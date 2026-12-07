-- Prove2me | solution 1 for ClusterDecomp.proposition_3_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T10:36:18.079858+00:00
-- url     : https://prove2.me/submissions/e392d72f-3f17-4a2a-8433-0294378b435f

import Mathlib
import Definitions.hex_91.hex_01.Def_ClusterDecomp_IsFairCut

open Finset
open scoped ENNReal

theorem solution {W : Type*} [Fintype W] [DecidableEq W] (c : W → W → ℝ) (s t : W)
    (S : Finset W) (α : ℝ) (hα : 0 < α) (hS : ClusterDecomp.IsFairCut c s t S α) :
    s ∈ S ∧ t ∉ S ∧ ∀ S' : Finset W, s ∈ S' → t ∉ S' →
      ClusterDecomp.cutCap c S Sᶜ ≤ α * ClusterDecomp.cutCap c S' S'ᶜ := by
  obtain ⟨hs, ht, f, hskew, hfeas, hcons, hfair⟩ := hS
  -- the net flow across any s,t-cut equals the net flow out of s
  have key : ∀ S' : Finset W, s ∈ S' → t ∉ S' →
      ∑ u ∈ S', ∑ v ∈ S'ᶜ, f u v = ∑ v, f s v := by
    intro S' hs' ht'
    have h1 : ∑ u ∈ S', ∑ v, f u v = ∑ v, f s v := by
      refine Finset.sum_eq_single_of_mem s hs' (fun x hx hxs => hcons x hxs ?_)
      rintro rfl; exact ht' hx
    have h2 : ∑ u ∈ S', ∑ v ∈ S', f u v = 0 := by
      have : ∑ u ∈ S', ∑ v ∈ S', f u v = -∑ u ∈ S', ∑ v ∈ S', f u v := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun u _ => by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun v _ => hskew v u
      linarith
    have h3 : ∀ u, ∑ v, f u v = ∑ v ∈ S', f u v + ∑ v ∈ S'ᶜ, f u v :=
      fun u => (Finset.sum_add_sum_compl S' (f u)).symm
    have h4 := h3 s
    rw [Finset.sum_congr rfl fun u _ => h3 u, Finset.sum_add_distrib] at h1
    linarith
  refine ⟨hs, ht, fun S' hs' ht' => ?_⟩
  have hlow : ClusterDecomp.cutCap c S Sᶜ / α ≤ ∑ v, f s v := by
    rw [← key S hs ht, ClusterDecomp.cutCap, Finset.sum_div]
    refine Finset.sum_le_sum fun u hu => ?_
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun v hv => hfair u hu v (Finset.mem_compl.mp hv)
  have hup : ∑ v, f s v ≤ ClusterDecomp.cutCap c S' S'ᶜ := by
    rw [← key S' hs' ht', ClusterDecomp.cutCap]
    exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => (le_abs_self _).trans (hfeas u v)
  rw [div_le_iff₀ hα] at hlow
  nlinarith
