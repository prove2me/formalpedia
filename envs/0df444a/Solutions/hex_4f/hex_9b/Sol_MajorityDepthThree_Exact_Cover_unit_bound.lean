-- Prove2me | solution 1 for MajorityDepthThree.Exact.Cover.unit_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:19:22.537187+00:00
-- url     : https://prove2.me/submissions/78367c0b-88ff-470d-978d-65589febd50e

import Definitions.hex_1b.hex_7b.Def_MajorityDepthThree_Exact_CoverInduction
import Theorems.hex_56.hex_56.Thm_MajorityDepthThree_Exact_Cover_residual_transversals
import Theorems.hex_2e.hex_39.Thm_MajorityDepthThree_Exact_Cover_restriction_cover_bound

set_option autoImplicit false

namespace MajorityDepthThree.Exact.ENGBUnit

theorem engbu_mem_trans {α : Type} [DecidableEq α] (V S : Finset α) (F : CNF α) :
    S ∈ transversals V F ↔ S ⊆ V ∧ ∀ c ∈ F, c.Holds S := by
  unfold transversals
  simp [Finset.mem_filter, Finset.mem_powerset]

end MajorityDepthThree.Exact.ENGBUnit

open MajorityDepthThree.Exact MajorityDepthThree.Exact.ENGBUnit

theorem solution {α : Type} [DecidableEq α] (V U : Finset α) (G : CNF α)
    (hv : ValidCNF V G) (hm : Monotone G)
    (hU : ∀ x ∈ U, (({x} : Finset α), (∅ : Finset α)) ∈ G) (ω : ℝ)
    (hb : coverValue (transversals (V \ U) (G.filter (fun c => Disjoint c.1 U))) r q ≤
      ω * p ^ (V \ U).card) :
    coverValue (transversals V G) r q ≤ (1 / 2 : ℝ) ^ U.card * ω * p ^ V.card := by
  classical
  have hUV : U ⊆ V := by
    intro x hx
    exact (hv _ (hU x hx)).1 (Finset.mem_singleton_self x)
  let ρ : Restriction V :=
    { pos := U, neg := ∅, pos_sub := hUV, neg_sub := Finset.empty_subset _,
      disjoint := Finset.disjoint_empty_right _, extra := ∅,
      extra_valid := by intro c hc; simp at hc }
  have hs : ρ.support = U := by simp [Restriction.support, ρ]
  have hr : restrictCNF G ρ = G.filter (fun c => Disjoint c.1 U) := by
    unfold restrictCNF
    rw [show ρ.extra = ∅ from rfl, Finset.union_empty, hs]
    ext c
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨d, ⟨hd, hd1, _⟩, rfl⟩
      have h1 : d.1 \ U = d.1 := Finset.sdiff_eq_self_of_disjoint hd1
      have h2 : d.2 = ∅ := hm d hd
      rw [h1, h2, Finset.empty_sdiff, ← h2]
      exact ⟨hd, hd1⟩
    · rintro ⟨hc, hc1⟩
      refine ⟨c, ⟨hc, hc1, ?_⟩, ?_⟩
      · rw [hm c hc]; exact Finset.disjoint_empty_left _
      · have h1 : c.1 \ U = c.1 := Finset.sdiff_eq_self_of_disjoint hc1
        have h2 : c.2 = ∅ := hm c hc
        rw [h1, h2, Finset.empty_sdiff, ← h2]
  have hcompat : ∀ S ∈ transversals V G, Compatible (transversals V G) ρ S := by
    intro S hS
    have hS' := (engbu_mem_trans V S G).mp hS
    have hUS : U ⊆ S := by
      intro x hx
      rcases hS'.2 _ (hU x hx) with h | h
      · obtain ⟨y, hy⟩ := h
        rw [Finset.mem_inter, Finset.mem_singleton] at hy
        rw [← hy.2]; exact hy.1
      · simp at h
    refine ⟨hUS, ?_⟩
    rw [Cover.residual_transversals V G hv ρ, hr, hs, engbu_mem_trans]
    refine ⟨Finset.sdiff_subset_sdiff hS'.1 (subset_refl _), ?_⟩
    intro c hc
    rw [Finset.mem_filter] at hc
    rcases hS'.2 c hc.1 with h | h
    · left
      obtain ⟨y, hy⟩ := h
      rw [Finset.mem_inter] at hy
      refine ⟨y, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hy.1, ?_⟩, hy.2⟩⟩
      exact Finset.disjoint_left.mp hc.2 hy.2
    · rw [hm c hc.1] at h
      simp at h
  have key := Cover.restriction_cover_bound V G hv (fun _ : Fin 1 => ρ) (fun _ => 1)
    (fun _ => ω) (fun _ => zero_le_one)
    (by
      intro S hS
      have hfilt : Finset.univ.filter
          (fun i : Fin 1 => Compatible (transversals V G) ρ S) = Finset.univ :=
        Finset.filter_true_of_mem (fun i _ => hcompat S hS)
      rw [hfilt]
      simp [ρ])
    (by
      intro _
      rw [hr, hs]; exact hb)
  refine key.trans (le_of_eq ?_)
  have h1 : ρ.neg.card = 0 := rfl
  have h2 : ρ.pos.card = U.card := rfl
  simp only [h1, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, pow_zero]
  ring
