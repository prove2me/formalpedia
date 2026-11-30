-- Prove2me | solution 1 for Avram2004.EX.S_Tplus_creep
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:05:04.409799+00:00
-- url     : https://prove2.me/submissions/0a1c3e95-e58c-4689-bd05-98c82d502f22

import Definitions.hex_4a.hex_cf.Def_Avram2004_EX_Defs

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Avram2004.EX.INFRA

open Avram2004.Markov92562e40

lemma iInf_coe_of_nonempty (S : Set ℝ≥0) (hS : S.Nonempty) :
    (⨅ t ∈ S, (t : WithTop ℝ≥0)) = ((sInf S : ℝ≥0) : WithTop ℝ≥0) := by
  rw [← sInf_image, WithTop.coe_sInf' hS (OrderBot.bddBelow S)]

lemma iInf_coe_of_empty (S : Set ℝ≥0) (hS : S = ∅) :
    (⨅ t ∈ S, (t : WithTop ℝ≥0)) = ⊤ := by
  rw [← sInf_image, hS]; simp

lemma of_iInf_coe_eq (S : Set ℝ≥0) (t₀ : ℝ≥0)
    (h : (⨅ t ∈ S, (t : WithTop ℝ≥0)) = (t₀ : WithTop ℝ≥0)) : S.Nonempty ∧ t₀ = sInf S := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [iInf_coe_of_empty S hS] at h; exact absurd h WithTop.top_ne_coe
  · refine ⟨hS, ?_⟩
    rw [iInf_coe_of_nonempty S hS] at h
    exact (WithTop.coe_injective h).symm

lemma le_at_sInf (f : ℝ≥0 → ℝ) (hrc : ∀ t, ContinuousWithinAt f (Set.Ici t) t) (a : ℝ)
    (S : Set ℝ≥0) (hS : S.Nonempty) (hsub : ∀ t ∈ S, f t ≤ a) : f (sInf S) ≤ a := by
  by_contra h
  push Not at h
  have hev : ∀ᶠ t in 𝓝[≥] (sInf S), a < f t := (hrc _).eventually (lt_mem_nhds h)
  obtain ⟨u, hu, hsub'⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hev
  have hut : u ≤ sInf S := by
    apply le_csInf hS
    intro x hx
    by_contra hxu
    push Not at hxu
    have hx1 : sInf S ≤ x := csInf_le (OrderBot.bddBelow S) hx
    exact absurd (hsub x hx) (not_le.mpr (hsub' ⟨hx1, hxu⟩))
  exact absurd hu (not_lt.mpr hut)

theorem S_Tminus_le_pf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) (x a : ℝ) (ω : Ω) (t : ℝ≥0)
    (ht : Exit.Tminus x X a ω = (t : WithTop ℝ≥0)) : x + X t ω ≤ a := by
  obtain ⟨hne, rfl⟩ := of_iInf_coe_eq _ t ht
  exact le_at_sInf (fun r => x + X r ω)
    (fun r => continuousWithinAt_const.add (hX.right_continuous ω r)) a _ hne (fun s hs => hs.2)

theorem S_Tplus_creep_pf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) {x b : ℝ} (hxb : x < b) (ω : Ω) (t : ℝ≥0)
    (ht : Exit.Tplus x X b ω = (t : WithTop ℝ≥0)) : x + X t ω = b := by
  obtain ⟨hne, rfl⟩ := of_iInf_coe_eq _ t ht
  set S := {t : ℝ≥0 | 0 < t ∧ b ≤ x + X t ω}
  have hge : b ≤ x + X (sInf S) ω := by
    have := le_at_sInf (fun r => -(x + X r ω))
      (fun r => (continuousWithinAt_const.add (hX.right_continuous ω r)).neg) (-b) S hne
      (fun s hs => by simp only [neg_le_neg_iff]; exact hs.2)
    simpa using this
  have hpos : 0 < sInf S := by
    rcases eq_or_lt_of_le (zero_le : (0:ℝ≥0) ≤ sInf S) with h | h
    · rw [← h, hX.start_zero] at hge; linarith
    · exact h
  have hbefore : ∀ s, s < sInf S → x + X s ω < b := by
    intro s hs
    rcases eq_or_lt_of_le (zero_le : (0:ℝ≥0) ≤ s) with h | h
    · rw [← h, hX.start_zero]; linarith
    · by_contra hc
      push Not at hc
      exact absurd (csInf_le (OrderBot.bddBelow S) ⟨h, hc⟩) (not_le.mpr hs)
  obtain ⟨l, hl⟩ := hX.left_limits ω _ hpos
  have : (𝓝[<] (sInf S)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hpos⟩
  have hlim : Function.leftLim (fun r => X r ω) (sInf S) = l := leftLim_eq_of_tendsto hl
  have hla : x + l ≤ b := by
    have : Tendsto (fun r => x + X r ω) (𝓝[<] (sInf S)) (𝓝 (x + l)) := hl.const_add x
    exact le_of_tendsto this (eventually_nhdsWithin_of_forall fun s hs => (hbefore s hs).le)
  have := hX.no_positive_jumps ω _ hpos
  rw [hlim] at this
  linarith


end Avram2004.EX.INFRA

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open Avram2004 Avram2004.EX Avram2004.Markov92562e40

theorem solution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) {x b : ℝ} (hxb : x < b) (ω : Ω) (t : ℝ≥0)
    (ht : Exit.Tplus x X b ω = (t : WithTop ℝ≥0)) : x + X t ω = b :=
  @Avram2004.EX.INFRA.S_Tplus_creep_pf Ω _ P X hX x b hxb ω t ht
