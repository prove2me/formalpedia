-- Prove2me | solution 1 for ReferencePricing.Myopic.myopic_underprices_along_paths
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T21:22:57.93868+00:00
-- url     : https://prove2.me/submissions/5f6ea0d2-cb92-4fb1-9e93-a71945a382e2

import Mathlib
import Definitions.hex_23.hex_86.Def_ReferencePricing_Myopic_Assumptions
import Definitions.hex_33.hex_fa.Def_ReferencePricing_Myopic_optPrice
import Definitions.hex_fc.hex_93.Def_ReferencePricing_Myopic_myopicPrice
import Theorems.hex_1e.hex_bb.Thm_ReferencePricing_Myopic_lemma1_myopicPrice_monotone
import Theorems.hex_33.hex_23.Thm_ReferencePricing_Myopic_myopicPrice_le_optPrice

open ReferencePricing.Myopic

lemma refpricing_sSup_Icc_mem (pbar : ℝ) (P : ℝ → Prop) (hpbar : 0 ≤ pbar) :
    sSup {p | p ∈ Set.Icc (0 : ℝ) pbar ∧ P p} ∈ Set.Icc (0 : ℝ) pbar := by
  set S := {p | p ∈ Set.Icc (0 : ℝ) pbar ∧ P p}
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h, Real.sSup_empty]; exact ⟨le_rfl, hpbar⟩
  · have hb : BddAbove S := ⟨pbar, fun p hp => hp.1.2⟩
    obtain ⟨q, hq⟩ := h
    exact ⟨le_trans hq.1.1 (le_csSup hb hq), csSup_le ⟨q, hq⟩ fun p hp => hp.1.2⟩

theorem solution (d : ℝ → ℝ) (R : ℝ → ℝ → ℝ) (α β pbar : ℝ)
    (hpbar : 0 < pbar) (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hR0 : ∀ r, R 0 r = 0) (hd : Differentiable ℝ d)
    (hA1 : Assumption1 d R pbar) (hA2 : Assumption2 R) (hA3 : Assumption3 d R pbar) :
    ∀ r₀ ∈ Set.Icc (0 : ℝ) pbar, ∀ t : ℕ,
      myopicState (profit d R) α pbar r₀ t ≤ statePath (profit d R) α β pbar r₀ t ∧
        myopicPricePath (profit d R) α pbar r₀ t ≤ pricePath (profit d R) α β pbar r₀ t := by
  intro r₀ hr₀
  have hmono := lemma1_myopicPrice_monotone d R pbar hpbar hR0 hd hA1 hA2 hA3
  have hle := myopicPrice_le_optPrice d R α β pbar hpbar hα₀ hα₁ hβ₀ hβ₁ hR0 hd hA1 hA2 hA3
  set f := myopicPrice (profit d R) pbar
  set g := optPrice (profit d R) α β pbar
  set m := myopicState (profit d R) α pbar r₀
  set s := statePath (profit d R) α β pbar r₀
  have hf : ∀ r, f r ∈ Set.Icc (0 : ℝ) pbar := fun r => refpricing_sSup_Icc_mem pbar _ hpbar.le
  have hg : ∀ r, g r ∈ Set.Icc (0 : ℝ) pbar := fun r => refpricing_sSup_Icc_mem pbar _ hpbar.le
  have hm1 : ∀ t, m (t + 1) = α * m t + (1 - α) * f (m t) := fun t => rfl
  have hs1 : ∀ t, s (t + 1) = α * s t + (1 - α) * g (s t) := fun t => rfl
  have hmmem : ∀ t, m t ∈ Set.Icc (0 : ℝ) pbar := by
    intro t; induction t with
    | zero => exact hr₀
    | succ t ih => rw [hm1]; constructor <;> nlinarith [ih.1, ih.2, (hf (m t)).1, (hf (m t)).2]
  have hsmem : ∀ t, s t ∈ Set.Icc (0 : ℝ) pbar := by
    intro t; induction t with
    | zero => exact hr₀
    | succ t ih => rw [hs1]; constructor <;> nlinarith [ih.1, ih.2, (hg (s t)).1, (hg (s t)).2]
  have hp : ∀ t, m t ≤ s t → f (m t) ≤ g (s t) := fun t h =>
    (hmono (hmmem t) (hsmem t) h).trans (hle _ (hsmem t))
  have hst : ∀ t, m t ≤ s t := by
    intro t; induction t with
    | zero => exact le_rfl
    | succ t ih => rw [hm1, hs1]; nlinarith [hp t ih]
  exact fun t => ⟨hst t, hp t (hst t)⟩
