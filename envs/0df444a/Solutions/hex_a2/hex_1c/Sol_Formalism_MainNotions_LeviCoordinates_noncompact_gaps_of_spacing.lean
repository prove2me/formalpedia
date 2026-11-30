-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.noncompact_gaps_of_spacing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:31:24.919706+00:00
-- url     : https://prove2.me/submissions/3a101341-7ac5-4f0f-9c24-6ef9a0cf4490

import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_e1.hex_d7.Def_Formalism_FlagUnipotentLattices_ThirdHeightFromSecond
import Definitions.hex_de.hex_94.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ExistsTowerOfLocalSetting
import Theorems.hex_ab.hex_73.Thm_Formalism_MainNotions_LeviCoordinates_mem_discrete_params_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.BasicNotions Formalism.BasicNotions.TH
private theorem noncompact_gaps_of_spacing_lemma {D : D7} (P : TPar D) (g : ℚ) (τ : D.what₂.Tau) (j : ℕ) (M3 : ℚ)
    (hM : 0 ≤ M3) (hg : 2 * M3 + (P.t : ℚ) + 3 ≤ g)
    (h1 : ∀ τ i (h0 : 0 < D.R.m), -P.b τ ⟨0, h0⟩ < P.v τ i)
    (h2 : ∀ τ (i i' : Fin D.R.m), i < i' → g ≤ P.b τ i' - P.b τ i)
    (h3 : ∀ τ (i : Fin D.R.m) (h : i.1 + 1 < D.R.m), P.e τ i < P.b τ ⟨i.1 + 1, h⟩)
    (i : Fin D.R.m) (hji : j < i.1) (w : ℚ)
    (hw : (∃ i', w = P.v τ i') ∨ (∃ i' : Fin D.R.m, w = -P.b τ i' ∧ i' ≠ i) ∨
      (∃ i' : Fin D.R.m, i'.1 < j ∧ ∃ a : ℕ, a < P.t ∧ w = -P.e τ i' + ((P.t : ℚ) - 1) / 2 - a)) :
    M3 < |w - -P.b τ i| := by
  have hi := i.isLt
  have ht0 : (0:ℚ) ≤ (P.t : ℚ) := Nat.cast_nonneg _
  rcases hw with ⟨i', rfl⟩ | ⟨i', rfl, hne⟩ | ⟨i', hi'j, a, ha, rfl⟩
  · have h0 : 0 < D.R.m := by omega
    have e1 := h1 τ i' h0
    have e2 := h2 τ ⟨0, h0⟩ i (Fin.lt_def.mpr (show 0 < i.1 by omega))
    rw [abs_of_pos (by linarith)]
    linarith
  · rcases lt_or_gt_of_ne hne with h | h
    · have := h2 τ i' i h
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have := h2 τ i i' h
      rw [abs_of_nonpos (by linarith)]
      linarith
  · have hlt : i'.1 + 1 < D.R.m := by omega
    have e3 := h3 τ i' hlt
    have e4 := h2 τ ⟨i'.1 + 1, hlt⟩ i (Fin.lt_def.mpr (show i'.1 + 1 < i.1 by omega))
    have ha' : (a : ℚ) + 1 ≤ (P.t : ℚ) := by exact_mod_cast Nat.succ_le_of_lt ha
    rw [abs_of_pos (by linarith)]
    linarith
end Formalism.MainNotions.LeviCoordinates
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.BasicNotions Formalism.BasicNotions.TH
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution {D : D7} (P : TPar D) (g : ℚ)
    (hg : 2 * ((D.R.r + D.R.m * P.t : ℕ) : ℚ) ^ 3 + (P.t : ℚ) + 3 ≤ g)
    (h1 : ∀ τ i (h0 : 0 < D.R.m), -P.b τ ⟨0, h0⟩ < P.v τ i)
    (h2 : ∀ τ (i i' : Fin D.R.m), i < i' → g ≤ P.b τ i' - P.b τ i)
    (h3 : ∀ τ (i : Fin D.R.m) (h : i.1 + 1 < D.R.m), P.e τ i < P.b τ ⟨i.1 + 1, h⟩) : NCGaps P := by
  intro j hj τ x hx y hy hxy
  have hM : (0:ℚ) ≤ ((D.R.r + D.R.m * P.t : ℕ) : ℚ) ^ 3 := by positivity
  obtain ⟨w, hw, hxc⟩ := mem_discrete_params_iff P j τ x hx
  obtain ⟨w', hw', hyc⟩ := mem_discrete_params_iff P j τ y hy
  have hd : x.1 - y.1 = w - w' := by rw [hw, hw']; ring
  rw [hd]
  cases hx2 : x.2 <;> cases hy2 : y.2
  · exact absurd (hx2.trans hy2.symm) hxy
  · rw [hx2] at hxc
    rw [hy2] at hyc
    obtain ⟨i, rfl, hi⟩ : ∃ i : Fin D.R.m, w = -P.b τ i ∧ ¬ (i.1 ≤ j ∨ Even (i.1 - j)) := by
      rcases hxc with ⟨h, -⟩ | ⟨i, hwi, hiff⟩ | ⟨h, -⟩
      · exact absurd h Bool.false_ne_true
      · exact ⟨i, hwi, fun h => absurd (hiff.mpr h) Bool.false_ne_true⟩
      · exact absurd h Bool.false_ne_true
    have hji : j < i.1 := by
      by_contra hc
      exact hi (Or.inl (by omega))
    have hy' : (∃ i', w' = P.v τ i') ∨ (∃ i' : Fin D.R.m, w' = -P.b τ i' ∧ i' ≠ i) ∨
        (∃ i' : Fin D.R.m, i'.1 < j ∧ ∃ a : ℕ, a < P.t ∧ w' = -P.e τ i' + ((P.t : ℚ) - 1) / 2 - a) := by
      rcases hyc with ⟨-, i', h⟩ | ⟨i', h, hiff⟩ | ⟨-, i', hlt, a, ha, h⟩
      · exact Or.inl ⟨i', h⟩
      · refine Or.inr (Or.inl ⟨i', h, ?_⟩)
        rintro rfl
        exact hi (hiff.mp rfl)
      · exact Or.inr (Or.inr ⟨i', hlt, a, ha, h⟩)
    rw [abs_sub_comm]
    exact noncompact_gaps_of_spacing_lemma P g τ j _ hM hg h1 h2 h3 i hji w' hy'
  · rw [hx2] at hxc
    rw [hy2] at hyc
    obtain ⟨i, rfl, hi⟩ : ∃ i : Fin D.R.m, w' = -P.b τ i ∧ ¬ (i.1 ≤ j ∨ Even (i.1 - j)) := by
      rcases hyc with ⟨h, -⟩ | ⟨i, hwi, hiff⟩ | ⟨h, -⟩
      · exact absurd h Bool.false_ne_true
      · exact ⟨i, hwi, fun h => absurd (hiff.mpr h) Bool.false_ne_true⟩
      · exact absurd h Bool.false_ne_true
    have hji : j < i.1 := by
      by_contra hc
      exact hi (Or.inl (by omega))
    have hx' : (∃ i', w = P.v τ i') ∨ (∃ i' : Fin D.R.m, w = -P.b τ i' ∧ i' ≠ i) ∨
        (∃ i' : Fin D.R.m, i'.1 < j ∧ ∃ a : ℕ, a < P.t ∧ w = -P.e τ i' + ((P.t : ℚ) - 1) / 2 - a) := by
      rcases hxc with ⟨-, i', h⟩ | ⟨i', h, hiff⟩ | ⟨-, i', hlt, a, ha, h⟩
      · exact Or.inl ⟨i', h⟩
      · refine Or.inr (Or.inl ⟨i', h, ?_⟩)
        rintro rfl
        exact hi (hiff.mp rfl)
      · exact Or.inr (Or.inr ⟨i', hlt, a, ha, h⟩)
    exact noncompact_gaps_of_spacing_lemma P g τ j _ hM hg h1 h2 h3 i hji w hx'
  · exact absurd (hx2.trans hy2.symm) hxy
end Formalism.MainNotions.LeviCoordinates
