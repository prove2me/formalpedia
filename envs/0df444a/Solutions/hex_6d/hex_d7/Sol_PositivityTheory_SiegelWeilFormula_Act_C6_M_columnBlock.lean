-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Act.C6.M.columnBlock
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:44:56.773568+00:00
-- url     : https://prove2.me/submissions/e8060140-19b2-4650-a940-eb8bd3caffa0

import Definitions.hex_11.hex_4d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ParabolicBlockForms_UpperBlockRankOneUpdate
import Definitions.hex_b9.hex_4f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnfoldingCompactness_IncMTranspose
import Definitions.hex_8a.hex_6a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ShiftCoordinatesColumn
import Theorems.hex_3e.hex_68.Thm_PositivityTheory_SiegelWeilFormula_Act_C6_M_U_apply
import Theorems.hex_e0.hex_96.Thm_PositivityTheory_SiegelWeilFormula_Act_C6_M_col_c
import Theorems.hex_1a.hex_ff.Thm_PositivityTheory_SiegelWeilFormula_Act_C6_M_qms_inl
import Theorems.hex_d3.hex_81.Thm_PositivityTheory_SiegelWeilFormula_Act_C6_M_qms_inr
import Theorems.hex_49.hex_f9.Thm_PositivityTheory_SiegelWeilFormula_Act_C6_M_shift_coordinates_column

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix PositivityTheory.SiegelWeilFormula.Act.C4.Bq
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C6 PositivityTheory.SiegelWeilFormula.Act.C6.M
variable {R : Type} [CommRing R] (s : R →+* R) (e : R) {n : ℕ} (i₀ : Fin n)
variable {s e i₀}
theorem solution (hs : ∀ a, s (s a) = a) (he : e * e = 1) (hse : s e = e) {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R}
    (hU : U s e M) (hN : NQ (Sum.inl i₀) (Sum.inr i₀) M) :
    M (Sum.inr i₀) (Sum.inr i₀) = 1 ∧ (∀ k, k ≠ i₀ → s (M (Sum.inr k) (Sum.inr i₀)) = -M (Sum.inl i₀) (Sum.inl k)) ∧
      ∀ k, k ≠ i₀ → s (M (Sum.inl k) (Sum.inr i₀)) = -(e * M (Sum.inl i₀) (Sum.inr k)) := by
  set W : Fin n ⊕ Fin n → R := fun r => (kunf.jw n e * M.map s) r (Sum.inr i₀) with hW
  have hyy : s (M (Sum.inr i₀) (Sum.inr i₀)) = 1 := by
    have h1 := U_apply hU (Sum.inl i₀) (Sum.inr i₀)
    rw [shift_coordinates_column hN W] at h1
    simp only [hW, qms_inl] at h1
    simpa [kunf.jw] using h1
  refine ⟨by rw [← hs (M _ _), hyy, map_one], fun k hk => ?_, fun k hk => ?_⟩
  · have h1 := U_apply hU (Sum.inl k) (Sum.inr i₀)
    rw [col_c hN (by simpa using hk) (by simp) W] at h1
    have h2 : s (M (Sum.inr k) (Sum.inr i₀)) + M (Sum.inl i₀) (Sum.inl k) = 0 := by
      simp only [hW, qms_inl, hyy, mul_one] at h1
      simpa [kunf.jw, Matrix.one_apply_ne hk] using h1
    exact eq_neg_of_add_eq_zero_left h2
  · have h1 := U_apply hU (Sum.inr k) (Sum.inr i₀)
    rw [col_c hN (by simp) (by simpa using hk) W] at h1
    have h2 : e * s (M (Sum.inl k) (Sum.inr i₀)) + M (Sum.inl i₀) (Sum.inr k) = 0 := by
      simp only [hW, qms_inl, qms_inr, hyy, mul_one] at h1
      simpa [kunf.jw] using h1
    have h3 := eq_neg_of_add_eq_zero_left h2
    calc s (M (Sum.inl k) (Sum.inr i₀)) = e * (e * s (M (Sum.inl k) (Sum.inr i₀))) := by rw [← mul_assoc, he, one_mul]
      _ = -(e * M (Sum.inl i₀) (Sum.inr k)) := by rw [h3, mul_neg]
