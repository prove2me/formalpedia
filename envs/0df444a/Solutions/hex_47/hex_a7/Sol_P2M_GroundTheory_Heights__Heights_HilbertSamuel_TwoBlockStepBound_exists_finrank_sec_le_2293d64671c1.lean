-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockStepBound_exists_finrank_sec_le_2293d64671c1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:09:46.441232+00:00
-- url     : https://prove2.me/submissions/12b56c20-6ebc-4d84-99cb-f680cb82688f

import Mathlib
import Definitions.hex_b4.hex_18.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockStepBound
import Definitions.hex_6c.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChangeOfLatticeNested
import Definitions.hex_95.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHilbert
import Definitions.hex_69.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenericFibre
import Definitions.hex_ae.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionsRank
import Definitions.hex_c7.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockStepBound
import Theorems.hex_2d.hex_23.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLatticeNested_proof_20a15653fe52
import Theorems.hex_bc.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_proof_3f3908ca59bd
import Theorems.hex_ca.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenericFibre_proof_60b7ad25b3a7
import Theorems.hex_88.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsRank_proof_77976d85e27e
import Theorems.hex_12.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_GenericFibreDim_proof_78a7cae5f150


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Module
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockStepBound
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockStepBound
theorem _root_.solution (hRank : RankOfSections.Statement) {x : Ix κ → Ω} {D : ℕ}
    (hX : IsArithVar (ι := GlobalTheory κ) (coordIdeal ℤ x) (D + 1)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ m : ℕ, 1 ≤ m → (finrank ℤ (sec ℤ x m) : ℝ) ≤ R * (m : ℝ) ^ D := by
  obtain ⟨hqP, hqd⟩ := GenericFibre.proof Ω κ x D hX
  obtain ⟨C, hC⟩ := hRank κ _ D hqP hqd
  set δ : ℝ := (GroundTheory.Heights₂.Heights.NumbersDVR.intNum ℚ
    ((coordIdeal ℤ x).map (MvPolynomial.map (Int.castRingHom ℚ))) (fun _ : Fin D => fun _ => (1 : ℤ)) : ℝ)
  refine ⟨|δ| + |C| * 2 ^ D, by positivity, fun m hm => ?_⟩
  have e : (GroundTheory.Heights₂.Heights.NumbersDVR.hilbFn (ι := GlobalTheory κ)
      ((coordIdeal ℤ x).map (MvPolynomial.map (Int.castRingHom ℚ))) (fun _ => (m : ℤ)) : ℝ) =
      (finrank ℤ (sec ℤ x m) : ℝ) := by exact_mod_cast SectionsRank.proof Ω κ x m
  have h := (abs_le.mp (hC m)).2
  rw [e] at h
  have ht : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0 : ℝ) ≤ (m : ℝ) ^ D := by positivity
  have h1 : ((m : ℝ) + 1) ^ ((D : ℝ) - 1) ≤ ((m : ℝ) + 1) ^ D := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h2 : ((m : ℝ) + 1) ^ D ≤ 2 ^ D * (m : ℝ) ^ D := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) D
  have h3 : δ * (m : ℝ) ^ D / D.factorial ≤ |δ| * (m : ℝ) ^ D := by
    have hf : (1 : ℝ) ≤ D.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero D)
    rw [div_le_iff₀ (by linarith)]
    calc δ * (m : ℝ) ^ D ≤ |δ| * (m : ℝ) ^ D := mul_le_mul_of_nonneg_right (le_abs_self δ) hp
      _ ≤ |δ| * (m : ℝ) ^ D * D.factorial := le_mul_of_one_le_right (by positivity) hf
  have h4 : C * ((m : ℝ) + 1) ^ ((D : ℝ) - 1) ≤ |C| * (2 ^ D * (m : ℝ) ^ D) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (h1.trans h2) (abs_nonneg C))
  nlinarith
end GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockStepBound
