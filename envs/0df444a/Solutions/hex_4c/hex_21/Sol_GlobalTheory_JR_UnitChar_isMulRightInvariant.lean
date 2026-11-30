-- Prove2me | solution 1 for GlobalTheory.JR.UnitChar.isMulRightInvariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:47:08.289215+00:00
-- url     : https://prove2.me/submissions/99fe8636-a442-444c-8d83-a8f9fc63bc48

import Mathlib
import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_78.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjTransposeVecMulVecSelf
import Definitions.hex_81.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCompactIntMatrix
import Definitions.hex_69.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryGroupPositiveCharacterTrivialAndUnimodula
import Theorems.hex_0c.hex_38.Thm_GlobalTheory_JR_UnitChar_hom_eq_one_of_bddPow
import Theorems.hex_16.hex_32.Thm_GlobalTheory_JR_UnitChar_real_eq_one
import Theorems.hex_f9.hex_a3.Thm_GlobalTheory_JR_UnitChar_two_ne_zero_of_unram
import Theorems.hex_f8.hex_7f.Thm_GlobalTheory_JR_UnitChar_isCompact_bdd
import Theorems.hex_3f.hex_72.Thm_GlobalTheory_JR_UnitChar_bddPow_inv
import Theorems.hex_11.hex_91.Thm_GlobalTheory_JR_MeasExist_isOpen_uO


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.UnitChar
variable {E : Type} [NontriviallyNormedField E] [StarRing E]
variable {F : Type} [NontriviallyNormedField F] [NormedAlgebra F E]
namespace GlobalTheory.JR.UnitChar
theorem _root_.solution [hU : Unram F E] (r : ℕ) (M : Meas r F E) :
    letI := M.mU; M.μU.IsMulRightInvariant := by
  letI := M.mU
  haveI := M.bU
  haveI := M.haarU
  haveI := hU.ultraE
  haveI := hU.lcE
  haveI : ProperSpace E := ProperSpace.of_locallyCompactSpace E
  haveI : NormedStarGroup E := ⟨fun y => (hU.norm_star y).le⟩
  haveI : SecondCountableTopology (Matrix (Fin r) (Fin r) E) :=
    inferInstanceAs (SecondCountableTopology (Fin r → Fin r → E))
  haveI : LocallyCompactSpace (Matrix (Fin r) (Fin r) E) :=
    inferInstanceAs (LocallyCompactSpace (Fin r → Fin r → E))
  haveI : LocallyCompactSpace (unitaryGroup (Fin r) E) :=
    (isClosed_unitary (R := Matrix (Fin r) (Fin r) E)).locallyCompactSpace
  haveI : SecondCountableTopology (unitaryGroup (Fin r) E) :=
    (isClosed_unitary (R := Matrix (Fin r) (Fin r) E)).isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  have hmap : ∀ g, Measure.map (· * g) M.μU = (Measure.modularCharacter g) • M.μU := fun g => by
    change _ = Measure.modularCharacterFun g • _
    rw [Measure.modularCharacterFun_eq_haarScalarFactor M.μU g]
    exact Measure.isMulLeftInvariant_eq_smul _ _
  have hK : MeasurableSet (uO r E : Set (unitaryGroup (Fin r) E)) := (MeasExist.isOpen_uO r E).measurableSet
  have hbound : ∀ C : ℝ, 0 ≤ C → ∀ h : unitaryGroup (Fin r) E,
      (∀ i j, ‖((h⁻¹ : unitaryGroup (Fin r) E) : Matrix (Fin r) (Fin r) E) i j‖ ≤ C) →
      (Measure.modularCharacter h : ENNReal) ≤
        M.μU {x | ∀ i j, ‖(x : Matrix (Fin r) (Fin r) E) i j‖ ≤ C} := by
    intro C hC h hh
    have e1 : (Measure.map (· * h) M.μU) (uO r E) = (Measure.modularCharacter h • M.μU) (uO r E) := by
      rw [hmap h]
    rw [Measure.map_apply (measurable_mul_const h) hK, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, M.volU, mul_one] at e1
    rw [← e1]
    apply measure_mono
    intro x hx i j
    have hx' : (x : Matrix (Fin r) (Fin r) E) =
        ((x * h : unitaryGroup (Fin r) E) : Matrix (Fin r) (Fin r) E) *
          ((h⁻¹ : unitaryGroup (Fin r) E) : Matrix (Fin r) (Fin r) E) := by
      rw [← MulMemClass.coe_mul, mul_inv_cancel_right]
    rw [hx', Matrix.mul_apply]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC
    intro l _
    rw [norm_mul]
    calc _ ≤ 1 * C := mul_le_mul (hx i l) (hh l j) (norm_nonneg _) zero_le_one
      _ = C := one_mul C
  have hone : ∀ g : unitaryGroup (Fin r) E, Measure.modularCharacter g = 1 := by
    refine hom_eq_one_of_bddPow hU.norm_star (two_ne_zero_of_unram (F := F))
      (Measure.modularCharacter (G := unitaryGroup (Fin r) E)) (fun g hg => ?_)
    obtain ⟨B, hB⟩ := hg
    obtain ⟨B', hB'⟩ := bddPow_inv hU.norm_star ⟨B, hB⟩
    set C := max (max B B') 0 with hC
    have hfin : M.μU {x | ∀ i j, ‖(x : Matrix (Fin r) (Fin r) E) i j‖ ≤ C} ≠ ⊤ :=
      ((isCompact_bdd r C).measure_lt_top).ne
    set T := (M.μU {x | ∀ i j, ‖(x : Matrix (Fin r) (Fin r) E) i j‖ ≤ C}).toNNReal
    have key : ∀ h : unitaryGroup (Fin r) E,
        (∀ i j, ‖((h⁻¹ : unitaryGroup (Fin r) E) : Matrix (Fin r) (Fin r) E) i j‖ ≤ C) →
        (Measure.modularCharacter h : ℝ) ≤ T := by
      intro h hh
      have h1 := ENNReal.toNNReal_mono hfin (hbound C (le_max_right _ _) h hh)
      rw [ENNReal.toNNReal_coe] at h1
      exact_mod_cast h1
    have hxy : (Measure.modularCharacter g : ℝ) * (Measure.modularCharacter g⁻¹ : ℝ) = 1 := by
      rw [← NNReal.coe_mul, ← map_mul, mul_inv_cancel, map_one, NNReal.coe_one]
    apply NNReal.coe_injective
    rw [NNReal.coe_one]
    refine real_eq_one (Measure.modularCharacterFun_pos g) (Measure.modularCharacterFun_pos g⁻¹) hxy (C := T)
      (fun n => ?_) (fun n => ?_)
    · change ((Measure.modularCharacter g : NNReal) : ℝ) ^ n ≤ T
      rw [← NNReal.coe_pow, ← map_pow]
      refine key _ fun i j => ?_
      rw [← inv_pow]
      exact (hB' n i j).trans ((le_max_right _ _).trans (le_max_left _ _))
    · change ((Measure.modularCharacter g⁻¹ : NNReal) : ℝ) ^ n ≤ T
      rw [← NNReal.coe_pow, ← map_pow]
      refine key _ fun i j => ?_
      rw [inv_pow, inv_inv]
      exact (hB n i j).trans ((le_max_left _ _).trans (le_max_left _ _))
  exact ⟨fun g => by rw [hmap g, hone g, one_smul]⟩
end GlobalTheory.JR.UnitChar
