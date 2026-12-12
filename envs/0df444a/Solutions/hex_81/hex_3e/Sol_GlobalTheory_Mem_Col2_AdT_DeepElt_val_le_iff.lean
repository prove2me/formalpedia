-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.AdT.DeepElt.val_le_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T07:06:03.746463+00:00
-- url     : https://prove2.me/submissions/1cb74441-b7bf-4a79-9a35-d9b955ffd789

import Mathlib
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_7f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicMatrixCongruenceBadPrimeIffCompletionStatement
import Definitions.hex_30.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NumberFieldGLDenseInCompletionGLTwoSidedStatement
import Definitions.hex_2c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryAdelicSupportedAtBadPrimePlaceStatement
import Definitions.hex_5d.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalAutomorphismCongruentNearFrameReading
import Definitions.hex_53.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalAutomorphismsNearSameAdelicCongruent
import Definitions.hex_42.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartFramesCongruentOneOfSameBadPlaceComponents
import Definitions.hex_de.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DeepElementConjRationalAtBadPrime
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.AdT GlobalTheory.Mem.Col2.AdT.DeepElt
open WithZero
variable {K : Type} [Field K] [Valued K (WithZero (Multiplicative ℤ))] {n : ℕ}
namespace GlobalTheory.Mem.Col2.AdT.DeepElt
theorem _root_.solution (π m : K) {N : ℕ} (hπ : Valued.v π = exp (-(N : ℤ))) :
    Valued.v (π⁻¹ * m) ≤ 1 ↔ Valued.v m ≤ exp (-(N : ℤ)) := by
  rw [map_mul, map_inv₀, hπ]
  have h0 : (exp (-(N : ℤ)) : WithZero (Multiplicative ℤ)) ≠ 0 := exp_ne_zero
  constructor
  · intro h
    calc Valued.v m = exp (-(N : ℤ)) * ((exp (-(N : ℤ)))⁻¹ * Valued.v m) := by
          rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]
      _ ≤ exp (-(N : ℤ)) * 1 := mul_le_mul' le_rfl h
      _ = _ := mul_one _
  · intro h
    calc (exp (-(N : ℤ)))⁻¹ * Valued.v m ≤ (exp (-(N : ℤ)))⁻¹ * exp (-(N : ℤ)) := mul_le_mul' le_rfl h
      _ = 1 := inv_mul_cancel₀ h0
end GlobalTheory.Mem.Col2.AdT.DeepElt
