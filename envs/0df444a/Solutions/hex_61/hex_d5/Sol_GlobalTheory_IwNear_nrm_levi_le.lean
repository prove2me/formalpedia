-- Prove2me | solution 1 for GlobalTheory.IwNear.nrm_levi_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:29:10.638275+00:00
-- url     : https://prove2.me/submissions/a4e3658a-d9da-4147-8fd2-200848ed9e49

import Mathlib
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_95.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagRadicalLowersLeviKeepsStatement
import Definitions.hex_74.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceLoweringMulKeepingIsotropicFlagStatement
import Definitions.hex_ca.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaFactorsNearOneGivenCompactFactor
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_c1.hex_94.Thm_GlobalTheory_FlagMeas_UnipRad_keeps
import Theorems.hex_f5.hex_6b.Thm_GlobalTheory_IwConst_hs_add
import Theorems.hex_8e.hex_15.Thm_GlobalTheory_IwConst_hs_nonneg
import Theorems.hex_2f.hex_cf.Thm_GlobalTheory_T_isotropicFlag_radical_lowers_levi_keeps
import Theorems.hex_20.hex_4d.Thm_GlobalTheory_T_trace_lowering_mul_keeping_isotropicFlag


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.IwConst
open GlobalTheory GlobalTheory.IwNear
open GlobalTheory.FlagLeviGroup
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.IwNear
theorem _root_.solution {a : ℕ} {j : Fin a → ℕ} {W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ)} (hW : IsIsoFlag ε j W)
    {u m : Formalism.REAL.UJ ε} (hu : u ∈ flagN ε W) (hm : m ∈ flagM ε W) :
    nrm (uMat m - 1) ≤ nrm (uMat (u * m) - 1) := by

  obtain ⟨hN, hM⟩ := GlobalTheory.T.isotropicFlag_radical_lowers_levi_keeps n ε a j W hW
  obtain ⟨htr, -, -, hmul⟩ := GlobalTheory.T.trace_lowering_mul_keeping_isotropicFlag n ε a j W hW
  have hX := hN u hu
  obtain ⟨hm1, hm2⟩ := hM m hm
  have hY : uMat m * (uMat m)ᴴ - uMat m ∈ keeps ε W := sub_mem (hmul _ hm1 _ hm2) hm1
  have e : uMat (u * m) - 1 = (uMat u - 1) * uMat m + (uMat m - 1) := by
    rw [show uMat (u * m) = uMat u * uMat m from rfl]
    noncomm_ring
  have key : ((((uMat u - 1) * uMat m) * (uMat m - 1)ᴴ).trace).re = 0 := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one,
      htr _ hX _ hY, Complex.zero_re]
  have hh : Formalism.REAL.hs (uMat m - 1) ≤ Formalism.REAL.hs (uMat (u * m) - 1) := by
    rw [e, hs_add, key]
    linarith [hs_nonneg ((uMat u - 1) * uMat m)]
  exact Real.sqrt_le_sqrt hh
end GlobalTheory.IwNear
