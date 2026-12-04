-- Prove2me | solution 1 for GlobalTheory.RealLift.GenLift.intw_fMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T17:12:04.252239+00:00
-- url     : https://prove2.me/submissions/69e3cdd9-8d90-46f9-8cd3-61a6fefe7e95

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_d2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinFirst
import Definitions.hex_48.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockJointHarmonicsHighestWeightEqBotOfNotShape
import Definitions.hex_c2.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankFockJointHarmonicsHighestWeightOfShape
import Definitions.hex_ab.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JointShapeUniqueAndDegWEq
import Definitions.hex_49.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeights
import Definitions.hex_d4.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicsGradedCompactStable
import Definitions.hex_1e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJointShapeGenerated
import Theorems.hex_b8.hex_32.Thm_GlobalTheory_RealLift_GenLift_shiftMod_act
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.FockAlg.MinFirst
noncomputable section
open GlobalTheory GlobalTheory.RealLift GlobalTheory.RealLift.GenLift
variable {P Q R S : ℕ}
namespace GlobalTheory.RealLift.GenLift
theorem _root_.solution {x t : ℚ} {M : GKMod R S} {pr : Pol P Q R S →ₗ[ℂ] M.V} (hL : IsLift x t M pr) :
    Intw (chMod P Q x) (shiftMod M t) (fMap x t pr) := by
  refine ⟨fun X => LinearMap.ext fun f => ?_, fun Y => LinearMap.ext fun f => ?_⟩
  · change (1 : ℂ) ⊗ₜ[ℂ] pr (fockAct1 P Q R S X f) =
      TensorProduct.map (chAct P Q x X) LinearMap.id ((1 : ℂ) ⊗ₜ[ℂ] pr f)
    rw [TensorProduct.map_tmul, LinearMap.id_apply, hL.2.1 X f, chAct_apply, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  · change (1 : ℂ) ⊗ₜ[ℂ] pr (fockAct2 P Q R S Y f) =
      TensorProduct.map LinearMap.id ((shiftMod M t).act Y) ((1 : ℂ) ⊗ₜ[ℂ] pr f)
    rw [TensorProduct.map_tmul, LinearMap.id_apply, shiftMod_act, hL.2.2 Y f, add_sub_cancel_right]
end GlobalTheory.RealLift.GenLift
