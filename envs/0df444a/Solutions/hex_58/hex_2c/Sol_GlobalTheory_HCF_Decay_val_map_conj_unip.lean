-- Prove2me | solution 1 for GlobalTheory.HCF.Decay.val_map_conj_unip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:16:06.323529+00:00
-- url     : https://prove2.me/submissions/c5f0674f-4834-40c7-bb3e-aae2d73b7150

import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_fe.hex_84.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsNormRconvLeSiegel
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_7c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjFiniteUnipotentMemOpenSubgroupStatement
import Definitions.hex_9a.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalNormLeOfAlternatingSumScaledUnipFDStatement
import Definitions.hex_43.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReproducingIdentityExtendsHarishChandraSpanStatement
import Definitions.hex_f6.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitOneAddOfSqStatement
import Definitions.hex_e7.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormToLMapPInfLeStatement
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightLeOfIsCompactStatement
import Definitions.hex_4c.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalRapidDecayOneSimpleRoot
import Theorems.hex_7a.hex_ce.Thm_GlobalTheory_HCF_Decay_conjY_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology GroundTheory.Automorphic.Reduction
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.HCF GlobalTheory.HCF.Decay
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.HCF.Decay
theorem _root_.solution {r : ℕ} (x : GA E a) (P : BlockIx a r → Ad E) :
    ((Matrix.GeneralLinearGroup.map (pInf E) (x⁻¹ * unip P * x) : GL (Fin a) (Cinf E)) : Matrix (Fin a) (Fin a) (Cinf E)) =
      1 + conjY E x P := by
  rw [conjY_apply]
  change (((x⁻¹ * unip P * x : GA E a)) : Matrix (Fin a) (Fin a) (Ad E)).map (pInf E) = _
  rw [Units.val_mul, Units.val_mul]
  change ((((x⁻¹ : GA E a) : Matrix (Fin a) (Fin a) (Ad E)) * (1 + nilM P)) * (x : Matrix (Fin a) (Fin a) (Ad E))).map (pInf E) = _
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Units.inv_mul, Matrix.map_add _ (map_add (pInf E)),
    Matrix.map_one _ (map_zero (pInf E)) (map_one (pInf E))]
end GlobalTheory.HCF.Decay
