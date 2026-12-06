-- Prove2me | solution 1 for GlobalTheory.SkewSelfDual.hform_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:09:18.475279+00:00
-- url     : https://prove2.me/submissions/0213f4ee-f26b-4ec4-8c0c-7fcf100cd498

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFundamentalDomainMulRight
import Definitions.hex_25.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_AdelicIsomorphismStatement
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
import Definitions.hex_e6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BridgeSIsBridge
import Definitions.hex_e5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopOfSmul
import Definitions.hex_0b.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianFormIntegralLatticeExists
import Theorems.hex_fe.hex_2c.Thm_GlobalTheory_SkewSelfDual_hform_eq
import Theorems.hex_91.hex_eb.Thm_GlobalTheory_Mem_ClassFinite_hform_eq
import Theorems.hex_7d.hex_f6.Thm_GlobalTheory_Member_RatElt_hform_eq
import Theorems.hex_39.hex_b1.Thm_GlobalTheory_TauLat_hform_eq
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThetaCplV
open Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SkewSelfDual
open GlobalTheory.ModularLattice
open scoped nonZeroDivisors
variable {E : Type} [Field E] (σ : E →+* E) {d : ℕ} (H : Matrix (Fin d) (Fin d) E)
namespace GlobalTheory.SkewSelfDual
theorem _root_.solution (y x x' : Fin d → E) :
    Formalism.UG.hform σ H y (x + x') = Formalism.UG.hform σ H y x + Formalism.UG.hform σ H y x' := by
  rw [hform_eq, hform_eq, hform_eq, Matrix.mulVec_add, dotProduct_add]
end GlobalTheory.SkewSelfDual
