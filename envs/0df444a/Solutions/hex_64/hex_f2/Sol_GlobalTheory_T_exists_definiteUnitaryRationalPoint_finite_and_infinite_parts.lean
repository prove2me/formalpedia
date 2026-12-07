-- Prove2me | solution 1 for GlobalTheory.T.exists_definiteUnitaryRationalPoint_finite_and_infinite_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:03:55.796471+00:00
-- url     : https://prove2.me/submissions/0c1e040c-6bf9-4acb-9bd0-dff985657b1e

import Mathlib
import Definitions.hex_da.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDefiniteUnitaryRationalPointFiniteAndInfin
import Definitions.hex_98.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSplitFinMulSplitInf
import Definitions.hex_c8.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDefiniteUnitaryRationalPointFiniteAndInfinStatement
import Theorems.hex_22.hex_37.Thm_GlobalTheory_BCT_RatPt_ratPt
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.BCT.TrKer
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (γ : UE E n), ∃ r ∈ ratU E n, splitFin E n r = finPt γ ∧ ∀ v : InfinitePlace E, cEmb v.embedding r = GeneralLinearGroup.map v.embedding γ.1 := by
  first | exact @GlobalTheory.BCT.RatPt.ratPt | exact GlobalTheory.BCT.RatPt.ratPt | (intros; apply GlobalTheory.BCT.RatPt.ratPt <;> assumption)
end _root_.GlobalTheory.T
