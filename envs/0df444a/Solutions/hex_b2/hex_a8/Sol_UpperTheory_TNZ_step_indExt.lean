-- Prove2me | solution 1 for UpperTheory.TNZ.step_indExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:52:44.40888+00:00
-- url     : https://prove2.me/submissions/d3be83ff-db81-454d-b51a-b00de7d621b2

import Definitions.hex_8c.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_TensorProductVectors
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_cb.hex_77.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PIndExt
import Theorems.hex_e6.hex_5a.Thm_UpperTheory_TNZ_P_indExt_exists_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open scoped TensorProduct Pointwise
open UpperTheory UpperTheory.TNZ
namespace UpperTheory.TNZ
theorem _root_.solution : InductionExtension := by
  intro hL hP k _ _ _ _ n G X _ _ σ v hv φ hφ
  exact P_indExt.exists_ext hL hP hφ hv
end UpperTheory.TNZ
