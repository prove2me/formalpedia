-- Prove2me | solution 2 for GlobalTheory.HermDiag.coe_complexConj_ringHom
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:01:17.907492+00:00
-- url     : https://prove2.me/submissions/570721db-46c4-4932-b78f-ab86f1f8bc75

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_8c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsOrthogonalBasisDotProductApplyEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HermDiag
open Module Matrix
open NumberField ReciprocityTheory.ChartRestriction.G
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
theorem solution :
    ⇑((IsCMField.complexConj E : E →+* E)) = FD.cc := by 
  rfl
