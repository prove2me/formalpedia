-- Prove2me | solution 3 for GlobalTheory.HermDiag.coe_complexConj_ringHom
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:37:43.374713+00:00
-- url     : https://prove2.me/submissions/3164d5d2-26f0-44e9-9ba6-6da56095c84b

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold FD.cc; first | rfl | simp_all | ring | omega | grind | aesop)
