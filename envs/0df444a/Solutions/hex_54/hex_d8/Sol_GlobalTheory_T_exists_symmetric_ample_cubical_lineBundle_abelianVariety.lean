-- Prove2me | solution 1 for GlobalTheory.T.exists_symmetric_ample_cubical_lineBundle_abelianVariety
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:45:56.912243+00:00
-- url     : https://prove2.me/submissions/e1289aaa-f282-4ca3-baf8-fc534c0a04c0

import Mathlib
import Definitions.hex_cb.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleCubicalLineBundle
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_f8.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleCubicalLineBundleStatement
import Theorems.hex_79.hex_0a.Thm_GlobalTheory_SS_exists_ampleCub_of_isAbelianScheme


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [IsAlgClosed k] (B : Over (Sp k)) [GrpObj B], IsAbelianScheme B → ∃ L : LB B.left, GlobalTheory.SS.AmpleCub B L := by
  first | exact @GlobalTheory.SS.exists_ampleCub_of_isAbelianScheme | exact GlobalTheory.SS.exists_ampleCub_of_isAbelianScheme | (intros; apply GlobalTheory.SS.exists_ampleCub_of_isAbelianScheme <;> assumption)
end _root_.GlobalTheory.T
