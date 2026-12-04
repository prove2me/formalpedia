-- Prove2me | solution 1 for GlobalTheory.LieFaithful.one_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:57:31.057845+00:00
-- url     : https://prove2.me/submissions/02e40d25-95cd-4e5a-984b-354c400ffd19

import Mathlib
import Definitions.hex_47.hex_03.Def_Formalism_LocalToGlobal_ProjectiveLattices_SatLeaves
import Definitions.hex_c5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UnifPreGenericFibreSurjectiveAppTopAndIsIntegral
import Definitions.hex_c7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapEqZeroOfCommuteDoubling
import Definitions.hex_f5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeHomEqOfTangentEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.LieFaithful
open IsLocalRing
variable {k : Type} [Field k]
variable (G : Over (Sp k)) [GrpObj G]
namespace GlobalTheory.LieFaithful
theorem _root_.solution {T : Over (Sp k)} : (1 : T ⟶ G).left = T.hom ≫ unitSec G := by
  rw [Hom.one_def, Over.comp_left]
  rfl
end GlobalTheory.LieFaithful
