-- Prove2me | solution 1 for GlobalTheory.Serre.Summand.idem_pr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:25:13.115808+00:00
-- url     : https://prove2.me/submissions/a4c1accc-5e3f-430c-9e25-49ae88fccab7

import Mathlib
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_ec.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegProd
import Definitions.hex_f6.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_RosatiAdj
import Definitions.hex_be.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentation
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Theorems.hex_9f.hex_3b.Thm_GlobalTheory_Serre_IsTensor_pow_mapLeft_pr
import Theorems.hex_3a.hex_86.Thm_P2M_GlobalTheory_Serre_Summand_toLin__matrix_b90a43fefd0f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Serre
variable {S : Scheme.{0}}
variable {O : Type} [CommRing O] {M : Type} [AddCommGroup M] [Module O M]
variable {G : Over S} [GrpObj G] [IsCommMonObj G]
open GlobalTheory.Serre.Summand
variable (P : Summand O M) (a : OAct O G)
namespace GlobalTheory.Serre.Summand
theorem _root_.solution (i : Fin P.n) :
    P.idem a ≫ powPr G i = ∏ j, powPr G j ≫ a.act (P.matrix i j) := by
  rw [idem, ← toLin'_matrix]
  exact IsTensor.pow_mapLeft_pr _ (powIsPowGrp G P.n) a _ i
end GlobalTheory.Serre.Summand
