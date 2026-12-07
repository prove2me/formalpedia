-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.Semi.TorusInj.charUnit_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:59:08.647785+00:00
-- url     : https://prove2.me/submissions/18dd57ab-126f-40ff-a91d-81173ddd0821

import Definitions.hex_6f.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_AbelianSchemeQuotients_QSurjective
import Definitions.hex_bc.hex_42.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_WeightedChartPullback_TorusInj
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
  CartesianMonoidalCategory
open scoped AlgebraMonoidAlgebra
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Semi.TorusInj
variable {S : Scheme.{0}} (X : Type) [AddCommGroup X] (Y : Over S)
variable {X Y} {V : Y.left.Opens} (hV : IsAffineOpen V)
attribute [local instance] zuAlg
theorem solution (χ : X) :
    (charUnit S X χ).val = ((tFst (S := S) X).appLE ⊤ ⊤
      (tle _)).hom
      ((Scheme.ΓSpecIso (torusRing ZU X)).inv.hom (AddMonoidAlgebra.single χ 1)) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
