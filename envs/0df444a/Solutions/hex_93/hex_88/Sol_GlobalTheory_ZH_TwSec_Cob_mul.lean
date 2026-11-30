-- Prove2me | solution 1 for GlobalTheory.ZH.TwSec.Cob.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:19:09.206719+00:00
-- url     : https://prove2.me/submissions/1174cfe6-0159-4bae-b8d2-ff399215a170

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_d2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPartPartSec
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_fc.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PureWeightSectionToTwistedPolarisationPower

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TwSec
variable {X Y Z : Scheme.{0}} {I I' : Type}
variable {W : I → X.Opens} {W' : I' → X.Opens} {c c₁ : ∀ y : X, I → I → (X.presheaf.stalk y)ˣ}
  {c' : ∀ y : X, I' → I' → (X.presheaf.stalk y)ˣ}
namespace GlobalTheory.ZH.TwSec
namespace Cob
theorem _root_.solution (h : Cob W c) (h₁ : Cob W c₁) : Cob W (fun y i j => c y i j * c₁ y i j) := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := h₁
  exact ⟨fun i => u i * v i, fun y i j hi hj => by
    rw [map_mul, map_mul, hu y i j hi hj, hv y i j hi hj, _root_.mul_mul_mul_comm]⟩
end Cob
end GlobalTheory.ZH.TwSec
