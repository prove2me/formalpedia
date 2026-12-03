-- Prove2me | solution 1 for GlobalTheory.PsiCoordLocal.ne_zero_of_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T07:51:30.609197+00:00
-- url     : https://prove2.me/submissions/8e91fa42-d994-47b8-a58c-028c6dfca117

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValPsiZero
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PsiCoordLocal
variable {R : Type} [CommRing R] [IsDomain R]
variable (D : DegPre R) (χ : D.X)
variable {D χ}
namespace GlobalTheory.PsiCoordLocal
theorem _root_.solution {r : R} (h : PsiCoord D χ r) : r ≠ 0 := by
  rintro rfl
  obtain ⟨j, -, h, e⟩ := h
  rw [map_zero, map_zero] at e
  have hu := ((D.psi χ).s j).isUnit.map ((TK R).left.presheaf.map (homOfLE h).op).hom
  rw [← e] at hu
  haveI : Nonempty (jK R ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens)) :=
    ⟨⟨closedPoint (FractionRing R), trivial⟩⟩
  exact not_isUnit_zero hu
end GlobalTheory.PsiCoordLocal
