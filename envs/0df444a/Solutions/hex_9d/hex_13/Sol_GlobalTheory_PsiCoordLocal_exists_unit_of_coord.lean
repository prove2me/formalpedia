-- Prove2me | solution 1 for GlobalTheory.PsiCoordLocal.exists_unit_of_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:21:44.350096+00:00
-- url     : https://prove2.me/submissions/d97319c1-fb9f-4d62-a221-f3215f8cdee7

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValPsiZero
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Theorems.hex_44.hex_aa.Thm_GlobalTheory_PsiCoordLocal_jK_app_inj
import Theorems.hex_eb.hex_a2.Thm_GlobalTheory_PsiCoordLocal_toOpen_top_bijective
import Theorems.hex_e0.hex_de.Thm_GlobalTheory_PsiCoordLocal_exists_trans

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
theorem _root_.solution {r r' : R} (h : PsiCoord D χ r) (h' : PsiCoord D χ r') : ∃ u : Rˣ, r' = u * r := by
  obtain ⟨j, hj, h, e⟩ := h
  obtain ⟨j', hj', h', e'⟩ := h'
  obtain ⟨u, hu⟩ := exists_trans D χ j' j hj' hj h' h
  let φ := RingEquiv.ofBijective _ (toOpen_top_bijective (R := R))
  refine ⟨Units.map φ.symm.toMonoidHom u, toOpen_top_bijective.1 (jK_app_inj ⊤ ?_)⟩
  have k : DegPre.toOpen (R := R) ⊤ (Units.map φ.symm.toMonoidHom u : Rˣ) = u := φ.apply_symm_apply u.val
  rw [map_mul, map_mul, k, e, e']
  exact congrArg Units.val hu
end GlobalTheory.PsiCoordLocal
