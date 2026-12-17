-- Prove2me | solution 1 for GlobalTheory.T.abelian_over_field_axes_wedge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:44:03.736355+00:00
-- url     : https://prove2.me/submissions/b1e3bc0c-1f16-4958-9198-18ace48cd937

import Mathlib
import Definitions.hex_48.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianOverFieldAxesWedge
import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_14.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianOverFieldAxesWedgeStatement
import Theorems.hex_8c.hex_c2.Thm_GlobalTheory_AbCoh_FieldSq_axes_noPrim_wedge


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : (∀ (k : Type) [CommRing k], IsField k → ∀ (B : Over (Sp k)) [GrpObj B] (g : ℕ), IsAbelianScheme B → SmoothOfRelativeDimension g B.hom → AxesVanishingStructureSheafDegOne B ∧ NoPrimitiveStructureSheafH2 B ∧ WedgeO (OAff B.hom)) := by
  first | exact @GlobalTheory.AbCoh.FieldSq.axes_noPrim_wedge | exact GlobalTheory.AbCoh.FieldSq.axes_noPrim_wedge | (intros; apply GlobalTheory.AbCoh.FieldSq.axes_noPrim_wedge <;> assumption)
end _root_.GlobalTheory.T
