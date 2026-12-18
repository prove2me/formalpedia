-- Prove2me | solution 1 for GlobalTheory.T.uniformised_group_abelian_where_trivialisations_units
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:53:13.013171+00:00
-- url     : https://prove2.me/submissions/08e1c1f0-1ccc-4a17-956f-82da9df7a37f

import Mathlib
import Definitions.hex_0e.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupAbelianWhereTrivialisationsUnits
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupAbelianWhereTrivialisationsUnitsStatement
import Theorems.hex_e0.hex_15.Thm_GlobalTheory_Mum_PsiUnitAb_subset_abLocus_of_psiUnitOn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], Base R → ∀ (D : DegData R (maximalIdeal R)) (A : PolAV (Sp (FractionRing R))) (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → Unif (maximalIdeal R) D A G → ∀ W : (Sp R).Opens, (∀ y, PsiUnitOn D.toPre y W) → (W : Set (Sp R)) ⊆ abLocus G := by
  first | exact @GlobalTheory.Mum.PsiUnitAb.subset_abLocus_of_psiUnitOn | exact GlobalTheory.Mum.PsiUnitAb.subset_abLocus_of_psiUnitOn | (intros; apply GlobalTheory.Mum.PsiUnitAb.subset_abLocus_of_psiUnitOn <;> assumption)
end _root_.GlobalTheory.T
