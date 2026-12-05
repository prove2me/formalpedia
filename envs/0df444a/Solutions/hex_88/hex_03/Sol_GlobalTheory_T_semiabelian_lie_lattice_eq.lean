-- Prove2me | solution 1 for GlobalTheory.T.semiabelian_lie_lattice_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:50:21.768993+00:00
-- url     : https://prove2.me/submissions/1440d23c-a8ec-4d75-8a9e-cdecdbafd223

import Mathlib
import Definitions.hex_f6.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SemiabelianLieLatticeEq
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_71.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SemiabelianLieLatticeEqStatement
import Theorems.hex_90.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_DvrExtension_lat_eq_of_dvr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
set_option maxHeartbeats 1000000
theorem solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Sp Ω ⟶ X), IsCptGen ξ → ∀ (G G' : Over X) [GrpObj G] [GrpObj G'] (GΩ : Over (Sp Ω)) [GrpObj GΩ] (φ : GΩ.left ⟶ G.left) (φ' : GΩ.left ⟶ G'.left), IsSemiAbelian G → IsSemiAbelian G' → IsGrpPullback GΩ G ξ φ → IsGrpPullback GΩ G' ξ φ' → ∀ (E : Type) [AddCommGroup E] [Module Ω E] (M : LieModel G ξ E) (M' : LieModel G' ξ E), (∀ e, ∃ v : epsAt (𝟙 (Sp Ω)) ⟶ GΩ, v.left ≫ φ = (M.pt e).left ∧ v.left ≫ φ' = (M'.pt e).left) → ∀ p : Cpt ξ, (∃ _ : IsDomain (X.presheaf.stalk p.1), IsDiscreteValuationRing (X.presheaf.stalk p.1)) → M.lat p = M'.lat p := by
  first | exact @GlobalTheory.CompanionTheory.Ar.DvrExtension.lat_eq_of_dvr | exact GlobalTheory.CompanionTheory.Ar.DvrExtension.lat_eq_of_dvr | (intros; apply GlobalTheory.CompanionTheory.Ar.DvrExtension.lat_eq_of_dvr <;> assumption)
