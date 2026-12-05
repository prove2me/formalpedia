-- Prove2me | solution 1 for GlobalTheory.T.semiabelian_torus_lie_sub
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:39:10.313498+00:00
-- url     : https://prove2.me/submissions/af093dc9-5260-4ca9-bee5-287e59b962c4

import Mathlib
import Definitions.hex_53.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SemiabelianTorusLieSub
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_83.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SemiabelianTorusLieSubStatement
import Theorems.hex_69.hex_7f.Thm_GlobalTheory_CompanionTheory_Ar_TsOk_saturated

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
theorem solution : ∀ (O K : Type) [CommRing O] [IsDedekindDomain O] [Field K] [Algebra O K] [IsFractionRing O K] (G : Over (Sp O)) [GrpObj G] (GK : Over (Sp K)) [GrpObj GK] (φ : GK.left ⟶ G.left), IsSemiAbelian G → IsGrpPullback GK G (spMap (algebraMap O K)) φ → ∀ (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (i : splitTorus (Sp K) X ⟶ GK) [IsMonHom i] [Mono i] (MT : LieModel (splitTorus (Sp K) X) (𝟙 _) (X →+ K)), IsCocharLie MT → ∀ (E : Type) [AddCommGroup E] [Module O E] (M : LieModel G (𝟙 _) E), ∃ io : (X →+ O) →ₗ[O] E, (∀ δ, M.Lifts (algebraMap O K) φ (io δ) (MT.pt ((algebraMap O K).toAddMonoidHom.comp δ) ≫ i)) ∧ Function.Injective io ∧ ∀ (a : O) (y : E), a ≠ 0 → a • y ∈ LinearMap.range io → y ∈ LinearMap.range io := by
  first | exact @GlobalTheory.CompanionTheory.Ar.TsOk.saturated | exact GlobalTheory.CompanionTheory.Ar.TsOk.saturated | (intros; apply GlobalTheory.CompanionTheory.Ar.TsOk.saturated <;> assumption)
