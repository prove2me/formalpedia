-- Prove2me | solution 1 for GlobalTheory.T.tangent_space_equiv_hol_unif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:42:39.543495+00:00
-- url     : https://prove2.me/submissions/185b8a72-3e8e-423d-8210-fd48dbbe4f63

import Mathlib
import Definitions.hex_36.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TangentSpaceEquivHolUnif
import Mathlib
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_88.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TangentSpaceEquivHolUnifStatement
import Theorems.hex_cb.hex_9c.Thm_GlobalTheory_CompanionTheory_Ar_HodgeLin_exists_linearEquiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X : Scheme.{0}) (G : Over X) [GrpObj G] (z : Spec (CommRingCat.of ℂ) ⟶ X) (V : Type) [AddCommGroup V] [Module ℂ V] (M : LieModel G z V) (A : Over (Sp ℂ)) [GrpObj A] (φ : A.left ⟶ G.left) (L : LB A.left) (g : ℕ) (u : HolUnif A L g), IsGrpPullback A G z φ → (∀ v, IsTangent v → ∃! w, u.IsDiff w v) → (∀ w, ∃! v, IsTangent v ∧ u.IsDiff w v) → ∃ D : V ≃ₗ[ℂ] (Fin g → ℂ), ∀ v, ∃ x : epsR ℂ ⟶ A, IsTangent x ∧ x.left ≫ φ = (M.pt v).left ∧ u.IsDiff (D v) x := by
  first | exact @GlobalTheory.CompanionTheory.Ar.HodgeLin.exists_linearEquiv | exact GlobalTheory.CompanionTheory.Ar.HodgeLin.exists_linearEquiv | (intros; apply GlobalTheory.CompanionTheory.Ar.HodgeLin.exists_linearEquiv <;> assumption)
end _root_.GlobalTheory.T
