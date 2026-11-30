-- Prove2me | solution 1 for GlobalTheory.T.hodge_tate_functional_endomorphism
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:24:31.942961+00:00
-- url     : https://prove2.me/submissions/c71bf095-0b65-45ba-8d0f-abd08a9c7fe9

import Mathlib
import Definitions.hex_0f.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFunctionalEndomorphism
import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_cc.hex_7f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HasValues
import Definitions.hex_b9.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFunctionalEndomorphismStatement
import Theorems.hex_9b.hex_c2.Thm_GlobalTheory_CompanionTheory_Ar_BT_hodgeTate_endo


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (T : Type) [CommGroup T] [Finite T] (Γ : QFGroup R T) (S : Scheme.{0}) (G : Over S) [GrpObj G] [IsCommMonObj G] (x : Spec (CommRingCat.of R) ⟶ S) (N : ℕ) (i : Γ.G.left ⟶ G.left), Γ.IsTorsionAlong G x N i → ∀ (L : Type) [AddCommGroup L] [Module R L] (M : LieModel G x L) (a : G ⟶ G) [IsMonHom a] (α : T →* T) (A : L →ₗ[R] L), (∀ t, (Γ.pt (α t)).left ≫ i = (Γ.pt t).left ≫ i ≫ a.left) → M.IsDiffOf a A → ∀ (χ : T →* Rˣ) (w : Module.Dual R L), Γ.IsHT i M N χ w → Γ.IsHT i M N (χ.comp α) (w ∘ₗ A) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.BT.hodgeTate_endo | exact GlobalTheory.CompanionTheory.Ar.BT.hodgeTate_endo | (intros; apply GlobalTheory.CompanionTheory.Ar.BT.hodgeTate_endo <;> assumption)
end _root_.GlobalTheory.T
