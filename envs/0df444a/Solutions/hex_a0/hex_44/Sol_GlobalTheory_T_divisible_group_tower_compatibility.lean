-- Prove2me | solution 1 for GlobalTheory.T.divisible_group_tower_compatibility
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:57:07.714885+00:00
-- url     : https://prove2.me/submissions/f662a5e2-951f-43b4-9b03-956dc377e9b4

import Mathlib
import Definitions.hex_18.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DivisibleGroupTowerCompatibility
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_34.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DivisibleGroupTowerCompatibilityStatement
import Theorems.hex_50.hex_ca.Thm_GlobalTheory_CompanionTheory_Ar_HT_tower_end_pdiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField GlobalTheory GlobalTheory.PDivGroup GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G.Semi
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [IsDomain O] [Algebra O C] (hv : v.Integers O) (hp : v (p : C) < 1) (hO : IsAdicComplete (Ideal.span {(p : O)}) O) (La : Type) [AddCommGroup La] [Module.Free ℤ La] [Module.Finite ℤ La] (L : Type) [AddCommGroup L] [Module O L] (X : OrdTower p O La L) (G : PDivGroup p O) (e : ∀ n, G.A n ≃ₐ[O] X.A n) (τ : La →+ G.Tate) (hre : X.Realises G e τ), (∀ (φ : La →+ La) (dφ : L →ₗ[O] L), X.Acts φ dφ → ∃ f : G ⟶ G, (∀ a, tateMap G G O f (τ a) = τ (φ a)) ∧ ∀ n (g : G.A n) (a : La), (e n (f.app n g)).1 (lev p n a) = (e n g).1 (lev p n (φ a))) ∧ ∀ (H : PDivGroup p O) (f f' : G ⟶ H), (∀ a, tateMap G H O f (τ a) = tateMap G H O f' (τ a)) → f = f' := by
  first | exact @GlobalTheory.CompanionTheory.Ar.HT.tower_end_pdiv | exact GlobalTheory.CompanionTheory.Ar.HT.tower_end_pdiv | (intros; apply GlobalTheory.CompanionTheory.Ar.HT.tower_end_pdiv <;> assumption)
end _root_.GlobalTheory.T
