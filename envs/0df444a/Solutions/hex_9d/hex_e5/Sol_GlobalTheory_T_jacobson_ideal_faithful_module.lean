-- Prove2me | solution 1 for GlobalTheory.T.jacobson_ideal_faithful_module
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:47:16.90039+00:00
-- url     : https://prove2.me/submissions/47c3c1c8-0a1f-42d6-bed8-7d06a5a7edcc

import Mathlib
import Definitions.hex_f1.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacobsonIdealFaithfulModule
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_8f.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacobsonIdealFaithfulModuleStatement
import Theorems.hex_e8.hex_e1.Thm_GlobalTheory_CompanionTheory_GE_Krull_fPow_torsion_of_chartIn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {X : Scheme.{0}} (J : X.IdealSheafData) {Z : Scheme.{0}} (ψ : Z ⟶ J.subscheme), IsProper ψ → ∀ (V : X.Opens) (hV : IsAffineOpen V) [IsNoetherianRing Γ(X, V)] (I : Ideal Γ(X, V)) {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra Γ(X, V) R] {M : Type} [AddCommGroup M] [Module R M] [Module Γ(X, V) M] [IsScalarTower Γ(X, V) R M] [Module.Finite R M], I.map (algebraMap Γ(X, V) R) ≤ Ideal.jacobson ⊥ → (∀ a ∈ J.ideal ⟨V, hV⟩, ∀ m : M, a • m = 0) → ∀ f : Γ(X, V), IsIso (ψ ∣_ (J.subschemeι ⁻¹ᵁ X.basicOpen f)) → ∀ y : M, (∀ n, ChartIn (ψ ≫ J.subschemeι) V (I ^ (n + 1) • ⊤ : Submodule Γ(X, V) M) y) → ∃ k : ℕ, f ^ k • y = 0 := by
  first | exact @GlobalTheory.CompanionTheory.GE.Krull.fPow_torsion_of_chartIn | exact GlobalTheory.CompanionTheory.GE.Krull.fPow_torsion_of_chartIn | (intros; apply GlobalTheory.CompanionTheory.GE.Krull.fPow_torsion_of_chartIn <;> assumption)
end _root_.GlobalTheory.T
