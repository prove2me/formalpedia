-- Prove2me | solution 1 for GlobalTheory.T.proper_birational_closed_system
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:15:42.789548+00:00
-- url     : https://prove2.me/submissions/4e87ac48-f5b8-4e0d-b498-331975a41a6c

import Mathlib
import Definitions.hex_c6.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperBirationalClosedSystem
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_e0.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperBirationalClosedSystemStatement
import Theorems.hex_3b.hex_00.Thm_GlobalTheory_CompanionTheory_GE_LocTors_adjKer_pow_smul_mem_secs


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
theorem _root_.solution : ∀ {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{0}} [X.Over (Spec (.of A))] [IsLocallyNoetherian X] (J : X.IdealSheafData) {Z : Scheme.{0}} [Z.Over (Spec (.of A))] (ψ : Z ⟶ J.subscheme), IsProper ψ → (ψ ≫ J.subschemeι) ≫ (X ↘ Spec (.of A)) = (Z ↘ Spec (.of A)) → ∀ (W : J.subscheme.Opens), IsIso (ψ ∣_ W) → ∀ {E : X.Modules}, IsCoherent E → ∀ {S : ℕ → Subobject E}, ClosedSys I E S → (∀ e, Killed J (S e)) → ∀ (B : Subobject ((Scheme.Modules.pullback (ψ ≫ J.subschemeι)).obj E)), (∀ e, B ⊔ powSub I _ (e + 1) = pullSys I (ψ ≫ J.subschemeι) E S e) → ∀ (V : X.affineOpens) (f : Γ(X, V)), J.subschemeι ⁻¹ᵁ X.basicOpen f ≤ W → ∀ x ∈ secs (adjKer (ψ ≫ J.subschemeι) B) V, ∃ k : ℕ, ∀ n, f ^ k • x ∈ secs (S n) V := by
  first | exact @GlobalTheory.CompanionTheory.GE.LocTors.adjKer_pow_smul_mem_secs | exact GlobalTheory.CompanionTheory.GE.LocTors.adjKer_pow_smul_mem_secs | (intros; apply GlobalTheory.CompanionTheory.GE.LocTors.adjKer_pow_smul_mem_secs <;> assumption)
end _root_.GlobalTheory.T
