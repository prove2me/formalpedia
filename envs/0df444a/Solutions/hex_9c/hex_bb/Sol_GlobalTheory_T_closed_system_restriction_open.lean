-- Prove2me | solution 1 for GlobalTheory.T.closed_system_restriction_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:41:09.857911+00:00
-- url     : https://prove2.me/submissions/672e54e7-9683-4ddf-8a7e-d18f60c19639

import Mathlib
import Definitions.hex_af.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedSystemRestrictionOpen
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Definitions.hex_92.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedSystemRestrictionOpenStatement
import Theorems.hex_d4.hex_95.Thm_GlobalTheory_CompanionTheory_GE_Extend_extend
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_QCoh_IsFlatOver_restrict
import Theorems.hex_45.hex_60.Thm_GroundTheory_Arith_SchemeCoh_IsBasisOn_restrict
import Theorems.hex_33.hex_98.Thm_GroundTheory_Arith_SchemeCoh_Scheme_Modules_SupportedIn_univ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{0}} [X.Over (Spec (.of A))] [IsProper (X ↘ Spec (.of A))] (O : X.Opens), letI : (O : Scheme.{0}).Over (Spec (.of A)) := ⟨O.ι ≫ (X ↘ Spec (.of A))⟩; ∀ {P : X.Modules} {E : (O : Scheme.{0}).Modules}, IsCoherent P → IsCoherent E → ∀ f : P.restrict O.ι ⟶ E, Epi f → ∀ S : ℕ → Subobject E, ClosedSys I E S → ∀ T : (O : Scheme.{0}).IdealSheafData, IsProper (T.subschemeι ≫ ((O : Scheme.{0}) ↘ Spec (.of A))) → Scheme.Modules.SupportedIn (cokernel (S 0).arrow) (T.support : Set (O : Scheme.{0})) → IsClosed (O.ι '' (T.support : Set (O : Scheme.{0}))) ∧ ∃ Sb : ℕ → Subobject P, ClosedSys I P Sb ∧ (∀ e (W : (O : Scheme.{0}).Opens), IsAffineOpen W → ∀ x : Γ(P, O.ι ''ᵁ W), x ∈ secs (Sb e) (O.ι ''ᵁ W) ↔ f.app W ((P.restrictAppIso O.ι W).inv x) ∈ secs (S e) W) ∧ ∀ e (V : X.Opens), Disjoint (V : Set X) (O.ι '' (T.support : Set (O : Scheme.{0}))) → secs (Sb e) V = Set.univ := by
  first | exact @GlobalTheory.CompanionTheory.GE.Extend.extend | exact GlobalTheory.CompanionTheory.GE.Extend.extend | (intros; apply GlobalTheory.CompanionTheory.GE.Extend.extend <;> assumption)
end _root_.GlobalTheory.T
