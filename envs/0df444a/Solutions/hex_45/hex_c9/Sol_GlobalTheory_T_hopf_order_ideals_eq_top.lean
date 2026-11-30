-- Prove2me | solution 1 for GlobalTheory.T.hopf_order_ideals_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:14:09.804026+00:00
-- url     : https://prove2.me/submissions/732087b1-0ec7-4ba2-ac06-c3b76687ef1f

import Mathlib
import Definitions.hex_7b.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderIdealsEqTop
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_9b.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderIdealsEqTopStatement
import Theorems.hex_de.hex_3a.Thm_GlobalTheory_CompanionTheory_Relay_hopf_order_ideals_eq_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C], v.Integers R → v (p : C) < 1 → ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F p] (f : ℕ), Fintype.card F = p ^ f → ∀ (N : Type) [AddCommGroup N] [Module F N] [Fintype N] [DecidableEq N] (AA : HopfOrder (C := C) R N), FStable F AA.carrier → ∀ (K : Submodule F N) (t : N), t ∉ K → GenAF p AA.carrier K.toAddSubgroup → ∀ χ : MulChar F R, idealX AA.carrier K t χ = ⊤ → ∃ τ : MulChar F R, IsFund p τ ∧ idealD p AA.carrier K t τ = ⊤ := by
  first | exact @GlobalTheory.CompanionTheory.Relay.hopf_order_ideals_eq_top | exact GlobalTheory.CompanionTheory.Relay.hopf_order_ideals_eq_top | (intros; apply GlobalTheory.CompanionTheory.Relay.hopf_order_ideals_eq_top <;> assumption)
end _root_.GlobalTheory.T
