-- Prove2me | solution 1 for GlobalTheory.T.ringHom_ker_eq_iff_frobeniusTwist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:24:16.391262+00:00
-- url     : https://prove2.me/submissions/396d149d-bf8f-4808-9c7e-95dcbd868e8f

import Mathlib
import Definitions.hex_7a.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomKerEqIffFrobeniusTwist
import Definitions.hex_1c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueEqZeroIffV
import Definitions.hex_05.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomKerEqIffFrobeniusTwistStatement
import Theorems.hex_3f.hex_ff.Thm_GlobalTheory_FrobOrbit_ringHom_ker_eq_iff_frobenius_twist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPowerSeries IsLocalRing ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FGDepth GlobalTheory.CharDepth GlobalTheory.FactorDepth GlobalTheory.IndefiniteRowSideFullHecke.TypedPartSplitPrimes GlobalTheory.PrimePart
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R k : Type) [CommRing R] [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (f : R →+* k) (h : ℕ), 0 < h → Nat.card (R ⧸ RingHom.ker f) = p ^ h → (∀ x : k, x ^ p ^ h = x → ∃ a, f a = x) ∧ ∃ F : ZMod h → (R →+* k), (∀ s a, F s a = f a ^ p ^ s.val) ∧ (∀ s a, F (s + 1) a = F s a ^ p) ∧ Function.Injective F ∧ ∀ g : R →+* k, RingHom.ker g = RingHom.ker f ↔ ∃ s, F s = g := by
  first | exact @GlobalTheory.FrobOrbit.ringHom_ker_eq_iff_frobenius_twist | exact GlobalTheory.FrobOrbit.ringHom_ker_eq_iff_frobenius_twist | (intros; apply GlobalTheory.FrobOrbit.ringHom_ker_eq_iff_frobenius_twist <;> assumption)
end _root_.GlobalTheory.T
