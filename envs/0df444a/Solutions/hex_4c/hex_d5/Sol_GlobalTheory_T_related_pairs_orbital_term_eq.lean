-- Prove2me | solution 1 for GlobalTheory.T.related_pairs_orbital_term_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:42:25.63445+00:00
-- url     : https://prove2.me/submissions/8517ef5c-8ac1-4783-85b4-9ddc403f681a

import Mathlib
import Definitions.hex_10.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_d0.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagHermitianTrivialOfSumFourSquares
import Definitions.hex_36.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelatedPairsOrbitalTermEqStatement
import Theorems.hex_fa.hex_1a.Thm_GlobalTheory_LKDef_DPair_rel_pol_c_term
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKDef GlobalTheory.LKCount
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000
theorem solution : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (Q Q' : DPair G), Q.Rel Q' → Q.pol = Q'.pol ∧ Q.c = Q'.c ∧ ∀ (Kf : Subgroup G.GAf) (f : G.GAf → ℂ) (r : ℕ) (K : Subgroup (Gr G r)) (φ : Gr G r → ℂ), 0 < r → (∀ k ∈ Kf, ∀ g, f (k⁻¹ * g * k) = f g) → (∀ k ∈ K, ∀ g, φ (k⁻¹ * g * sigG G r k) = φ g) → Q.term Kf f r K φ = Q'.term Kf f r K φ := by
  first | exact @GlobalTheory.LKDef.DPair.rel_pol_c_term | exact GlobalTheory.LKDef.DPair.rel_pol_c_term | (intros; apply GlobalTheory.LKDef.DPair.rel_pol_c_term <;> assumption)
