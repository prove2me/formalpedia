-- Prove2me | solution 1 for GlobalTheory.CobEdges.coeff_edges_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T04:33:06.594126+00:00
-- url     : https://prove2.me/submissions/d473755d-93d6-4f03-b2cc-1ff677c7853b

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_22.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffEdgesMemOfCoboundaryTwoCoeffsInIdeal
import Theorems.hex_b2.hex_a4.Thm_GlobalTheory_CobEdges_sumElim_zero_right
import Theorems.hex_de.hex_7b.Thm_GlobalTheory_CobEdges_sumElim_zero_left
import Theorems.hex_4c.hex_43.Thm_GlobalTheory_CobEdges_up_const
import Theorems.hex_d8.hex_76.Thm_GlobalTheory_CobEdges_up_unit
import Theorems.hex_19.hex_0e.Thm_GlobalTheory_CobEdges_up_unit_left
import Theorems.hex_19.hex_b7.Thm_GlobalTheory_CobEdges_killCompl_formalGroupLawCoboundaryTwo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
open GlobalTheory GlobalTheory.CobEdges
namespace GlobalTheory.CobEdges
theorem _root_.solution : ∀ (B O Q : Type) [CommRing B] [CommRing Q] [CommRing O] [Algebra B Q] (θ : B →+* O) (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) B), IsLift θ μ → ∀ (N : Ideal B) (c : MvPowerSeries (Fin d ⊕ Fin d) Q), constantCoeff c = 0 → In N (cob2 (up Q μ) c) → ∀ a : Fin d →₀ ℕ, (∃ b ∈ N, coeff (Finsupp.sumElim a 0) c = algebraMap B Q b) ∧ (∃ b ∈ N, coeff (Finsupp.sumElim 0 a) c = algebraMap B Q b) := by
  intro B O Q _ _ _ _ θ d μ hL N c hc hN a
  obtain ⟨k1, k3⟩ := killCompl_formalGroupLawCoboundaryTwo (up_const (Q := Q) hL) (up_unit hL) (up_unit_left hL) c hc
  refine ⟨?_, ?_⟩
  · obtain ⟨b, hb, e⟩ := hN (Finsupp.embDomain Function.Embedding.inl a)
    refine ⟨-b, N.neg_mem hb, ?_⟩
    rw [← coeff_killCompl, k1, map_neg, coeff_killCompl, ← sumElim_zero_right] at e
    rw [map_neg, ← e, neg_neg]
  · obtain ⟨b, hb, e⟩ := hN (Finsupp.embDomain (e3 d) a)
    refine ⟨b, hb, ?_⟩
    rw [← coeff_killCompl, k3, coeff_killCompl, ← sumElim_zero_left] at e
    exact e
end GlobalTheory.CobEdges
