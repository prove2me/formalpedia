-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CompMod.exists_eq_add_of_mem_span_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:28:17.366899+00:00
-- url     : https://prove2.me/submissions/d368c9ea-c130-41f5-aa75-833157b2e68b

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_ae.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftIdempotentAdicComplete
import Definitions.hex_6c.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ComparableModSquareLocalization

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CompMod
namespace GlobalTheory.CompanionTheory.CompMod
theorem _root_.solution {S : Type} [CommRing S] (ϖ x y : S)
    (h : Ideal.Quotient.mk (Ideal.span {ϖ ^ 2}) x ∈
      Ideal.span {Ideal.Quotient.mk (Ideal.span {ϖ ^ 2}) y}) :
    ∃ c d : S, x = y * c + ϖ ^ 2 * d := by
  obtain ⟨c', hc'⟩ := Ideal.mem_span_singleton.1 h
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c'
  rw [← map_mul] at hc'
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 hc')
  exact ⟨c, d, by linear_combination hd⟩
end GlobalTheory.CompanionTheory.CompMod
