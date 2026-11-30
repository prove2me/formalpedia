-- Prove2me | solution 1 for GlobalTheory.NormSum.letters_and_sizes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:10:20.302126+00:00
-- url     : https://prove2.me/submissions/f5d4f8ce-3c9b-4670-8f7e-b98c732128eb

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_2a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationDenominatorsAndHostFieldSizes
import Theorems.hex_d3.hex_fd.Thm_GlobalTheory_NormSum_Denom_exists_letters
import Theorems.hex_bc.hex_c2.Thm_GlobalTheory_NormSum_Denom_d_le_rd_sq
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_6b.hex_cb.Thm_Formalism_FrobeniusOrbits_Galois_finrank_cmField
import Theorems.hex_cc.hex_c9.Thm_Formalism_FrobeniusOrbits_finrank_cmField
import Theorems.hex_ba.hex_17.Thm_Formalism_HC_HostAx_finrank_cmField
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.NormSum
namespace GlobalTheory.NormSum
theorem _root_.solution : ∀ (D : D7), admG1 D → (∃ (S : Finset ℕ) (dl : ℕ → ℝ), Letters D S dl) ∧ Real.log D.host.d ≤ 2 * Real.log D.host.rdE ∧ 1 ≤ D.host.rdE ∧ 1 ≤ fF D ∧ Fintype.card D.what₂.Tau = fF D ∧ Module.finrank ℚ D.host.E = 2 * fF D := by
  intro D _
  obtain ⟨h1, h0⟩ := Denom.d_le_rd_sq D
  have hd : (1 : ℝ) ≤ D.host.d := by exact_mod_cast D.host.hyp.2.1.one_le
  refine ⟨Denom.exists_letters D, ?_, by nlinarith, ?_, D.what₂.card_Tau, ?_⟩
  · have := Real.log_le_log (by linarith) h1
    rw [Real.log_pow] at this
    exact_mod_cast this
  · unfold fF Ranks.f Ranks.n
    have := D.R.ord_pos
    omega
  · rw [D.host.finrank_cmField]
    unfold fF Ranks.f Ranks.n
    ring
end GlobalTheory.NormSum
