-- Prove2me | solution 1 for GlobalTheory.JetTieCompare.mem_int_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:44:15.447432+00:00
-- url     : https://prove2.me/submissions/840dcf73-389f-418b-9cdd-92a7e19ae820

import Mathlib
import Definitions.hex_41.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_IntegralJetEntries
import Definitions.hex_19.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsRBasisOfLocBasis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions
noncomputable section
open GlobalTheory GlobalTheory.JetTieCompare
open GlobalTheory.IndefiniteRowSideFullHecke.IntegralJetEntries (IsRBasis)
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.JetTieCompare
theorem _root_.solution (x : ℂ_[p]) : x ∈ 𝓞_ℂ_[p] ↔ ‖x‖ ≤ 1 := by
  rw [PadicComplexInt, Valuation.mem_valuationSubring_iff, PadicComplex.norm_eq_norm, Valuation.norm_def,
    PadicComplex.RankOne.hom_eq_embedding, Valuation.embedding_restrict]
  exact_mod_cast Iff.rfl
end GlobalTheory.JetTieCompare
