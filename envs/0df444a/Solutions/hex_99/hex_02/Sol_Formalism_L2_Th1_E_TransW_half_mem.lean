-- Prove2me | solution 1 for Formalism.L2.Th1.E.TransW.half_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:31:48.333213+00:00
-- url     : https://prove2.me/submissions/efb307c5-4801-4cb6-b22a-50843ea9d511

import Definitions.hex_8f.hex_b6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementW
import Definitions.hex_a5.hex_99.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_VIntegral
import Definitions.hex_07.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSysW
import Definitions.hex_a6.hex_dc.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_TransW

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1.F (opU sgStar th0 taylor0)
open Formalism.L2.Th1.B (fExp)
open TransW
open Formalism.L2.Th1.E.TransW
variable {l : ℕ} [Fact l.Prime] {L : PeriodPair} {ι : ℂ ≃+* ℂ_[l]} {W : WeierstrassCurve ℂ_[l]}
namespace Formalism.L2.Th1.E.TransW
theorem _root_.solution {ω₀ : ℂ} (hω : ω₀ ∈ L.lattice) (N : ℕ) : ((2 * N : ℕ) : ℂ) * (ω₀ / 2) ∈ L.lattice := by
  have h : ((2 * N : ℕ) : ℂ) * (ω₀ / 2) = N • ω₀ := by
    rw [nsmul_eq_mul]
    push_cast
    ring
  rw [h]
  exact nsmul_mem hω N
end Formalism.L2.Th1.E.TransW
