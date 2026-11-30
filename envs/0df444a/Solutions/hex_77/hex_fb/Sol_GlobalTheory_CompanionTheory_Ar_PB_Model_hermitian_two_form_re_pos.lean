-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.Model.hermitian_two_form_re_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:31:34.106891+00:00
-- url     : https://prove2.me/submissions/0c6818d1-3baa-474e-8511-e737edd7f465

import Mathlib
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
import Definitions.hex_af.hex_1b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GramSignatureTwoOneEntryZeroZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Model
open Matrix
open scoped ComplexOrder
namespace GlobalTheory.CompanionTheory.Ar.PB.Model
theorem _root_.solution {G : Matrix (Fin 2) (Fin 2) ℂ} (hG : G.PosDef) (a : ℂ) :
    0 < (herm2 G ![1, a] ![1, a]).re := by
  have := hG.dotProduct_mulVec_pos (x := ![1, a]) (by intro h; simpa using congrFun h 0)
  exact (Complex.lt_def.mp this).1
end GlobalTheory.CompanionTheory.Ar.PB.Model
