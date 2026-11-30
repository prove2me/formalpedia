-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.Model.gram_signature_two_one_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:14:17.58601+00:00
-- url     : https://prove2.me/submissions/0fdf8326-ac84-4db9-9eed-81626d2924f1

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
theorem _root_.solution (z : ℂ) : (gramOf (sigForm 2 1) !![1, 0; z, 1]).det = -1 := by
  simp [gramOf, sigForm, det_conjTranspose, det_fin_two_of, Fin.prod_univ_two]
end GlobalTheory.CompanionTheory.Ar.PB.Model
