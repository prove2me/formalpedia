-- Prove2me | solution 2 for GlobalTheory.PsCo.PcEF.VandermondeCompactNoncompactSplit.sign_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:29:59.018748+00:00
-- url     : https://prove2.me/submissions/c2b8f54c-152b-4798-a290-9f65beba24eb

import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_2c.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VdmSplit
import Definitions.hex_1e.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeSplitsCompactNoncompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PsCo.PcEG
open Finset
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF GlobalTheory.PsCo.PcEF.VandermondeCompactNoncompactSplit
variable {n : ℕ}
namespace GlobalTheory.PsCo.PcEF.VandermondeCompactNoncompactSplit
theorem _root_.solution (ε : Fin n → Bool) :
    (∏ x : Fin n × Fin n, if ε x.1 = true ∧ ε x.2 = false ∧ x.2 < x.1 then (-1 : ℂ) else 1) =
      (-1) ^ ReciprocityTheory.ChartRestriction.DS.TRGap.sDeg ε := by
  rw [← Finset.prod_filter, Finset.prod_const]
  rfl
end GlobalTheory.PsCo.PcEF.VandermondeCompactNoncompactSplit
