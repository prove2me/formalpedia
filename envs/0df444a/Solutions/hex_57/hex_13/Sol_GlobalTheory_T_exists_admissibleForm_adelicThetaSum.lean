-- Prove2me | solution 1 for GlobalTheory.T.exists_admissibleForm_adelicThetaSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:47:56.46689+00:00
-- url     : https://prove2.me/submissions/768dd1d0-0245-45a7-ae02-7ec2e1314577

import Mathlib
import Definitions.hex_b3.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmissibleFormAdelicThetaSum
import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_e8.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmissibleFormAdelicThetaSumStatement
import Theorems.hex_20.hex_4b.Thm_GlobalTheory_WeilM_exists_adm_eq_thetaSum_of_locallyCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] [LocallyCompactSpace (AdeleRing (𝓞 F) F)] (κ : Type) [Fintype κ], ∃ l : ((κ → AdeleRing (𝓞 F) F) → ℂ) →ₗ[ℂ] ℂ, l ∈ (GlobalTheory.WeilM.adeleClass F).adm κ ∧ ∀ Φ ∈ GlobalTheory.WeilM.schA F κ, l Φ = GlobalTheory.WeilM.thetaSum F Φ := by
  first | exact @GlobalTheory.WeilM.exists_adm_eq_thetaSum_of_locallyCompact | exact GlobalTheory.WeilM.exists_adm_eq_thetaSum_of_locallyCompact | (intros; apply GlobalTheory.WeilM.exists_adm_eq_thetaSum_of_locallyCompact <;> assumption)
end _root_.GlobalTheory.T
