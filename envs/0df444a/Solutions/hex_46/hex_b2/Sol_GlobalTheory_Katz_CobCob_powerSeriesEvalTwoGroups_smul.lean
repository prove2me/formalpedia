-- Prove2me | solution 1 for GlobalTheory.Katz.CobCob.powerSeriesEvalTwoGroups_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T14:57:19.55979+00:00
-- url     : https://prove2.me/submissions/30f79a20-b1e5-4675-bf14-f54cb09b687b

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_f5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundaryTwoCoboundaryOne
import Theorems.hex_72.hex_ab.Thm_GlobalTheory_Katz_CobCob_elim_has

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
open GlobalTheory
open GlobalTheory.Katz
open GlobalTheory.Katz.CobCob
variable {R : Type} [CommRing R] {d : ℕ} {τ : Type}
namespace GlobalTheory.Katz.CobCob
theorem _root_.solution {u v : Fin d → MvPowerSeries τ R} (hu : ∀ i, constantCoeff (u i) = 0)
    (hv : ∀ i, constantCoeff (v i) = 0) (r : R) (c : MvPowerSeries (Fin d ⊕ Fin d) R) :
    at2 (r • c) u v = r • at2 c u v := subst_smul (elim_has hu hv) _ _
end GlobalTheory.Katz.CobCob
