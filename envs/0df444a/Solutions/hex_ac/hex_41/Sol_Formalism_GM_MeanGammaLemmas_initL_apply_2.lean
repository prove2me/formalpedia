-- Prove2me | solution 2 for Formalism.GM.MeanGammaLemmas.initL_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:56:55.976571+00:00
-- url     : https://prove2.me/submissions/a35120f8-4add-4591-9e52-9527e9ff2ad5

import Definitions.hex_df.hex_dd.Def_Formalism_MahlerMeasure_StatementTM
import Definitions.hex_03.hex_f9.Def_Formalism_MahlerMeasure_GamInt
import Definitions.hex_50.hex_d9.Def_Formalism_MahlerMeasure_LegendreDigits
import Definitions.hex_f6.hex_bc.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_MeanGam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.GM Formalism.GM.MeanGammaLemmas
open MvPolynomial Finset Formalism.GM.M
variable {p : ℕ} [hp : Fact p.Prime] {σ : Type}
theorem solution (v : σ) (e : ℕ) (f : MvPolynomial σ ℚ_[p]) : initL p v e f = initPart v e f := by 
  rfl
