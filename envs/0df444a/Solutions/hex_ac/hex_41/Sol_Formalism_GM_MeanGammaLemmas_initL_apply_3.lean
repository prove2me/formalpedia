-- Prove2me | solution 3 for Formalism.GM.MeanGammaLemmas.initL_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:38:29.583856+00:00
-- url     : https://prove2.me/submissions/77a9daea-fbb3-486e-866d-b818f680a0e1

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold initL; try unfold initPart; first | rfl | simp_all | ring | omega | grind | aesop)
