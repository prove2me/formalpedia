-- Prove2me | solution 1 for GlobalTheory.QLog.NmulSubst.nmul_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:12:26.798251+00:00
-- url     : https://prove2.me/submissions/0d77a9a9-653e-44f3-a87e-25e6370a5855

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_95.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstFormalGroupLawNatMultipleEqCoboundarySum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.NmulSubst
namespace GlobalTheory.QLog.NmulSubst
theorem _root_.solution {R : Type} [CommRing R] {d : ℕ} (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R)
    (k : ℕ) : nmul μ (k + 1) = op μ (nmul μ k) (fun i => X i) := by
  unfold nmul
  exact Function.iterate_succ_apply' _ _ _
end GlobalTheory.QLog.NmulSubst
