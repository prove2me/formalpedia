-- Prove2me | solution 1 for GlobalTheory.MomOne.SmallPt.norm_ev_sub_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:39:51.963387+00:00
-- url     : https://prove2.me/submissions/fb268a0d-9e0a-408f-96b2-7dd53889b816

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RingHomPointBijective
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_17.hex_82.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallPointMultiplicativeCoordinateExistsUnique
import Theorems.hex_b1.hex_e9.Thm_GlobalTheory_MomOne_SmallPt_norm_ev_sub
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk



set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
noncomputable section
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.SmallPt
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.SmallPt
theorem _root_.solution {f : ℂ_[q]⟦X⟧} (hf : Bd 1 f) (h1 : ‖coeff 1 f‖ = 1) {a b : ℂ_[q]} (ha : ‖a‖ < 1)
    (hb : ‖b‖ < 1) : ‖ev f a - ev f b‖ = ‖a - b‖ := by
  by_cases hab : a = b
  · subst hab; simp
  have hr1 : max ‖a‖ ‖b‖ < 1 := max_lt ha hb
  have hD := norm_ev_sub hf hr1 (le_max_left _ _) (le_max_right _ _)
  have hpos : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hab)
  have hlin : ‖coeff 1 f * (a - b)‖ = ‖a - b‖ := by rw [norm_mul, h1, one_mul]
  have hlt : ‖ev f a - ev f b - coeff 1 f * (a - b)‖ < ‖coeff 1 f * (a - b)‖ := by
    rw [hlin]
    calc _ ≤ max ‖a‖ ‖b‖ * ‖a - b‖ := hD
      _ < 1 * ‖a - b‖ := mul_lt_mul_of_pos_right hr1 hpos
      _ = ‖a - b‖ := one_mul _
  have hsplit : ev f a - ev f b =
      coeff 1 f * (a - b) + (ev f a - ev f b - coeff 1 f * (a - b)) := by ring
  rw [hsplit, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le, hlin]
end GlobalTheory.MomOne.SmallPt
