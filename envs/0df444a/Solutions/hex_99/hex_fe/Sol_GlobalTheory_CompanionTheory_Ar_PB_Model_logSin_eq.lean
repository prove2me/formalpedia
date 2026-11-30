-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.Model.logSin_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:04:14.971032+00:00
-- url     : https://prove2.me/submissions/9a7434af-a89d-44b5-9232-f02172c6af2a

import Mathlib
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
import Definitions.hex_af.hex_1b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GramSignatureTwoOneEntryZeroZero
import Theorems.hex_2e.hex_9b.Thm_GlobalTheory_CompanionTheory_Ar_PB_Model_hermitian_two_form_eq
import Theorems.hex_77.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_PB_Model_hermitian_two_form_re_pos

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
theorem _root_.solution {G : Matrix (Fin 2) (Fin 2) ℂ} (hG : G.PosDef) {a b : ℂ} (hab : a ≠ b) :
    logSin G a b = Real.log ‖a - b‖ + (xiPot G a + xiPot G b) / 2 := by
  have ha := hermitian_two_form_re_pos hG a
  have hb := hermitian_two_form_re_pos hG b
  have hd : 0 < G.det.re := (Complex.lt_def.mp hG.det_pos).1
  have h10 : G 1 0 = starRingEnd ℂ (G 0 1) := (hG.1.apply 1 0).symm
  have h00 : (G 0 0).im = 0 := Complex.conj_eq_iff_im.mp (hG.1.apply 0 0)
  have h11 : (G 1 1).im = 0 := Complex.conj_eq_iff_im.mp (hG.1.apply 1 1)
  have key : (herm2 G ![1, a] ![1, a]).re * (herm2 G ![1, b] ![1, b]).re - ‖herm2 G ![1, a] ![1, b]‖ ^ 2
      = ‖a - b‖ ^ 2 * G.det.re := by
    rw [Complex.sq_norm, Complex.sq_norm, det_fin_two]
    simp only [hermitian_two_form_eq, h10, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im, h00, h11]
    ring
  have hn : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  have e : 1 - ‖herm2 G ![1, a] ![1, b]‖ ^ 2 /
      ((herm2 G ![1, a] ![1, a]).re * (herm2 G ![1, b] ![1, b]).re)
      = ‖a - b‖ ^ 2 * G.det.re / ((herm2 G ![1, a] ![1, a]).re * (herm2 G ![1, b] ![1, b]).re) := by
    rw [← key]; field_simp
  rw [logSin, e, Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) hd.ne',
    Real.log_mul ha.ne' hb.ne', Real.log_pow, xiPot, xiPot]
  push_cast; ring
end GlobalTheory.CompanionTheory.Ar.PB.Model
