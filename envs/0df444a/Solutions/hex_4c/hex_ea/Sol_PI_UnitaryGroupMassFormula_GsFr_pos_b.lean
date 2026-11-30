-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.pos_b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:50:42.736862+00:00
-- url     : https://prove2.me/submissions/ac77543f-3e72-47d5-b7eb-7b51b56c38bb

import Definitions.hex_68.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_IsotropicSubspaceEqPrimed
import Definitions.hex_a9.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_HmSelfRe
import Theorems.hex_9f.hex_10.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_add_l
import Theorems.hex_b2.hex_25.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_smul_l
import Theorems.hex_16.hex_fb.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_add_r
import Theorems.hex_76.hex_3b.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_smul_r
import Theorems.hex_01.hex_0c.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_symm
import Theorems.hex_df.hex_ef.Thm_PI_UnitaryGroupMassFormula_GsFr_Hb_ct
import Theorems.hex_c7.hex_15.Thm_PI_UnitaryGroupMassFormula_GsFr_re_Hb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution {k : ℕ} {zb u : Fin (k + 1) → ℂ} (hz : (herm (Hb k) zb zb).re < 0) (hu : herm (Hb k) u zb = 0)
    (hu0 : u ≠ 0) : 0 < (herm (Hb k) u u).re := by
  by_contra hle
  push Not at hle
  by_cases hl : u (Fin.last k) = 0
  · apply hu0
    rw [re_Hb, hl] at hle
    simp only [map_zero, sub_zero] at hle
    have hs : ∀ i ∈ (Finset.univ : Finset (Fin k)), Complex.normSq (u i.castSucc) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg _)).1
        (le_antisymm hle (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _))
    funext i
    refine Fin.lastCases hl (fun j => ?_) i
    exact Complex.normSq_eq_zero.1 (hs j (Finset.mem_univ _))
  · set a := zb (Fin.last k)
    set b := -(u (Fin.last k))
    set v := a • u + b • zb with hv
    have hzu : herm (Hb k) zb u = 0 := by rw [hm_symm _ (Hb_ct k), hu, star_zero]
    have hvv : herm (Hb k) v v = a * star a * herm (Hb k) u u + b * star b * herm (Hb k) zb zb := by
      simp only [hv, hm_add_l, hm_add_r, hm_smul_l, hm_smul_r, hu, hzu]
      ring
    have hvl : v (Fin.last k) = 0 := by
      simp only [hv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, b]; ring
    have h1 : 0 ≤ (herm (Hb k) v v).re := by
      rw [re_Hb, hvl]; simp only [map_zero, sub_zero]
      exact Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
    have hb : 0 < Complex.normSq b := Complex.normSq_pos.2 (neg_ne_zero.2 hl)
    have h2 : (herm (Hb k) v v).re = Complex.normSq a * (herm (Hb k) u u).re +
        Complex.normSq b * (herm (Hb k) zb zb).re := by
      rw [hvv, Complex.add_re]
      simp only [Complex.star_def]
      rw [Complex.mul_conj, Complex.mul_conj, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    have : Complex.normSq a * (herm (Hb k) u u).re ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg _) hle
    nlinarith
end PI.UnitaryGroupMassFormula.GsFr
