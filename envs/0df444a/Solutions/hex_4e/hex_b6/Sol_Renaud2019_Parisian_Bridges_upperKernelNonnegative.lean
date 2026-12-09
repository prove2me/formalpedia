-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.upperKernelNonnegative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:55:26.330577+00:00
-- url     : https://prove2.me/submissions/cdb7f6d4-5d9f-4d8c-9410-ed4c016e1e91

import Theorems.hex_d9.hex_6c.Thm_Renaud2019_Parisian_first_passage
import Theorems.hex_cf.hex_45.Thm_Noba2018_Periodic_two_sided_exit

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hL : UsualRiskModel L) (r : ℝ) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L r W) (hV : IsScaleFunction L (r+1) V)
    (a x y : ℝ) (hxa : x ≤ a) (hya : y ≤ a) :
    0 ≤ Real.exp (-phi L r*(a-x))*W (a-y)-W (x-y) := by
  let z := x-y
  let b := a-y
  let E := Real.exp (-phi L r*(a-x))
  have hz : z ≤ b := by dsimp [z,b]; linarith
  have hb : 0 ≤ b := sub_nonneg.mpr hya
  have he : b-z = a-x := by dsimp [b,z]; ring
  change 0 ≤ E*W b-W z
  by_cases hz₀ : 0 ≤ z
  · rcases hb.eq_or_lt with h | h
    · have hzx : z=0 := by linarith
      have ha : a-x=0 := by linarith
      simp [E,hzx,← h,ha]
    · by_cases hw : W b = 0
      · have hbz : W z = 0 := le_antisymm ((hW.2.2.2.1 hz₀ hb hz).trans_eq hw) (hW.2.1 _ hz₀)
        simp [hw,hbz]
      · have hw' : 0 < W b := lt_of_le_of_ne (hW.2.1 _ hb) (Ne.symm hw)
        have hN : Noba2018.Periodic.RiskModel L := by
          refine ⟨hL.1, ⟨?_⟩, hL.2.2⟩
          intro t
          rw [Filtration.rightCont_eq_of_neBot_nhdsGT, hL.2.1 t, iInf_subtype]
          exact le_rfl
        have hTwo := (Noba2018.Periodic.two_sided_exit L hN r 1 hr zero_lt_one W V hW hV b h z ⟨hz₀,hz⟩).1
        have hOne := (first_passage L hL r hr.le).2 z b hz
        have hineq : ENNReal.ofReal (W z/W b) ≤ ENNReal.ofReal E := by
          unfold E
          rw [← hTwo,← he,← hOne]
          apply lintegral_mono
          intro w
          change (if twoSidedExitUpTimeCorrected L (b-z) w <
              twoSidedExitDownTimeCorrected L (-z) w then _ else 0) ≤ _
          by_cases hHit : twoSidedExitUpTimeCorrected L (b-z) w <
              twoSidedExitDownTimeCorrected L (-z) w
          · simp only [if_pos hHit,firstUp,if_pos hz,finiteDiscount,
              if_neg (ne_of_lt (hHit.trans_le le_top)),neg_mul,le_refl]
          · simp [hHit]
        have hreal := (ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)).mp hineq
        exact sub_nonneg.mpr ((div_le_iff₀ hw').mp hreal)
  · rw [hW.1 z (lt_of_not_ge hz₀),sub_zero]
    exact mul_nonneg (Real.exp_nonneg _) (hW.2.1 _ hb)
