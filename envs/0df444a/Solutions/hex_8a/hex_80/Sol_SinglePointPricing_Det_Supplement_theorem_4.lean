-- Prove2me | solution 1 for SinglePointPricing.Det.Supplement.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:35:24.370352+00:00
-- url     : https://prove2.me/submissions/089536cd-810a-4773-8f36-9b2c58bf0bda

import Mathlib
import Definitions.hex_77.hex_b4.Def_SinglePointPricing_Det_Supplement_LPint

open SinglePointPricing
open SinglePointPricing.Det
open SinglePointPricing.Det.Supplement

open MeasureTheory
set_option maxHeartbeats 0

/-- Theorem 4, corrected using the proof's (F-2) indexing, the missing lower
grid coverage premise, and the saturated terminal high-branch oracle.
Part 1 takes `1 ≤ N`: its printed grid `1..2n` with `n > 1` is the grid `0..2N+1`
with `n = N + 1`. Part 2 keeps `1 < N`, as its printed grid is already `0..2N+1`.
The approximation constant depends on `α, ql, qh` only. -/
theorem solution (α ql qh : ℝ) (hα : α ∈ Set.Icc 0 1)
    (hql : ql ∈ Set.Ioo 0 1) (hqh : qh ∈ Set.Ioo 0 1) (hlh : ql < qh) :
    (∀ (w : ℝ) (N : ℕ) (a : ℕ → ℝ), 0 < w → 1 ≤ N →
      IncreasingGrid a (2 * N + 2) → PositiveGrid a (2 * N + 2) →
      a (N + 1) = w → a 0 ≤ rLow α w ql →
      (∃ p : ℕ → ℝ, GridWeights p (2 * N + 2) ∧
        LPintFeasible α w ql qh a N p (LPintVal α w ql qh a N)) ∧
      (∀ (p : ℕ → ℝ) (c : ℝ), LPintFeasible α w ql qh a N p c →
        GridWeights p (2 * N + 2) →
        IsMech (gridMech a p (2 * N + 2)) ∧
          c ≤ sInf (ratio (gridMech a p (2 * N + 2)) '' FClassI α w ql qh)) ∧
      LPintVal α w ql qh a N ≤ maximin {Ψ | IsMech Ψ} (FClassI α w ql qh)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (w : ℝ) (N : ℕ), 0 < w → 1 < N →
      ∃ a : ℕ → ℝ, IncreasingGrid a (2 * N + 2) ∧ PositiveGrid a (2 * N + 2) ∧
        a 0 = rLow α w ql ∧ a (N + 1) = w ∧
        maximin {Ψ | IsMech Ψ} (FClassI α w ql qh) ≤
          LPintVal α w ql qh a N + C / Real.sqrt N) := by
            set_option maxHeartbeats 0 in
              all_goals
                classical
                have hInv : ∀ q : ℝ, q ∈ Set.Ioo 0 1 → 0 < GammaAInv α q := by
                  intro q hq
                  by_cases ha : α = 1
                  · simp only [GammaAInv, if_pos ha]
                    exact neg_pos.mpr (Real.log_neg hq.1 hq.2)
                  · have ha' : 0 < 1 - α := sub_pos.mpr (lt_of_le_of_ne hα.2 ha)
                    simp only [GammaAInv, if_neg ha]
                    apply div_pos _ ha'
                    apply sub_pos.mpr
                    exact Real.one_lt_rpow_of_pos_of_lt_one_of_neg hq.1 hq.2 (neg_neg_of_pos ha')
                have hlow : ∀ w : ℝ, 0 < w → 0 < rLow α w ql ∧ rLow α w ql < w := by
                  intro w hw
                  have hi := hInv ql hql
                  constructor
                  · exact div_pos hw (by linarith)
                  · rw [rLow, div_lt_iff₀ (by linarith : 0 < GammaAInv α ql + 1)]
                    nlinarith
                have hGamma : ∀ v : ℝ, 0 ≤ v → 0 < GammaA α v ∧ GammaA α v ≤ 1 := by
                  intro v hv
                  by_cases ha : α = 1
                  · simp only [GammaA, if_pos ha]
                    exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv)⟩
                  · have ht : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
                    have hb : 1 ≤ 1 + (1 - α) * v := by nlinarith
                    simp only [GammaA, if_neg ha]
                    exact ⟨Real.rpow_pos_of_pos (by linarith) _,
                      Real.rpow_le_one_of_one_le_of_nonpos hb (neg_nonpos.mpr (one_div_nonneg.mpr ht))⟩
                have hGammaAnti : AntitoneOn (GammaA α) (Set.Ici 0) := by
                  intro x hx y hy hxy
                  by_cases ha : α = 1
                  · simp only [GammaA, if_pos ha]
                    exact Real.exp_le_exp.mpr (neg_le_neg hxy)
                  · simp only [GammaA, if_neg ha]
                    apply Real.rpow_le_rpow_of_nonpos
                    · nlinarith [mul_nonneg (sub_nonneg.mpr hα.2) hx]
                    · nlinarith [mul_nonneg (sub_nonneg.mpr hα.2) (sub_nonneg.mpr hxy)]
                    · exact neg_nonpos.mpr (one_div_nonneg.mpr (sub_nonneg.mpr hα.2))
                have hInvOne : GammaAInv α 1 = 0 := by
                  by_cases ha : α = 1 <;> simp [GammaAInv, ha]
                have hGammaZero : GammaA α 0 = 1 := by simp [GammaA]
                have hGammaInv : ∀ q : ℝ, q ∈ Set.Ioo 0 1 → GammaA α (GammaAInv α q) = q := by
                  intro q hq
                  by_cases ha : α = 1
                  · simp [GammaA, GammaAInv, ha, Real.exp_log hq.1]
                  · have ht : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
                    simp only [GammaA, GammaAInv, if_neg ha]
                    have hb : 1 + (1 - α) * ((q ^ (-(1 - α)) - 1) / (1 - α)) =
                        q ^ (-(1 - α)) := by field_simp <;> ring
                    rw [hb, ← Real.rpow_mul hq.1.le]
                    have he : -(1 - α) * -(1 / (1 - α)) = (1 : ℝ) := by field_simp
                    rw [he, Real.rpow_one]
                have hInvAnti : AntitoneOn (GammaAInv α) (Set.Ioc 0 1) := by
                  intro x hx y hy hxy
                  by_cases ha : α = 1
                  · simp only [GammaAInv, if_pos ha]
                    exact neg_le_neg (Real.log_le_log hx.1 hxy)
                  · have ht : 0 < 1 - α := sub_pos.mpr (lt_of_le_of_ne hα.2 ha)
                    simp only [GammaAInv, if_neg ha]
                    apply div_le_div_of_nonneg_right _ ht.le
                    apply sub_le_sub_right
                    exact Real.rpow_le_rpow_of_nonpos hx.1 hxy (by linarith)
                have hInvNonneg : ∀ q : ℝ, q ∈ Set.Ioc 0 1 → 0 ≤ GammaAInv α q := by
                  intro q hq
                  have h := hInvAnti hq (show (1 : ℝ) ∈ Set.Ioc 0 1 from ⟨zero_lt_one, le_rfl⟩) hq.2
                  simpa [hInvOne] using h
                have hGammaInv' : ∀ q : ℝ, q ∈ Set.Ioc 0 1 → GammaA α (GammaAInv α q) = q := by
                  intro q hq
                  rcases lt_or_eq_of_le hq.2 with h | rfl
                  · exact hGammaInv q ⟨hq.1, h⟩
                  · rw [hInvOne, hGammaZero]
                have hInvGamma : ∀ v : ℝ, 0 ≤ v → GammaAInv α (GammaA α v) = v := by
                  intro v hv
                  by_cases ha : α = 1
                  · simp [GammaA, GammaAInv, ha, Real.log_exp]
                  · have ht : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
                    have hb : 0 ≤ 1 + (1 - α) * v := by nlinarith [hα.2]
                    simp only [GammaA, GammaAInv, if_neg ha]
                    rw [← Real.rpow_mul hb]
                    have he : -(1 / (1 - α)) * -(1 - α) = (1 : ℝ) := by field_simp
                    rw [he, Real.rpow_one]
                    field_simp
                    <;> ring
                have hInvScale : ∀ u s : ℝ, 0 < u → 0 < s →
                    GammaAInv α u = GammaAInv α s + s ^ (α - 1) * GammaAInv α (u / s) := by
                  intro u s hu hs
                  by_cases ha : α = 1
                  · simp [GammaAInv, ha, Real.log_div hu.ne' hs.ne']
                    ring
                  · have ht : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
                    have he : -(1 - α) = α - 1 := by ring
                    simp only [GammaAInv, if_neg ha, he, Real.div_rpow hu.le hs.le]
                    field_simp [ht, (Real.rpow_pos_of_pos hs (α - 1)).ne']
                    <;> ring
                have hGammaBernoulli : ∀ v : ℝ, 0 ≤ v → 1 - v ≤ GammaA α v := by
                  intro v hv
                  by_cases ha : α = 1
                  · simp only [GammaA, if_pos ha]
                    linarith [Real.add_one_le_exp (-v)]
                  · have ht : 0 < 1 - α := sub_pos.mpr (lt_of_le_of_ne hα.2 ha)
                    have hb : 0 < 1 + (1 - α) * v := by nlinarith
                    have hlog := Real.log_le_sub_one_of_pos hb
                    have hdiv : Real.log (1 + (1 - α) * v) / (1 - α) ≤ v := by
                      apply (div_le_iff₀ ht).mpr
                      nlinarith
                    simp only [GammaA, if_neg ha, Real.rpow_def_of_pos hb]
                    calc
                      1 - v ≤ Real.exp (-v) := by linarith [Real.add_one_le_exp (-v)]
                      _ ≤ Real.exp (Real.log (1 + (1 - α) * v) * -(1 / (1 - α))) := by
                        apply Real.exp_le_exp.mpr
                        have he : Real.log (1 + (1 - α) * v) * -(1 / (1 - α)) =
                            -(Real.log (1 + (1 - α) * v) / (1 - α)) := by ring
                        rw [he]
                        linarith
                have hFbarLow : ∀ (w q r v : ℝ), 0 < w → q ∈ Set.Ioo 0 1 →
                    r ∈ Set.Ico 0 w → 0 ≤ v →
                    0 ≤ Fbar α w q r v ∧ Fbar α w q r v ≤ 1 := by
                  intro w q r v hw hq hr hv
                  simp only [Fbar, if_pos hr.2, Gbar, hInvOne, zero_mul, zero_div, hGammaZero]
                  by_cases hvr : v < r
                  · simp [hvr]
                  · simp only [if_neg hvr]
                    by_cases hvw : v ≤ w
                    · simp only [if_pos hvw, div_one]
                      have ht : 0 ≤ GammaAInv α q * (v - r) / (w - r) :=
                        div_nonneg (mul_nonneg (hInv q hq).le (sub_nonneg.mpr (le_of_not_gt hvr)))
                          (sub_nonneg.mpr hr.2.le)
                      obtain ⟨hpos, hone⟩ := hGamma _ ht
                      constructor
                      · simpa using hpos.le
                      · simpa using hone
                    · simp [hvw]
                have hFbarAtW : ∀ (w q r : ℝ), q ∈ Set.Ioo 0 1 → r < w →
                    Fbar α w q r w = q := by
                  intro w q r hq hr
                  simp only [Fbar, if_pos hr, Gbar, if_neg (not_lt.mpr hr.le), if_pos le_rfl,
                    one_mul, div_one]
                  rw [mul_div_cancel_right₀ _ (sub_ne_zero.mpr (ne_of_gt hr)), hGammaInv q hq]
                have hrevLow : ∀ (w q r v : ℝ), 0 < w → q ∈ Set.Ioo 0 1 →
                    r ∈ Set.Ico 0 w → 0 ≤ v → v * Fbar α w q r v ≤ w := by
                  intro w q r v hw hq hr hv
                  by_cases hvw : v ≤ w
                  · exact (mul_le_mul_of_nonneg_left (hFbarLow w q r v hw hq hr hv).2 hv).trans (by simpa using hvw)
                  · have hzero : Fbar α w q r v = 0 := by
                      have hvr : ¬ v < r := not_lt.mpr (hr.2.le.trans (le_of_not_ge hvw))
                      simp [Fbar, hr.2, Gbar, hvr, hvw]
                    simp [hzero, hw.le]
                have hoptLow : ∀ (w q r : ℝ), 0 < w → q ∈ Set.Ioo 0 1 →
                    r ∈ Set.Ico 0 w → w * q ≤ optFun (Fbar α w q r) ∧ optFun (Fbar α w q r) ≤ w := by
                  intro w q r hw hq hr
                  have hbound : ∀ x ∈ ((fun v : ℝ => v * Fbar α w q r v) '' Set.Ici 0), x ≤ w := by
                    rintro _ ⟨v, hv, rfl⟩
                    exact hrevLow w q r v hw hq hr hv
                  have hbd : BddAbove ((fun v : ℝ => v * Fbar α w q r v) '' Set.Ici 0) := ⟨w, hbound⟩
                  constructor
                  · rw [optFun]
                    have hm : w * q ∈ (fun v : ℝ => v * Fbar α w q r v) '' Set.Ici 0 := by
                      refine ⟨w, hw.le, ?_⟩
                      dsimp
                      rw [hFbarAtW w q r hq hr.2]
                    exact le_csSup hbd hm
                  · exact csSup_le ⟨_, ⟨0, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ hbound
                have hFbarLowMono : ∀ (w q : ℝ), 0 < w → q ∈ Set.Ioo 0 1 →
                    ∀ r ∈ Set.Ico 0 w, ∀ s ∈ Set.Ico 0 w, r ≤ s →
                    ∀ v : ℝ, 0 ≤ v → Fbar α w q r v ≤ Fbar α w q s v := by
                  intro w q hw hq r hr s hs hrs v hv
                  have hform : ∀ t : ℝ, t < w → Fbar α w q t v =
                      if v < t then 1 else if v ≤ w then GammaA α (GammaAInv α q * (v - t) / (w - t)) else 0 := by
                    intro t ht
                    simp [Fbar, ht, Gbar, hInvOne, hGammaZero]
                  by_cases hvr : v < r
                  · have hvs : v < s := hvr.trans_le hrs
                    rw [hform r hr.2, hform s hs.2, if_pos hvr, if_pos hvs]
                  · by_cases hvs : v < s
                    · rw [hform s hs.2, if_pos hvs]
                      exact (hFbarLow w q r v hw hq hr hv).2
                    · rw [hform r hr.2, hform s hs.2, if_neg hvr, if_neg hvs]
                      by_cases hvw : v ≤ w
                      · rw [if_pos hvw, if_pos hvw]
                        have hrv : 0 ≤ v - r := sub_nonneg.mpr (le_of_not_gt hvr)
                        have hsv : 0 ≤ v - s := sub_nonneg.mpr (le_of_not_gt hvs)
                        have hfrac : (v - s) / (w - s) ≤ (v - r) / (w - r) := by
                          apply (div_le_div_iff₀ (sub_pos.mpr hs.2) (sub_pos.mpr hr.2)).mpr
                          nlinarith [mul_nonneg (sub_nonneg.mpr hrs) (sub_nonneg.mpr hvw)]
                        apply hGammaAnti
                        · exact div_nonneg (mul_nonneg (hInv q hq).le hsv) (sub_nonneg.mpr hs.2.le)
                        · exact div_nonneg (mul_nonneg (hInv q hq).le hrv) (sub_nonneg.mpr hr.2.le)
                        · simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hfrac (hInv q hq).le
                      · simp [hvw]
                have hoptLowMono : ∀ (w q : ℝ), 0 < w → q ∈ Set.Ioo 0 1 →
                    MonotoneOn (fun r => optFun (Fbar α w q r)) (Set.Ico 0 w) := by
                  intro w q hw hq r hr s hs hrs
                  change sSup ((fun v : ℝ => v * Fbar α w q r v) '' Set.Ici 0) ≤ _
                  refine csSup_le ⟨_, ⟨0, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
                  rintro _ ⟨v, hv, rfl⟩
                  have hbd : BddAbove ((fun v : ℝ => v * Fbar α w q s v) '' Set.Ici 0) := by
                    refine ⟨w, ?_⟩
                    rintro _ ⟨v, hv, rfl⟩
                    exact hrevLow w q s v hw hq hs hv
                  exact (mul_le_mul_of_nonneg_left (hFbarLowMono w q hw hq r hr s hs hrs v hv) hv).trans
                    (le_csSup hbd ⟨v, hv, rfl⟩)
                have hleftPositive : ∀ (w q b : ℝ), 0 < w → q ∈ Set.Ioo 0 1 →
                    b ∈ Set.Ioc 0 w → 0 < leftOracle α w q b := by
                  intro w q b hw hq hb
                  have hne : (Set.Ioo (0 : ℝ) b).Nonempty := Set.nonempty_Ioo.mpr hb.1
                  have hm : MonotoneOn (fun r => optFun (Fbar α w q r)) (Set.Ioo 0 b) :=
                    (hoptLowMono w q hw hq).mono (fun r hr => ⟨hr.1.le, hr.2.trans_le hb.2⟩)
                  have hbd : BddAbove ((fun r => optFun (Fbar α w q r)) '' Set.Ioo 0 b) := by
                    refine ⟨w, ?_⟩
                    rintro _ ⟨r, hr, rfl⟩
                    exact (hoptLow w q r hw hq ⟨hr.1.le, hr.2.trans_le hb.2⟩).2
                  have heq : leftOracle α w q b =
                      sSup ((fun r => optFun (Fbar α w q r)) '' Set.Ioo 0 b) :=
                    hm.tendsto_nhdsWithin_Ioo_left hne hbd |>.limUnder_eq
                  rw [heq]
                  obtain ⟨r, hr⟩ := hne
                  exact (mul_pos hw hq.1).trans_le ((hoptLow w q r hw hq
                    ⟨hr.1.le, hr.2.trans_le hb.2⟩).1.trans (le_csSup hbd ⟨r, hr, rfl⟩))
                have hleftBound : ∀ (w q b r : ℝ), 0 < w → q ∈ Set.Ioo 0 1 →
                    b ∈ Set.Ioc 0 w → r ∈ Set.Ico 0 b →
                    optFun (Fbar α w q r) ≤ leftOracle α w q b := by
                  intro w q b r hw hq hb hr
                  have hne : (Set.Ioo (0 : ℝ) b).Nonempty := Set.nonempty_Ioo.mpr hb.1
                  have hm := (hoptLowMono w q hw hq).mono
                    (show Set.Ioo 0 b ⊆ Set.Ico 0 w from fun s hs => ⟨hs.1.le, hs.2.trans_le hb.2⟩)
                  have hbd : BddAbove ((fun r => optFun (Fbar α w q r)) '' Set.Ioo 0 b) := by
                    refine ⟨w, ?_⟩
                    rintro _ ⟨s, hs, rfl⟩
                    exact (hoptLow w q s hw hq ⟨hs.1.le, hs.2.trans_le hb.2⟩).2
                  have heq : leftOracle α w q b =
                      sSup ((fun r => optFun (Fbar α w q r)) '' Set.Ioo 0 b) :=
                    hm.tendsto_nhdsWithin_Ioo_left hne hbd |>.limUnder_eq
                  rw [heq]
                  obtain ⟨s, hrs, hsb⟩ := exists_between hr.2
                  exact ((hoptLowMono w q hw hq) ⟨hr.1, hr.2.trans_le hb.2⟩
                    ⟨hr.1.trans hrs.le, hsb.trans_le hb.2⟩ hrs.le).trans
                    (le_csSup hbd ⟨s, ⟨hr.1.trans_lt hrs, hsb⟩, rfl⟩)
                have hFbarHigh : ∀ (w q r v : ℝ), 0 < w → q ∈ Set.Ioo 0 1 →
                    w ≤ r → 0 ≤ v → 0 ≤ Fbar α w q r v ∧ Fbar α w q r v ≤ 1 := by
                  intro w q r v hw hq hr hv
                  simp only [Fbar, if_neg (not_lt.mpr hr), Gbar, if_neg (not_lt.mpr hv),
                    div_one, sub_zero, one_mul]
                  split_ifs with hvr
                  · exact ⟨(hGamma _ (div_nonneg (mul_nonneg (hInv q hq).le hv) hw.le)).1.le,
                      (hGamma _ (div_nonneg (mul_nonneg (hInv q hq).le hv) hw.le)).2⟩
                  · exact ⟨le_rfl, zero_le_one⟩
                have hFbarHighMono : ∀ (w q : ℝ), 0 < w → q ∈ Set.Ioo 0 1 →
                    ∀ r s : ℝ, w ≤ r → w ≤ s → r ≤ s → ∀ v : ℝ, 0 ≤ v →
                    Fbar α w q r v ≤ Fbar α w q s v := by
                  intro w q hw hq r s hr hs hrs v hv
                  by_cases hvr : v ≤ r
                  · simp [Fbar, not_lt.mpr hr, not_lt.mpr hs, Gbar, not_lt.mpr hv, hvr, hvr.trans hrs]
                  · have hz : Fbar α w q r v = 0 := by
                      simp [Fbar, not_lt.mpr hr, Gbar, not_lt.mpr hv, hvr]
                    rw [hz]
                    exact (hFbarHigh w q s v hw hq hs hv).1
                have hoptHighMono : ∀ (w q : ℝ), 0 < w → q ∈ Set.Ioo 0 1 →
                    MonotoneOn (fun r => optFun (Fbar α w q r)) (Set.Ici w) := by
                  intro w q hw hq r hr s hs hrs
                  change sSup ((fun v : ℝ => v * Fbar α w q r v) '' Set.Ici 0) ≤ _
                  refine csSup_le ⟨_, ⟨0, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
                  rintro _ ⟨v, hv, rfl⟩
                  have hbd : BddAbove ((fun v : ℝ => v * Fbar α w q s v) '' Set.Ici 0) := by
                    refine ⟨s, ?_⟩
                    rintro _ ⟨u, hu, rfl⟩
                    by_cases hus : u ≤ s
                    · exact (mul_le_mul_of_nonneg_left (hFbarHigh w q s u hw hq hs hu).2 hu).trans (by simpa using hus)
                    · have hz : Fbar α w q s u = 0 := by
                        simp [Fbar, not_lt.mpr (Set.mem_Ici.mp hs), Gbar, not_lt.mpr (Set.mem_Ici.mp hu), hus]
                      simpa [hz] using hw.le.trans hs
                  exact (mul_le_mul_of_nonneg_left (hFbarHighMono w q hw hq r s hr hs hrs v hv) hv).trans
                    (le_csSup hbd ⟨v, hv, rfl⟩)
                have hFbarNonneg : ∀ (w q r v : ℝ), 0 < w → q ∈ Set.Ioo 0 1 →
                    0 ≤ r → 0 ≤ v → 0 ≤ Fbar α w q r v := by
                  intro w q r v hw hq hr hv
                  by_cases hrw : r < w
                  · exact (hFbarLow w q r v hw hq ⟨hr, hrw⟩ hv).1
                  · exact (hFbarHigh w q r v hw hq (le_of_not_gt hrw) hv).1
                have hoptHigh : ∀ (w q r : ℝ), 0 < w → q ∈ Set.Ioo 0 1 →
                    w ≤ r → 0 < optFun (Fbar α w q r) := by
                  intro w q r hw hq hr
                  have hat : Fbar α w q r w = q := by
                    simp only [Fbar, if_neg (not_lt.mpr hr), Gbar, if_neg (not_lt.mpr hw.le),
                      if_pos hr, div_one, sub_zero, one_mul]
                    rw [mul_div_cancel_right₀ _ hw.ne', hGammaInv q hq]
                  have hbd : BddAbove ((fun v : ℝ => v * Fbar α w q r v) '' Set.Ici 0) := by
                    refine ⟨r, ?_⟩
                    rintro _ ⟨v, hv, rfl⟩
                    by_cases hvr : v ≤ r
                    · exact (mul_le_mul_of_nonneg_left (hFbarHigh w q r v hw hq hr hv).2 hv).trans (by simpa using hvr)
                    · have hzero : Fbar α w q r v = 0 := by
                        simp [Fbar, not_lt.mpr hr, Gbar, not_lt.mpr (Set.mem_Ici.mp hv), hvr]
                      simpa [hzero] using hw.le.trans hr
                  have hm : w * q ∈ (fun v : ℝ => v * Fbar α w q r v) '' Set.Ici 0 := by
                    exact ⟨w, hw.le, by dsimp; rw [hat]⟩
                  exact (mul_pos hw hq.1).trans_le (le_csSup hbd hm)
                have low_oracle_shift : ∀ (w q r b : ℝ), 0 < w → q ∈ Set.Ioo 0 1 →
                    0 ≤ r → r < b → b ≤ w →
                    leftOracle α w q b ≤ optFun (Fbar α w q r) + (b - r) := by
                  intro w q r b hw hq hr hrb hbw
                  have hrw : r < w := hrb.trans_le hbw
                  have hbdR : BddAbove ((fun v : ℝ => v * Fbar α w q r v) '' Set.Ici 0) := by
                    refine ⟨w, ?_⟩
                    rintro _ ⟨v, hv, rfl⟩
                    exact hrevLow w q r v hw hq ⟨hr, hrw⟩ hv
                  have hRpoint : ∀ v : ℝ, 0 ≤ v → v * Fbar α w q r v ≤ optFun (Fbar α w q r) := by
                    intro v hv
                    exact le_csSup hbdR ⟨v, hv, rfl⟩
                  have hshift : ∀ s : ℝ, r ≤ s → s < w →
                      optFun (Fbar α w q s) ≤ optFun (Fbar α w q r) + (s - r) := by
                    intro s hrs hsw
                    have htail : ∀ v : ℝ, 0 ≤ v → Fbar α w q s (v + (s - r)) ≤ Fbar α w q r v := by
                      intro v hv
                      by_cases hvr : v < r
                      · have he : Fbar α w q r v = 1 := by simp [Fbar, hrw, Gbar, hvr, hInvOne, hGammaZero]
                        rw [he]
                        exact (hFbarLow w q s _ hw hq ⟨hr.trans hrs, hsw⟩ (by linarith)).2
                      · have hvs : ¬ v + (s - r) < s := by linarith
                        by_cases hvw : v + (s - r) ≤ w
                        · have hvw' : v ≤ w := by linarith
                          simp only [Fbar, if_pos hrw, if_pos hsw, Gbar, if_neg hvr, if_neg hvs,
                            if_pos hvw, if_pos hvw', one_mul, div_one]
                          have he : v + (s - r) - s = v - r := by ring
                          rw [he]
                          have hnum : 0 ≤ GammaAInv α q * (v - r) :=
                            mul_nonneg (hInv q hq).le (sub_nonneg.mpr (le_of_not_gt hvr))
                          exact hGammaAnti (div_nonneg hnum (sub_nonneg.mpr hrw.le))
                            (div_nonneg hnum (sub_nonneg.mpr hsw.le))
                            (div_le_div_of_nonneg_left hnum (sub_pos.mpr hsw) (by linarith))
                        · have he : Fbar α w q s (v + (s - r)) = 0 := by
                            simp [Fbar, hsw, Gbar, hvs, hvw]
                          rw [he]
                          exact (hFbarLow w q r v hw hq ⟨hr, hrw⟩ hv).1
                    unfold optFun
                    refine csSup_le ⟨_, ⟨0, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
                    rintro _ ⟨v, hv, rfl⟩
                    change v * Fbar α w q s v ≤ optFun (Fbar α w q r) + (s - r)
                    by_cases hsmall : v ≤ s - r
                    · have hf := (hFbarLow w q s v hw hq ⟨hr.trans hrs, hsw⟩ hv).2
                      have hR0 := (hoptLow w q r hw hq ⟨hr, hrw⟩).1
                      have hRq := mul_pos hw hq.1
                      have hp : v * Fbar α w q s v ≤ v := by
                        simpa only [mul_one] using mul_le_mul_of_nonneg_left hf (Set.mem_Ici.mp hv)
                      nlinarith only [hp, hsmall, hR0, hRq]
                    · have hv' : 0 ≤ v - (s - r) := by linarith
                      have hh := htail (v - (s - r)) hv'
                      simp only [sub_add_cancel] at hh
                      have h1 := mul_le_mul_of_nonneg_left hh hv'
                      have h2 := mul_le_mul_of_nonneg_left
                        (hFbarLow w q s v hw hq ⟨hr.trans hrs, hsw⟩ hv).2 (sub_nonneg.mpr hrs)
                      have h3 := hRpoint (v - (s - r)) hv'
                      nlinarith
                  have hne : (Set.Ioo (0 : ℝ) b).Nonempty := Set.nonempty_Ioo.mpr (hr.trans_lt hrb)
                  have hm := (hoptLowMono w q hw hq).mono
                    (show Set.Ioo 0 b ⊆ Set.Ico 0 w from fun s hs => ⟨hs.1.le, hs.2.trans_le hbw⟩)
                  have hbd : BddAbove ((fun s => optFun (Fbar α w q s)) '' Set.Ioo 0 b) := by
                    refine ⟨w, ?_⟩
                    rintro _ ⟨s, hs, rfl⟩
                    exact (hoptLow w q s hw hq ⟨hs.1.le, hs.2.trans_le hbw⟩).2
                  have heq : leftOracle α w q b = sSup ((fun s => optFun (Fbar α w q s)) '' Set.Ioo 0 b) :=
                    hm.tendsto_nhdsWithin_Ioo_left hne hbd |>.limUnder_eq
                  rw [heq]
                  refine csSup_le (hne.image _) ?_
                  rintro _ ⟨s, hs, rfl⟩
                  by_cases hsr : s ≤ r
                  · exact ((hoptLowMono w q hw hq) ⟨hs.1.le, hs.2.trans_le hbw⟩ ⟨hr, hrw⟩ hsr).trans
                      (le_add_of_nonneg_right (sub_nonneg.mpr hrb.le))
                  · exact (hshift s (le_of_not_ge hsr) (hs.2.trans_le hbw)).trans (by linarith [hs.2])
                have high_scalar_bound : ∀ v : ℝ, 0 ≤ v → v * GammaA α v ≤ vTilde α := by
                  intro v hv
                  by_cases ha0 : α = 0
                  · simp only [ha0, GammaA, vTilde]
                    norm_num [Real.rpow_neg_one]
                    change v / (1 + v) ≤ 1
                    apply (div_le_one (by linarith : 0 < 1 + v)).mpr
                    linarith
                  · by_cases ha1 : α = 1
                    · simp only [ha1, GammaA, vTilde, one_ne_zero, ↓reduceIte]
                      have h := Real.add_one_le_exp (v - 1)
                      have hm := mul_le_mul_of_nonneg_right h (Real.exp_pos (-v)).le
                      have he : Real.exp (v - 1) * Real.exp (-v) = Real.exp (-1) := by
                        rw [← Real.exp_add]
                        congr 1
                        ring
                      rw [he] at hm
                      nlinarith
                    · have ha : 0 < α := lt_of_le_of_ne hα.1 (Ne.symm ha0)
                      have ht : 0 < 1 - α := sub_pos.mpr (lt_of_le_of_ne hα.2 ha1)
                      let B : ℝ := 1 + (1 - α) * v
                      have hB : 0 < B := by dsimp [B]; nlinarith
                      have hbern := rpow_one_add_le_one_add_mul_self
                        (s := α * v - 1) (by nlinarith : -1 ≤ α * v - 1)
                        ht.le (by linarith [hα.1] : 1 - α ≤ 1)
                      have hbern' : (α * v) ^ (1 - α) ≤ α * B := by
                        have he1 : 1 + (α * v - 1) = α * v := by ring
                        have he2 : 1 + (1 - α) * (α * v - 1) = α * B := by dsimp [B]; ring
                        rwa [he1, he2] at hbern
                      have hp := Real.rpow_le_rpow (Real.rpow_nonneg (mul_nonneg ha.le hv) _)
                        hbern' (one_div_nonneg.mpr ht.le)
                      rw [← Real.rpow_mul (mul_nonneg ha.le hv),
                        show (1 - α) * (1 / (1 - α)) = (1 : ℝ) by field_simp [ht.ne'],
                        Real.rpow_one, Real.mul_rpow ha.le hB.le] at hp
                      have hpow : α ^ (1 / (1 - α)) = α * α ^ (α / (1 - α)) := by
                        calc
                          α ^ (1 / (1 - α)) = α ^ (1 + α / (1 - α)) := by
                            congr 1
                            field_simp
                            <;> ring
                          _ = α * α ^ (α / (1 - α)) := by rw [Real.rpow_add ha, Real.rpow_one]
                      rw [hpow] at hp
                      have hbase := Real.rpow_pos_of_pos hB (1 / (1 - α))
                      simp only [GammaA, if_neg ha1, vTilde, if_neg ha0]
                      change v * B ^ (-(1 / (1 - α))) ≤ α ^ (α / (1 - α))
                      rw [Real.rpow_neg hB.le]
                      change v / B ^ (1 / (1 - α)) ≤ α ^ (α / (1 - α))
                      apply (div_le_iff₀ hbase).mpr
                      nlinarith
                have high_oracle_bound : ∀ (w q r : ℝ), 0 < w → q ∈ Set.Ioo 0 1 → w ≤ r →
                    optFun (Fbar α w q r) ≤ topOracle α w q := by
                  intro w q r hw hq hr
                  have htop : 0 ≤ topOracle α w q := by
                    have hv : 0 < vTilde α := by
                      unfold vTilde
                      split_ifs with h0 h1
                      · exact zero_lt_one
                      · exact Real.exp_pos _
                      · exact Real.rpow_pos_of_pos (lt_of_le_of_ne hα.1 (Ne.symm h0)) _
                    exact (div_pos (mul_pos hw hv) (hInv q hq)).le
                  unfold optFun
                  refine csSup_le ⟨_, ⟨0, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
                  rintro _ ⟨v, hv, rfl⟩
                  simp only [Fbar, if_neg (not_lt.mpr hr), Gbar,
                    if_neg (not_lt.mpr (Set.mem_Ici.mp hv)), div_one, sub_zero, one_mul]
                  split_ifs with hvr
                  · have ht := high_scalar_bound (GammaAInv α q * v / w)
                      (div_nonneg (mul_nonneg (hInv q hq).le hv) hw.le)
                    apply (le_div_iff₀ (hInv q hq)).mpr
                    have he : v * GammaA α (GammaAInv α q * v / w) * GammaAInv α q =
                        w * ((GammaAInv α q * v / w) * GammaA α (GammaAInv α q * v / w)) := by
                      field_simp
                      <;> ring
                    rw [he]
                    exact mul_le_mul_of_nonneg_left ht hw.le
                  · simpa using htop
                have high_saturation : ∀ (w r : ℝ), 0 < w → 0 < α → w ≤ r →
                    w ≤ α * GammaAInv α qh * r → topOracle α w qh ≤ optFun (Fbar α w qh r) := by
                  intro w r hw ha hwr hsat
                  have hK := hInv qh hqh
                  have hpeak : (1 / α) * GammaA α (1 / α) = vTilde α := by
                    by_cases ha1 : α = 1
                    · simp [GammaA, vTilde, ha1]
                    · have hd : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
                      have hb : 1 + (1 - α) * (1 / α) = α⁻¹ := by field_simp <;> ring
                      simp only [GammaA, if_neg ha1, vTilde, if_neg ha.ne', if_neg ha1]
                      rw [hb, Real.inv_rpow ha.le, ← Real.rpow_neg ha.le]
                      simp only [neg_neg]
                      calc
                        (1 / α) * α ^ (1 / (1 - α)) = α ^ (1 / (1 - α)) / α ^ (1 : ℝ) := by rw [Real.rpow_one]; ring
                        _ = α ^ (1 / (1 - α) - 1) := (Real.rpow_sub ha _ _).symm
                        _ = α ^ (α / (1 - α)) := by congr 1; field_simp <;> ring
                  let v : ℝ := w / (α * GammaAInv α qh)
                  have hv : 0 < v := div_pos hw (mul_pos ha hK)
                  have hvr : v ≤ r := (div_le_iff₀ (mul_pos ha hK)).mpr (by nlinarith)
                  have hf : Fbar α w qh r v = GammaA α (1 / α) := by
                    simp only [Fbar, if_neg (not_lt.mpr hwr), Gbar, if_neg (not_lt.mpr hv.le),
                      if_pos hvr, div_one, sub_zero, one_mul]
                    congr 1
                    dsimp [v]
                    field_simp
                  have he : v * Fbar α w qh r v = topOracle α w qh := by
                    rw [hf]
                    unfold topOracle
                    rw [← hpeak]
                    dsimp [v]
                    field_simp
                    <;> ring
                  have hbd : BddAbove ((fun p : ℝ => p * Fbar α w qh r p) '' Set.Ici 0) := by
                    refine ⟨r, ?_⟩
                    rintro _ ⟨p, hp, rfl⟩
                    by_cases hpr : p ≤ r
                    · exact (mul_le_mul_of_nonneg_left (hFbarHigh w qh r p hw hqh hwr hp).2 hp).trans (by simpa using hpr)
                    · have hz : Fbar α w qh r p = 0 := by
                        simp [Fbar, not_lt.mpr hwr, Gbar, not_lt.mpr (Set.mem_Ici.mp hp), hpr]
                      simpa [hz] using hw.le.trans hwr
                  exact le_csSup hbd ⟨v, hv.le, he⟩
                have htopPositive : ∀ (w q : ℝ), 0 < w → q ∈ Set.Ioo 0 1 →
                    0 < topOracle α w q := by
                  intro w q hw hq
                  have hv : 0 < vTilde α := by
                    unfold vTilde
                    split_ifs with ha0 ha1
                    · exact zero_lt_one
                    · exact Real.exp_pos _
                    · exact Real.rpow_pos_of_pos (lt_of_le_of_ne hα.1 (Ne.symm ha0)) _
                  exact div_pos (mul_pos hw hv) (hInv q hq)
                have hnormPositive : ∀ (w : ℝ) (N : ℕ) (a : ℕ → ℝ), 0 < w →
                    IncreasingGrid a (2 * N + 2) → PositiveGrid a (2 * N + 2) →
                    a (N + 1) = w → ∀ i < 2 * N + 2, 0 < lpIntNorm α w ql qh a N i := by
                  intro w N a hw ha hpos haw i hi
                  unfold lpIntNorm
                  split_ifs with hil hih
                  · apply hleftPositive w ql (a (i + 1)) hw hql
                    constructor
                    · exact hpos _ (by omega)
                    · rw [← haw]
                      rcases lt_or_eq_of_le (Nat.add_le_add_right hil 1) with h | h
                      · exact (ha _ _ h (by omega)).le
                      · rw [h]
                  · apply hoptHigh w qh (a (i + 1)) hw hqh
                    rw [← haw]
                    exact (ha _ _ (by omega) (by omega)).le
                  · exact htopPositive w qh hw hqh
                have finite_attainment : ∀ (n : ℕ) (hn : 0 < n)
                    (K : Fin n → Fin n → ℝ),
                    (∀ i, 0 ≤ K i ⟨0, hn⟩) →
                    ∃ p : Fin n → ℝ, p ∈ stdSimplex ℝ (Fin n) ∧
                      (∀ i, sSup {c : ℝ | ∃ p : Fin n → ℝ,
                        (∀ j, 0 ≤ p j) ∧ (∑ j, p j) ≤ 1 ∧
                        ∀ i, c ≤ ∑ j, K i j * p j} ≤ ∑ j, K i j * p j) := by
                  intro n hn K hK
                  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
                  let L : (Fin n → ℝ) → Fin n → ℝ := fun p i => ∑ j, K i j * p j
                  let f : (Fin n → ℝ) → ℝ := fun p =>
                    Finset.univ.inf' Finset.univ_nonempty (L p)
                  have hf : Continuous f := by
                    apply Continuous.finset_inf'_apply
                    intro i hi
                    fun_prop
                  obtain ⟨p, hp, hmax⟩ := (isCompact_stdSimplex ℝ (Fin n)).exists_isMaxOn
                    ⟨Pi.single ⟨0, hn⟩ 1, single_mem_stdSimplex ℝ _⟩ hf.continuousOn
                  have hf_le : ∀ q i, f q ≤ L q i := by
                    intro q i
                    exact Finset.inf'_le _ (Finset.mem_univ i)
                  have hle_f : ∀ q c, (∀ i, c ≤ L q i) → c ≤ f q := by
                    intro q c hc
                    exact Finset.le_inf' _ _ (fun i hi => hc i)
                  have hfill : ∀ q : Fin n → ℝ, (∀ j, 0 ≤ q j) → (∑ j, q j) ≤ 1 →
                      ∃ q' ∈ stdSimplex ℝ (Fin n), ∀ i, L q i ≤ L q' i := by
                    intro q hq hqsum
                    let q' : Fin n → ℝ := fun j => q j + if j = (0 : Fin n) then 1 - ∑ k, q k else 0
                    refine ⟨q', ⟨?_, ?_⟩, ?_⟩
                    · intro j
                      dsimp [q']
                      split_ifs <;> linarith [hq j]
                    · dsimp [q']
                      rw [Finset.sum_add_distrib]
                      simp
                    · intro i
                      dsimp [L, q']
                      simp_rw [mul_add, Finset.sum_add_distrib]
                      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
                      exact le_add_of_nonneg_right (mul_nonneg (hK i) (sub_nonneg.mpr hqsum))
                  let V : Set ℝ := {c | ∃ q : Fin n → ℝ,
                    (∀ j, 0 ≤ q j) ∧ (∑ j, q j) ≤ 1 ∧ ∀ i, c ≤ L q i}
                  have hpV : f p ∈ V := by
                    exact ⟨p, hp.1, hp.2.le, hf_le p⟩
                  have hV : ∀ c ∈ V, c ≤ f p := by
                    rintro c ⟨q, hq, hqsum, hqc⟩
                    obtain ⟨q', hq', hqq'⟩ := hfill q hq hqsum
                    exact (hle_f q' c (fun i => (hqc i).trans (hqq' i))).trans (hmax hq')
                  have hsup : sSup V = f p := by
                    apply le_antisymm
                    · exact csSup_le ⟨f p, hpV⟩ hV
                    · exact le_csSup ⟨f p, hV⟩ hpV
                  refine ⟨p, hp, ?_⟩
                  intro i
                  change sSup V ≤ L p i
                  rw [hsup]
                  exact hf_le p i
                have lp_attainment : ∀ (w : ℝ) (N : ℕ) (a : ℕ → ℝ), 0 < w →
                    IncreasingGrid a (2 * N + 2) → PositiveGrid a (2 * N + 2) → a (N + 1) = w →
                    ∃ p : ℕ → ℝ, GridWeights p (2 * N + 2) ∧
                      LPintFeasible α w ql qh a N p (LPintVal α w ql qh a N) := by
                  intro w N a hw ha hpos haw
                  let n := 2 * N + 2
                  have hn : 0 < n := by dsimp [n]; omega
                  let K : Fin n → Fin n → ℝ := fun i j =>
                    a j * Fbar α w (rowQuantile ql qh N i) (a i) (a j) / lpIntNorm α w ql qh a N i
                  have hK : ∀ i j, 0 ≤ K i j := by
                    intro i j
                    have hq : rowQuantile ql qh N i ∈ Set.Ioo 0 1 := by
                      unfold rowQuantile
                      split_ifs <;> assumption
                    exact div_nonneg (mul_nonneg (hpos _ j.2).le
                      (hFbarNonneg _ _ _ _ hw hq (hpos _ i.2).le (hpos _ j.2).le))
                      (hnormPositive w N a hw ha hpos haw i i.2).le
                  obtain ⟨p, hp, hpc⟩ := finite_attainment n hn K (fun i => hK i ⟨0, hn⟩)
                  let P : ℕ → ℝ := fun j => if hj : j < n then p ⟨j, hj⟩ else 0
                  have hP : GridWeights P n := by
                    constructor
                    · intro j hj
                      simpa only [P, dif_pos hj] using hp.1 ⟨j, hj⟩
                    · rw [← Fin.sum_univ_eq_sum_range]
                      simpa [P] using hp.2
                  have hval : LPintVal α w ql qh a N = sSup {c : ℝ | ∃ q : Fin n → ℝ,
                      (∀ j, 0 ≤ q j) ∧ (∑ j, q j) ≤ 1 ∧ ∀ i, c ≤ ∑ j, K i j * q j} := by
                    unfold LPintVal
                    congr 1
                    ext c
                    constructor
                    · rintro ⟨Q, hQ0, hQsum, hQc⟩
                      refine ⟨fun j => Q j, (fun j => hQ0 _ j.2), ?_, ?_⟩
                      · simpa only [Fin.sum_univ_eq_sum_range] using hQsum
                      · intro i
                        have h := hQc i i.2
                        convert h using 1
                        rw [← Fin.sum_univ_eq_sum_range, Finset.sum_div]
                        apply Finset.sum_congr rfl
                        intro j hj
                        dsimp [K]
                        ring
                    · rintro ⟨q, hq0, hqsum, hqc⟩
                      let Q : ℕ → ℝ := fun j => if hj : j < n then q ⟨j, hj⟩ else 0
                      refine ⟨Q, (fun j hj => ?_), ?_, ?_⟩
                      · simpa only [Q, n, dif_pos hj] using hq0 ⟨j, hj⟩
                      · rw [← Fin.sum_univ_eq_sum_range]
                        simpa [Q, n] using hqsum
                      · intro i hi
                        have h := hqc ⟨i, hi⟩
                        convert h using 1
                        rw [← Fin.sum_univ_eq_sum_range, Finset.sum_div]
                        apply Finset.sum_congr rfl
                        intro j hj
                        simp only [Q, n, dif_pos j.2]
                        dsimp [K]
                        ring
                  refine ⟨P, hP, hP.1, hP.2.le, ?_⟩
                  intro i hi
                  rw [hval]
                  convert hpc ⟨i, hi⟩ using 1
                  rw [← Fin.sum_univ_eq_sum_range, Finset.sum_div]
                  apply Finset.sum_congr rfl
                  intro j hj
                  simp only [P, n, dif_pos j.2]
                  dsimp [K]
                  ring
                have lp_bdd : ∀ (w : ℝ) (N : ℕ) (a : ℕ → ℝ), 0 < w →
                    IncreasingGrid a (2 * N + 2) → PositiveGrid a (2 * N + 2) → a (N + 1) = w →
                    BddAbove {c : ℝ | ∃ p : ℕ → ℝ, LPintFeasible α w ql qh a N p c} := by
                  intro w N a hw ha hpos haw
                  let B := (∑ j ∈ Finset.range (2 * N + 2),
                    a j * Fbar α w ql (a 0) (a j)) / lpIntNorm α w ql qh a N 0
                  refine ⟨B, ?_⟩
                  rintro c ⟨p, hpc⟩
                  have hrow := hpc.2.2 0 (by omega)
                  simp only [rowQuantile, if_pos (Nat.zero_le N)] at hrow
                  apply hrow.trans
                  apply div_le_div_of_nonneg_right _ (hnormPositive w N a hw ha hpos haw 0 (by omega)).le
                  apply Finset.sum_le_sum
                  intro j hj
                  have hjn := Finset.mem_range.mp hj
                  have hp1 : p j ≤ 1 := by
                    have hh : p j ≤ ∑ k ∈ Finset.range (2 * N + 2), p k :=
                      Finset.single_le_sum (fun k hk => hpc.1 k (Finset.mem_range.mp hk)) hj
                    exact hh.trans hpc.2.1
                  have hf : 0 ≤ a j * Fbar α w ql (a 0) (a j) :=
                    mul_nonneg (hpos j hjn).le (hFbarNonneg w ql (a 0) (a j) hw hql
                      (hpos 0 (by omega)).le (hpos j hjn).le)
                  simpa only [mul_one] using mul_le_mul_of_nonneg_left hp1 hf
                have grid_isMech : ∀ (a p : ℕ → ℝ) (n : ℕ), PositiveGrid a n →
                    GridWeights p n → IsMech (gridMech a p n) := by
                  intro a p n ha hp
                  constructor
                  · apply isProbabilityMeasure_iff.mpr
                    simp only [gridMech, Measure.finsetSum_apply, Measure.smul_apply,
                      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
                    rw [← ENNReal.ofReal_sum_of_nonneg (fun i hi => hp.1 i (Finset.mem_range.mp hi)), hp.2]
                    simp
                  · simp only [gridMech, Measure.finsetSum_apply]
                    apply Finset.sum_eq_zero
                    intro i hi
                    have hnot : a i ∉ Set.Iio (0 : ℝ) := not_lt.mpr (ha i (Finset.mem_range.mp hi)).le
                    simp [Measure.smul_apply, Measure.dirac_apply', hnot]
                have low_row_guarantee : ∀ (w : ℝ) (N : ℕ) (a p : ℕ → ℝ) (c r : ℝ),
                    0 < w → IncreasingGrid a (2 * N + 2) → PositiveGrid a (2 * N + 2) →
                    a (N + 1) = w → LPintFeasible α w ql qh a N p c → 0 ≤ c →
                    a 0 ≤ r → r < w →
                    c * optFun (Fbar α w ql r) ≤
                      ∑ j ∈ Finset.range (2 * N + 2), a j * Fbar α w ql r (a j) * p j := by
                  intro w N a p c r hw ha hpos haw hpc hc har hrw
                  have hex : ∃ k : ℕ, r < a k := ⟨N + 1, haw ▸ hrw⟩
                  let k := Nat.find hex
                  have hk : r < a k := Nat.find_spec hex
                  have hkN : k ≤ N + 1 := Nat.find_min' hex (haw ▸ hrw)
                  have hkpos : 0 < k := by
                    by_contra hh
                    have he : k = 0 := by omega
                    rw [he] at hk
                    linarith
                  let i := k - 1
                  have hik : i + 1 = k := by dsimp [i]; omega
                  have hiN : i ≤ N := by dsimp [i]; omega
                  have hir : a i ≤ r := le_of_not_gt (Nat.find_min hex (by dsimp [i]; omega))
                  have hiw : a i < w := hir.trans_lt hrw
                  have hin : i < 2 * N + 2 := by omega
                  have hbn : i + 1 < 2 * N + 2 := by omega
                  have hbw : a (i + 1) ≤ w := by
                    rw [← haw]
                    rcases lt_or_eq_of_le (Nat.add_le_add_right hiN 1) with hh | hh
                    · exact (ha _ _ hh (by omega)).le
                    · rw [hh]
                  have hrow := hpc.2.2 i hin
                  simp only [rowQuantile, if_pos hiN, lpIntNorm] at hrow
                  have hprod : c * leftOracle α w ql (a (i + 1)) ≤
                      ∑ j ∈ Finset.range (2 * N + 2), a j * Fbar α w ql (a i) (a j) * p j :=
                    (le_div_iff₀ (hleftPositive w ql _ hw hql ⟨hpos _ hbn, hbw⟩)).mp hrow
                  calc
                    c * optFun (Fbar α w ql r) ≤ c * leftOracle α w ql (a (i + 1)) := by
                      apply mul_le_mul_of_nonneg_left _ hc
                      exact hleftBound w ql _ r hw hql ⟨hpos _ hbn, hbw⟩
                        ⟨(hpos 0 (by omega)).le.trans har, hik ▸ hk⟩
                    _ ≤ ∑ j ∈ Finset.range (2 * N + 2), a j * Fbar α w ql (a i) (a j) * p j := hprod
                    _ ≤ ∑ j ∈ Finset.range (2 * N + 2), a j * Fbar α w ql r (a j) * p j := by
                      apply Finset.sum_le_sum
                      intro j hj
                      have hjn := Finset.mem_range.mp hj
                      apply mul_le_mul_of_nonneg_right _ (hpc.1 j hjn)
                      apply mul_le_mul_of_nonneg_left _ (hpos j hjn).le
                      exact hFbarLowMono w ql hw hql (a i) ⟨(hpos i hin).le, hiw⟩
                        r ⟨(hpos 0 (by omega)).le.trans har, hrw⟩ hir (a j) (hpos j hjn).le
                have opt_at_low : ∀ (w r : ℝ), 0 < w → r ∈ Set.Ico 0 w →
                    r ≤ optFun (Fbar α w ql r) := by
                  intro w r hw hr
                  have hbd : BddAbove ((fun v : ℝ => v * Fbar α w ql r v) '' Set.Ici 0) := by
                    refine ⟨w, ?_⟩
                    rintro _ ⟨v, hv, rfl⟩
                    exact hrevLow w ql r v hw hql hr hv
                  have hrr : Fbar α w ql r r = 1 := by
                    simp [Fbar, hr.2, hr.2.le, Gbar, hGammaZero]
                  apply le_csSup hbd
                  exact ⟨r, hr.1, by dsimp; rw [hrr, mul_one]⟩
                have opt_at_high : ∀ (w r : ℝ), 0 < w → w ≤ r →
                    r * GammaA α (GammaAInv α qh * r / w) ≤ optFun (Fbar α w qh r) := by
                  intro w r hw hwr
                  have hbd : BddAbove ((fun v : ℝ => v * Fbar α w qh r v) '' Set.Ici 0) := by
                    refine ⟨r, ?_⟩
                    rintro _ ⟨v, hv, rfl⟩
                    by_cases hvr : v ≤ r
                    · exact (mul_le_mul_of_nonneg_left (hFbarHigh w qh r v hw hqh hwr hv).2 hv).trans (by simpa using hvr)
                    · have hz : Fbar α w qh r v = 0 := by
                        simp [Fbar, not_lt.mpr hwr, Gbar, not_lt.mpr (Set.mem_Ici.mp hv), hvr]
                      simpa [hz] using hw.le.trans hwr
                  apply le_csSup hbd
                  refine ⟨r, hw.le.trans hwr, ?_⟩
                  dsimp
                  simp [Fbar, not_lt.mpr hwr, Gbar, not_lt.mpr (hw.le.trans hwr), hInvOne]
                have high_oracle_growth : ∀ (w r b : ℝ), 0 < w → w ≤ r → r ≤ b →
                    optFun (Fbar α w qh b) ≤ optFun (Fbar α w qh r) +
                      (b - r) * GammaA α (GammaAInv α qh * r / w) := by
                  intro w r b hw hwr hrb
                  have hwb : w ≤ b := hwr.trans hrb
                  have hH : 0 < GammaA α (GammaAInv α qh * r / w) :=
                    (hGamma _ (div_nonneg (mul_nonneg (hInv qh hqh).le (hw.le.trans hwr)) hw.le)).1
                  have hR : 0 < optFun (Fbar α w qh r) := hoptHigh w qh r hw hqh hwr
                  have hbd : BddAbove ((fun v : ℝ => v * Fbar α w qh r v) '' Set.Ici 0) := by
                    refine ⟨r, ?_⟩
                    rintro _ ⟨v, hv, rfl⟩
                    by_cases hvr : v ≤ r
                    · exact (mul_le_mul_of_nonneg_left (hFbarHigh w qh r v hw hqh hwr hv).2 hv).trans (by simpa using hvr)
                    · have hz : Fbar α w qh r v = 0 := by
                        simp [Fbar, not_lt.mpr hwr, Gbar, not_lt.mpr (Set.mem_Ici.mp hv), hvr]
                      simpa [hz] using hw.le.trans hwr
                  unfold optFun
                  refine csSup_le ⟨_, ⟨0, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
                  rintro _ ⟨v, hv, rfl⟩
                  change v * Fbar α w qh b v ≤ optFun (Fbar α w qh r) + (b - r) * GammaA α (GammaAInv α qh * r / w)
                  by_cases hvr : v ≤ r
                  · have he : Fbar α w qh b v = Fbar α w qh r v := by
                      simp [Fbar, not_lt.mpr hwr, not_lt.mpr hwb, Gbar, not_lt.mpr (Set.mem_Ici.mp hv), hvr, hvr.trans hrb]
                    rw [he]
                    exact (le_csSup hbd ⟨v, hv, rfl⟩).trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hrb) hH.le))
                  · by_cases hvb : v ≤ b
                    · have hanti := hGammaAnti
                        (div_nonneg (mul_nonneg (hInv qh hqh).le (hw.le.trans hwr)) hw.le)
                        (div_nonneg (mul_nonneg (hInv qh hqh).le hv) hw.le)
                        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_of_not_ge hvr) (hInv qh hqh).le) hw.le)
                      have hh := opt_at_high w r hw hwr
                      have hm := mul_le_mul_of_nonneg_left hanti (Set.mem_Ici.mp hv)
                      have hbH := mul_le_mul_of_nonneg_right hvb hH.le
                      simp only [Fbar, if_neg (not_lt.mpr hwb), Gbar, if_neg (not_lt.mpr (Set.mem_Ici.mp hv)),
                        if_pos hvb, div_one, sub_zero, one_mul]
                      nlinarith only [hh, hm, hbH]
                    · have hz : Fbar α w qh b v = 0 := by
                        simp [Fbar, not_lt.mpr hwb, Gbar, not_lt.mpr (Set.mem_Ici.mp hv), hvb]
                      rw [hz, mul_zero]
                      exact add_nonneg hR.le (mul_nonneg (sub_nonneg.mpr hrb) hH.le)
                have high_row_guarantee : ∀ (w : ℝ) (N : ℕ) (a p : ℕ → ℝ) (c r : ℝ),
                    0 < w → IncreasingGrid a (2 * N + 2) → PositiveGrid a (2 * N + 2) →
                    a (N + 1) = w → LPintFeasible α w ql qh a N p c → 0 ≤ c →
                    w ≤ r → c * optFun (Fbar α w qh r) ≤
                      ∑ j ∈ Finset.range (2 * N + 2), a j * Fbar α w qh r (a j) * p j := by
                  intro w N a p c r hw ha hpos haw hpc hc hwr
                  have hex : ∃ i : ℕ, N < i ∧ i < 2 * N + 2 ∧ a i ≤ r ∧
                      (i < 2 * N + 1 → r < a (i + 1)) := by
                    by_cases hlast : r < a (2 * N + 1)
                    · have he : ∃ k : ℕ, r < a k := ⟨2 * N + 1, hlast⟩
                      let k := Nat.find he
                      have hk : r < a k := Nat.find_spec he
                      have hkN : k ≤ 2 * N + 1 := Nat.find_min' he hlast
                      have hkbig : N + 1 < k := by
                        by_contra hh
                        have hh' : k ≤ N + 1 := by omega
                        have hak : a k ≤ w := by
                          rw [← haw]
                          rcases lt_or_eq_of_le hh' with h | h
                          · exact (ha _ _ h (by omega)).le
                          · rw [h]
                        linarith
                      refine ⟨k - 1, by omega, by omega, ?_, ?_⟩
                      · exact le_of_not_gt (Nat.find_min he (by omega : k - 1 < k))
                      · intro hi
                        simpa [show k - 1 + 1 = k by omega] using hk
                    · exact ⟨2 * N + 1, by omega, by omega, le_of_not_gt hlast, by omega⟩
                  obtain ⟨i, hiN, hin, hir, hnext⟩ := hex
                  have hiw : w ≤ a i := by
                    rw [← haw]
                    rcases lt_or_eq_of_le (show N + 1 ≤ i by omega) with hh | hh
                    · exact (ha _ _ hh hin).le
                    · rw [hh]
                  have hnorm : optFun (Fbar α w qh r) ≤ lpIntNorm α w ql qh a N i := by
                    simp only [lpIntNorm, if_neg (by omega : ¬ i ≤ N)]
                    split_ifs with hh
                    · exact hoptHighMono w qh hw hqh hwr (hiw.trans (ha i (i + 1) (by omega) (by omega)).le)
                        (hnext hh).le
                    · exact high_oracle_bound w qh r hw hqh hwr
                  have hrow := hpc.2.2 i hin
                  simp only [rowQuantile, if_neg (by omega : ¬ i ≤ N)] at hrow
                  calc
                    c * optFun (Fbar α w qh r) ≤ c * lpIntNorm α w ql qh a N i :=
                      mul_le_mul_of_nonneg_left hnorm hc
                    _ ≤ ∑ j ∈ Finset.range (2 * N + 2), a j * Fbar α w qh (a i) (a j) * p j :=
                      (le_div_iff₀ (hnormPositive w N a hw ha hpos haw i hin)).mp hrow
                    _ ≤ ∑ j ∈ Finset.range (2 * N + 2), a j * Fbar α w qh r (a j) * p j := by
                      apply Finset.sum_le_sum
                      intro j hj
                      have hjn := Finset.mem_range.mp hj
                      apply mul_le_mul_of_nonneg_right _ (hpc.1 j hjn)
                      apply mul_le_mul_of_nonneg_left _ (hpos j hjn).le
                      exact hFbarHighMono w qh hw hqh (a i) r hiw hwr hir (a j) (hpos j hjn).le
                have support_nonneg : ∀ μ : Measure ℝ, μ (Set.Iio 0) = 0 → ∀ᵐ v ∂μ, 0 ≤ v := by
                  intro μ hμ
                  rw [ae_iff]
                  have he : {v : ℝ | ¬ 0 ≤ v} = Set.Iio 0 := by ext v; simp
                  rw [he]
                  exact hμ
                have sf_nonneg : ∀ (μ : Measure ℝ) (p : ℝ), 0 ≤ sf μ p := by
                  intro μ p
                  exact ENNReal.toReal_nonneg
                have sf_facts : ∀ μ : Measure ℝ, IsProbabilityMeasure μ →
                    Antitone (sf μ) ∧ ∀ p : ℝ, sf μ p ≤ 1 := by
                  intro μ hμ
                  haveI : IsProbabilityMeasure μ := hμ
                  constructor
                  · intro x y hxy
                    exact ENNReal.toReal_mono (measure_ne_top _ _)
                      (measure_mono (Set.Ici_subset_Ici.mpr hxy))
                  · intro p
                    exact measureReal_le_one
                have sf_zero : ∀ μ : Measure ℝ, InG μ → sf μ 0 = 1 := by
                  intro μ hμ
                  haveI : IsProbabilityMeasure μ := hμ.1
                  unfold sf
                  have hh : μ (Set.Ici (0 : ℝ)) = 1 := by
                    rw [← Set.compl_Iio, measure_compl measurableSet_Iio (measure_ne_top _ _), hμ.2.1]
                    simp
                  simp [hh]
                have inverse_chord : ∀ (μ : Measure ℝ), InG μ → IsAlphaSR α μ →
                    ∀ r : ℝ, 0 < r → 0 < sf μ r → ∀ v ∈ Set.Icc 0 r,
                    GammaAInv α (sf μ v) ≤ (v / r) * GammaAInv α (sf μ r) := by
                  intro μ hμ hsr r hr hsf v hv
                  have hsf0 := sf_zero μ hμ
                  have ht : 0 ≤ v / r := div_nonneg hv.1 hr.le
                  have ht1 : v / r ≤ 1 := (div_le_one hr).mpr hv.2
                  have hh := hsr.2 (show (0 : ℝ) ∈ {v | 0 ≤ v ∧ 0 < sf μ v} from
                    ⟨le_rfl, by rw [hsf0]; norm_num⟩) (show r ∈ {v | 0 ≤ v ∧ 0 < sf μ v} from ⟨hr.le, hsf⟩)
                    (sub_nonneg.mpr ht1) ht (show (1 - v / r) + v / r = 1 by ring)
                  simpa only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hr.ne', hsf0, hInvOne,
                    mul_zero, zero_add] using hh
                have low_dominance : ∀ (μ : Measure ℝ) (w r : ℝ), μ ∈ FClassI α w ql qh →
                    0 < w → 0 ≤ r → r < w → ∀ v : ℝ, 0 ≤ v →
                    sf μ r * Fbar α w ql r v ≤ sf μ v := by
                  intro μ w r hμ hw hr hrw v hv
                  have hanti := (sf_facts μ hμ.1.1).1
                  have hmax := (sf_facts μ hμ.1.1).2
                  have hwpos : 0 < sf μ w := hql.1.trans_le hμ.2.2.1
                  have hrpos : 0 < sf μ r := hwpos.trans_le (hanti hrw.le)
                  have hform : Fbar α w ql r v = if v < r then 1 else
                      if v ≤ w then GammaA α (GammaAInv α ql * (v - r) / (w - r)) else 0 := by
                    simp [Fbar, hrw, Gbar, hInvOne, hGammaZero]
                  rw [hform]
                  by_cases hvr : v < r
                  · simp only [if_pos hvr, mul_one]
                    exact hanti hvr.le
                  · rw [if_neg hvr]
                    by_cases hvw : v ≤ w
                    · rw [if_pos hvw]
                      have hrv : r ≤ v := le_of_not_gt hvr
                      have hvpos : 0 < sf μ v := hwpos.trans_le (hanti hvw)
                      have hratioW : sf μ w / sf μ r ∈ Set.Ioc 0 1 :=
                        ⟨div_pos hwpos hrpos, (div_le_one hrpos).mpr (hanti hrw.le)⟩
                      have hratioV : sf μ v / sf μ r ∈ Set.Ioc 0 1 :=
                        ⟨div_pos hvpos hrpos, (div_le_one hrpos).mpr (hanti hrv)⟩
                      have hqlratio : ql ≤ sf μ w / sf μ r := by
                        apply (le_div_iff₀ hrpos).mpr
                        nlinarith [hmax r, hμ.2.2.1]
                      have hratphi := hInvAnti ⟨hql.1, hql.2.le⟩ hratioW hqlratio
                      let t : ℝ := (v - r) / (w - r)
                      have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hrv) (sub_nonneg.mpr hrw.le)
                      have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hrw)).mpr (by linarith)
                      have he : (1 - t) * r + t * w = v := by dsimp [t]; field_simp [(sub_pos.mpr hrw).ne']; ring
                      have hconv := hμ.2.1.2 ⟨hr, hrpos⟩ ⟨hw.le, hwpos⟩
                        (sub_nonneg.mpr ht1) ht (show (1 - t) + t = 1 by ring)
                      simp only [smul_eq_mul, he] at hconv
                      have hscale : 0 < (sf μ r) ^ (α - 1) := Real.rpow_pos_of_pos hrpos _
                      have hsw := hInvScale (sf μ w) (sf μ r) hwpos hrpos
                      have hsv := hInvScale (sf μ v) (sf μ r) hvpos hrpos
                      have hphiv : GammaAInv α (sf μ v / sf μ r) ≤ t * GammaAInv α ql := by
                        have hp : (sf μ r) ^ (α - 1) * GammaAInv α (sf μ v / sf μ r) ≤
                            (sf μ r) ^ (α - 1) * (t * GammaAInv α (sf μ w / sf μ r)) := by
                          nlinarith
                        have hq := mul_le_mul_of_nonneg_left
                          (mul_le_mul_of_nonneg_left hratphi ht) hscale.le
                        exact (mul_le_mul_iff_right₀ hscale).mp (hp.trans hq)
                      have hgam : GammaA α (t * GammaAInv α ql) ≤ sf μ v / sf μ r := by
                        have hh := hGammaAnti (hInvNonneg _ hratioV)
                          (mul_nonneg ht (hInv ql hql).le) hphiv
                        simpa only [hGammaInv' _ hratioV] using hh
                      have hg := (le_div_iff₀ hrpos).mp hgam
                      have hearg : t * GammaAInv α ql = GammaAInv α ql * (v - r) / (w - r) := by
                        dsimp [t]
                        ring
                      rw [hearg] at hg
                      nlinarith
                    · simp only [if_neg hvw, mul_zero]
                      exact sf_nonneg μ v
                have small_price_bound : ∀ (μ : Measure ℝ) (w b r : ℝ), μ ∈ FClassI α w ql qh →
                    0 < w → 0 < b → b ≤ rLow α w ql → 0 ≤ r → r ≤ b →
                    r * sf μ r ≤ b * sf μ b := by
                  intro μ w b r hμ hw hb hbl hr hrb
                  have hbw : b < w := hbl.trans_lt (hlow w hw).2
                  rcases lt_or_eq_of_le hrb with hrb | rfl
                  · have hrw : r < w := hrb.trans hbw
                    have hK := hInv ql hql
                    have hkb : b * (GammaAInv α ql + 1) ≤ w :=
                      (le_div_iff₀ (by linarith : 0 < GammaAInv α ql + 1)).mp hbl
                    have hd := low_dominance μ w r hμ hw hr hrw b hb.le
                    have hshape : Fbar α w ql r b = GammaA α (GammaAInv α ql * (b - r) / (w - r)) := by
                      simp [Fbar, hrw, Gbar, not_lt.mpr hrb.le, hbw.le]
                    rw [hshape] at hd
                    have hber := hGammaBernoulli (GammaAInv α ql * (b - r) / (w - r))
                      (div_nonneg (mul_nonneg hK.le (sub_nonneg.mpr hrb.le)) (sub_nonneg.mpr hrw.le))
                    have hsf := sf_nonneg μ r
                    have hdiv : b * GammaAInv α ql * (b - r) / (w - r) ≤ b - r := by
                      apply (div_le_iff₀ (sub_pos.mpr hrw)).mpr
                      nlinarith [mul_nonneg (sub_nonneg.mpr hrb.le)
                        (show 0 ≤ w - r - b * GammaAInv α ql by linarith)]
                    have hbr : r ≤ b * (1 - GammaAInv α ql * (b - r) / (w - r)) := by
                      have he : b * (1 - GammaAInv α ql * (b - r) / (w - r)) =
                          b - b * GammaAInv α ql * (b - r) / (w - r) := by ring
                      rw [he]
                      linarith
                    calc
                      r * sf μ r ≤ (b * (1 - GammaAInv α ql * (b - r) / (w - r))) * sf μ r :=
                        mul_le_mul_of_nonneg_right hbr hsf
                      _ ≤ b * sf μ b := by
                        have hh := (mul_le_mul_of_nonneg_left hber hsf).trans hd
                        nlinarith
                  · exact le_rfl
                have high_dominance : ∀ (μ : Measure ℝ) (w r : ℝ), μ ∈ FClassI α w ql qh →
                    0 < w → w ≤ r → 0 < sf μ r → ∀ v : ℝ, 0 ≤ v →
                    sf μ r * Fbar α w qh r v ≤ GammaA α (GammaAInv α qh * r / w) * sf μ v := by
                  intro μ w r hμ hw hwr hsf v hv
                  have hr : 0 < r := hw.trans_le hwr
                  have hanti := (sf_facts μ hμ.1.1).1
                  have hmax := (sf_facts μ hμ.1.1).2
                  let R : ℝ := GammaAInv α qh * r / w
                  have hR : 0 ≤ R := div_nonneg (mul_nonneg (hInv qh hqh).le hr.le) hw.le
                  have hT : 0 < GammaA α R := (hGamma R hR).1
                  have hsT : sf μ r ≤ GammaA α R := by
                    have hc := inverse_chord μ hμ.1 hμ.2.1 r hr hsf w ⟨hw.le, hwr⟩
                    have hq := hInvAnti (show sf μ w ∈ Set.Ioc 0 1 from
                      ⟨hql.1.trans_le hμ.2.2.1, hmax w⟩) ⟨hqh.1, hqh.2.le⟩ hμ.2.2.2
                    have harg : R ≤ GammaAInv α (sf μ r) := by
                      apply (div_le_iff₀ hw).mpr
                      have hhc := mul_le_mul_of_nonneg_right (hq.trans hc) hr.le
                      have he : (w / r * GammaAInv α (sf μ r)) * r = w * GammaAInv α (sf μ r) := by
                        field_simp
                      rw [he] at hhc
                      simpa only [mul_comm] using hhc
                    have hh := hGammaAnti hR (hInvNonneg _ ⟨hsf, hmax r⟩) harg
                    simpa only [hGammaInv' _ ⟨hsf, hmax r⟩] using hh
                  by_cases hvr : v ≤ r
                  · have hvpos : 0 < sf μ v := hsf.trans_le (hanti hvr)
                    let H : ℝ := GammaA α (GammaAInv α qh * v / w)
                    have harg : 0 ≤ GammaAInv α qh * v / w :=
                      div_nonneg (mul_nonneg (hInv qh hqh).le hv) hw.le
                    have hH : 0 < H := (hGamma _ harg).1
                    let k : ℝ := sf μ r / GammaA α R
                    have hk : 0 < k := div_pos hsf hT
                    have hk1 : k ≤ 1 := (div_le_one hT).mpr hsT
                    have hkR : k * GammaA α R = sf μ r := by dsimp [k]; field_simp
                    have hkH1 : k * H ≤ 1 := by nlinarith [(hGamma _ harg).2]
                    have hphiK := hInvNonneg k ⟨hk, hk1⟩
                    have hphiR : GammaAInv α (sf μ r) =
                        GammaAInv α k + k ^ (α - 1) * R := by
                      have hh := hInvScale (k * GammaA α R) k (mul_pos hk hT) hk
                      rw [mul_div_cancel_left₀ _ hk.ne', hInvGamma R hR, hkR] at hh
                      exact hh
                    have hphiH : GammaAInv α (k * H) = GammaAInv α k +
                        k ^ (α - 1) * (GammaAInv α qh * v / w) := by
                      have hh := hInvScale (k * H) k (mul_pos hk hH) hk
                      have hInvH : GammaAInv α H = GammaAInv α qh * v / w := hInvGamma _ harg
                      rw [mul_div_cancel_left₀ _ hk.ne', hInvH] at hh
                      exact hh
                    have hch := inverse_chord μ hμ.1 hμ.2.1 r hr hsf v ⟨hv, hvr⟩
                    have hdiff : GammaAInv α (k * H) - (v / r) * GammaAInv α (sf μ r) =
                        (1 - v / r) * GammaAInv α k := by
                      rw [hphiH, hphiR]
                      dsimp [R]
                      field_simp [hr.ne', hw.ne']
                      <;> ring
                    have hphile : GammaAInv α (sf μ v) ≤ GammaAInv α (k * H) := by
                      have hnn := mul_nonneg (sub_nonneg.mpr ((div_le_one hr).mpr hvr)) hphiK
                      linarith
                    have hh := hGammaAnti (hInvNonneg _ ⟨hvpos, hmax v⟩)
                      (hInvNonneg _ ⟨mul_pos hk hH, hkH1⟩) hphile
                    rw [hGammaInv' _ ⟨hvpos, hmax v⟩, hGammaInv' _ ⟨mul_pos hk hH, hkH1⟩] at hh
                    have hm := mul_le_mul_of_nonneg_left hh hT.le
                    simp only [Fbar, if_neg (not_lt.mpr hwr), Gbar, if_neg (not_lt.mpr hv),
                      if_pos hvr, div_one, sub_zero, one_mul]
                    change sf μ r * H ≤ GammaA α R * sf μ v
                    nlinarith [hkR]
                  · have hz : Fbar α w qh r v = 0 := by
                      simp [Fbar, not_lt.mpr hwr, Gbar, not_lt.mpr hv, hvr]
                    rw [hz, mul_zero]
                    exact mul_nonneg hT.le (sf_nonneg μ v)
                have opt_bounds : ∀ μ : Measure ℝ, InG μ →
                    (∀ p : ℝ, 0 ≤ p → p * sf μ p ≤ opt μ) ∧
                    0 ≤ opt μ ∧ opt μ ≤ ∫ v, v ∂μ := by
                  intro μ hμ
                  have hbound : ∀ p : ℝ, p * sf μ p ≤ ∫ v, v ∂μ := by
                    intro p
                    exact mul_meas_ge_le_integral_of_nonneg (support_nonneg μ hμ.2.1) hμ.2.2.1 p
                  have hbd : BddAbove ((fun p : ℝ => p * sf μ p) '' Set.Ici 0) := by
                    refine ⟨∫ v, v ∂μ, ?_⟩
                    rintro _ ⟨p, hp, rfl⟩
                    exact hbound p
                  have hzero : 0 ∈ ((fun p : ℝ => p * sf μ p) '' Set.Ici 0) :=
                    ⟨0, Set.mem_Ici.mpr le_rfl, by simp⟩
                  refine ⟨(fun p hp => le_csSup hbd ⟨p, hp, rfl⟩), le_csSup hbd hzero, ?_⟩
                  exact csSup_le ⟨0, hzero⟩ (by rintro _ ⟨p, hp, rfl⟩; exact hbound p)
                have ratio_bounds : ∀ (Ψ μ : Measure ℝ), IsMech Ψ → InG μ →
                    0 ≤ ratio Ψ μ ∧ ratio Ψ μ ≤ 1 := by
                  intro Ψ μ hΨ hμ
                  haveI : IsProbabilityMeasure Ψ := hΨ.1
                  have ho := opt_bounds μ hμ
                  have hnum0 : 0 ≤ ∫ p, p * sf μ p ∂Ψ := by
                    apply integral_nonneg_of_ae
                    filter_upwards [support_nonneg Ψ hΨ.2] with p hp
                    exact mul_nonneg hp (sf_nonneg μ p)
                  have hnum1 : (∫ p, p * sf μ p ∂Ψ) ≤ opt μ := by
                    by_cases hi : Integrable (fun p => p * sf μ p) Ψ
                    · calc
                        (∫ p, p * sf μ p ∂Ψ) ≤ ∫ _, opt μ ∂Ψ := by
                          apply integral_mono_ae hi (integrable_const _)
                          filter_upwards [support_nonneg Ψ hΨ.2] with p hp
                          exact ho.1 p hp
                        _ = opt μ := by simp
                    · simpa [integral_undef hi] using ho.2.1
                  refine ⟨div_nonneg hnum0 ho.2.1, ?_⟩
                  by_cases hz : opt μ = 0
                  · simp [ratio, hz]
                  · exact (div_le_one (lt_of_le_of_ne ho.2.1 (Ne.symm hz))).mpr hnum1
                have grid_integral : ∀ (a p : ℕ → ℝ) (n : ℕ), GridWeights p n →
                    ∀ f : ℝ → ℝ, (∫ x, f x ∂gridMech a p n) = ∑ j ∈ Finset.range n, f (a j) * p j := by
                  intro a p n hp f
                  unfold gridMech
                  rw [integral_finsetSum_measure]
                  · apply Finset.sum_congr rfl
                    intro j hj
                    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hp.1 j (Finset.mem_range.mp hj))]
                    simp [mul_comm]
                  · intro j hj
                    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
                have robust_bounds : ∀ (w : ℝ) (Ψ : Measure ℝ), IsMech Ψ →
                    0 ≤ sInf (ratio Ψ '' FClassI α w ql qh) ∧ sInf (ratio Ψ '' FClassI α w ql qh) ≤ 1 := by
                  intro w Ψ hΨ
                  have hzero : ∀ x ∈ ratio Ψ '' FClassI α w ql qh, 0 ≤ x := by
                    rintro _ ⟨μ, hμ, rfl⟩
                    exact (ratio_bounds Ψ μ hΨ hμ.1).1
                  refine ⟨Real.sInf_nonneg hzero, ?_⟩
                  rcases (FClassI α w ql qh).eq_empty_or_nonempty with he | ⟨μ, hμ⟩
                  · simp [he]
                  · exact (csInf_le ⟨0, hzero⟩ ⟨μ, hμ, rfl⟩).trans (ratio_bounds Ψ μ hΨ hμ.1).2
                have maximin_bdd : ∀ w : ℝ, BddAbove ((fun Ψ => sInf (ratio Ψ '' FClassI α w ql qh)) '' {Ψ | IsMech Ψ}) := by
                  intro w
                  refine ⟨1, ?_⟩
                  rintro _ ⟨Ψ, hΨ, rfl⟩
                  exact (robust_bounds w Ψ hΨ).2
                have feasible_law_bound : ∀ (w : ℝ) (N : ℕ) (a p : ℕ → ℝ) (c : ℝ),
                    0 < w → IncreasingGrid a (2 * N + 2) → PositiveGrid a (2 * N + 2) →
                    a (N + 1) = w → a 0 ≤ rLow α w ql → LPintFeasible α w ql qh a N p c →
                    GridWeights p (2 * N + 2) → 0 < c → ∀ μ ∈ FClassI α w ql qh,
                    c ≤ ratio (gridMech a p (2 * N + 2)) μ := by
                  intro w N a p c hw ha hpos haw ha0 hpc hp hc μ hμ
                  let S : ℝ := ∑ j ∈ Finset.range (2 * N + 2), a j * sf μ (a j) * p j
                  have hS : 0 ≤ S := by
                    apply Finset.sum_nonneg
                    intro j hj
                    exact mul_nonneg (mul_nonneg (hpos _ (Finset.mem_range.mp hj)).le (sf_nonneg μ _))
                      (hp.1 _ (Finset.mem_range.mp hj))
                  have lowbound : ∀ r : ℝ, a 0 ≤ r → r < w → c * (r * sf μ r) ≤ S := by
                    intro r har hrw
                    have hr : 0 ≤ r := (hpos 0 (by omega)).le.trans har
                    have hrow := low_row_guarantee w N a p c r hw ha hpos haw hpc hc.le har hrw
                    have hopt := opt_at_low w r hw ⟨hr, hrw⟩
                    have hcr := (mul_le_mul_of_nonneg_left hopt hc.le).trans hrow
                    calc
                      c * (r * sf μ r) = sf μ r * (c * r) := by ring
                      _ ≤ sf μ r * ∑ j ∈ Finset.range (2 * N + 2), a j * Fbar α w ql r (a j) * p j :=
                        mul_le_mul_of_nonneg_left hcr (sf_nonneg μ r)
                      _ = ∑ j ∈ Finset.range (2 * N + 2), sf μ r * (a j * Fbar α w ql r (a j) * p j) := by
                        rw [Finset.mul_sum]
                      _ ≤ S := by
                        apply Finset.sum_le_sum
                        intro j hj
                        have hjn := Finset.mem_range.mp hj
                        have hh := mul_le_mul_of_nonneg_left (low_dominance μ w r hμ hw hr hrw
                          (a j) (hpos _ hjn).le) (mul_nonneg (hpos _ hjn).le (hp.1 _ hjn))
                        nlinarith
                  have hall : ∀ r : ℝ, 0 ≤ r → c * (r * sf μ r) ≤ S := by
                    intro r hr
                    by_cases hrw : r < w
                    · by_cases hra : a 0 ≤ r
                      · exact lowbound r hra hrw
                      · have hs := small_price_bound μ w (a 0) r hμ hw (hpos 0 (by omega)) ha0 hr
                          (le_of_not_ge hra)
                        exact (mul_le_mul_of_nonneg_left hs hc.le).trans
                          (lowbound (a 0) le_rfl (ha0.trans_lt (hlow w hw).2))
                    · have hwr : w ≤ r := le_of_not_gt hrw
                      by_cases hsf : sf μ r = 0
                      · simpa [hsf] using hS
                      · have hsfpos : 0 < sf μ r := lt_of_le_of_ne (sf_nonneg μ r) (Ne.symm hsf)
                        let H := GammaA α (GammaAInv α qh * r / w)
                        have hH : 0 < H := (hGamma _ (div_nonneg (mul_nonneg (hInv qh hqh).le hr) hw.le)).1
                        have hrow := high_row_guarantee w N a p c r hw ha hpos haw hpc hc.le hwr
                        have hopt := opt_at_high w r hw hwr
                        have hcr := (mul_le_mul_of_nonneg_left hopt hc.le).trans hrow
                        have hsum : sf μ r * (∑ j ∈ Finset.range (2 * N + 2),
                            a j * Fbar α w qh r (a j) * p j) ≤ H * S := by
                          rw [Finset.mul_sum, Finset.mul_sum]
                          apply Finset.sum_le_sum
                          intro j hj
                          have hjn := Finset.mem_range.mp hj
                          have hh := mul_le_mul_of_nonneg_left (high_dominance μ w r hμ hw hwr hsfpos
                            (a j) (hpos _ hjn).le) (mul_nonneg (hpos _ hjn).le (hp.1 _ hjn))
                          nlinarith
                        have hm := (mul_le_mul_of_nonneg_left hcr (sf_nonneg μ r)).trans hsum
                        have hh : H * (c * (r * sf μ r)) ≤ H * S := by nlinarith
                        exact (mul_le_mul_iff_right₀ hH).mp hh
                  have hopt : opt μ ≤ S / c := by
                    unfold opt
                    refine csSup_le ⟨_, ⟨0, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
                    rintro _ ⟨r, hr, rfl⟩
                    apply (le_div_iff₀ hc).mpr
                    nlinarith [hall r hr]
                  have hoppos : 0 < opt μ :=
                    (mul_pos hw (hql.1.trans_le hμ.2.2.1)).trans_le ((opt_bounds μ hμ.1).1 w hw.le)
                  unfold ratio
                  rw [grid_integral a p _ hp]
                  apply (le_div_iff₀ hoppos).mpr
                  have hh := (le_div_iff₀ hc).mp hopt
                  nlinarith
                have truncated_gamma_law : ∀ (s t u : ℝ), 0 ≤ s → 0 < t → s < u →
                    ∃ μ : Measure ℝ, InG μ ∧ IsAlphaSR α μ ∧
                      ∀ v : ℝ, 0 ≤ v → sf μ v =
                        if v < s then 1 else if v ≤ u then GammaA α ((v - s) / t) else 0 := by
                  intro s t u hs ht hsu
                  have hu : 0 < u := hs.trans_lt hsu
                  let ν : Measure ℝ := ProbabilityTheory.expMeasure 1
                  haveI : IsProbabilityMeasure ν := ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
                  haveI : NullSingletonClass ν := by
                    dsimp [ν, ProbabilityTheory.expMeasure, ProbabilityTheory.gammaMeasure]
                    infer_instance
                  have htail : ∀ z : ℝ, 0 ≤ z → ν.real (Set.Ici z) = Real.exp (-z) := by
                    intro z hz
                    rw [← Set.compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]
                    have he : ν.real (Set.Iio z) = ν.real (Set.Iic z) :=
                      congrArg ENNReal.toReal (measure_congr Iio_ae_eq_Iic)
                    rw [he, ← ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_expMeasure_eq zero_lt_one]
                    simp [hz]
                  let g : ℝ → ℝ := fun x => min (s + t * GammaAInv α (Real.exp (-max x 0))) u
                  have hg : Measurable g := by
                    dsimp [g, GammaAInv]
                    split_ifs <;> fun_prop
                  have hq : ∀ x : ℝ, Real.exp (-max x 0) ∈ Set.Ioc 0 1 := by
                    intro x
                    exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))⟩
                  have hgs : ∀ x, s ≤ g x := by
                    intro x
                    exact le_min (le_add_of_nonneg_right (mul_nonneg ht.le (hInvNonneg _ (hq x)))) hsu.le
                  have hgu : ∀ x, g x ≤ u := fun x => min_le_right _ _
                  let μ : Measure ℝ := ν.map g
                  haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hg.aemeasurable
                  have hbound : ∀ᵐ v ∂μ, v ∈ Set.Icc (0 : ℝ) u := by
                    rw [ae_iff]
                    change μ (Set.Icc (0 : ℝ) u)ᶜ = 0
                    rw [Measure.map_apply hg measurableSet_Icc.compl]
                    have he : g ⁻¹' (Set.Icc (0 : ℝ) u)ᶜ = ∅ := by
                      ext x
                      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, Set.mem_empty_iff_false, iff_false, not_not]
                      exact ⟨hs.trans (hgs x), hgu x⟩
                    simp [he]
                  have hint : Integrable (fun v : ℝ => v) μ := by
                    apply (integrable_const u).mono' measurable_id.aestronglyMeasurable
                    filter_upwards [hbound] with v hv
                    simpa only [id_eq, Real.norm_eq_abs, abs_of_nonneg hv.1] using hv.2
                  have hsupport : μ (Set.Iio 0) = 0 := by
                    rw [Measure.map_apply hg measurableSet_Iio]
                    have he : g ⁻¹' Set.Iio 0 = ∅ := by
                      ext x
                      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false]
                      exact not_lt.mpr (hs.trans (hgs x))
                    simp [he]
                  have hsf : ∀ v : ℝ, 0 ≤ v → sf μ v =
                      if v < s then 1 else if v ≤ u then GammaA α ((v - s) / t) else 0 := by
                    intro v hv
                    by_cases hvs : v ≤ s
                    · have he : g ⁻¹' Set.Ici v = Set.univ := by
                        ext x
                        simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_univ, iff_true]
                        exact hvs.trans (hgs x)
                      have hsf1 : sf μ v = 1 := by
                        unfold sf
                        rw [Measure.map_apply hg measurableSet_Ici, he]
                        simp
                      rw [hsf1]
                      rcases lt_or_eq_of_le hvs with hh | rfl
                      · simp [hh]
                      · simp [hsu.le, hGammaZero]
                    · have hsv : s < v := lt_of_not_ge hvs
                      by_cases hvu : v ≤ u
                      · simp only [if_neg (not_lt.mpr hsv.le), if_pos hvu]
                        let z : ℝ := (v - s) / t
                        have hz : 0 < z := div_pos (sub_pos.mpr hsv) ht
                        have hH := hGamma z hz.le
                        have hHlt : GammaA α z < 1 := by
                          apply lt_of_le_of_ne hH.2
                          intro he
                          have hh := hInvGamma z hz.le
                          rw [he, hInvOne] at hh
                          linarith
                        let L : ℝ := -Real.log (GammaA α z)
                        have hL : 0 < L := neg_pos.mpr (Real.log_neg hH.1 hHlt)
                        have he : g ⁻¹' Set.Ici v = Set.Ici L := by
                          ext x
                          change v ≤ min (s + t * GammaAInv α (Real.exp (-max x 0))) u ↔ L ≤ x
                          rw [le_min_iff, and_iff_left hvu]
                          calc
                            v ≤ s + t * GammaAInv α (Real.exp (-max x 0)) ↔
                                z ≤ GammaAInv α (Real.exp (-max x 0)) := by
                              dsimp [z]
                              rw [div_le_iff₀ ht]
                              constructor <;> intro hh <;> nlinarith
                            _ ↔ Real.exp (-max x 0) ≤ GammaA α z := by
                              constructor
                              · intro hh
                                have hh' := hGammaAnti hz.le (hInvNonneg _ (hq x)) hh
                                simpa only [hGammaInv' _ (hq x)] using hh'
                              · intro hh
                                have hh' := hInvAnti (hq x) ⟨hH.1, hH.2⟩ hh
                                simpa only [hInvGamma z hz.le] using hh'
                            _ ↔ L ≤ max x 0 := by
                              rw [← Real.exp_log hH.1, Real.exp_le_exp]
                              dsimp [L]
                              constructor <;> intro hh <;> linarith
                            _ ↔ L ≤ x := by simp [le_max_iff, not_le.mpr hL]
                        unfold sf
                        rw [Measure.map_apply hg measurableSet_Ici, he]
                        change ν.real (Set.Ici L) = GammaA α z
                        rw [htail L hL.le]
                        dsimp [L]
                        rw [neg_neg, Real.exp_log hH.1]
                      · have he : g ⁻¹' Set.Ici v = ∅ := by
                          ext x
                          simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_empty_iff_false, iff_false]
                          exact not_le.mpr ((hgu x).trans_lt (lt_of_not_ge hvu))
                        unfold sf
                        rw [Measure.map_apply hg measurableSet_Ici, he]
                        simp [not_lt.mpr hsv.le, hvu]
                  have hsfpos : ∀ v ∈ Set.Icc (0 : ℝ) u, 0 < sf μ v := by
                    intro v hv
                    rw [hsf v hv.1]
                    simp only [if_pos hv.2]
                    split_ifs with hvs
                    · exact zero_lt_one
                    · exact (hGamma _ (div_nonneg (sub_nonneg.mpr (le_of_not_gt hvs)) ht.le)).1
                  have hing : InG μ := by
                    refine ⟨inferInstance, hsupport, hint, ?_⟩
                    have hh := mul_meas_ge_le_integral_of_nonneg (support_nonneg μ hsupport) hint u
                    change u * sf μ u ≤ _ at hh
                    exact (mul_pos hu (hsfpos u ⟨hu.le, le_rfl⟩)).trans_le hh
                  have hdom : {v : ℝ | 0 ≤ v ∧ 0 < sf μ v} = Set.Icc 0 u := by
                    ext v
                    constructor
                    · rintro ⟨hv, hp⟩
                      refine ⟨hv, ?_⟩
                      by_contra hh
                      rw [hsf v hv, if_neg (not_lt.mpr (hsu.le.trans (le_of_not_ge hh))), if_neg hh] at hp
                      exact lt_irrefl _ hp
                    · intro hv
                      exact ⟨hv.1, hsfpos v hv⟩
                  have hphi : ∀ v ∈ Set.Icc (0 : ℝ) u,
                      GammaAInv α (sf μ v) = max 0 ((v - s) / t) := by
                    intro v hv
                    rw [hsf v hv.1]
                    by_cases hvs : v < s
                    · rw [if_pos hvs, hInvOne, max_eq_left]
                      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hvs.le) ht.le
                    · rw [if_neg hvs, if_pos hv.2, hInvGamma _
                        (div_nonneg (sub_nonneg.mpr (le_of_not_gt hvs)) ht.le), max_eq_right]
                      exact div_nonneg (sub_nonneg.mpr (le_of_not_gt hvs)) ht.le
                  have hsr : IsAlphaSR α μ := by
                    unfold IsAlphaSR
                    rw [hdom]
                    refine ⟨convex_Icc _ _, ?_⟩
                    intro x hx y hy a b ha hb hab
                    have hz : a * x + b * y ∈ Set.Icc (0 : ℝ) u := (convex_Icc _ _) hx hy ha hb hab
                    simp only [smul_eq_mul, hphi x hx, hphi y hy, hphi _ hz]
                    apply max_le
                    · exact add_nonneg (mul_nonneg ha (le_max_left _ _)) (mul_nonneg hb (le_max_left _ _))
                    · have h1 := mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) ((x - s) / t)) ha
                      have h2 := mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) ((y - s) / t)) hb
                      have he : (a * x + b * y - s) / t = a * ((x - s) / t) + b * ((y - s) / t) := by
                        field_simp
                        nlinarith [hab]
                      rw [he]
                      linarith
                  exact ⟨μ, hing, hsr, hsf⟩
                have fbar_law : ∀ (w q r : ℝ), 0 < w → q ∈ Set.Ioo 0 1 → 0 ≤ r →
                    ∃ μ : Measure ℝ, InG μ ∧ IsAlphaSR α μ ∧ sf μ w = q ∧
                      (∀ v : ℝ, 0 ≤ v → sf μ v = Fbar α w q r v) := by
                  intro w q r hw hq hr
                  have hK := hInv q hq
                  by_cases hrw : r < w
                  · obtain ⟨μ, hing, hsr, hsf⟩ := truncated_gamma_law r ((w - r) / GammaAInv α q) w hr
                      (div_pos (sub_pos.mpr hrw) hK) hrw
                    have heq : ∀ v : ℝ, 0 ≤ v → sf μ v = Fbar α w q r v := by
                      intro v hv
                      rw [hsf v hv]
                      simp only [Fbar, if_pos hrw, Gbar, hInvOne, zero_mul, zero_div, hGammaZero, div_one, one_mul]
                      have he : (v - r) / ((w - r) / GammaAInv α q) =
                          GammaAInv α q * (v - r) / (w - r) := by field_simp <;> ring
                      rw [he]
                    refine ⟨μ, hing, hsr, ?_, heq⟩
                    rw [heq w hw.le, hFbarAtW w q r hq hrw]
                  · have hwr : w ≤ r := le_of_not_gt hrw
                    obtain ⟨μ, hing, hsr, hsf⟩ := truncated_gamma_law 0 (w / GammaAInv α q) r le_rfl
                      (div_pos hw hK) (hw.trans_le hwr)
                    have heq : ∀ v : ℝ, 0 ≤ v → sf μ v = Fbar α w q r v := by
                      intro v hv
                      rw [hsf v hv]
                      simp only [Fbar, if_neg hrw, Gbar, if_neg (not_lt.mpr hv), sub_zero, div_one, one_mul]
                      have he : v / (w / GammaAInv α q) = GammaAInv α q * v / w := by field_simp <;> ring
                      rw [he]
                    refine ⟨μ, hing, hsr, ?_, heq⟩
                    rw [heq w hw.le]
                    simp only [Fbar, if_neg hrw, Gbar, if_neg (not_lt.mpr hw.le), if_pos hwr, div_one, sub_zero, one_mul]
                    rw [mul_div_cancel_right₀ _ hw.ne', hGammaInv q hq]
                have interval_nonempty : ∀ w : ℝ, 0 < w → (FClassI α w ql qh).Nonempty := by
                  intro w hw
                  obtain ⟨μ, hing, hsr, hsfw, hsf⟩ := fbar_law w ql 0 hw hql le_rfl
                  exact ⟨μ, hing, hsr, by rw [hsfw]; exact ⟨le_rfl, hlh.le⟩⟩
                have rounding_revenue_bound : ∀ (w : ℝ) (N : ℕ) (a : ℕ → ℝ) (k : ℝ → ℕ),
                    0 < w → IncreasingGrid a (2 * N + 2) → PositiveGrid a (2 * N + 2) →
                    a 0 = rLow α w ql → (∀ x, k x < 2 * N + 2) →
                    (∀ x, a 0 ≤ x → a (k x) ≤ x) →
                    (∀ x, k x < 2 * N + 1 → x < a (k x + 1)) →
                    (∀ x, x < a 0 → k x = 0) →
                    ∀ μ ∈ FClassI α w ql qh,
                    (∀ x, a (2 * N + 1) < x → sf μ x = 0) →
                    ∀ x : ℝ, 0 ≤ x →
                    x * sf μ x ≤ a (k x) * sf μ (a (k x)) +
                      (gridGap a (2 * N + 1) / rLow α w ql) * opt μ := by
                  intro w N a k hw ha hpos ha0 hk hdown hnext hfirst μ hμ htail x hx
                  have hrl := (hlow w hw).1
                  have hbd : BddAbove ((fun i : Fin (2 * N + 1) => a (i.val + 1) - a i.val) '' Set.univ) :=
                    (Set.finite_univ.image _).bddAbove
                  have hstep : ∀ j < 2 * N + 1, a (j + 1) - a j ≤ gridGap a (2 * N + 1) := by
                    intro j hj
                    exact le_csSup hbd ⟨⟨j, hj⟩, Set.mem_univ _, rfl⟩
                  have hgap0 : 0 ≤ gridGap a (2 * N + 1) :=
                    (sub_pos.mpr (ha 0 1 (by omega) (by omega))).le.trans (hstep 0 (by omega))
                  have hopt0 := (opt_bounds μ hμ.1).2.1
                  have herr0 : 0 ≤ (gridGap a (2 * N + 1) / rLow α w ql) * opt μ :=
                    mul_nonneg (div_nonneg hgap0 hrl.le) hopt0
                  by_cases hxa : x < a 0
                  · have hsmall := small_price_bound μ w (a 0) x hμ hw (hpos 0 (by omega)) ha0.le hx hxa.le
                    have hkind : k x = 0 := hfirst x hxa
                    rw [hkind]
                    linarith
                  · have hax : a 0 ≤ x := le_of_not_gt hxa
                    by_cases hxl : x ≤ a (2 * N + 1)
                    · have hakx : a (k x) ≤ x := hdown x hax
                      have hd : x - a (k x) ≤ gridGap a (2 * N + 1) := by
                        by_cases hki : k x < 2 * N + 1
                        · have hnx := hnext x hki
                          linarith [hstep (k x) hki]
                        · have he : k x = 2 * N + 1 := by have hh := hk x; omega
                          rw [he]
                          have hxe : x = a (2 * N + 1) := le_antisymm hxl (by simpa [he] using hakx)
                          simpa [hxe] using hgap0
                      have hsfa := (sf_facts μ hμ.1.1).1 hakx
                      have hsf0 := sf_nonneg μ x
                      have hp0 := (hpos _ (hk x)).le
                      have hsfbound : sf μ x ≤ opt μ / rLow α w ql := by
                        apply (le_div_iff₀ hrl).mpr
                        have hh := (opt_bounds μ hμ.1).1 x hx
                        rw [ha0] at hax
                        nlinarith
                      have he := mul_le_mul_of_nonneg_left hsfbound hgap0
                      have he' : gridGap a (2 * N + 1) * sf μ x ≤
                          (gridGap a (2 * N + 1) / rLow α w ql) * opt μ := by
                        calc
                          gridGap a (2 * N + 1) * sf μ x ≤ gridGap a (2 * N + 1) * (opt μ / rLow α w ql) := he
                          _ = (gridGap a (2 * N + 1) / rLow α w ql) * opt μ := by ring
                      have hprice := mul_le_mul_of_nonneg_right hd hsf0
                      have htailmono := mul_le_mul_of_nonneg_left hsfa hp0
                      nlinarith
                    · rw [htail x (lt_of_not_ge hxl), mul_zero]
                      exact add_nonneg (mul_nonneg (hpos _ (hk x)).le (sf_nonneg μ _)) herr0
                have construct_grid : ∀ (w : ℝ) (N : ℕ), 0 < w → 1 < N →
                    ∃ a : ℕ → ℝ, IncreasingGrid a (2 * N + 2) ∧
                      PositiveGrid a (2 * N + 2) ∧ a 0 = rLow α w ql ∧ a (N + 1) = w ∧
                      a (2 * N + 1) = w * (1 + Real.sqrt N) ∧
                      gridGap a (2 * N + 1) ≤ w / Real.sqrt N := by
                  intro w N hw hN
                  obtain ⟨hrpos, hrw⟩ := hlow w hw
                  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
                  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNr
                  have hd : (0 : ℝ) < N + 1 := by positivity
                  let a : ℕ → ℝ := fun i => if i ≤ N + 1 then
                    rLow α w ql + (w - rLow α w ql) * (i : ℝ) / (N + 1)
                    else w + w * ((i : ℝ) - (N + 1)) / Real.sqrt N
                  have ha0 : a 0 = rLow α w ql := by simp [a]
                  have haw : a (N + 1) = w := by
                    simp only [a, le_refl, ↓reduceIte, Nat.cast_add, Nat.cast_one]
                    field_simp
                    ring
                  have hmono : StrictMono a := by
                    intro i j hij
                    have hijR : (i : ℝ) < j := by exact_mod_cast hij
                    by_cases hi : i ≤ N + 1
                    · by_cases hj : j ≤ N + 1
                      · simp only [a, if_pos hi, if_pos hj]
                        have hdlt := div_lt_div_of_pos_right
                          (mul_lt_mul_of_pos_left hijR (sub_pos.mpr hrw)) hd
                        linarith
                      · have hjR : (N : ℝ) + 1 < j := by exact_mod_cast (by omega : N + 1 < j)
                        have hiR : (i : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hi
                        have hleft : rLow α w ql + (w - rLow α w ql) * (i : ℝ) / (N + 1) ≤ w := by
                          have hdiv : (w - rLow α w ql) * (i : ℝ) / (N + 1) ≤ w - rLow α w ql := by
                            apply (div_le_iff₀ hd).mpr
                            nlinarith
                          linarith
                        have hright : 0 < w * ((j : ℝ) - (N + 1)) / Real.sqrt N :=
                          div_pos (mul_pos hw (sub_pos.mpr hjR)) hs
                        simp only [a, if_pos hi, if_neg hj]
                        linarith
                    · have hj : ¬ j ≤ N + 1 := by omega
                      simp only [a, if_neg hi, if_neg hj]
                      have hdlt := div_lt_div_of_pos_right
                        (mul_lt_mul_of_pos_left (sub_lt_sub_right hijR ((N : ℝ) + 1)) hw) hs
                      linarith
                  refine ⟨a, (fun i j hij hj => hmono hij), ?_, ha0, haw, ?_, ?_⟩
                  · intro i hi
                    by_cases hi0 : i = 0
                    · simpa [hi0, ha0] using hrpos
                    · exact hrpos.trans_le (ha0 ▸ hmono.monotone (Nat.zero_le i))
                  · have hlast : ¬ 2 * N + 1 ≤ N + 1 := by omega
                    simp only [a, if_neg hlast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
                    have hsq : (Real.sqrt (N : ℝ)) ^ 2 = N := Real.sq_sqrt hNr.le
                    field_simp
                    nlinarith
                  · have hsle : Real.sqrt (N : ℝ) ≤ (N : ℝ) + 1 := by
                      nlinarith [Real.sq_sqrt hNr.le, Real.sqrt_nonneg (N : ℝ)]
                    have hstep : (w - rLow α w ql) / ((N : ℝ) + 1) ≤ w / Real.sqrt N := by
                      apply (div_le_div_iff₀ hd hs).mpr
                      nlinarith [mul_nonneg hw.le (sub_nonneg.mpr hsle),
                        mul_nonneg hrpos.le hs.le]
                    have hgap : ∀ i : ℕ, a (i + 1) - a i ≤ w / Real.sqrt N := by
                      intro i
                      by_cases hi : i < N + 1
                      · have hi0 : i ≤ N + 1 := hi.le
                        have hi1 : i + 1 ≤ N + 1 := by omega
                        calc
                          a (i + 1) - a i = (w - rLow α w ql) / ((N : ℝ) + 1) := by
                            simp only [a, if_pos hi0, if_pos hi1, Nat.cast_add, Nat.cast_one]
                            ring
                          _ ≤ w / Real.sqrt N := hstep
                      · by_cases hie : i = N + 1
                        · rw [hie, haw]
                          have hnext : ¬ N + 1 + 1 ≤ N + 1 := by omega
                          simp only [a, if_neg hnext, Nat.cast_add, Nat.cast_one]
                          ring_nf
                          exact le_rfl
                        · have hi0 : ¬ i ≤ N + 1 := by omega
                          have hi1 : ¬ i + 1 ≤ N + 1 := by omega
                          have he : a (i + 1) - a i = w / Real.sqrt N := by
                            simp only [a, if_neg hi0, if_neg hi1, Nat.cast_add, Nat.cast_one]
                            ring
                          exact he.le
                    unfold gridGap
                    refine csSup_le ⟨_, ⟨⟨0, by omega⟩, Set.mem_univ _, rfl⟩⟩ ?_
                    rintro _ ⟨i, hi, rfl⟩
                    exact hgap i
                constructor
                · intro w N a hw hN ha hpos haw ha0
                  have hguarantee : ∀ (p : ℕ → ℝ) (c : ℝ), LPintFeasible α w ql qh a N p c →
                      GridWeights p (2 * N + 2) →
                      c ≤ sInf (ratio (gridMech a p (2 * N + 2)) '' FClassI α w ql qh) := by
                    intro p c hpc hp
                    by_cases hc : c ≤ 0
                    · exact hc.trans (robust_bounds w _ (grid_isMech a p _ hpos hp)).1
                    · have hcpos : 0 < c := lt_of_not_ge hc
                      apply le_csInf ((interval_nonempty w hw).image _)
                      rintro _ ⟨μ, hμ, rfl⟩
                      exact feasible_law_bound w N a p c hw ha hpos haw ha0 hpc hp hcpos μ hμ
                  refine ⟨lp_attainment w N a hw ha hpos haw,
                    (fun p c hpc hp => ⟨grid_isMech a p _ hpos hp, hguarantee p c hpc hp⟩), ?_⟩
                  obtain ⟨p, hp, hpc⟩ := lp_attainment w N a hw ha hpos haw
                  exact (hguarantee p _ hpc hp).trans (le_csSup (maximin_bdd w)
                    ⟨gridMech a p _, grid_isMech a p _ hpos hp, rfl⟩)
                · let K : ℝ := GammaAInv α ql + 1
                  have hK : 0 < K := by dsimp [K]; linarith [hInv ql hql]
                  let A : ℝ := if α = 0 then 1 / (1 - qh) else 1 / (α * GammaAInv α qh)
                  have hA : 0 < A := by
                    dsimp [A]
                    split_ifs with ha
                    · exact one_div_pos.mpr (sub_pos.mpr hqh.2)
                    · exact one_div_pos.mpr (mul_pos (lt_of_le_of_ne hα.1 (Ne.symm ha)) (hInv qh hqh))
                  let C : ℝ := 2 * K + A
                  have hC : 0 < C := add_pos (mul_pos (by norm_num) hK) hA
                  refine ⟨C, hC, ?_⟩
                  intro w N hw hN
                  obtain ⟨a, ha, hpos, ha0, haw, hlast, hgap⟩ := construct_grid w N hw hN
                  refine ⟨a, ha, hpos, ha0, haw, ?_⟩
                  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
                  have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNr
                  have hrl : 0 < rLow α w ql := (hlow w hw).1
                  let T : ℝ := if α * GammaAInv α qh * a (2 * N + 1) < w then 1 else 0
                  let D : ℝ := qh * (1 + (qh⁻¹ - 1) * a (2 * N + 1) / w)
                  have hD : D = 1 + (1 - qh) * Real.sqrt N := by
                    dsimp [D]
                    rw [hlast]
                    field_simp [hqh.1.ne', hw.ne']
                    <;> ring
                  have hDpos : 0 < D := by
                    rw [hD]
                    nlinarith [mul_pos (sub_pos.mpr hqh.2) hs]
                  have hT : T ≤ 1 := by dsimp [T]; split_ifs <;> norm_num
                  let U : ℝ := if α = 0 then T / D else T
                  have hU0 : 0 ≤ U := by
                    have hT0 : 0 ≤ T := by dsimp [T]; split_ifs <;> norm_num
                    dsimp [U]
                    split_ifs
                    · exact div_nonneg hT0 hDpos.le
                    · exact hT0
                  have hdiscrete : maximin {Ψ | IsMech Ψ} (FClassI α w ql qh) ≤
                      LPintVal α w ql qh a N + 2 * gridGap a (2 * N + 1) / rLow α w ql + U := by
                    unfold maximin
                    have hmech0 : IsMech (Measure.dirac (0 : ℝ)) := by
                      exact ⟨inferInstance, by simp⟩
                    refine csSup_le ⟨_, ⟨Measure.dirac 0, hmech0, rfl⟩⟩ ?_
                    rintro _ ⟨Ψ, hΨ, rfl⟩
                    let E : ℝ := 2 * gridGap a (2 * N + 1) / rLow α w ql + U
                    have hround : ∃ p : ℕ → ℝ, GridWeights p (2 * N + 2) ∧
                        LPintFeasible α w ql qh a N p
                          (sInf (ratio Ψ '' FClassI α w ql qh) - E) := by
                      haveI : IsProbabilityMeasure Ψ := hΨ.1
                      let k : ℝ → ℕ := fun x => Nat.findGreatest (fun j => a j ≤ x) (2 * N + 1)
                      have hk : ∀ x, k x < 2 * N + 2 := by
                        intro x
                        have hh := Nat.findGreatest_le (P := fun j => a j ≤ x) (2 * N + 1)
                        dsimp [k]
                        omega
                      have hkm : Measurable k := measurable_findGreatest (fun j hj => measurableSet_Ici)
                      have hdown : ∀ x, a 0 ≤ x → a (k x) ≤ x := by
                        intro x hx
                        exact Nat.findGreatest_spec (P := fun j => a j ≤ x) (Nat.zero_le _) hx
                      have hnext : ∀ x, k x < 2 * N + 1 → x < a (k x + 1) := by
                        intro x hx
                        exact lt_of_not_ge (Nat.findGreatest_is_greatest
                          (by omega : k x < k x + 1) (by omega : k x + 1 ≤ 2 * N + 1))
                      let p : ℕ → ℝ := fun j => Ψ.real (k ⁻¹' {j})
                      have hp : GridWeights p (2 * N + 2) := by
                        refine ⟨fun j hj => measureReal_nonneg, ?_⟩
                        dsimp [p]
                        rw [sum_measureReal_preimage_singleton _ (fun j hj => hkm (measurableSet_singleton j))]
                        have he : k ⁻¹' (↑(Finset.range (2 * N + 2)) : Set ℕ) = Set.univ := by
                          ext x
                          simpa only [Set.mem_preimage, Finset.mem_coe, Finset.mem_range, Set.mem_univ, iff_true] using hk x
                        rw [he]
                        simp
                      have hroundIntegral : ∀ F : ℕ → ℝ, (∫ x, F (k x) ∂Ψ) =
                          ∑ j ∈ Finset.range (2 * N + 2), F j * p j := by
                        intro F
                        have hmeas : ∀ j : ℕ, MeasurableSet (k ⁻¹' {j}) := fun j => hkm (measurableSet_singleton j)
                        have hpoint : ∀ x : ℝ, F (k x) = ∑ j ∈ Finset.range (2 * N + 2),
                            (k ⁻¹' {j}).indicator (fun _ : ℝ => F j) x := by
                          intro x
                          rw [Finset.sum_eq_single (k x)]
                          · simp
                          · intro j hj hne
                            simp [Set.indicator, Ne.symm hne]
                          · intro hh
                            exact (hh (Finset.mem_range.mpr (hk x))).elim
                        simp_rw [hpoint]
                        rw [integral_finsetSum _ (fun j hj => (integrable_const (F j)).indicator (hmeas j))]
                        apply Finset.sum_congr rfl
                        intro j hj
                        rw [integral_indicator (hmeas j), integral_const]
                        simp [p, smul_eq_mul, mul_comm]
                      have hroundInt : ∀ F : ℕ → ℝ, Integrable (fun x => F (k x)) Ψ := by
                        intro F
                        apply (integrable_const (∑ j ∈ Finset.range (2 * N + 2), ‖F j‖)).mono'
                          (measurable_from_nat.comp hkm).aestronglyMeasurable
                        filter_upwards [] with x
                        exact Finset.single_le_sum (fun j hj => norm_nonneg (F j)) (Finset.mem_range.mpr (hk x))
                      have hfirst : ∀ x, x < a 0 → k x = 0 := by
                        intro x hx
                        apply Nat.findGreatest_eq_zero_iff.mpr
                        intro j hj hjn
                        have hh := ha 0 j hj (by omega : j < 2 * N + 2)
                        intro hh'
                        linarith
                      refine ⟨p, hp, hp.1, hp.2.le, ?_⟩
                      intro i hi
                      have hrowNature : ∃ μ ∈ FClassI α w ql qh,
                          ratio Ψ μ ≤ (∑ j ∈ Finset.range (2 * N + 2),
                            a j * Fbar α w (rowQuantile ql qh N i) (a i) (a j) * p j) /
                            lpIntNorm α w ql qh a N i + E := by
                        have hq : rowQuantile ql qh N i ∈ Set.Ioo 0 1 := by
                          unfold rowQuantile
                          split_ifs <;> assumption
                        obtain ⟨μ, hing, hsr, hsfw, hsf⟩ := fbar_law w (rowQuantile ql qh N i) (a i)
                          hw hq (hpos i hi).le
                        have hμ : μ ∈ FClassI α w ql qh := by
                          refine ⟨hing, hsr, ?_⟩
                          rw [hsfw]
                          unfold rowQuantile
                          split_ifs
                          · exact ⟨le_rfl, hlh.le⟩
                          · exact ⟨hlh.le, le_rfl⟩
                        refine ⟨μ, hμ, ?_⟩
                        have hopt : opt μ = optFun (Fbar α w (rowQuantile ql qh N i) (a i)) := by
                          unfold opt optFun
                          congr 1
                          ext z
                          constructor <;> rintro ⟨v, hv, rfl⟩
                          · exact ⟨v, hv, by dsimp; rw [hsf v hv]⟩
                          · exact ⟨v, hv, by dsimp; rw [hsf v hv]⟩
                        let S : ℝ := ∑ j ∈ Finset.range (2 * N + 2),
                          a j * Fbar α w (rowQuantile ql qh N i) (a i) (a j) * p j
                        let R : ℝ := opt μ
                        let M : ℝ := lpIntNorm α w ql qh a N i
                        let d : ℝ := gridGap a (2 * N + 1) / rLow α w ql
                        have hR : 0 < R := (mul_pos hw (hql.1.trans_le hμ.2.2.1)).trans_le
                          ((opt_bounds μ hing).1 w hw.le)
                        have hM : 0 < M := hnormPositive w N a hw ha hpos haw i hi
                        have hgapbd : BddAbove ((fun j : Fin (2 * N + 1) => a (j.val + 1) - a j.val) '' Set.univ) :=
                          (Set.finite_univ.image _).bddAbove
                        have hgap0 : 0 ≤ gridGap a (2 * N + 1) :=
                          (sub_pos.mpr (ha 0 1 (by omega) (by omega))).le.trans
                            (le_csSup hgapbd ⟨⟨0, by omega⟩, Set.mem_univ _, rfl⟩)
                        have hd : 0 ≤ d := div_nonneg hgap0 hrl.le
                        have hT0 : 0 ≤ T := by dsimp [T]; split_ifs <;> norm_num
                        have hL : 0 ≤ d + U := add_nonneg hd hU0
                        have hai : a i ≤ a (2 * N + 1) := by
                          rcases lt_or_eq_of_le (show i ≤ 2 * N + 1 by omega) with hh | hh
                          · exact (ha _ _ hh (by omega)).le
                          · rw [hh]
                        have hawlast : w ≤ a (2 * N + 1) := by
                          rw [← haw]
                          exact (ha _ _ (by omega) (by omega)).le
                        have htail : ∀ x, a (2 * N + 1) < x → sf μ x = 0 := by
                          intro x hx
                          have hx0 : 0 ≤ x := (hpos _ (by omega)).le.trans hx.le
                          rw [hsf x hx0]
                          by_cases hrw : a i < w
                          · simp [Fbar, hrw, Gbar, not_lt.mpr (hai.trans hx.le),
                              not_le.mpr (hawlast.trans_lt hx)]
                          · simp [Fbar, hrw, Gbar, not_lt.mpr hx0, not_le.mpr (hai.trans_lt hx)]
                        have hrevint : Integrable (fun x => x * sf μ x) Ψ := by
                          apply (integrable_const R).mono'
                            (measurable_id.mul (sf_facts μ hing.1).1.measurable).aestronglyMeasurable
                          filter_upwards [support_nonneg Ψ hΨ.2] with x hx
                          have hh := (opt_bounds μ hing).1 x hx
                          simpa only [Pi.mul_apply, id_eq, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx (sf_nonneg μ x))] using hh
                        have hrowintegral : (∫ x, a (k x) * sf μ (a (k x)) ∂Ψ) = S := by
                          rw [hroundIntegral (fun j => a j * sf μ (a j))]
                          apply Finset.sum_congr rfl
                          intro j hj
                          rw [hsf _ (hpos _ (Finset.mem_range.mp hj)).le]
                        have hnum : (∫ x, x * sf μ x ∂Ψ) ≤ S + d * R := by
                          calc
                            (∫ x, x * sf μ x ∂Ψ) ≤ ∫ x, a (k x) * sf μ (a (k x)) + d * R ∂Ψ := by
                              apply integral_mono_ae hrevint ((hroundInt (fun j => a j * sf μ (a j))).add (integrable_const (d * R)))
                              filter_upwards [support_nonneg Ψ hΨ.2] with x hx
                              exact rounding_revenue_bound w N a k hw ha hpos ha0 hk hdown hnext hfirst μ hμ htail x hx
                            _ = S + d * R := by rw [integral_add (hroundInt (fun j => a j * sf μ (a j))) (integrable_const (d * R)), hrowintegral]; simp
                        have hratio : ratio Ψ μ ≤ S / R + d := by
                          apply (div_le_iff₀ hR).mpr
                          rw [add_mul, div_mul_cancel₀ _ hR.ne']
                          exact hnum
                        have hS0 : 0 ≤ S := by
                          apply Finset.sum_nonneg
                          intro j hj
                          have hjn := Finset.mem_range.mp hj
                          exact mul_nonneg (mul_nonneg (hpos _ hjn).le
                            (hFbarNonneg _ _ _ _ hw hq (hpos _ hi).le (hpos _ hjn).le)) (hp.1 _ hjn)
                        have hSR : S ≤ R := by
                          have hh := (ratio_bounds (gridMech a p (2 * N + 2)) μ (grid_isMech a p _ hpos hp) hing).2
                          unfold ratio at hh
                          rw [grid_integral a p _ hp] at hh
                          have he : (∑ j ∈ Finset.range (2 * N + 2), a j * sf μ (a j) * p j) = S := by
                            apply Finset.sum_congr rfl
                            intro j hj
                            rw [hsf _ (hpos _ (Finset.mem_range.mp hj)).le]
                          rw [he] at hh
                          exact (div_le_one hR).mp hh
                        have hendpoint : (1 - (d + U)) * M ≤ R := by
                          by_cases hil : i ≤ N
                          · have hrw : a i < w := by rw [← haw]; exact ha i (N + 1) (by omega) (by omega)
                            have hbn : i + 1 < 2 * N + 2 := by omega
                            have hbw : a (i + 1) ≤ w := by
                              rw [← haw]
                              rcases lt_or_eq_of_le (Nat.add_le_add_right hil 1) with hh | hh
                              · exact (ha _ _ hh (by omega)).le
                              · rw [hh]
                            have hir : a i < a (i + 1) := ha _ _ (by omega) hbn
                            have hdelta : a (i + 1) - a i ≤ gridGap a (2 * N + 1) :=
                              le_csSup hgapbd ⟨⟨i, by omega⟩, Set.mem_univ _, rfl⟩
                            have hRlow : rLow α w ql ≤ R := by
                              have ha0i : a 0 ≤ a i := by
                                rcases Nat.eq_zero_or_pos i with hh | hh
                                · rw [hh]
                                · exact (ha _ _ hh hi).le
                              rw [ha0] at ha0i
                              have hh := opt_at_low w (a i) hw ⟨(hpos _ hi).le, hrw⟩
                              have he : R = optFun (Fbar α w ql (a i)) := by simpa [R, rowQuantile, hil] using hopt
                              rw [he]
                              exact ha0i.trans hh
                            have hRM : R ≤ M := by
                              have hh := hleftBound w ql (a (i + 1)) (a i) hw hql
                                ⟨hpos _ hbn, hbw⟩ ⟨(hpos _ hi).le, hir⟩
                              simpa [R, M, hopt, rowQuantile, lpIntNorm, hil] using hh
                            have hupper : M ≤ R + gridGap a (2 * N + 1) := by
                              have hh := low_oracle_shift w ql (a i) (a (i + 1)) hw hql (hpos _ hi).le hir hbw
                              have he : R = optFun (Fbar α w ql (a i)) := by simpa [R, rowQuantile, hil] using hopt
                              rw [← he] at hh
                              exact (show M ≤ R + (a (i + 1) - a i) by simpa [M, lpIntNorm, hil] using hh).trans (by linarith)
                            have hmuld := mul_le_mul_of_nonneg_left (hRlow.trans hRM) hd
                            have he : d * rLow α w ql = gridGap a (2 * N + 1) := by dsimp [d]; field_simp
                            rw [he] at hmuld
                            have htailM := mul_nonneg hU0 hM.le
                            nlinarith only [hupper, hmuld, htailM]
                          · have hiw : w ≤ a i := by
                              rw [← haw]
                              rcases lt_or_eq_of_le (show N + 1 ≤ i by omega) with hh | hh
                              · exact (ha _ _ hh hi).le
                              · rw [hh]
                            have ha0i : rLow α w ql ≤ a i := by
                              rw [← ha0]
                              exact (ha 0 i (by omega) hi).le
                            have hRval : R = optFun (Fbar α w qh (a i)) := by simpa [R, rowQuantile, hil] using hopt
                            by_cases hit : i < 2 * N + 1
                            · have hbn : i + 1 < 2 * N + 2 := by omega
                              have hir : a i < a (i + 1) := ha _ _ (by omega) hbn
                              have hMval : M = optFun (Fbar α w qh (a (i + 1))) := by simp [M, lpIntNorm, hil, hit]
                              have hupper := high_oracle_growth w (a i) (a (i + 1)) hw hiw hir.le
                              rw [← hRval, ← hMval] at hupper
                              have hRM : R ≤ M := by
                                rw [hRval, hMval]
                                exact hoptHighMono w qh hw hqh hiw (hiw.trans hir.le) hir.le
                              let H := GammaA α (GammaAInv α qh * a i / w)
                              have hH : 0 ≤ H := (hGamma _ (div_nonneg (mul_nonneg (hInv qh hqh).le (hpos _ hi).le) hw.le)).1.le
                              have hrHR : a i * H ≤ R := by
                                rw [hRval]
                                exact opt_at_high w (a i) hw hiw
                              have hMH : rLow α w ql * H ≤ M :=
                                (mul_le_mul_of_nonneg_right ha0i hH).trans (hrHR.trans hRM)
                              have hdelta : a (i + 1) - a i ≤ gridGap a (2 * N + 1) :=
                                le_csSup hgapbd ⟨⟨i, hit⟩, Set.mem_univ _, rfl⟩
                              have hgapH := mul_le_mul_of_nonneg_right hdelta hH
                              have hmuld := mul_le_mul_of_nonneg_left hMH hd
                              have he : d * (rLow α w ql * H) = gridGap a (2 * N + 1) * H := by dsimp [d]; field_simp <;> ring
                              rw [he] at hmuld
                              have htailM := mul_nonneg hU0 hM.le
                              nlinarith only [hupper, hgapH, hmuld, htailM]
                            · have hie : i = 2 * N + 1 := by omega
                              by_cases halpha : α = 0
                              · have hT1 : T = 1 := by simp [T, halpha, hw]
                                have hMT : M = w / GammaAInv 0 qh := by
                                  simp [M, lpIntNorm, hil, hit, topOracle, halpha, vTilde]
                                have hKi : GammaAInv 0 qh = qh⁻¹ - 1 := by norm_num [GammaAInv, Real.rpow_neg_one]
                                have hKi0 : 0 < GammaAInv 0 qh := by simpa [halpha] using hInv qh hqh
                                have hdenpos : 0 < w + GammaAInv 0 qh * a i := add_pos hw (mul_pos hKi0 (hpos _ hi))
                                have hbase : 0 < 1 + GammaAInv 0 qh * a i / w := by
                                  have hh := div_nonneg (mul_nonneg hKi0.le (hpos _ hi).le) hw.le
                                  linarith
                                have hDval : D = qh * (1 + GammaAInv 0 qh * a i / w) := by simp only [D, hKi, hie]
                                have hHval : GammaA 0 (GammaAInv 0 qh * a i / w) = (1 + GammaAInv 0 qh * a i / w)⁻¹ := by
                                  norm_num [GammaA, Real.rpow_neg_one]
                                have he : (1 - qh / D) * M = a i * GammaA 0 (GammaAInv 0 qh * a i / w) := by
                                  rw [hMT, hDval, hHval]
                                  field_simp [hqh.1.ne', hKi0.ne', hw.ne', hbase.ne', hdenpos.ne']
                                  <;> ring
                                have hh := opt_at_high w (a i) hw hiw
                                rw [← hRval] at hh
                                have hh' : (1 - qh / D) * M ≤ R := by rw [he]; simpa only [halpha] using hh
                                have hsmall : qh / D ≤ 1 / D := div_le_div_of_nonneg_right hqh.2.le hDpos.le
                                have hUeq : U = 1 / D := by simp [U, halpha, hT1]
                                rw [hUeq]
                                have hdM := mul_nonneg hd hM.le
                                have hmono := mul_le_mul_of_nonneg_right (show 1 - 1 / D ≤ 1 - qh / D by linarith) hM.le
                                nlinarith only [hh', hdM, hmono]
                              · have ha : 0 < α := lt_of_le_of_ne hα.1 (Ne.symm halpha)
                                by_cases hsat : α * GammaAInv α qh * a (2 * N + 1) < w
                                · have hUeq : U = 1 := by simp [U, halpha, T, hsat]
                                  rw [hUeq]
                                  have hh := mul_nonneg hd hM.le
                                  nlinarith only [hh, hR]
                                · have hUeq : U = 0 := by simp [U, halpha, T, hsat]
                                  have hMT : M = topOracle α w qh := by simp [M, lpIntNorm, hil, hit]
                                  have hh := high_saturation w (a i) hw ha hiw (by simpa only [hie] using le_of_not_gt hsat)
                                  rw [← hRval, ← hMT] at hh
                                  rw [hUeq]
                                  have hh' := mul_nonneg hd hM.le
                                  nlinarith only [hh, hh']
                        have hcompare : S / R ≤ S / M + (d + U) := by
                          by_cases hMR : M ≤ R
                          · exact (div_le_div_of_nonneg_left hS0 hM hMR).trans
                              (le_add_of_nonneg_right hL)
                          · have hRM : R ≤ M := (le_of_not_ge hMR)
                            have he : S / R - S / M = (S * M - S * R) / (R * M) := by field_simp <;> ring
                            have hdiff : S / R - S / M ≤ d + U := by
                              rw [he]
                              apply (div_le_iff₀ (mul_pos hR hM)).mpr
                              have h1 := mul_nonneg (sub_nonneg.mpr hSR) (sub_nonneg.mpr hRM)
                              have h2 := mul_nonneg hR.le (sub_nonneg.mpr hendpoint)
                              nlinarith only [h1, h2]
                            linarith
                        dsimp [E]
                        change ratio Ψ μ ≤ S / M + (2 * gridGap a (2 * N + 1) / rLow α w ql + U)
                        have he : 2 * gridGap a (2 * N + 1) / rLow α w ql = 2 * d := by dsimp [d]; ring
                        rw [he]
                        linarith
                      obtain ⟨μ, hμ, hcomp⟩ := hrowNature
                      have hbd : BddBelow (ratio Ψ '' FClassI α w ql qh) := by
                        refine ⟨0, ?_⟩
                        rintro _ ⟨ν, hν, rfl⟩
                        exact (ratio_bounds Ψ ν hΨ hν.1).1
                      have hh := csInf_le hbd (show ratio Ψ μ ∈ ratio Ψ '' FClassI α w ql qh from ⟨μ, hμ, rfl⟩)
                      linarith
                    obtain ⟨p, hp, hpc⟩ := hround
                    have hh : sInf (ratio Ψ '' FClassI α w ql qh) - E ≤ LPintVal α w ql qh a N :=
                      le_csSup (lp_bdd w N a hw ha hpos haw) ⟨p, hpc⟩
                    dsimp [E] at hh
                    linarith
                  have hgapbound : 2 * gridGap a (2 * N + 1) / rLow α w ql ≤ 2 * K / Real.sqrt N := by
                    calc
                      2 * gridGap a (2 * N + 1) / rLow α w ql ≤ 2 * (w / Real.sqrt N) / rLow α w ql :=
                        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgap (by norm_num)) hrl.le
                      _ = 2 * K / Real.sqrt N := by
                        dsimp [rLow, K]
                        field_simp
                        <;> ring
                  have htail : U ≤ A / Real.sqrt N := by
                    by_cases ha : α = 0
                    · have hUeq : U = T / D := by simp [U, ha]
                      have hAeq : A = 1 / (1 - qh) := by simp [A, ha]
                      rw [hUeq, hAeq]
                      calc
                        T / D ≤ 1 / D := div_le_div_of_nonneg_right hT hDpos.le
                        _ ≤ 1 / ((1 - qh) * Real.sqrt N) := by
                          apply one_div_le_one_div_of_le (mul_pos (sub_pos.mpr hqh.2) hs)
                          rw [hD]
                          linarith
                        _ = (1 / (1 - qh)) / Real.sqrt N := by rw [div_div]
                    · have ha' : 0 < α := lt_of_le_of_ne hα.1 (Ne.symm ha)
                      have hprod : 0 < α * GammaAInv α qh := mul_pos ha' (hInv qh hqh)
                      have hUeq : U = T := by simp [U, ha]
                      have hAeq : A = 1 / (α * GammaAInv α qh) := by simp [A, ha]
                      rw [hUeq, hAeq]
                      by_cases ht : α * GammaAInv α qh * a (2 * N + 1) < w
                      · simp only [T, if_pos ht]
                        rw [hlast] at ht
                        apply (le_div_iff₀ hs).mpr
                        simp only [one_mul]
                        apply (le_div_iff₀ hprod).mpr
                        have ht' : α * GammaAInv α qh * (1 + Real.sqrt N) < 1 := by
                          apply (mul_lt_mul_iff_right₀ hw).mp
                          nlinarith only [ht]
                        nlinarith only [ht', hprod]
                      · simp only [T, if_neg ht]
                        positivity
                  have herror : 2 * K / Real.sqrt N + A / Real.sqrt N = C / Real.sqrt N := by
                    dsimp [C]
                    ring
                  nlinarith
