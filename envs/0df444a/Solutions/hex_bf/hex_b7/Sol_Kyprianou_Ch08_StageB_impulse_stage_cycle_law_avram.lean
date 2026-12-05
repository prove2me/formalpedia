-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.impulse_stage_cycle_law_avram
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:51:51.003098+00:00
-- url     : https://prove2.me/submissions/8fc6c37c-8047-40dc-a365-7328915d0140

import Definitions.hex_62.hex_23.Def_Kyprianou_Ch08_ImpulseStageRewards
import Theorems.hex_ae.hex_bd.Thm_Kyprianou_Ch08_StageB_impulse_first_cycle_failure_exact
import Theorems.hex_95.hex_0f.Thm_Kyprianou_Ch08_StageB_impulse_first_upper_clock_restart
import Theorems.hex_61.hex_9f.Thm_Kyprianou_Ch08_StageB_impulse_stage_reward_restart_exact
import Theorems.hex_26.hex_d5.Thm_Kyprianou_Ch08_StageB_strict_ruin_clock_truncated_agrees_before_horizon
import Theorems.hex_8f.hex_af.Thm_Kyprianou_Ch08_StageB_sup_impulse_reserve_in_stage
import Theorems.hex_5c.hex_78.Thm_Kyprianou_Ch08_StageB_source_cycle_clocks_agree_avram
import Theorems.hex_01.hex_44.Thm_AvramDividend_Classical_firstUpcrossing_value_eq_threshold
import Theorems.hex_f0.hex_a7.Thm_AvramDividend_Classical_firstUpcrossing_finite_attained_times_strict
import Theorems.hex_a9.hex_c8.Thm_AvramDividend_Classical_chat03_official_strict_passage_no_finite_ties
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Set MeasureTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal

theorem solution {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} (A : SpectrallyNegativeLevy P F)
    (q θ x a d : ℝ) (hx : 0 ≤ x) (hxa : x ≤ a) (ha : 0 < a) (hd : 0 < d)
    (w : Ω) (hB : ∀ t : ℝ≥0, BddAbove {y : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ y = A.X s w}) :
    let U := tauPlus (shifted A.X (a-x)) (a+d) w
    let t := U.untopD (0 : ℝ≥0)
    let Y := fun s (_ : Unit) => A.X (t+s) w - A.X t w
    impulseStageReward A.X q θ x a d 0 w =
      ENNReal.ofReal (Real.exp (-θ*a)) * ENNReal.ofReal (strictDownTiltedCyclePayoff A.X q θ (a-x) (a+d) w) ∧
    ∀ n : ℕ, impulseStageReward A.X q θ x a d (n+1) w =
      ENNReal.ofReal (strictUpperCycleDiscount A.X q (a-x) (a+d) w) *
        impulseStageReward Y q θ 0 a d n () := by
  intro U t Y
  let X := A.X
  let L := tauMinus (shifted X (a-x)) 0 w
  let H := supImpulseRuin X x a d w
  let T (n : ℕ) := tauPlus X (x+(n:ℝ)*d) w
  have hU : U = T 1 := by
    unfold U T X tauPlus shifted
    congr 1
    ext j
    constructor <;> rintro ⟨s,hs,hj,ht⟩ <;> exact ⟨s,hs,hj,by norm_num at *; linarith⟩
  have hD0 : strictDownTiltedCyclePayoff X q θ (a-x) (a+d) w =
      if L < U then (match L with
        | ⊤ => 0
        | (s : ℝ≥0) => Real.exp (-q * (s : ℝ) + θ * shifted X (a-x) s w)) else 0 := rfl
  have hU0 : strictUpperCycleDiscount X q (a-x) (a+d) w =
      if U < L then discountedAt q U else 0 := rfl
  have h1 : T 1 = tauPlus X (x+d) w := by simp [T]
  have hU1 : U = tauPlus X (x+d) w := hU.trans h1
  have hTr : min H U = min L U := by
    apply strict_ruin_clock_truncated_agrees_before_horizon (supImpulseReserve X x a d)
      (shifted X (a-x)) w U 0
    intro s hs
    have h := sup_impulse_reserve_in_stage X w x a d hd s 0 (Or.inl rfl)
      (by change (s : WithTop ℝ≥0) < T 1; rwa [← hU])
    simpa [shifted] using h
  have hM : Monotone T := by
    intro n m hnm
    unfold T tauPlus
    apply sInf_le_sInf
    rintro _ ⟨s,hs,rfl,hx⟩
    have hn : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hnm
    exact ⟨s,hs,rfl,by linarith [mul_le_mul_of_nonneg_right hn hd.le]⟩
  obtain ⟨hUA,hLA⟩ := source_cycle_clocks_agree_avram A (a-x) (a+d)
    (sub_nonneg.mpr hxa) (by linarith) w
  have hUA' : @Eq ℝ≥0∞ U (twoSidedExitUpTime A (x+d) w) := by
    convert hUA using 2 <;> ring
  have hLA' : @Eq ℝ≥0∞ L (twoSidedExitDownTime A (-(a-x)) w) := hLA
  have hStage (n : ℕ) : impulseStageReward X q θ x a d n w =
      if (n=0 ∨ T n ≤ H) ∧ H < T (n+1) then ENNReal.ofReal (supImpulsePayoff X q θ x a d w) else 0 :=
    rfl
  rcases lt_trichotomy L U with hl | htie | hu
  · have hL1 : L < tauPlus X (x+d) w := hU1 ▸ hl
    obtain ⟨he, hp⟩ := impulse_first_cycle_failure_exact X w q θ x a d hd hL1
    change H = L at he
    refine ⟨?_, fun n => ?_⟩
    · rw [hStage, show T (0+1) = U from hU.symm, he, if_pos ⟨Or.inl rfl,hl⟩,hp,
        ENNReal.ofReal_mul (Real.exp_nonneg _)]
    · rw [hU0, if_neg (not_lt_of_ge hl.le), ENNReal.ofReal_zero, zero_mul, hStage]
      apply if_neg
      rintro ⟨h,_⟩
      exact hl.not_ge ((hU ▸ hM (show 1 ≤ n+1 by omega)).trans (he ▸ h.resolve_left (Nat.succ_ne_zero n)))
  · have hUT : U = ⊤ := by
      by_contra hfin
      obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp hfin
      exact chat03_official_strict_passage_no_finite_ties A w (-(a-x)) (x+d) (by linarith) s
        (hUA'.symm.trans hs.symm) (hLA'.symm.trans (htie.trans hs.symm))
    have hHT : H = ⊤ := by
      have hLT : L = ⊤ := htie.trans hUT
      rw [hUT,hLT,min_eq_left le_top,min_self] at hTr
      exact hTr
    have hPay0 : supImpulsePayoff X q θ x a d w = 0 := by
      unfold supImpulsePayoff
      rw [show supImpulseRuin X x a d w = ⊤ from hHT]
    refine ⟨?_,fun n => ?_⟩
    · change impulseStageReward X q θ x a d 0 w = _
      rw [hStage,hPay0]
      simp [X, hD0, htie]
    · change impulseStageReward X q θ x a d (n+1) w =
          ENNReal.ofReal (strictUpperCycleDiscount X q (a-x) (a+d) w) * _
      rw [hStage,hPay0,hU0,if_neg (not_lt_of_ge htie.le)]
      simp
  · have hf : U ≠ ⊤ := (hu.trans_le le_top).ne
    have ht : (t : WithTop ℝ≥0) = U := by
      obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp hf
      simp only [t,← hs,WithTop.untopD_coe]
    have hsU : U ≤ H := by
      rw [min_eq_right hu.le] at hTr
      exact hTr ▸ min_le_left H U
    refine ⟨?_, fun n => ?_⟩
    · rw [hStage, hD0, if_neg (not_lt_of_ge hu.le), ENNReal.ofReal_zero, mul_zero]
      apply if_neg
      rintro ⟨_,hh⟩
      exact (not_lt_of_ge hsU) (by simpa only [← hU] using hh)
    · have hAt : X t w = x+d :=
        firstUpcrossing_value_eq_threshold A (x+d) (by linarith) w t (ht.trans hUA')
      have hNext : (t : WithTop ℝ≥0) < tauPlus X (x+(2:ℝ)*d) w := by
        by_cases hNextFin : tauPlus X (x+(2:ℝ)*d) w = ⊤
        · rw [hNextFin]; exact WithTop.coe_lt_top _
        · obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp hNextFin
          have hh := (source_cycle_clocks_agree_avram A 0 (x+(2:ℝ)*d)
            le_rfl (by linarith) w).1
          have hg : @Eq ℝ≥0∞ (tauPlus X (x+(2:ℝ)*d) w) (twoSidedExitUpTime A (x+(2:ℝ)*d) w) := by
            have he : shifted A.X 0 = A.X := by funext t w; simp [shifted]
            rw [he,sub_zero] at hh
            exact hh
          have hz := firstUpcrossing_finite_attained_times_strict A w (x+d) (x+(2:ℝ)*d)
            (by linarith) (by linarith) t s (ht.trans hUA') (hs.trans hg)
          rw [← hs,WithTop.coe_lt_coe,← NNReal.coe_lt_coe]
          exact hz
      have hp (s : ℝ≥0) (hst : s ≤ t) : X s w ≤ x+d := by
        rcases lt_or_eq_of_le hst with hs | rfl
        · by_cases hz : s=0
          · simp [X,hz,A.X_zero]; linarith
          · by_contra! hm
            have hA : tauPlus X (x+d) w ≤ (s : WithTop ℝ≥0) :=
              sInf_le ⟨s,pos_iff_ne_zero.mpr hz,rfl,hm⟩
            rw [← hU1, ← ht,WithTop.coe_le_coe] at hA
            exact hs.not_ge hA
        · exact hAt.le
      have hₙ := impulse_first_upper_clock_restart X w x a d ha hxa hd t
        (A.X_zero w) (hU1.symm.trans ht.symm) hNext hAt hp (ht ▸ hu) hB
      have hr := impulse_stage_reward_restart_exact X w q θ x a d hd t
        (hU1.symm.trans ht.symm) hAt hp hₙ.1 hₙ.2 n
      have hDisc : discountedAt q U = Real.exp (-q*(t:ℝ)) := by rw [← ht] <;> rfl
      rw [hU0,if_pos hu,hDisc]
      exact hr
