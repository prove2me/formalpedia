-- Prove2me | solution 1 for AdiabaticQPE.theorem_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:38:25.815487+00:00
-- url     : https://prove2.me/submissions/0088e80b-3d3d-49f7-92a6-cde3725f8ce8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_a3.hex_a8.Def_AdiabaticQPE_Clock
import Definitions.hex_be.hex_e9.Def_AdiabaticQPE_TwoLevel
import Definitions.hex_50.hex_1c.Def_AdiabaticQPE_Comparator
import Definitions.hex_b1.hex_0b.Def_BBPSSW_Distill_pauli
import Theorems.hex_85.hex_8f.Thm_AdiabaticQPE_theorem_3
import Theorems.hex_69.hex_ee.Thm_AdiabaticQPE_lemma_4

open Matrix

namespace T1aux
open AdiabaticQPE

section inv
variable (g : ℝ → ℝ) (hmono : StrictMonoOn g (Set.Icc 0 1)) (hcont : ContinuousOn g (Set.Icc 0 1))
include hmono

lemma inv_eq {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : invOnUnit g (g s) = s := by
  unfold invOnUnit
  have : {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ g t ≤ g s} = Set.Icc 0 s := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_Icc]
    constructor
    · rintro ⟨⟨ht0, ht1⟩, hle⟩
      refine ⟨ht0, ?_⟩
      exact (hmono.le_iff_le ⟨ht0, ht1⟩ hs).mp hle
    · rintro ⟨ht0, hts⟩
      exact ⟨⟨ht0, hts.trans hs.2⟩, (hmono.le_iff_le ⟨ht0, hts.trans hs.2⟩ hs).mpr hts⟩
  rw [this, csSup_Icc hs.1]

include hcont in
lemma inv_spec {y : ℝ} (hy : y ∈ Set.Icc (g 0) (g 1)) :
    invOnUnit g y ∈ Set.Icc (0 : ℝ) 1 ∧ g (invOnUnit g y) = y := by
  obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc zero_le_one hcont hy
  rw [← hgc, inv_eq g hmono hc]
  exact ⟨hc, rfl⟩

include hcont in
lemma inv_monotoneOn : MonotoneOn (invOnUnit g) (Set.Icc (g 0) (g 1)) := by
  intro y hy y' hy' hyy'
  obtain ⟨h1, h2⟩ := inv_spec g hmono hcont hy
  obtain ⟨h1', h2'⟩ := inv_spec g hmono hcont hy'
  by_contra hlt
  push_neg at hlt
  have := hmono h1' h1 hlt
  rw [h2, h2'] at this
  linarith

include hcont in
lemma inv_image (a b : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b) :
    invOnUnit g '' Set.Icc (g a) (g b) = Set.Icc a b := by
  ext s
  constructor
  · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
    have hy : y ∈ Set.Icc (g 0) (g 1) := by
      constructor
      · exact le_trans (hmono.monotoneOn ⟨le_rfl, zero_le_one⟩ ha ha.1) hy1
      · exact le_trans hy2 (hmono.monotoneOn hb ⟨zero_le_one, le_rfl⟩ hb.2)
    have hm := inv_monotoneOn g hmono hcont
    have hga : g a ∈ Set.Icc (g 0) (g 1) := ⟨hmono.monotoneOn ⟨le_rfl, zero_le_one⟩ ha ha.1,
      hmono.monotoneOn ha ⟨zero_le_one, le_rfl⟩ ha.2⟩
    have hgb : g b ∈ Set.Icc (g 0) (g 1) := ⟨hmono.monotoneOn ⟨le_rfl, zero_le_one⟩ hb hb.1,
      hmono.monotoneOn hb ⟨zero_le_one, le_rfl⟩ hb.2⟩
    constructor
    · have := hm hga hy hy1; rwa [inv_eq g hmono ha] at this
    · have := hm hy hgb hy2; rwa [inv_eq g hmono hb] at this
  · rintro ⟨hs1, hs2⟩
    have hs : s ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.1.trans hs1, hs2.trans hb.2⟩
    refine ⟨g s, ⟨hmono.monotoneOn ha hs hs1, hmono.monotoneOn hs hb hs2⟩, inv_eq g hmono hs⟩

include hcont in
lemma inv_continuousOn : ContinuousOn (invOnUnit g) (Set.Icc (g 0) (g 1)) := by
  intro y hy
  obtain ⟨hc, hgc⟩ := inv_spec g hmono hcont hy
  set c := invOnUnit g y with hcdef
  have hm := inv_monotoneOn g hmono hcont
  -- right continuity
  have hR : ContinuousWithinAt (invOnUnit g) (Set.Icc y (g 1)) y := by
    rcases eq_or_lt_of_le hy.2 with he | hlt
    · rw [he, Set.Icc_self]; exact continuousWithinAt_singleton
    · have hc1 : c < 1 := by
        by_contra h; push_neg at h
        have : c = 1 := le_antisymm hc.2 h
        rw [this] at hgc; linarith
      have h1 : ContinuousWithinAt (invOnUnit g) (Set.Ici y) y := by
        apply continuousWithinAt_right_of_monotoneOn_of_image_mem_nhdsWithin
          (s := Set.Icc y (g 1))
        · exact hm.mono (Set.Icc_subset_Icc hy.1 le_rfl)
        · exact Icc_mem_nhdsGE hlt
        · rw [← hgc, inv_image g hmono hcont c 1 hc ⟨zero_le_one, le_rfl⟩ hc.2, inv_eq g hmono hc]
          exact Icc_mem_nhdsGE hc1
      exact h1.mono Set.Icc_subset_Ici_self
  have hL : ContinuousWithinAt (invOnUnit g) (Set.Icc (g 0) y) y := by
    rcases eq_or_lt_of_le hy.1 with he | hlt
    · rw [← he, Set.Icc_self]; exact continuousWithinAt_singleton
    · have hc0 : 0 < c := by
        by_contra h; push_neg at h
        have : c = 0 := le_antisymm h hc.1
        rw [this] at hgc; linarith
      have h1 : ContinuousWithinAt (invOnUnit g) (Set.Iic y) y := by
        apply continuousWithinAt_left_of_monotoneOn_of_image_mem_nhdsWithin
          (s := Set.Icc (g 0) y)
        · exact hm.mono (Set.Icc_subset_Icc le_rfl hy.2)
        · exact Icc_mem_nhdsLE hlt
        · rw [← hgc, inv_image g hmono hcont 0 c ⟨le_rfl, zero_le_one⟩ hc hc.1, inv_eq g hmono hc]
          exact Icc_mem_nhdsLE hc0
      exact h1.mono Set.Icc_subset_Iic_self
  have : Set.Icc (g 0) (g 1) = Set.Icc (g 0) y ∪ Set.Icc y (g 1) :=
    (Set.Icc_union_Icc_eq_Icc hy.1 hy.2).symm
  rw [this]
  exact hL.union hR

include hcont in
lemma inv_hasDerivWithinAt {s g' : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hd : HasDerivWithinAt g g' (Set.Icc 0 1) s) (hg' : g' ≠ 0) :
    HasDerivWithinAt (invOnUnit g) g'⁻¹ (Set.Icc (g 0) (g 1)) (g s) := by
  have hgs : g s ∈ Set.Icc (g 0) (g 1) :=
    ⟨hmono.monotoneOn ⟨le_rfl, zero_le_one⟩ hs hs.1, hmono.monotoneOn hs ⟨zero_le_one, le_rfl⟩ hs.2⟩
  have hT : Filter.Tendsto (invOnUnit g) (nhdsWithin (g s) (Set.Icc (g 0) (g 1)))
      (nhdsWithin (invOnUnit g (g s)) (Set.Icc 0 1)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · exact (inv_continuousOn g hmono hcont (g s) hgs).tendsto
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact (inv_spec g hmono hcont hy).1
  rw [inv_eq g hmono hs] at hT
  have hd' : HasFDerivWithinAt g
      ((ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 g' hg') : ℝ →L[ℝ] ℝ))
      (Set.Icc 0 1) (invOnUnit g (g s)) := by
    rw [inv_eq g hmono hs]; exact hd.hasFDerivWithinAt
  have := HasFDerivWithinAt.of_local_left_inverse (by rwa [inv_eq g hmono hs]) hd' hgs
    (by filter_upwards [self_mem_nhdsWithin] with y hy; exact (inv_spec g hmono hcont hy).2)
  have e1 : ((((ContinuousLinearEquiv.unitsEquivAut ℝ) (Units.mk0 g' hg')).symm :
      ℝ →L[ℝ] ℝ) 1) = g'⁻¹ := by
    rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.unitsEquivAut_apply_symm, one_mul]
    simp
  exact this.hasDerivWithinAt.congr_deriv e1

end inv
end T1aux


namespace T1aux
open AdiabaticQPE

lemma rGap_sq (ν z : ℝ) : rGap ν z ^ 2 = (1 - z) ^ 2 + z ^ 2 * ν ^ 2 := by
  unfold rGap; rw [Real.sq_sqrt (by positivity)]

lemma rGap_pos {ν : ℝ} (hν : 0 < ν) (z : ℝ) : 0 < rGap ν z := by
  unfold rGap
  apply Real.sqrt_pos.mpr
  rcases eq_or_ne z 0 with h | h
  · subst h; norm_num
  · have : 0 < z ^ 2 * ν ^ 2 := by positivity
    nlinarith [sq_nonneg (1 - z)]

lemma rGap_continuous (ν : ℝ) : Continuous (rGap ν) := by
  unfold rGap; fun_prop

lemma rcAction_hasDerivAt {ν : ℝ} (hν : 0 < ν) (s : ℝ) :
    HasDerivAt (rcAction ν) (1 / rGap ν s ^ 2) s := by
  have hc : Continuous (fun z => 1 / rGap ν z ^ 2) := by
    apply Continuous.div continuous_const ((rGap_continuous ν).pow 2)
    intro z; exact (pow_pos (rGap_pos hν z) 2).ne'
  exact (hc.integral_hasStrictDerivAt 0 s).hasDerivAt

lemma rcAction_zero (ν : ℝ) : rcAction ν 0 = 0 := by
  unfold rcAction; simp

lemma rcAction_strictMono {ν : ℝ} (hν : 0 < ν) : StrictMono (rcAction ν) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(rcAction_hasDerivAt hν x).deriv]
  exact div_pos one_pos (pow_pos (rGap_pos hν x) 2)

lemma rcAction_continuous {ν : ℝ} (hν : 0 < ν) : Continuous (rcAction ν) :=
  continuous_iff_continuousAt.mpr fun s => (rcAction_hasDerivAt hν s).continuousAt

lemma clock_zero_one {q : ℝ} {F : ℝ → ℝ} (hF : IsDCClock q F) : F 0 = 0 ∧ F 1 = 1 := by
  obtain ⟨_, _, ⟨u₀, hu₀, h0, h1⟩, _⟩ := hF
  exact ⟨h0 0 ⟨le_rfl, hu₀.le⟩, h1 1 ⟨by linarith, le_rfl⟩⟩

lemma clock_mem {q : ℝ} {F : ℝ → ℝ} (hF : IsDCClock q F) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    F x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := clock_zero_one hF
  have hm := hF.2.1
  constructor
  · rw [← h0]; exact hm ⟨le_rfl, zero_le_one⟩ hx hx.1
  · rw [← h1]; exact hm hx ⟨zero_le_one, le_rfl⟩ hx.2

section sched
variable {q ν : ℝ} {F : ℝ → ℝ} (hF : IsDCClock q F) (hν : 0 < ν)
include hF hν

lemma sched_spec {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : schedX ν F x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold schedX
  have hmono : StrictMonoOn (rcAction ν) (Set.Icc 0 1) := (rcAction_strictMono hν).strictMonoOn _
  have hcont : ContinuousOn (rcAction ν) (Set.Icc 0 1) := (rcAction_continuous hν).continuousOn
  have h1 := clock_mem hF hx
  have hpos : 0 ≤ rcAction ν 1 := by
    have := rcAction_strictMono hν (zero_lt_one); rw [rcAction_zero] at this; linarith
  apply (inv_spec (rcAction ν) hmono hcont _).1
  rw [rcAction_zero]
  constructor
  · exact mul_nonneg hpos h1.1
  · calc rcAction ν 1 * F x ≤ rcAction ν 1 * 1 := mul_le_mul_of_nonneg_left h1.2 hpos
      _ = rcAction ν 1 := mul_one _

lemma sched_continuousOn : ContinuousOn (schedX ν F) (Set.Icc 0 1) := by
  have hmono : StrictMonoOn (rcAction ν) (Set.Icc 0 1) := (rcAction_strictMono hν).strictMonoOn _
  have hcont : ContinuousOn (rcAction ν) (Set.Icc 0 1) := (rcAction_continuous hν).continuousOn
  have hpos : 0 ≤ rcAction ν 1 := by
    have := rcAction_strictMono hν (zero_lt_one); rw [rcAction_zero] at this; linarith
  have hFc : ContinuousOn F (Set.Icc 0 1) := hF.1.continuousOn
  unfold schedX
  apply (inv_continuousOn (rcAction ν) hmono hcont).comp (continuousOn_const.mul hFc)
  intro x hx
  have h1 := clock_mem hF hx
  rw [rcAction_zero]
  constructor
  · exact mul_nonneg hpos h1.1
  · calc rcAction ν 1 * F x ≤ rcAction ν 1 * 1 := mul_le_mul_of_nonneg_left h1.2 hpos
      _ = rcAction ν 1 := mul_one _

lemma sched_zero : schedX ν F 0 = 0 := by
  have hmono : StrictMonoOn (rcAction ν) (Set.Icc 0 1) := (rcAction_strictMono hν).strictMonoOn _
  unfold schedX
  rw [(clock_zero_one hF).1, mul_zero]
  have := inv_eq (rcAction ν) hmono ⟨le_rfl, zero_le_one⟩
  rwa [rcAction_zero] at this

lemma sched_one : schedX ν F 1 = 1 := by
  have hmono : StrictMonoOn (rcAction ν) (Set.Icc 0 1) := (rcAction_strictMono hν).strictMonoOn _
  unfold schedX
  rw [(clock_zero_one hF).2, mul_one]
  exact inv_eq (rcAction ν) hmono ⟨zero_le_one, le_rfl⟩

end sched
end T1aux


namespace T1aux
open AdiabaticQPE

section gap
variable {q ν d : ℝ} {F : ℝ → ℝ} (hF : IsDCClock q F) (hν : 0 < ν) (hd : 0 < d)
include hF hν hd

lemma gapf_continuousOn : ContinuousOn (fun x => rGap d (schedX ν F x)) (Set.Icc 0 1) :=
  (rGap_continuous d).comp_continuousOn (sched_continuousOn hF hν)

lemma gapTime_hasDerivWithinAt {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (gapTime ν F d) (rcAction ν 1 / 4 * rGap d (schedX ν F x))
      (Set.Icc 0 1) x := by
  have hc := gapf_continuousOn hF hν hd
  haveI : Fact (x ∈ Set.Icc (0 : ℝ) 1) := ⟨hx⟩
  have hint : IntervalIntegrable (fun x => rGap d (schedX ν F x)) MeasureTheory.volume 0 x := by
    apply ContinuousOn.intervalIntegrable
    apply hc.mono
    rw [Set.uIcc_of_le hx.1]
    exact Set.Icc_subset_Icc le_rfl hx.2
  have h := intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Icc 0 1)
    (t := Set.Icc 0 1) hint (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x)
    (hc x hx)
  exact h.const_mul (rcAction ν 1 / 4)

lemma gapTime_zero : gapTime ν F d 0 = 0 := by
  unfold gapTime; simp

lemma Theta_pos : 0 < rcAction ν 1 := by
  have := rcAction_strictMono hν (zero_lt_one); rw [rcAction_zero] at this; exact this

lemma gapTime_strictMonoOn : StrictMonoOn (gapTime ν F d) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  have hc := gapf_continuousOn hF hν hd
  have hi : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      IntervalIntegrable (fun x => rGap d (schedX ν F x)) MeasureTheory.volume a b := by
    intro a b ha hb
    apply ContinuousOn.intervalIntegrable
    apply hc.mono
    intro z hz
    rcases le_total a b with hab | hab
    · rw [Set.uIcc_of_le hab] at hz; exact ⟨ha.1.trans hz.1, hz.2.trans hb.2⟩
    · rw [Set.uIcc_of_ge hab] at hz; exact ⟨hb.1.trans hz.1, hz.2.trans ha.2⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  unfold gapTime
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 x h0 hx) (hi x y hx hy)]
  have hpos : 0 < ∫ t in x..y, rGap d (schedX ν F t) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hi x y hx hy)
      (fun t _ => rGap_pos hd _) hxy
  have hΘ := Theta_pos hF hν hd
  nlinarith

lemma gapTime_continuousOn : ContinuousOn (gapTime ν F d) (Set.Icc 0 1) :=
  fun x hx => (gapTime_hasDerivWithinAt hF hν hd hx).continuousWithinAt

lemma gapTime_one_pos : 0 < gapTime ν F d 1 := by
  have := gapTime_strictMonoOn hF hν hd ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
  rwa [gapTime_zero hF hν hd] at this

end gap
end T1aux


namespace T1aux
open AdiabaticQPE

lemma Tstage_pos {ν A : ℝ} (hν : 0 < ν) (hA : 0 < A) : 0 < Tstage ν A := by
  unfold Tstage
  have := rcAction_strictMono hν (zero_lt_one); rw [rcAction_zero] at this
  positivity

/-- Change of variables `t = T_stage · x(z)`: the reparametrized evolution is a propagator of
`A K_Δ(z)` on `[0, Z_Δ]`. -/
lemma reparam_isPropagator {q ν Δ A : ℝ} {F : ℝ → ℝ} (hF : IsDCClock q F) (hν : 0 < ν)
    (hΔ : 0 < |Δ|) (hA : 0 < A) (V : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hV : IsPropagator (fun t => hDelta Δ (rcSchedule ν F A t)) V (Tstage ν A)) :
    IsPropagator (fun z => (A : ℂ) • normComparator ν F Δ z)
      (fun z => V (Tstage ν A * invOnUnit (gapTime ν F |Δ|) z)) (gapTimeEnd ν F Δ) := by
  set d := |Δ| with hd
  set g := gapTime ν F d with hg
  set T := Tstage ν A with hT
  have hTpos : 0 < T := Tstage_pos hν hA
  have hmono : StrictMonoOn g (Set.Icc 0 1) := gapTime_strictMonoOn hF hν hΔ
  have hcont : ContinuousOn g (Set.Icc 0 1) := gapTime_continuousOn hF hν hΔ
  have hg0 : g 0 = 0 := gapTime_zero hF hν hΔ
  have hZ : gapTimeEnd ν F Δ = g 1 := rfl
  have hΘ := Theta_pos hF hν hΔ
  constructor
  · show V (T * invOnUnit g 0) = 1
    have : invOnUnit g 0 = 0 := by
      have := inv_eq g hmono ⟨le_rfl, zero_le_one⟩; rwa [hg0] at this
    rw [this, mul_zero]; exact hV.1
  · intro z hz i j
    rw [hZ] at hz ⊢
    have hz' : z ∈ Set.Icc (g 0) (g 1) := by rw [hg0]; exact hz
    obtain ⟨hx, hgx⟩ := inv_spec g hmono hcont hz'
    set x₀ := invOnUnit g z with hx₀
    set s := schedX ν F x₀ with hs
    have hr : 0 < rGap d s := rGap_pos hΔ s
    set g' := rcAction ν 1 / 4 * rGap d s with hg'
    have hg'pos : 0 < g' := by positivity
    -- derivative of x(z)
    have hdx : HasDerivWithinAt (invOnUnit g) g'⁻¹ (Set.Icc 0 (g 1)) z := by
      have h := inv_hasDerivWithinAt g hmono hcont hx
        (gapTime_hasDerivWithinAt hF hν hΔ hx) hg'pos.ne'
      rw [hgx, hg0] at h
      exact h
    have hdτ : HasDerivWithinAt (fun w => T * invOnUnit g w) (T * g'⁻¹) (Set.Icc 0 (g 1)) z :=
      hdx.const_mul T
    have hτmem : T * x₀ ∈ Set.Icc 0 T := by
      constructor
      · exact mul_nonneg hTpos.le hx.1
      · calc T * x₀ ≤ T * 1 := mul_le_mul_of_nonneg_left hx.2 hTpos.le
          _ = T := mul_one T
    have hmaps : Set.MapsTo (fun w => T * invOnUnit g w) (Set.Icc 0 (g 1)) (Set.Icc 0 T) := by
      intro w hw
      have hw' : w ∈ Set.Icc (g 0) (g 1) := by rw [hg0]; exact hw
      obtain ⟨hxw, _⟩ := inv_spec g hmono hcont hw'
      constructor
      · exact mul_nonneg hTpos.le hxw.1
      · calc T * invOnUnit g w ≤ T * 1 := mul_le_mul_of_nonneg_left hxw.2 hTpos.le
          _ = T := mul_one T
    have hVd := hV.2 (T * x₀) hτmem i j
    have hcomp := HasDerivWithinAt.scomp z hVd hdτ hmaps
    refine hcomp.congr_deriv ?_
    -- algebra
    have hsched : rcSchedule ν F A (T * x₀) = s := by
      unfold rcSchedule
      rw [← hT, mul_div_cancel_left₀ _ hTpos.ne']
    show (T * g'⁻¹) • (-Complex.I * (hDelta Δ (rcSchedule ν F A (T * x₀)) * V (T * x₀)) i j) =
      -Complex.I * (((A : ℂ) • normComparator ν F Δ z) * V (T * invOnUnit g z)) i j
    rw [hsched]
    have hK : normComparator ν F Δ z = (((rGap d s)⁻¹ : ℝ) : ℂ) • hDelta Δ s := rfl
    rw [hK]
    have hτ' : T * g'⁻¹ = A / rGap d s := by
      rw [hT, hg']; unfold Tstage; field_simp
    rw [hτ']
    have hrC : ((rGap d s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    simp only [Complex.real_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    push_cast
    field_simp
    rfl

end T1aux


namespace T1aux
open AdiabaticQPE BBPSSW.Distill

lemma halfGap2_smul (c : ℝ) (hc : 0 < c) (K : Matrix (Fin 2) (Fin 2) ℂ) :
    halfGap2 (((c : ℝ) : ℂ) • K) = c * halfGap2 K := by
  unfold halfGap2
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [show ((c : ℂ) * K 0 0 - (c : ℂ) * K 1 1) / 2 = (c : ℂ) * ((K 0 0 - K 1 1) / 2) by ring,
    Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, ← mul_add,
    Real.sqrt_mul (by positivity), Real.sqrt_mul_self hc.le]

lemma groundProj2_smul (c : ℝ) (hc : 0 < c) (K : Matrix (Fin 2) (Fin 2) ℂ) :
    groundProj2 (((c : ℝ) : ℂ) • K) = groundProj2 K := by
  unfold groundProj2
  rw [halfGap2_smul c hc]
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  congr 2
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [show ((c : ℂ) * K 0 0 + (c : ℂ) * K 1 1) / 2 = (c : ℂ) * ((K 0 0 + K 1 1) / 2) by ring,
    ← smul_smul, ← smul_sub, smul_smul]
  congr 1
  push_cast
  rw [mul_inv, mul_comm (c : ℂ)⁻¹, mul_assoc, inv_mul_cancel₀ hcC, mul_one]

lemma hDelta_isHermitian (Δ s : ℝ) : (hDelta Δ s).IsHermitian := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [hDelta, pauli, Matrix.add_apply, Matrix.smul_apply, Complex.conj_ofReal]

lemma halfGap2_hDelta (Δ s : ℝ) : halfGap2 (hDelta Δ s) = rGap |Δ| s := by
  unfold halfGap2 rGap hDelta
  simp [pauli, Matrix.add_apply, Matrix.smul_apply]
  congr 1
  rw [show ((s : ℂ) - 1) = ((s - 1 : ℝ) : ℂ) by push_cast; ring, Complex.normSq_ofReal]
  ring

lemma normComparator_herm_gap {ν Δ : ℝ} {F : ℝ → ℝ} (hd : 0 < |Δ|) (z : ℝ) :
    (normComparator ν F Δ z).IsHermitian ∧ 1 ≤ halfGap2 (normComparator ν F Δ z) := by
  set s := schedX ν F (invOnUnit (gapTime ν F |Δ|) z)
  have hr : 0 < rGap |Δ| s := rGap_pos hd s
  have hK : normComparator ν F Δ z = (((rGap |Δ| s)⁻¹ : ℝ) : ℂ) • hDelta Δ s := rfl
  rw [hK]
  constructor
  · unfold IsHermitian
    rw [conjTranspose_smul, (hDelta_isHermitian Δ s).eq]
    congr 1
    simp [Complex.conj_ofReal]
  · rw [halfGap2_smul _ (inv_pos.mpr hr), halfGap2_hDelta, inv_mul_cancel₀ hr.ne']

end T1aux


open AdiabaticQPE T1aux in
theorem solution (q : ℝ) (hq : 1 < q) (F : ℝ → ℝ) (hF : IsDCClock q F) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ ν : ℝ, 0 < ν → ν ≤ 1 / 2 → ∀ Δ : ℝ, ν < |Δ| → |Δ| ≤ 1 →
      ∀ A : ℝ, 1 ≤ A → ∀ V : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
        IsPropagator (fun t => hDelta Δ (rcSchedule ν F A t)) V (Tstage ν A) →
        specNorm ((1 - groundProj2 (hDelta Δ 1)) * V (Tstage ν A) * groundProj2 (hDelta Δ 0)) ≤
          C * Real.exp (-(c * A / Real.log (Real.exp 1 + A) ^ q)) := by
  obtain ⟨C₀, R₀, hC₀, hR₀, hL4⟩ := AdiabaticQPE.lemma_4 q hq F hF
  obtain ⟨C, c, hC, hc, hT3⟩ := AdiabaticQPE.theorem_3 q hq C₀ R₀ hC₀ hR₀
  refine ⟨C, c, hC, hc, ?_⟩
  intro ν hν hν2 Δ hΔ1 hΔ2 A hA V hV
  have hd : 0 < |Δ| := lt_trans hν hΔ1
  obtain ⟨hsmooth, hbounds⟩ := hL4 ν hν hν2 Δ hΔ1.le hΔ2
  have hZ : 0 < gapTimeEnd ν F Δ := gapTime_one_pos hF hν hd
  have hU := reparam_isPropagator hF hν hd (by linarith) V hV
  have h3 := hT3 (gapTimeEnd ν F Δ) hZ (normComparator ν F Δ) hsmooth
    (fun z _ => normComparator_herm_gap hd z)
    (fun n hn => ⟨(hbounds n hn).2.2.1, (hbounds n hn).2.2.2⟩)
    (fun n hn => ⟨(hbounds n hn).1, (hbounds n hn).2.1⟩) A hA _ hU
  -- identify the endpoints
  set g := gapTime ν F |Δ| with hg
  have hmono : StrictMonoOn g (Set.Icc 0 1) := gapTime_strictMonoOn hF hν hd
  have hg0 : g 0 = 0 := gapTime_zero hF hν hd
  have hinv0 : invOnUnit g 0 = 0 := by
    have := inv_eq g hmono ⟨le_rfl, zero_le_one⟩; rwa [hg0] at this
  have hinv1 : invOnUnit g (gapTimeEnd ν F Δ) = 1 := inv_eq g hmono ⟨zero_le_one, le_rfl⟩
  have hK0 : groundProj2 (normComparator ν F Δ 0) = groundProj2 (hDelta Δ 0) := by
    have hK : normComparator ν F Δ 0 =
        (((rGap |Δ| (schedX ν F (invOnUnit g 0)))⁻¹ : ℝ) : ℂ) •
          hDelta Δ (schedX ν F (invOnUnit g 0)) := rfl
    rw [hK, groundProj2_smul _ (inv_pos.mpr (rGap_pos hd _)), hinv0, sched_zero hF hν]
  have hK1 : groundProj2 (normComparator ν F Δ (gapTimeEnd ν F Δ)) =
      groundProj2 (hDelta Δ 1) := by
    have hK : normComparator ν F Δ (gapTimeEnd ν F Δ) =
        (((rGap |Δ| (schedX ν F (invOnUnit g (gapTimeEnd ν F Δ))))⁻¹ : ℝ) : ℂ) •
          hDelta Δ (schedX ν F (invOnUnit g (gapTimeEnd ν F Δ))) := rfl
    rw [hK, groundProj2_smul _ (inv_pos.mpr (rGap_pos hd _)), hinv1, sched_one hF hν]
  rw [hK0, hK1] at h3
  have hVZ : V (Tstage ν A * invOnUnit g (gapTimeEnd ν F Δ)) = V (Tstage ν A) := by
    rw [hinv1, mul_one]
  rw [hVZ] at h3
  exact h3
