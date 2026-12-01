-- Prove2me | solution 1 for OpenProblems.QEDE075.claim
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-12-01T04:06:34.012303+00:00
-- url     : https://prove2.me/submissions/4c9217a5-a781-444a-98be-edcd050236a0

import Definitions.hex_ac.hex_23.Def_QED_E075

namespace OpenProblems.QEDE075

lemma wind_circle_velocity_bounds (c q r : ℝ)
    (hc : -1 ≤ c) (hc' : c ≤ 1) (hq : -1 ≤ q) (hq' : q ≤ 1)
    (hcircle : c^2 + q^2 = 1) (hr : 0 ≤ r) (hrb : r ≤ 1 + (99/100:ℝ)*c) :
    r*c ≤ 2 ∧ -(r*c) ≤ 13/50 ∧ -(r*c)-2*(r*q) ≤ 9/4 ∧
      r*c-2*(r*q) ≤ 39/10 ∧ 2*(r*c)-r*q ≤ 9/2 ∧ r*q ≤ 2 := by
  have hr₂ : r ≤ 2 := by linarith
  have hcauchy (v : ℝ) (hv : v^2 ≤ 5) : v ≤ 9/4 := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < v+9/4 by linarith)]
  have hs : -q ≤ 1-c^2/2 := by nlinarith [sq_nonneg (1+q)]
  have hs₄ : -q ≤ 1-c^2/2-c^4/8 := by
    have hh := mul_nonneg (show 0 ≤ 1+q-c^2/2 by linarith)
      (show 0 ≤ 1+q+c^2/2 by nlinarith [sq_nonneg c])
    nlinarith
  refine ⟨le_trans (mul_le_of_le_one_right hr hc') hr₂, ?_, ?_, ?_, ?_,
    le_trans (mul_le_of_le_one_right hr hq') hr₂⟩
  · rcases le_total 0 c with h | h
    · nlinarith [mul_nonneg hr h]
    · have hrc := mul_le_mul_of_nonpos_right hrb h
      nlinarith [sq_nonneg (99*c+50)]
  · suffices r*(-c-2*q) ≤ 9/4 by linarith
    rcases le_total (-c-2*q) 0 with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos hr h).trans (by norm_num)
    rcases le_total c 0 with hc₀ | hc₀
    · have hr₁ : r ≤ 1 := by linarith
      have hh := hcauchy (-c-2*q) (by nlinarith [sq_nonneg (2*c-q)])
      calc
        r*(-c-2*q) ≤ 1*(-c-2*q) := mul_le_mul_of_nonneg_right hr₁ h
        _ ≤ 9/4 := by simpa using hh
    · have hrc : r ≤ 1+c := by linarith
      have hcap := mul_le_mul_of_nonneg_left
        (show -c-2*q ≤ 2-c-c^2 by linarith) (show 0 ≤ 1+c by linarith)
      have htop : (1+c)*(2-c-c^2) ≤ 9/4 := by
        nlinarith [sq_nonneg (2*c-1/2), pow_nonneg hc₀ 3]
      exact (mul_le_mul_of_nonneg_right hrc h).trans (hcap.trans htop)
  · suffices r*(c-2*q) ≤ 39/10 by linarith
    rcases le_total (c-2*q) 0 with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos hr h).trans (by norm_num)
    rcases le_total c 0 with hc₀ | hc₀
    · have hr₁ : r ≤ 1 := by linarith
      calc
        r*(c-2*q) ≤ 1*(c-2*q) := mul_le_mul_of_nonneg_right hr₁ h
        _ ≤ 39/10 := by linarith
    · have hrc : r ≤ 1+c := by linarith
      apply (mul_le_mul_of_nonneg_right hrc h).trans
      by_cases hsmall : c ≤ 4/5
      · have hcap := mul_le_mul_of_nonneg_left
          (show c-2*q ≤ 2+c-c^2 by linarith) (show 0 ≤ 1+c by linarith)
        have hprod := mul_nonneg (sub_nonneg.mpr hsmall)
          (show 0 ≤ 3-(c^2+c*(4/5)+(4/5)^2) by
            nlinarith [mul_nonneg hc₀ (sub_nonneg.mpr hsmall)])
        exact hcap.trans (by nlinarith)
      · have hcap := mul_le_mul_of_nonneg_left
          (show c-2*q ≤ 2+c-c^2-c^4/4 by linarith) (show 0 ≤ 1+c by linarith)
        have hprod := mul_nonneg (sq_nonneg (1-c)) (show 0 ≤ c+2 by linarith)
        have hpow : (4/5:ℝ)^4 ≤ c^4 := by gcongr <;> exact le_of_not_ge hsmall
        have hgain := mul_nonneg (show 0 ≤ c^4 by positivity) hc₀
        exact hcap.trans (by nlinarith)
  · suffices r*(2*c-q) ≤ 9/2 by linarith
    rcases le_total (2*c-q) 0 with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos hr h).trans (by norm_num)
    have hh := hcauchy (2*c-q) (by nlinarith [sq_nonneg (c+2*q)])
    calc
      r*(2*c-q) ≤ 2*(2*c-q) := mul_le_mul_of_nonneg_right hr₂ h
      _ ≤ 9/2 := by linarith

end OpenProblems.QEDE075

namespace OpenProblems.QEDE075

noncomputable def windLo (s : ℝ) (i : Fin 4) : ℝ :=
  match i.val with
  | 0 => (max ((-13/50)*s) (max ((-9/4)*s + -6000) (-3000000000)))
  | 1 => (max (-1*s + 150000) (max ((-39/40)*s + 75000) (max ((-9/10)*s + 120000) (-3200000))))
  | 2 => (max ((-13/50)*s) (max ((-1/4)*s + (20000000/3)) (max ((-39/70)*s + (60000000/7)) (max ((-9/4)*s + 15000000) (-3000000000)))))
  | _ => (max ((-9/8)*s + 1500000000) (max ((-39/20)*s + -1500000000) (max ((-9/2)*s + -6000000000) (-12030000000))))

noncomputable def windHi (s : ℝ) (i : Fin 4) : ℝ :=
  match i.val with
  | 0 => (min (2*s) (min ((39/10)*s + 6000) (min ((9/4)*s + 1500) (min (294000) (7500750)))))
  | 1 => (min ((13/100)*s + 150000) (min (2*s) (min (3000) (1500150000))))
  | 2 => (min (2*s) (min ((1/2)*s + 7500000) (min (7500750) (6700000))))
  | _ => (min (2*s) (min (3000) (1500150000)))

def windOK (s : ℝ) (i : Fin 4) : Prop :=
  match i.val with
  | 0 => (0 ≤ 2*s + -3000)
  | 1 => (0 ≤ (9/4)*s + 300000)
  | 2 => True
  | _ => (0 ≤ 2*s + 3000000000) ∧ (0 ≤ (13/50)*s + -3000000000)

noncomputable def windWidth (s : ℝ) (i : Fin 4) : ℝ := by
  classical
  exact if windOK s i then max 0 (windHi s i - windLo s i) else 0

lemma windWidth_le {s : ℝ} {i : Fin 4} {l u b : ℝ}
    (hl : l ≤ windLo s i) (hu : windHi s i ≤ u)
    (hb : 0 ≤ b) (hlu : u-l ≤ b) : windWidth s i ≤ b := by
  classical
  unfold windWidth
  split
  · exact max_le hb (by linarith)
  · exact hb

noncomputable def windCost (s : ℝ) : ℝ :=
  windWidth s 0 + (2236068/1000000)*windWidth s 1 +
    (4123106/1000000)*windWidth s 2 + windWidth s 3

private lemma wind_cost_phase_0 (s : ℝ) (hLower₀ : 1500 ≤ s) (hUpper0 : s < 147000) :
    windCost s ≤ (51/20)*s := by
  have hw0 : windWidth s 0 ≤ (2*s) - ((-13/50)*s) := by
    apply windWidth_le (l := (-13/50)*s) (u := 2*s)
    · simp [windLo, le_max_iff]
    · simp [windHi, min_le_iff]
    · linarith only [hLower₀, hUpper0]
    · exact le_rfl
  have hw1 : windWidth s 1 ≤ 0 := by
    apply windWidth_le (l := -1*s + 150000) (u := 3000)
    · simp [windLo, le_max_iff]
    · simp [windHi, min_le_iff]
    · exact le_rfl
    · linarith only [hLower₀, hUpper0]
  have hw2 : windWidth s 2 ≤ 0 := by
    apply windWidth_le (l := (-9/4)*s + 15000000) (u := 2*s)
    · simp [windLo, le_max_iff]
    · simp [windHi, min_le_iff]
    · exact le_rfl
    · linarith only [hLower₀, hUpper0]
  have hw3 : windWidth s 3 ≤ 0 := by
    have hn : ¬ windOK s 3 := by
      intro hf
      have ht : 0 ≤ (13/50)*s + -3000000000 := hf.2
      linarith only [ht, hLower₀, hUpper0]
    simp [windWidth, hn]
  unfold windCost
  linarith only [hw0, hw1, hw2, hw3, hLower₀, hUpper0]

private lemma wind_cost_phase_1 (s : ℝ) (hLower1 : 147000 ≤ s) (hUpper1 : s < 300000) :
    windCost s ≤ (51/20)*s := by
  have hw0 : windWidth s 0 ≤ (294000) - ((-13/50)*s) := by
    apply windWidth_le (l := (-13/50)*s) (u := 294000)
    · simp [windLo, le_max_iff]
    · simp [windHi, min_le_iff]
    · linarith only [hLower1, hUpper1]
    · exact le_rfl
  have hw1 : windWidth s 1 ≤ (3000) - (-1*s + 150000) := by
    apply windWidth_le (l := -1*s + 150000) (u := 3000)
    · simp [windLo, le_max_iff]
    · simp [windHi, min_le_iff]
    · linarith only [hLower1, hUpper1]
    · exact le_rfl
  have hw2 : windWidth s 2 ≤ 0 := by
    apply windWidth_le (l := (-9/4)*s + 15000000) (u := 2*s)
    · simp [windLo, le_max_iff]
    · simp [windHi, min_le_iff]
    · exact le_rfl
    · linarith only [hLower1, hUpper1]
  have hw3 : windWidth s 3 ≤ 0 := by
    have hn : ¬ windOK s 3 := by
      intro hf
      have ht : 0 ≤ (13/50)*s + -3000000000 := hf.2
      linarith only [ht, hLower1, hUpper1]
    simp [windWidth, hn]
  unfold windCost
  linarith only [hw0, hw1, hw2, hw3, hLower1, hUpper1]

private lemma wind_cost_phase_2 (s : ℝ) (hLower2 : 300000 ≤ s) (hUpper2 : s < 3350000) :
    windCost s ≤ (51/20)*s := by
  have hw0 : windWidth s 0 ≤ (294000) - ((-13/50)*s) := by
    apply windWidth_le (l := (-13/50)*s) (u := 294000)
    · simp [windLo, le_max_iff]
    · simp [windHi, min_le_iff]
    · linarith only [hLower2, hUpper2]
    · exact le_rfl
  have hw1 : windWidth s 1 ≤ (3000) - ((-9/10)*s + 120000) := by
    apply windWidth_le (l := (-9/10)*s + 120000) (u := 3000)
    · simp [windLo, le_max_iff]
    · simp [windHi, min_le_iff]
    · linarith only [hLower2, hUpper2]
    · exact le_rfl
  have hw2 : windWidth s 2 ≤ 0 := by
    apply windWidth_le (l := (-9/4)*s + 15000000) (u := 2*s)
    · simp [windLo, le_max_iff]
    · simp [windHi, min_le_iff]
    · exact le_rfl
    · linarith only [hLower2, hUpper2]
  have hw3 : windWidth s 3 ≤ 0 := by
    have hn : ¬ windOK s 3 := by
      intro hf
      have ht : 0 ≤ (13/50)*s + -3000000000 := hf.2
      linarith only [ht, hLower2, hUpper2]
    simp [windWidth, hn]
  unfold windCost
  linarith only [hw0, hw1, hw2, hw3, hLower2, hUpper2]

private lemma wind_cost_phase_3 (s : ℝ) (hLower3 : 3350000 ≤ s) (hUpper3 : s < (33200000/9)) :
    windCost s ≤ (51/20)*s := by
  have hw0 : windWidth s 0 ≤ (294000) - ((-13/50)*s) := by
    apply windWidth_le (l := (-13/50)*s) (u := 294000)
    · simp [windLo, le_max_iff]
    · simp [windHi, min_le_iff]
    · linarith only [hLower3, hUpper3]
    · exact le_rfl
  have hw1 : windWidth s 1 ≤ (3000) - ((-9/10)*s + 120000) := by
    apply windWidth_le (l := (-9/10)*s + 120000) (u := 3000)
    · simp [windLo, le_max_iff]
    · simp [windHi, min_le_iff]
    · linarith only [hLower3, hUpper3]
    · exact le_rfl
  have hw2 : windWidth s 2 ≤ 0 := by
    apply windWidth_le (l := (-9/4)*s + 15000000) (u := 6700000)
    · simp [windLo, le_max_iff]
    · simp [windHi, min_le_iff]
    · exact le_rfl
    · linarith only [hLower3, hUpper3]
  have hw3 : windWidth s 3 ≤ 0 := by
    have hn : ¬ windOK s 3 := by
      intro hf
      have ht : 0 ≤ (13/50)*s + -3000000000 := hf.2
      linarith only [ht, hLower3, hUpper3]
    simp [windWidth, hn]
  unfold windCost
  linarith only [hw0, hw1, hw2, hw3, hLower3, hUpper3]

private lemma wind_cost_phase_4 (s : ℝ) (hLower4 : (33200000/9) ≤ s) (hUpper4 : s < (300000000/79)) :
    windCost s ≤ (51/20)*s := by
  have hw0 : windWidth s 0 ≤ (294000) - ((-13/50)*s) := by
    apply windWidth_le (l := (-13/50)*s) (u := 294000)
    · simp [windLo, le_max_iff]
    · simp [windHi, min_le_iff]
    · linarith only [hLower4, hUpper4]
    · exact le_rfl
  have hw1 : windWidth s 1 ≤ (3000) - (-3200000) := by
    apply windWidth_le (l := -3200000) (u := 3000)
    · simp [windLo, le_max_iff]
    · simp [windHi, min_le_iff]
    · linarith only [hLower4, hUpper4]
    · exact le_rfl
  have hw2 : windWidth s 2 ≤ (6700000) - ((-9/4)*s + 15000000) := by
    apply windWidth_le (l := (-9/4)*s + 15000000) (u := 6700000)
    · simp [windLo, le_max_iff]
    · simp [windHi, min_le_iff]
    · linarith only [hLower4, hUpper4]
    · exact le_rfl
  have hw3 : windWidth s 3 ≤ 0 := by
    have hn : ¬ windOK s 3 := by
      intro hf
      have ht : 0 ≤ (13/50)*s + -3000000000 := hf.2
      linarith only [ht, hLower4, hUpper4]
    simp [windWidth, hn]
  unfold windCost
  linarith only [hw0, hw1, hw2, hw3, hLower4, hUpper4]

private lemma wind_cost_phase_5 (s : ℝ) (hLower5 : (300000000/79) ≤ s) (hUpper5 : s < (800000000/129)) :
    windCost s ≤ (51/20)*s := by
  have hw0 : windWidth s 0 ≤ (294000) - ((-13/50)*s) := by
    apply windWidth_le (l := (-13/50)*s) (u := 294000)
    · simp [windLo, le_max_iff]
    · simp [windHi, min_le_iff]
    · linarith only [hLower5, hUpper5]
    · exact le_rfl
  have hw1 : windWidth s 1 ≤ (3000) - (-3200000) := by
    apply windWidth_le (l := -3200000) (u := 3000)
    · simp [windLo, le_max_iff]
    · simp [windHi, min_le_iff]
    · linarith only [hLower5, hUpper5]
    · exact le_rfl
  have hw2 : windWidth s 2 ≤ (6700000) - ((-39/70)*s + (60000000/7)) := by
    apply windWidth_le (l := (-39/70)*s + (60000000/7)) (u := 6700000)
    · simp [windLo, le_max_iff]
    · simp [windHi, min_le_iff]
    · linarith only [hLower5, hUpper5]
    · exact le_rfl
  have hw3 : windWidth s 3 ≤ 0 := by
    have hn : ¬ windOK s 3 := by
      intro hf
      have ht : 0 ≤ (13/50)*s + -3000000000 := hf.2
      linarith only [ht, hLower5, hUpper5]
    simp [windWidth, hn]
  unfold windCost
  linarith only [hw0, hw1, hw2, hw3, hLower5, hUpper5]

private lemma wind_cost_phase_6 (s : ℝ) (hLower6 : (800000000/129) ≤ s) (hUpper6 : s < (150000000000/13)) :
    windCost s ≤ (51/20)*s := by
  have hw0 : windWidth s 0 ≤ (294000) - ((-13/50)*s) := by
    apply windWidth_le (l := (-13/50)*s) (u := 294000)
    · simp [windLo, le_max_iff]
    · simp [windHi, min_le_iff]
    · linarith only [hLower6, hUpper6]
    · exact le_rfl
  have hw1 : windWidth s 1 ≤ (3000) - (-3200000) := by
    apply windWidth_le (l := -3200000) (u := 3000)
    · simp [windLo, le_max_iff]
    · simp [windHi, min_le_iff]
    · linarith only [hLower6, hUpper6]
    · exact le_rfl
  have hw2 : windWidth s 2 ≤ (6700000) - ((-1/4)*s + (20000000/3)) := by
    apply windWidth_le (l := (-1/4)*s + (20000000/3)) (u := 6700000)
    · simp [windLo, le_max_iff]
    · simp [windHi, min_le_iff]
    · linarith only [hLower6, hUpper6]
    · exact le_rfl
  have hw3 : windWidth s 3 ≤ 0 := by
    have hn : ¬ windOK s 3 := by
      intro hf
      have ht : 0 ≤ (13/50)*s + -3000000000 := hf.2
      linarith only [ht, hLower6, hUpper6]
    simp [windWidth, hn]
  unfold windCost
  linarith only [hw0, hw1, hw2, hw3, hLower6, hUpper6]

private lemma wind_cost_phase_7 (s : ℝ) (hLower7 : (150000000000/13) ≤ s) (hUpper7 : s < (36080000000/3)) :
    windCost s ≤ (51/20)*s := by
  have hw0 : windWidth s 0 ≤ (294000) - (-3000000000) := by
    apply windWidth_le (l := -3000000000) (u := 294000)
    · simp [windLo, le_max_iff]
    · simp [windHi, min_le_iff]
    · linarith only [hLower7, hUpper7]
    · exact le_rfl
  have hw1 : windWidth s 1 ≤ (3000) - (-3200000) := by
    apply windWidth_le (l := -3200000) (u := 3000)
    · simp [windLo, le_max_iff]
    · simp [windHi, min_le_iff]
    · linarith only [hLower7, hUpper7]
    · exact le_rfl
  have hw2 : windWidth s 2 ≤ (6700000) - ((-1/4)*s + (20000000/3)) := by
    apply windWidth_le (l := (-1/4)*s + (20000000/3)) (u := 6700000)
    · simp [windLo, le_max_iff]
    · simp [windHi, min_le_iff]
    · linarith only [hLower7, hUpper7]
    · exact le_rfl
  have hw3 : windWidth s 3 ≤ (3000) - ((-9/8)*s + 1500000000) := by
    apply windWidth_le (l := (-9/8)*s + 1500000000) (u := 3000)
    · simp [windLo, le_max_iff]
    · simp [windHi, min_le_iff]
    · linarith only [hLower7, hUpper7]
    · exact le_rfl
  unfold windCost
  linarith only [hw0, hw1, hw2, hw3, hLower7, hUpper7]

private lemma wind_cost_phase_8 (s : ℝ) (hLower8 : (36080000000/3) ≤ s) :
    windCost s ≤ (51/20)*s := by
  have hw0 : windWidth s 0 ≤ (294000) - (-3000000000) := by
    apply windWidth_le (l := -3000000000) (u := 294000)
    · simp [windLo, le_max_iff]
    · simp [windHi, min_le_iff]
    · linarith only [hLower8]
    · exact le_rfl
  have hw1 : windWidth s 1 ≤ (3000) - (-3200000) := by
    apply windWidth_le (l := -3200000) (u := 3000)
    · simp [windLo, le_max_iff]
    · simp [windHi, min_le_iff]
    · linarith only [hLower8]
    · exact le_rfl
  have hw2 : windWidth s 2 ≤ (6700000) - (-3000000000) := by
    apply windWidth_le (l := -3000000000) (u := 6700000)
    · simp [windLo, le_max_iff]
    · simp [windHi, min_le_iff]
    · linarith only [hLower8]
    · exact le_rfl
  have hw3 : windWidth s 3 ≤ (3000) - (-12030000000) := by
    apply windWidth_le (l := -12030000000) (u := 3000)
    · simp [windLo, le_max_iff]
    · simp [windHi, min_le_iff]
    · linarith only [hLower8]
    · exact le_rfl
  unfold windCost
  linarith only [hw0, hw1, hw2, hw3, hLower8]

lemma wind_cost_bound (s : ℝ) (hLower₀ : 1500 ≤ s) :
    windCost s ≤ (51/20)*s := by
  by_cases hUpper0 : s < 147000
  · exact wind_cost_phase_0 s hLower₀ hUpper0
  · have hLower1 : 147000 ≤ s := le_of_not_gt hUpper0
    by_cases hUpper1 : s < 300000
    · exact wind_cost_phase_1 s hLower1 hUpper1
    · have hLower2 : 300000 ≤ s := le_of_not_gt hUpper1
      by_cases hUpper2 : s < 3350000
      · exact wind_cost_phase_2 s hLower2 hUpper2
      · have hLower3 : 3350000 ≤ s := le_of_not_gt hUpper2
        by_cases hUpper3 : s < (33200000/9)
        · exact wind_cost_phase_3 s hLower3 hUpper3
        · have hLower4 : (33200000/9) ≤ s := le_of_not_gt hUpper3
          by_cases hUpper4 : s < (300000000/79)
          · exact wind_cost_phase_4 s hLower4 hUpper4
          · have hLower5 : (300000000/79) ≤ s := le_of_not_gt hUpper4
            by_cases hUpper5 : s < (800000000/129)
            · exact wind_cost_phase_5 s hLower5 hUpper5
            · have hLower6 : (800000000/129) ≤ s := le_of_not_gt hUpper5
              by_cases hUpper6 : s < (150000000000/13)
              · exact wind_cost_phase_6 s hLower6 hUpper6
              · have hLower7 : (150000000000/13) ≤ s := le_of_not_gt hUpper6
                by_cases hUpper7 : s < (36080000000/3)
                · exact wind_cost_phase_7 s hLower7 hUpper7
                · have hLower8 : (36080000000/3) ≤ s := le_of_not_gt hUpper7
                  exact wind_cost_phase_8 s hLower8

end OpenProblems.QEDE075

namespace OpenProblems.QEDE075

open MeasureTheory Set intervalIntegral

noncomputable def windScore (a b : ℝ) : ℂ →L[ℝ] ℝ :=
  a • Complex.reCLM + b • Complex.imCLM

@[simp] lemma windScore_apply (a b : ℝ) (z : ℂ) :
    windScore a b z = a*z.re + b*z.im := rfl

lemma windBounds {z : ℂ} (hz : z ∈ Fset (99/100)) :
    z.re ≤ 2 ∧ -z.re ≤ 13/50 ∧ -z.re-2*z.im ≤ 9/4 ∧
      z.re-2*z.im ≤ 39/10 ∧ 2*z.re-z.im ≤ 9/2 ∧ z.im ≤ 2 := by
  let V := {z : ℂ | z.re ≤ 2 ∧ -z.re ≤ 13/50 ∧ -z.re-2*z.im ≤ 9/4 ∧
     z.re-2*z.im ≤ 39/10 ∧ 2*z.re-z.im ≤ 9/2 ∧ z.im ≤ 2}
  change z ∈ V
  have hc : Convex ℝ V := by
    intro x hx y hy a b ha hb hab
    change x.re ≤ 2 ∧ -x.re ≤ 13/50 ∧ -x.re-2*x.im ≤ 9/4 ∧
      x.re-2*x.im ≤ 39/10 ∧ 2*x.re-x.im ≤ 9/2 ∧ x.im ≤ 2 at hx
    change y.re ≤ 2 ∧ -y.re ≤ 13/50 ∧ -y.re-2*y.im ≤ 9/4 ∧
      y.re-2*y.im ≤ 39/10 ∧ 2*y.re-y.im ≤ 9/2 ∧ y.im ≤ 2 at hy
    rcases hx with ⟨hx₁,hx₂,hx₃,hx₄,hx₅,hx₆⟩
    rcases hy with ⟨hy₁,hy₂,hy₃,hy₄,hy₅,hy₆⟩
    change (a • x + b • y).re ≤ 2 ∧ -(a • x + b • y).re ≤ 13/50 ∧
      -(a • x + b • y).re-2*(a • x + b • y).im ≤ 9/4 ∧
      (a • x + b • y).re-2*(a • x + b • y).im ≤ 39/10 ∧
      2*(a • x + b • y).re-(a • x + b • y).im ≤ 9/2 ∧
      (a • x + b • y).im ≤ 2
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero,zero_add]
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left hx₁ ha, mul_le_mul_of_nonneg_left hy₁ hb]
    · nlinarith [mul_le_mul_of_nonneg_left hx₂ ha, mul_le_mul_of_nonneg_left hy₂ hb]
    · nlinarith [mul_le_mul_of_nonneg_left hx₃ ha, mul_le_mul_of_nonneg_left hy₃ hb]
    · nlinarith [mul_le_mul_of_nonneg_left hx₄ ha, mul_le_mul_of_nonneg_left hy₄ hb]
    · nlinarith [mul_le_mul_of_nonneg_left hx₅ ha, mul_le_mul_of_nonneg_left hy₅ hb]
    · nlinarith [mul_le_mul_of_nonneg_left hx₆ ha, mul_le_mul_of_nonneg_left hy₆ hb]
  apply convexHull_min _ hc hz
  rintro w ⟨r,θ,hr,hrb,rfl⟩
  have h := wind_circle_velocity_bounds (Real.cos θ) (Real.sin θ) r
    (Real.neg_one_le_cos θ) (Real.cos_le_one θ) (Real.neg_one_le_sin θ)
    (Real.sin_le_one θ) (by nlinarith [Real.sin_sq_add_cos_sq θ]) hr hrb
  simpa only [V, mem_setOf_eq, Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,add_zero,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im] using h

noncomputable def windRange (s : ℝ) : Set ℂ :=
  {z | z.re ≤ 2*s ∧ -z.re ≤ (13/50)*s ∧ -z.re-2*z.im ≤ (9/4)*s ∧
    z.re-2*z.im ≤ (39/10)*s ∧ 2*z.re-z.im ≤ (9/2)*s ∧ z.im ≤ 2*s}

lemma windRange_mono {s t : ℝ} (h : s ≤ t) : windRange s ⊆ windRange t := by
  rintro z ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

lemma wind_linear_path (x : ℝ → ℂ) {K : NNReal} (hx : LipschitzWith K x)
    {t a b v : ℝ} (ht : 0 ≤ t) (hinit : windScore a b (x 0) ≤ 10*v)
    (hpath : ∀ᵐ s ∂volume, s ∈ Icc 0 t → ∀ w : ℂ, HasDerivAt x w s →
      w ∈ Fset (99/100))
    (hbound : ∀ w ∈ Fset (99/100), windScore a b w ≤ v) :
    windScore a b (x t) ≤ v*(10+t) := by
  let f : ℝ → ℝ := windScore a b ∘ x
  have hf := (windScore a b).lipschitz.comp hx
  have ha : AbsolutelyContinuousOnInterval f 0 t :=
    hf.lipschitzOnWith.absolutelyContinuousOnInterval
  have hb : deriv f ≤ᵐ[volume.restrict (Icc 0 t)] fun _ => v := by
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [hpath,hx.ae_differentiableAt (μ:=volume)] with s hdir hs hs'
    have hder := (windScore a b).hasFDerivAt.comp_hasDerivAt s hs.hasDerivAt
    change HasDerivAt f (windScore a b (deriv x s)) s at hder
    rw [hder.deriv]
    exact hbound _ (hdir hs' _ hs.hasDerivAt)
  have hc := integral_mono_ae_restrict ht ha.intervalIntegrable_deriv
    (intervalIntegrable_const (c:=v)) hb
  rw [ha.integral_deriv_eq_sub, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hc
  change windScore a b (x t) - windScore a b (x 0) ≤ t*v at hc
  nlinarith

lemma wind_reached_range (x : ℝ → ℂ) {K : NNReal} (hx : LipschitzWith K x)
    (hzero : ‖x 0‖ < 1) {t : ℝ} (ht : 0 ≤ t)
    (hpath : ∀ᵐ s ∂volume, s ∈ Icc 0 t → ∀ w : ℂ, HasDerivAt x w s →
      w ∈ Fset (99/100)) : x t ∈ windRange (10+t) := by
  have hre := Complex.abs_re_le_norm (x 0)
  have him := Complex.abs_im_le_norm (x 0)
  have hright := le_abs_self (x 0).re
  have hleft := neg_le_abs (x 0).re
  have hup := le_abs_self (x 0).im
  have hdown := neg_le_abs (x 0).im
  have aux (a b v : ℝ) (hinit : a*(x 0).re+b*(x 0).im ≤ 10*v)
      (hvel : ∀ z ∈ Fset (99/100), a*z.re+b*z.im ≤ v) :
      a*(x t).re+b*(x t).im ≤ v*(10+t) :=
    wind_linear_path x hx ht hinit hpath hvel
  change (x t).re ≤ 2*(10+t) ∧ -(x t).re ≤ (13/50)*(10+t) ∧
    -(x t).re-2*(x t).im ≤ (9/4)*(10+t) ∧
    (x t).re-2*(x t).im ≤ (39/10)*(10+t) ∧
    2*(x t).re-(x t).im ≤ (9/2)*(10+t) ∧ (x t).im ≤ 2*(10+t)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa using aux 1 0 2 (by linarith) (fun z hz => by simpa using (windBounds hz).1)
  · simpa using aux (-1) 0 (13/50) (by linarith)
      (fun z hz => by simpa using (windBounds hz).2.1)
  · convert aux (-1) (-2) (9/4) (by linarith)
      (fun z hz => by linarith [(windBounds hz).2.2.1]) using 1 <;> ring
  · convert aux 1 (-2) (39/10) (by linarith)
      (fun z hz => by linarith [(windBounds hz).2.2.2.1]) using 1 <;> ring
  · convert aux 2 (-1) (9/2) (by linarith)
      (fun z hz => by linarith [(windBounds hz).2.2.2.2.1]) using 1 <;> ring
  · simpa using aux 0 1 2 (by linarith)
      (fun z hz => by simpa using (windBounds hz).2.2.2.2.2)

end OpenProblems.QEDE075

namespace OpenProblems.QEDE075

open MeasureTheory Set

def windFence (z : ℂ) : Prop :=
  z.im ≤ 3000 ∧ z.re+2*z.im ≤ 300000 ∧
    4*z.re-z.im ≤ 30000000 ∧ -z.re ≤ 3000000000

def windOn (i : Fin 4) (z : ℂ) : Prop :=
  match i.val with
  | 0 => z.im = 3000
  | 1 => z.re+2*z.im = 300000
  | 2 => 4*z.re-z.im = 30000000
  | _ => -z.re = 3000000000

def windFace (s : ℝ) (i : Fin 4) : Set ℂ :=
  {z | z ∈ windRange s ∧ windFence z ∧ windOn i z}

noncomputable def windBase (i : Fin 4) : ℂ :=
  match i.val with
  | 0 => ⟨0,3000⟩
  | 1 => ⟨300000,0⟩
  | 2 => ⟨0,-30000000⟩
  | _ => ⟨-3000000000,0⟩

noncomputable def windDirection (i : Fin 4) : ℂ :=
  match i.val with
  | 0 => ⟨1,0⟩
  | 1 => ⟨-2,1⟩
  | 2 => ⟨1,4⟩
  | _ => ⟨0,1⟩

noncomputable def windLine (i : Fin 4) (r : ℝ) : ℂ :=
  windBase i + r • windDirection i

lemma wind_on_param {i : Fin 4} {z : ℂ} (hz : windOn i z) :
    ∃ r : ℝ, windLine i r = z := by
  fin_cases i
  · refine ⟨z.re,Complex.ext ?_ ?_⟩ <;> norm_num [windLine,windBase,windDirection]
    exact hz.symm
  · refine ⟨z.im,Complex.ext ?_ ?_⟩ <;> norm_num [windLine,windBase,windDirection]
    change z.re+2*z.im = 300000 at hz
    linarith
  · refine ⟨z.re,Complex.ext ?_ ?_⟩ <;> norm_num [windLine,windBase,windDirection]
    change 4*z.re-z.im = 30000000 at hz
    linarith
  · refine ⟨z.im,Complex.ext ?_ ?_⟩ <;> norm_num [windLine,windBase,windDirection]
    change -z.re = 3000000000 at hz
    linarith

lemma wind_param_limits (s q : ℝ) (i : Fin 4) :
    windLine i q ∈ windFace s i ↔ windOK s i ∧ q ∈ Icc (windLo s i) (windHi s i) := by
  fin_cases i <;>
    simp [windFace,windRange,windFence,windOn,windLine,windBase,windDirection,
      windOK,windLo,windHi,max_le_iff,le_min_iff] <;> grind

lemma wind_face_image (s : ℝ) (i : Fin 4) (h : windOK s i) :
    windFace s i = windLine i '' Icc (windLo s i) (windHi s i) := by
  ext z
  constructor
  · intro hz
    obtain ⟨r,rfl⟩ := wind_on_param hz.2.2
    exact ⟨r,((wind_param_limits s r i).mp hz).2,rfl⟩
  · rintro ⟨r,hr,rfl⟩
    exact (wind_param_limits s r i).mpr ⟨h,hr⟩

lemma wind_face_infeasible (s : ℝ) (i : Fin 4) (h : ¬ windOK s i) :
    windFace s i = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨r,rfl⟩ := wind_on_param hz.2.2
  exact h ((wind_param_limits s r i).mp hz).1

lemma wind_face_early (s : ℝ) (hs : s < 1500) (i : Fin 4) :
    windFace s i = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro z ⟨⟨h₁,h₂,h₃,h₄,h₅,h₆⟩,_,he⟩
  fin_cases i <;> norm_num [windOn] at he
  all_goals linarith

noncomputable def windWeight (i : Fin 4) : NNReal :=
  match i.val with
  | 0 => 1
  | 1 => 2236068/1000000
  | 2 => 4123106/1000000
  | _ => 1

lemma wind_direction_norm (i : Fin 4) : ‖windDirection i‖ ≤ (windWeight i : ℝ) := by
  have hh := Complex.sq_norm (windDirection i)
  by_contra! h
  have hm := mul_pos (sub_pos.mpr h) (show 0 < ‖windDirection i‖+(windWeight i:ℝ) by
    exact add_pos_of_pos_of_nonneg (lt_of_le_of_lt (by positivity) h) (by positivity))
  fin_cases i <;>
    norm_num [windDirection,windWeight,Complex.normSq_apply,NNReal.coe_div] at hh hm ⊢ <;>
    first | nlinarith | rcases hh with hh | hh <;> nlinarith

lemma windLine_lip (i : Fin 4) : LipschitzWith (windWeight i) (windLine i) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro a b
  rw [dist_eq_norm,dist_eq_norm,Real.norm_eq_abs]
  have h : windLine i a - windLine i b = (a-b) • windDirection i := by
    rw [windLine,windLine,sub_smul]
    abel
  rw [h,norm_smul,Real.norm_eq_abs,mul_comm (abs _)]
  exact mul_le_mul_of_nonneg_right (wind_direction_norm i) (abs_nonneg _)

lemma wind_face_measure (s : ℝ) (i : Fin 4) :
    Measure.hausdorffMeasure (1:ℝ) (windFace s i) ≤
      ENNReal.ofReal ((windWeight i:ℝ)*windWidth s i) := by
  classical
  by_cases h : windOK s i
  · rw [wind_face_image s i h]
    have hm := (windLine_lip i).hausdorffMeasure_image_le (by norm_num : (0:ℝ) ≤ 1)
      (Icc (windLo s i) (windHi s i))
    rw [ENNReal.rpow_one,hausdorffMeasure_real,Real.volume_Icc] at hm
    rw [← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_mul (by positivity)] at hm
    apply hm.trans
    apply ENNReal.ofReal_le_ofReal
    unfold windWidth
    rw [if_pos h]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  · rw [wind_face_infeasible s i h,measure_empty]
    exact bot_le

end OpenProblems.QEDE075

namespace OpenProblems.QEDE075

open MeasureTheory Set

def windBarrier (t : ℝ) : Set ℂ :=
  windFace (10+t) 0 ∪ (windFace (10+t) 1 ∪
    (windFace (10+t) 2 ∪ windFace (10+t) 3))

lemma windWidth_nonneg (s : ℝ) (i : Fin 4) : 0 ≤ windWidth s i := by
  classical
  unfold windWidth
  split
  · exact le_max_left _ _
  · exact le_rfl

lemma wind_barrier_measure (t : ℝ) (ht : 0 ≤ t) :
    Measure.hausdorffMeasure (1:ℝ) (windBarrier t) ≤ ENNReal.ofReal ((257/100)*t) := by
  let μ : Measure ℂ := Measure.hausdorffMeasure (1:ℝ)
  let s := 10+t
  change μ (windFace s 0 ∪ (windFace s 1 ∪ (windFace s 2 ∪ windFace s 3))) ≤ _
  by_cases hs : s < 1500
  · rw [wind_face_early s hs 0,wind_face_early s hs 1,
      wind_face_early s hs 2,wind_face_early s hs 3]
    simp
  have hs' : 1500 ≤ s := le_of_not_gt hs
  have hbudget := wind_cost_bound s hs'
  have hc : windCost s ≤ (257/100)*t := by
    have hs0 : s = 10+t := rfl
    linarith
  let A (i : Fin 4) := (windWeight i:ℝ)*windWidth s i
  have hn (i : Fin 4) : 0 ≤ A i := mul_nonneg (by positivity) (windWidth_nonneg s i)
  have h (i : Fin 4) : μ (windFace s i) ≤ ENNReal.ofReal (A i) := wind_face_measure s i
  calc
    _ ≤ ENNReal.ofReal (A 0) +
        (ENNReal.ofReal (A 1) + (ENNReal.ofReal (A 2) + ENNReal.ofReal (A 3))) := by
      exact (measure_union_le _ _).trans (add_le_add (h 0)
        ((measure_union_le _ _).trans (add_le_add (h 1)
          ((measure_union_le _ _).trans (add_le_add (h 2) (h 3))))))
    _ = ENNReal.ofReal (windCost s) := by
      rw [← ENNReal.ofReal_add (hn 2) (hn 3),
        ← ENNReal.ofReal_add (hn 1) (add_nonneg (hn 2) (hn 3)),
        ← ENNReal.ofReal_add (hn 0) (add_nonneg (hn 1) (add_nonneg (hn 2) (hn 3)))]
      congr 1
      norm_num [A,windCost,windWeight,NNReal.coe_div]
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal hc

def WindRectifiable (S : Set ℂ) : Prop :=
  S = ∅ ∨ ∃ c : ℕ → ℝ → ℂ, (∀ m : ℕ, ∃ K : NNReal, LipschitzWith K (c m)) ∧
    S = ⋃ m : ℕ, c m '' Icc (0:ℝ) 1

lemma wind_face_rectifiable (s : ℝ) (i : Fin 4) : WindRectifiable (windFace s i) := by
  by_cases h : windOK s i
  · rw [wind_face_image s i h]
    let lo := windLo s i
    let hi := windHi s i
    change WindRectifiable (windLine i '' Icc lo hi)
    by_cases hlu : lo ≤ hi
    · let f : ℝ → ℝ := fun r => lo + (hi-lo)*r
      have hf : LipschitzWith ⟨hi-lo,sub_nonneg.mpr hlu⟩ f := by
        apply lipschitzWith_iff_dist_le_mul.mpr
        intro a b
        rw [Real.dist_eq,Real.dist_eq]
        change |lo + (hi-lo)*a - (lo + (hi-lo)*b)| ≤ (hi-lo)*|a-b|
        rw [show lo + (hi-lo)*a - (lo + (hi-lo)*b) = (hi-lo)*(a-b) by ring,
          abs_mul,abs_of_nonneg (sub_nonneg.mpr hlu)]
      have hI : f '' Icc (0:ℝ) 1 = Icc lo hi := by
        ext u
        constructor
        · rintro ⟨r,⟨hr₁,hr₂⟩,rfl⟩
          exact ⟨by dsimp [f]; nlinarith [mul_nonneg (sub_nonneg.mpr hlu) hr₁],
            by dsimp [f]; nlinarith [mul_le_mul_of_nonneg_left hr₂ (sub_nonneg.mpr hlu)]⟩
        · intro hu
          rcases hlu.eq_or_lt with he | he
          · refine ⟨0,by norm_num,?_⟩
            dsimp [f]
            linarith [hu.1,hu.2]
          · refine ⟨(u-lo)/(hi-lo),⟨div_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr hlu),
              (div_le_one (sub_pos.mpr he)).mpr (by linarith [hu.2])⟩,?_⟩
            dsimp [f]
            field_simp [ne_of_gt (sub_pos.mpr he)]
            <;> ring
      refine Or.inr ⟨fun _ => windLine i ∘ f, fun _ => ⟨_,(windLine_lip i).comp hf⟩, ?_⟩
      rw [iUnion_const]
      change windLine i '' Icc lo hi = (windLine i ∘ f) '' Icc 0 1
      rw [← hI,image_image]
      rfl
    · refine Or.inl ?_
      rw [Icc_eq_empty hlu,image_empty]
  · exact Or.inl (wind_face_infeasible s i h)

lemma wind_rectifiable_union {S T : Set ℂ} (hS : WindRectifiable S) (hT : WindRectifiable T) :
    WindRectifiable (S ∪ T) := by
  rcases hS with rfl | ⟨c,hc,rfl⟩
  · simpa using hT
  rcases hT with rfl | ⟨d,hd,rfl⟩
  · rw [union_empty]
    exact Or.inr ⟨c,hc,rfl⟩
  let e (n : ℕ) := if n%2=0 then c (n/2) else d (n/2)
  refine Or.inr ⟨e,?_ ,?_⟩
  · intro n
    by_cases hn : n%2=0 <;> simp only [e,hn,if_true,if_false]
    · exact hc _
    · exact hd _
  · ext z
    constructor
    · intro hz
      rcases hz with h | h <;> rw [mem_iUnion] at h <;> rw [mem_iUnion]
      · obtain ⟨n,hn⟩ := h
        refine ⟨2*n,?_⟩
        have ha : 2*n%2=0 := by omega
        have hb : (2*n)/2=n := by omega
        simpa only [e,ha,if_true,hb] using hn
      · obtain ⟨n,hn⟩ := h
        refine ⟨2*n+1,?_⟩
        have ha : (2*n+1)%2≠0 := by omega
        have hb : (2*n+1)/2=n := by omega
        simpa only [e,ha,if_false,hb] using hn
    · rw [mem_iUnion]
      rintro ⟨n,hn⟩
      by_cases h : n%2=0
      · exact Or.inl (mem_iUnion.mpr ⟨n/2, by simpa only [e,h,if_true] using hn⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨n/2, by simpa only [e,h,if_false] using hn⟩)

lemma wind_barrier_admissible : Admissible (257/100) windBarrier := by
  refine ⟨?_,wind_barrier_measure,?_⟩
  · intro s t _ hst
    have hface (i : Fin 4) : windFace (10+s) i ⊆ windFace (10+t) i :=
      fun _ h => ⟨windRange_mono (by linarith) h.1,h.2⟩
    exact union_subset_union (hface 0)
      (union_subset_union (hface 1) (union_subset_union (hface 2) (hface 3)))
  · intro t _
    exact wind_rectifiable_union (wind_face_rectifiable _ _)
      (wind_rectifiable_union (wind_face_rectifiable _ _)
        (wind_rectifiable_union (wind_face_rectifiable _ _) (wind_face_rectifiable _ _)))

end OpenProblems.QEDE075

namespace OpenProblems.QEDE075

open Set MeasureTheory

noncomputable def windSlack (z : ℂ) : ℝ :=
  max (z.im-3000) (max (z.re+2*z.im-300000)
    (max (4*z.re-z.im-30000000) (-z.re-3000000000)))

lemma windSlack_continuous : Continuous windSlack := by
  unfold windSlack
  fun_prop

lemma windSlack_zero_mem {z : ℂ} {t : ℝ} (hz : z ∈ windRange (10+t))
    (h : windSlack z = 0) : z ∈ windBarrier t := by
  have hn := h.le
  unfold windSlack at hn
  simp only [max_le_iff,sub_nonpos] at hn
  have hFence : windFence z := hn
  have he : z.im = 3000 ∨ z.re+2*z.im = 300000 ∨
      4*z.re-z.im = 30000000 ∨ -z.re = 3000000000 := by
    by_contra! hne
    obtain ⟨h0,h1,h2,h3⟩ := hne
    have hneg : windSlack z < 0 := by
      unfold windSlack
      simp only [max_lt_iff,sub_neg]
      exact ⟨lt_of_le_of_ne hn.1 h0, lt_of_le_of_ne hn.2.1 h1,
        lt_of_le_of_ne hn.2.2.1 h2, lt_of_le_of_ne hn.2.2.2 h3⟩
    exact (ne_of_lt hneg) h
  rcases he with h0 | h1 | h2 | h3
  · exact Or.inl ⟨hz,hFence,h0⟩
  · exact Or.inr (Or.inl ⟨hz,hFence,h1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hz,hFence,h2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hz,hFence,h3⟩))

lemma windSlack_initial {z : ℂ} (h : ‖z‖ < 1) : windSlack z < 0 := by
  have hx := (abs_lt.mp ((Complex.abs_re_le_norm z).trans_lt h))
  have hy := (abs_lt.mp ((Complex.abs_im_le_norm z).trans_lt h))
  unfold windSlack
  simp only [max_lt_iff,sub_neg]
  exact ⟨by linarith [hy.2], by linarith [hx.2,hy.2],
    by linarith [hx.2,hy.1], by linarith [hx.1]⟩

lemma wind_barrier_confines : Confines (99/100) (257/100) := by
  refine ⟨windBarrier,wind_barrier_admissible,20000000000,?_⟩
  intro t ht z hburn
  rcases hburn with ⟨x,⟨K,hx⟩,hzero,rfl,hdir,havoid⟩
  have hf : windSlack (x t) < 0 := by
    by_contra! hlast
    have hc : Continuous (windSlack ∘ x) := windSlack_continuous.comp hx.continuous
    have hmem : (0:ℝ) ∈ Icc ((windSlack ∘ x) 0) ((windSlack ∘ x) t) :=
      ⟨(windSlack_initial hzero).le,hlast⟩
    obtain ⟨s,hs,he⟩ := intermediate_value_Icc ht hc.continuousOn hmem
    have hdir' : ∀ᵐ r ∂volume, r ∈ Icc 0 s → ∀ v : ℂ, HasDerivAt x v r →
        v ∈ Fset (99/100) := by
      filter_upwards [hdir] with r hr hrr v hv
      exact hr ⟨hrr.1,hrr.2.trans hs.2⟩ v hv
    have hb := wind_reached_range x hx hzero hs.1 hdir'
    exact havoid s hs (windSlack_zero_mem hb he)
  unfold windSlack at hf
  simp only [max_lt_iff,sub_neg] at hf
  have hx' : |(x t).re| ≤ 3000000000 := abs_le.mpr ⟨
    by linarith [hf.2.2.2], by linarith [hf.1,hf.2.2.1]⟩
  have hy' : |(x t).im| ≤ 13000000000 := abs_le.mpr ⟨
    by linarith [hf.2.2.1,hf.2.2.2], by linarith [hf.1]⟩
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

lemma wind_benchmark : (257/100:ℝ) < U (99/100) := by
  have hB : BddAbove (range fun θ : ℝ => (1+(99/100:ℝ)*Real.cos θ)*Real.sin θ) := by
    refine ⟨2,?_⟩
    rintro y ⟨θ,rfl⟩
    have h0 : 0 ≤ 1+(99/100:ℝ)*Real.cos θ := by linarith [Real.neg_one_le_cos θ]
    have h1 := mul_le_of_le_one_right h0 (Real.sin_le_one θ)
    linarith [Real.cos_le_one θ]
  have hθ := le_csSup hB (mem_range_self (Real.pi/3))
  rw [Real.cos_pi_div_three,Real.sin_pi_div_three] at hθ
  have hs : (173/100:ℝ) < Real.sqrt 3 := by
    have hh := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    by_contra! h
    have hp := mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 173/100 + Real.sqrt 3 by positivity)
    nlinarith
  unfold U
  linarith

theorem _root_.solution : Claim :=
  ⟨99/100,by norm_num,by norm_num,257/100,wind_benchmark,wind_barrier_confines⟩

end OpenProblems.QEDE075
