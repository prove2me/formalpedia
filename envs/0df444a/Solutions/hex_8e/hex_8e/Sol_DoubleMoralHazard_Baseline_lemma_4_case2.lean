-- Prove2me | solution 1 for DoubleMoralHazard.Baseline.lemma_4_case2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:10:12.593165+00:00
-- url     : https://prove2.me/submissions/acbaad26-61e8-4a44-b329-cc49af933063

import Mathlib
import Definitions.hex_7d.hex_59.Def_DoubleMoralHazard_Baseline_Params
import Definitions.hex_a8.hex_4e.Def_DoubleMoralHazard_Baseline_HJB

open Set Filter Topology

namespace L4Gen

structure GP where
  r : ℝ
  l1 : ℝ
  l2 : ℝ
  h1 : ℝ
  h2 : ℝ
  hr : 0 < r
  hl1 : 0 < l1
  hl2 : 0 ≤ l2
  hh1 : 0 < h1
  hh2 : 0 < h2

namespace GP

variable (G : GP)

noncomputable def wb : ℝ := (G.l1 * G.h1 + G.l2 * G.h2) / G.r
noncomputable def a : ℝ := (G.r + G.l1 + G.l2) / G.r
noncomputable def hm : ℝ := min G.h1 G.h2

lemma wb_pos : 0 < G.wb := by
  unfold wb; have := G.hr; have := G.hl1; have := G.hl2; have := G.hh1; have := G.hh2
  positivity

lemma hm_pos : 0 < G.hm := lt_min G.hh1 G.hh2

lemma one_lt_a : 1 < G.a := by
  unfold a; rw [lt_div_iff₀ G.hr]; have := G.hl1; have := G.hl2; linarith

lemma ra : G.r * G.a = G.r + G.l1 + G.l2 := by
  unfold a; field_simp [G.hr.ne']

lemma rwb : G.r * G.wb = G.l1 * G.h1 + G.l2 * G.h2 := by
  unfold wb; field_simp [G.hr.ne']

noncomputable def J (y : ℝ → ℝ) (s : ℝ) : ℝ :=
  (G.wb - s) ^ (-G.a - 1) * (G.l1 * y (s + G.h1) + G.l2 * y (s + G.h2))

noncomputable def T (y : ℝ → ℝ) (w : ℝ) : ℝ :=
  (max (G.wb - w) 0) ^ G.a * (1 - (1 / G.r) * ∫ s in w..G.wb, G.J y s)

def Good (y : ℝ → ℝ) : Prop := Continuous y ∧ ∀ w, G.wb ≤ w → y w = 0

lemma J_zero (y : ℝ → ℝ) (hy : G.Good y) (s : ℝ) (hs : G.wb - G.hm ≤ s) : G.J y s = 0 := by
  unfold J
  have h1 : y (s + G.h1) = 0 := hy.2 _ (by have := min_le_left G.h1 G.h2; unfold hm at hs; linarith)
  have h2 : y (s + G.h2) = 0 := hy.2 _ (by have := min_le_right G.h1 G.h2; unfold hm at hs; linarith)
  rw [h1, h2]; ring

lemma J_cont (y : ℝ → ℝ) (hy : G.Good y) : Continuous (G.J y) := by
  rw [continuous_iff_continuousAt]
  intro s0
  by_cases hs : s0 < G.wb
  · unfold J
    apply ContinuousAt.mul
    · exact (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith))).comp
        (continuousAt_const.sub continuousAt_id)
    · exact ((continuousAt_const.mul ((hy.1.comp (continuous_add_const _)).continuousAt)).add
        (continuousAt_const.mul ((hy.1.comp (continuous_add_const _)).continuousAt)))
  · push Not at hs
    have hev : G.J y =ᶠ[𝓝 s0] fun _ => 0 := by
      have : Ioi (G.wb - G.hm) ∈ 𝓝 s0 := Ioi_mem_nhds (by have := G.hm_pos; linarith)
      filter_upwards [this] with s hs'
      exact G.J_zero y hy s (le_of_lt hs')
    exact continuousAt_const.congr hev.symm

lemma integral_cont (f : ℝ → ℝ) (hf : Continuous f) (b : ℝ) :
    Continuous (fun w => ∫ s in w..b, f s) := by
  have : (fun w => ∫ s in w..b, f s) = fun w => -∫ s in b..w, f s := by
    funext w; exact intervalIntegral.integral_symm _ _
  rw [this, continuous_iff_continuousAt]
  intro w
  exact ((hf.integral_hasStrictDerivAt b w).hasDerivAt.continuousAt).neg

lemma T_good (y : ℝ → ℝ) (hy : G.Good y) : G.Good (G.T y) := by
  refine ⟨?_, ?_⟩
  · unfold T
    apply Continuous.mul
    · exact (Real.continuous_rpow_const (by linarith [G.one_lt_a])).comp
        ((continuous_const.sub continuous_id).max continuous_const)
    · exact continuous_const.sub (continuous_const.mul (integral_cont _ (G.J_cont y hy) _))
  · intro w hw
    unfold T
    rw [max_eq_right (by linarith), Real.zero_rpow (by linarith [G.one_lt_a]), zero_mul]

lemma T_local (y1 y2 : ℝ → ℝ) (x : ℝ) (h : ∀ w, x ≤ w → y1 w = y2 w) :
    ∀ w, x - G.hm ≤ w → G.T y1 w = G.T y2 w := by
  intro w hw
  unfold T
  by_cases hwb : w ≤ G.wb
  · congr 3
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hwb] at hs
    unfold J
    have e1 : G.hm ≤ G.h1 := min_le_left _ _
    have e2 : G.hm ≤ G.h2 := min_le_right _ _
    rw [h _ (by linarith [hs.1]), h (s + G.h2) (by linarith [hs.1])]
  · push Not at hwb
    rw [max_eq_right (by linarith), Real.zero_rpow (by linarith [G.one_lt_a]), zero_mul, zero_mul]

noncomputable def it (n : ℕ) : ℝ → ℝ := (G.T)^[n] 0

lemma it_succ (n : ℕ) : G.it (n + 1) = G.T (G.it n) := by
  unfold it; exact Function.iterate_succ_apply' _ _ _

lemma it_good (n : ℕ) : G.Good (G.it n) := by
  induction n with
  | zero => exact ⟨continuous_const, fun _ _ => rfl⟩
  | succ n ih => rw [it_succ]; exact G.T_good _ ih

lemma it_agree (n : ℕ) : ∀ w, G.wb - n * G.hm ≤ w → G.it (n + 1) w = G.it n w := by
  induction n with
  | zero =>
    intro w hw
    simp only [Nat.cast_zero, zero_mul, sub_zero] at hw
    rw [(G.it_good 1).2 w hw, (G.it_good 0).2 w hw]
  | succ n ih =>
    intro w hw
    have hw' : G.wb - n * G.hm - G.hm ≤ w := by push_cast at hw; linarith
    calc G.it (n + 1 + 1) w = G.T (G.it (n + 1)) w := by rw [G.it_succ (n + 1)]
      _ = G.T (G.it n) w := G.T_local _ _ (G.wb - n * G.hm) ih w hw'
      _ = G.it (n + 1) w := by rw [G.it_succ n]

noncomputable def N : ℕ := ⌈(G.wb + 1) / G.hm⌉₊

noncomputable def y : ℝ → ℝ := G.it G.N

lemma y_good : G.Good G.y := G.it_good _

lemma y_fix (w : ℝ) (hw : -1 ≤ w) : G.T G.y w = G.y w := by
  unfold y
  rw [← G.it_succ]
  apply G.it_agree
  have h1 : (G.wb + 1) / G.hm ≤ (G.N : ℝ) := Nat.le_ceil _
  have h2 : G.wb + 1 ≤ G.N * G.hm := by rwa [div_le_iff₀ G.hm_pos] at h1
  linarith

lemma y_near (w : ℝ) (hw1 : -1 ≤ w) (hw : G.wb - G.hm ≤ w) : G.y w = (max (G.wb - w) 0) ^ G.a := by
  rw [← G.y_fix w hw1]
  unfold T
  have : ∫ s in w..G.wb, G.J G.y s = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
    · simp
    intro s hs
    apply G.J_zero _ G.y_good
    rcases le_total w G.wb with h | h
    · rw [uIcc_of_le h] at hs; linarith [hs.1]
    · rw [uIcc_of_ge h] at hs; have := G.hm_pos; linarith [hs.1]
  rw [this]; ring

lemma y_hasDeriv_lt (w : ℝ) (hw1 : -1 < w) (hw2 : w < G.wb) :
    HasDerivAt G.y ((G.l1 * G.y (w + G.h1) + G.l2 * G.y (w + G.h2) - (G.r + G.l1 + G.l2) * G.y w)
      / (G.r * (G.wb - w))) w := by
  have he : 0 < G.wb - w := by linarith
  have hJ := G.J_cont G.y G.y_good
  have hI : HasDerivAt (fun u => ∫ s in u..G.wb, G.J G.y s) (-G.J G.y w) w :=
    intervalIntegral.integral_hasDerivAt_left (hJ.intervalIntegrable _ _)
      (hJ.stronglyMeasurableAtFilter _ _) hJ.continuousAt
  have hP := ((hasDerivAt_id w).const_sub G.wb).rpow_const (p := G.a) (Or.inl he.ne')
  have hT := hP.mul ((hasDerivAt_const w (1:ℝ)).sub (hI.const_mul (1 / G.r)))
  have hev : G.y =ᶠ[𝓝 w] fun u => (G.wb - id u) ^ G.a * (1 - (1 / G.r) * ∫ s in u..G.wb, G.J G.y s) := by
    filter_upwards [Ioo_mem_nhds hw1 hw2] with u hu
    rw [← G.y_fix u hu.1.le]
    unfold T
    rw [max_eq_left (by linarith [hu.2])]
    rfl
  refine (hT.congr_of_eventuallyEq hev).congr_deriv ?_
  have hyw : G.y w = (G.wb - w) ^ G.a * (1 - (1 / G.r) * ∫ s in w..G.wb, G.J G.y s) := by
    rw [← G.y_fix w hw1.le]; unfold T; rw [max_eq_left he.le]
  simp only [Pi.sub_apply, id]
  rw [hyw, show G.J G.y w = (G.wb - w) ^ (-G.a - 1) * (G.l1 * G.y (w + G.h1) + G.l2 * G.y (w + G.h2))
    from rfl]
  set B := (1 - (1 / G.r) * ∫ s in w..G.wb, G.J G.y s)
  set S := G.l1 * G.y (w + G.h1) + G.l2 * G.y (w + G.h2)
  set e := G.wb - w
  have hX : 0 < e ^ G.a := Real.rpow_pos_of_pos he _
  rw [Real.rpow_sub_one he.ne', Real.rpow_sub_one he.ne', Real.rpow_neg he.le]
  have hra := G.ra
  have hr := G.hr
  field_simp
  rw [← hra]
  ring

lemma one_le_a : 1 ≤ G.a := G.one_lt_a.le

lemma y_hasDeriv_ge (w : ℝ) (hw : G.wb ≤ w) : HasDerivAt G.y 0 w := by
  rcases hw.lt_or_eq with hw | hw
  · apply (hasDerivAt_const w (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hw] with u hu
    exact G.y_good.2 u (le_of_lt hu)
  · subst hw
    have h1 : HasDerivWithinAt G.y 0 (Ici G.wb) G.wb :=
      (hasDerivWithinAt_const G.wb (Ici G.wb) (0:ℝ)).congr (fun u hu => G.y_good.2 u hu)
        (G.y_good.2 _ le_rfl)
    have hP := ((hasDerivAt_id G.wb).const_sub G.wb).rpow_const (p := G.a) (Or.inr G.one_le_a)
    simp only [id, sub_self] at hP
    rw [Real.zero_rpow (by linarith [G.one_lt_a]), mul_zero] at hP
    have h2 : HasDerivWithinAt G.y 0 (Iic G.wb) G.wb := by
      apply hP.hasDerivWithinAt.congr_of_eventuallyEq
      · rw [EventuallyEq, eventually_nhdsWithin_iff]
        have hm := G.hm_pos
        have hwb := G.wb_pos
        filter_upwards [Ioi_mem_nhds (show max (G.wb - G.hm) (-1) < G.wb by
          apply max_lt <;> linarith)] with u hu hu'
        rw [G.y_near u (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hu))
          (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hu)), max_eq_left (by simpa using hu')]
      · rw [G.y_good.2 _ le_rfl, sub_self, Real.zero_rpow (by linarith [G.one_lt_a])]
    have := h2.union h1
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this

lemma y_hasDeriv (w : ℝ) (hw : -1 < w) : HasDerivAt G.y (deriv G.y w) w := by
  rcases lt_or_ge w G.wb with h | h
  · exact (G.y_hasDeriv_lt w hw h).differentiableAt.hasDerivAt
  · exact (G.y_hasDeriv_ge w h).differentiableAt.hasDerivAt

lemma psi_lt (w : ℝ) (hw1 : -1 < w) (hw2 : w < G.wb) :
    deriv G.y w = (G.l1 * G.y (w + G.h1) + G.l2 * G.y (w + G.h2) - (G.r + G.l1 + G.l2) * G.y w)
      / (G.r * (G.wb - w)) := (G.y_hasDeriv_lt w hw1 hw2).deriv

lemma psi_ge (w : ℝ) (hw : G.wb ≤ w) : deriv G.y w = 0 := (G.y_hasDeriv_ge w hw).deriv

lemma y_near' (w : ℝ) (hw1 : -1 ≤ w) (hw : G.wb - G.hm ≤ w) (hw2 : w ≤ G.wb) :
    G.y w = (G.wb - w) ^ G.a := by
  rw [G.y_near w hw1 hw, max_eq_left (by linarith)]

lemma y_shift_zero (w : ℝ) (hw : G.wb - G.hm ≤ w) : G.y (w + G.h1) = 0 ∧ G.y (w + G.h2) = 0 := by
  have e1 : G.hm ≤ G.h1 := min_le_left _ _
  have e2 : G.hm ≤ G.h2 := min_le_right _ _
  exact ⟨G.y_good.2 _ (by linarith), G.y_good.2 _ (by linarith)⟩

lemma psi_near (w : ℝ) (hw1 : -1 < w) (hw : G.wb - G.hm ≤ w) (hw2 : w < G.wb) :
    deriv G.y w = -(G.a * (G.wb - w) ^ (G.a - 1)) := by
  have he : 0 < G.wb - w := by linarith
  rw [G.psi_lt w hw1 hw2, (G.y_shift_zero w hw).1, (G.y_shift_zero w hw).2,
    G.y_near' w hw1.le hw hw2.le, Real.rpow_sub_one he.ne', ← G.ra]
  have hr := G.hr
  field_simp
  ring

lemma psi_cont : ContinuousOn (deriv G.y) (Ioi (-1)) := by
  intro w hw
  simp only [mem_Ioi] at hw
  apply ContinuousAt.continuousWithinAt
  rcases lt_trichotomy w G.wb with h | h | h
  · have hQ : ContinuousAt (fun u => (G.l1 * G.y (u + G.h1) + G.l2 * G.y (u + G.h2)
        - (G.r + G.l1 + G.l2) * G.y u) / (G.r * (G.wb - u))) w := by
      have hc := G.y_good.1
      apply ContinuousAt.div
      · exact (((continuousAt_const.mul ((hc.comp (continuous_add_const _)).continuousAt)).add
          (continuousAt_const.mul ((hc.comp (continuous_add_const _)).continuousAt))).sub
          (continuousAt_const.mul hc.continuousAt))
      · exact continuousAt_const.mul (continuousAt_const.sub continuousAt_id)
      · have := G.hr; have : 0 < G.wb - w := by linarith
        positivity
    apply hQ.congr
    filter_upwards [Ioo_mem_nhds hw h] with u hu
    exact (G.psi_lt u hu.1 hu.2).symm
  · subst h
    have hm := G.hm_pos
    have hwb := G.wb_pos
    have hc : ContinuousAt (fun u => -(G.a * (max (G.wb - u) 0) ^ (G.a - 1))) G.wb :=
      (continuousAt_const.mul ((Real.continuous_rpow_const (by linarith [G.one_lt_a])).comp
        ((continuous_const.sub continuous_id).max continuous_const)).continuousAt).neg
    apply hc.congr
    filter_upwards [Ioi_mem_nhds (show max (G.wb - G.hm) (-1) < G.wb by
      apply max_lt <;> linarith)] with u hu
    have hu1 : -1 < u := lt_of_le_of_lt (le_max_right _ _) hu
    have hu2 : G.wb - G.hm ≤ u := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hu)
    rcases lt_or_ge u G.wb with h' | h'
    · rw [G.psi_near u hu1 hu2 h', max_eq_left (by linarith)]
    · rw [G.psi_ge u h', max_eq_right (by linarith),
        Real.zero_rpow (by linarith [G.one_lt_a]), mul_zero, neg_zero]
  · apply continuousAt_const.congr
    filter_upwards [Ioi_mem_nhds h] with u hu
    exact (G.psi_ge u hu.le).symm

lemma psi_hasDeriv (w : ℝ) (hw1 : -1 < w) (hw2 : w < G.wb) :
    HasDerivAt (deriv G.y) ((G.l1 * deriv G.y (w + G.h1) + G.l2 * deriv G.y (w + G.h2)
      - (G.l1 + G.l2) * deriv G.y w) / (G.r * (G.wb - w))) w := by
  have he : 0 < G.wb - w := by linarith
  have hr := G.hr
  have hN : HasDerivAt (fun u => G.l1 * G.y (u + G.h1) + G.l2 * G.y (u + G.h2)
      - (G.r + G.l1 + G.l2) * G.y u)
      (G.l1 * deriv G.y (w + G.h1) + G.l2 * deriv G.y (w + G.h2)
        - (G.r + G.l1 + G.l2) * deriv G.y w) w := by
    have d1 := HasDerivAt.comp_add_const w G.h1 (G.y_hasDeriv (w + G.h1) (by linarith [G.hh1]))
    have d2 := HasDerivAt.comp_add_const w G.h2 (G.y_hasDeriv (w + G.h2) (by linarith [G.hh2]))
    exact ((d1.const_mul G.l1).add (d2.const_mul G.l2)).sub ((G.y_hasDeriv w hw1).const_mul _)
  have hD : HasDerivAt (fun u => G.r * (G.wb - u)) (G.r * (-1)) w :=
    ((hasDerivAt_id w).const_sub G.wb).const_mul G.r
  have hQ := hN.div hD (by positivity)
  have hev : deriv G.y =ᶠ[𝓝 w] ((fun u => G.l1 * G.y (u + G.h1) + G.l2 * G.y (u + G.h2)
      - (G.r + G.l1 + G.l2) * G.y u) / fun u => G.r * (G.wb - u)) := by
    filter_upwards [Ioo_mem_nhds hw1 hw2] with u hu
    rw [G.psi_lt u hu.1 hu.2]; rfl
  refine (hQ.congr_of_eventuallyEq hev).congr_deriv ?_
  have hpsi := G.psi_lt w hw1 hw2
  rw [eq_div_iff (by positivity)] at hpsi
  rw [← hpsi]
  field_simp
  ring

noncomputable def R (w : ℝ) : ℝ :=
  G.l1 * deriv G.y (w + G.h1) + G.l2 * deriv G.y (w + G.h2) - (G.l1 + G.l2) * deriv G.y w

lemma R_cont : ContinuousOn G.R (Ici 0) := by
  have hc := G.psi_cont
  unfold R
  have e1 : ContinuousOn (fun w => deriv G.y (w + G.h1)) (Ici 0) :=
    hc.comp (continuous_add_const _).continuousOn (fun w hw => by
      simp only [mem_Ici, mem_Ioi] at *; linarith [G.hh1])
  have e2 : ContinuousOn (fun w => deriv G.y (w + G.h2)) (Ici 0) :=
    hc.comp (continuous_add_const _).continuousOn (fun w hw => by
      simp only [mem_Ici, mem_Ioi] at *; linarith [G.hh2])
  have e0 : ContinuousOn (deriv G.y) (Ici 0) :=
    hc.mono (fun w hw => by simp only [mem_Ici, mem_Ioi] at *; linarith)
  exact ((continuousOn_const.mul e1).add (continuousOn_const.mul e2)).sub (continuousOn_const.mul e0)

lemma psi_near_neg (w : ℝ) (hw0 : 0 ≤ w) (hw : G.wb - G.hm ≤ w) (hw2 : w < G.wb) :
    deriv G.y w < 0 := by
  rw [G.psi_near w (by linarith) hw hw2]
  have : 0 < G.a := by linarith [G.one_lt_a]
  have : 0 < (G.wb - w) ^ (G.a - 1) := Real.rpow_pos_of_pos (by linarith) _
  have : 0 < G.a * (G.wb - w) ^ (G.a - 1) := by positivity
  linarith

lemma R_near (w : ℝ) (hw0 : 0 ≤ w) (hw : G.wb - G.hm ≤ w) (hw2 : w < G.wb) : 0 < G.R w := by
  have e1 : G.hm ≤ G.h1 := min_le_left _ _
  have e2 : G.hm ≤ G.h2 := min_le_right _ _
  unfold R
  rw [G.psi_ge _ (by linarith), G.psi_ge _ (by linarith)]
  have := G.psi_near_neg w hw0 hw hw2
  have := G.hl1; have := G.hl2
  nlinarith

lemma dpsi_pos_of_R (w : ℝ) (hw1 : -1 < w) (hw2 : w < G.wb) (hR : 0 < G.R w) : 0 < deriv (deriv G.y) w := by
  rw [(G.psi_hasDeriv w hw1 hw2).deriv]
  have := G.hr
  have : 0 < G.wb - w := by linarith
  exact div_pos hR (by positivity)

lemma R_pos (w : ℝ) (hw0 : 0 ≤ w) (hw2 : w < G.wb) : 0 < G.R w := by
  by_contra hcon
  push Not at hcon
  have hm := G.hm_pos
  have hw0' : w < G.wb - G.hm := by
    by_contra h; push Not at h; exact absurd (G.R_near w hw0 h hw2) (by linarith)
  set S := {u : ℝ | u ∈ Icc 0 (G.wb - G.hm) ∧ G.R u ≤ 0} with hS
  have hSc : IsCompact S := by
    apply isCompact_Icc.of_isClosed_subset
    · have := (G.R_cont.mono ((Icc_subset_Ici_self : Icc (0:ℝ) (G.wb - G.hm) ⊆ Ici 0))).preimage_isClosed_of_isClosed
        (isClosed_Icc (a := 0) (b := G.wb - G.hm)) (isClosed_Iic (a := (0:ℝ)))
      convert this using 1
      ext u; simp [hS, mem_preimage]
    · intro u hu; exact hu.1
  have hSne : S.Nonempty := ⟨w, ⟨hw0, hw0'.le⟩, hcon⟩
  have hmem := hSc.sSup_mem hSne
  set ws := sSup S
  have hbdd : BddAbove S := ⟨G.wb - G.hm, fun u hu => hu.1.2⟩
  have hws0 : 0 ≤ ws := hmem.1.1
  have hwswb : ws < G.wb := by linarith [hmem.1.2]
  -- deriv of psi positive on (ws, wb)
  have hpos : ∀ u ∈ Ioo ws G.wb, 0 < deriv (deriv G.y) u := by
    intro u hu
    apply G.dpsi_pos_of_R u (by linarith [hu.1]) hu.2
    by_cases hu' : u ≤ G.wb - G.hm
    · by_contra hR; push Not at hR
      have : u ≤ ws := le_csSup hbdd ⟨⟨by linarith [hu.1], hu'⟩, hR⟩
      linarith [hu.1]
    · push Not at hu'; exact G.R_near u (by linarith [hu.1]) hu'.le hu.2
  have hsm : StrictMonoOn (deriv G.y) (Icc ws G.wb) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact G.psi_cont.mono (fun u hu => by simp only [mem_Icc, mem_Ioi] at *; linarith [hu.1])
    · rwa [interior_Icc]
  have hstep : ∀ h : ℝ, 0 < h → deriv G.y ws < deriv G.y (ws + h) := by
    intro h hh
    by_cases hc : ws + h ≤ G.wb
    · exact hsm ⟨le_rfl, hwswb.le⟩ ⟨by linarith, hc⟩ (by linarith)
    · push Not at hc
      rw [G.psi_ge _ hc.le, ← G.psi_ge G.wb le_rfl]
      exact hsm ⟨le_rfl, hwswb.le⟩ ⟨hwswb.le, le_rfl⟩ hwswb
  have h1 := hstep G.h1 G.hh1
  have h2 := hstep G.h2 G.hh2
  have hR : 0 < G.R ws := by
    unfold R
    have := G.hl1; have := G.hl2
    nlinarith
  linarith [hmem.2]

lemma psi_strictMono : StrictMonoOn (deriv G.y) (Icc 0 G.wb) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact G.psi_cont.mono (fun u hu => by simp only [mem_Icc, mem_Ioi] at *; linarith [hu.1])
  · rw [interior_Icc]
    intro u hu
    exact G.dpsi_pos_of_R u (by linarith [hu.1]) hu.2 (G.R_pos u hu.1.le hu.2)

lemma psi_nonpos (w : ℝ) (hw : 0 ≤ w) : deriv G.y w ≤ 0 := by
  rcases lt_or_ge w G.wb with h | h
  · have := G.psi_strictMono ⟨hw, h.le⟩ ⟨G.wb_pos.le, le_rfl⟩ h
    rw [G.psi_ge _ le_rfl] at this; exact this.le
  · rw [G.psi_ge _ h]

lemma psi_neg (w : ℝ) (hw : 0 ≤ w) (h : w < G.wb) : deriv G.y w < 0 := by
  have := G.psi_strictMono ⟨hw, h.le⟩ ⟨G.wb_pos.le, le_rfl⟩ h
  rwa [G.psi_ge _ le_rfl] at this

lemma psi_mono : MonotoneOn (deriv G.y) (Ici 0) := by
  intro u hu v hv huv
  simp only [mem_Ici] at hu hv
  rcases lt_or_ge v G.wb with h | h
  · exact G.psi_strictMono.monotoneOn ⟨hu, by linarith⟩ ⟨hv, h.le⟩ huv
  · rw [G.psi_ge v h]; exact G.psi_nonpos u hu

lemma y0_pos : 0 < G.y 0 := by
  have hanti : StrictAntiOn G.y (Icc 0 G.wb) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · exact G.y_good.1.continuousOn
    · rw [interior_Icc]; intro u hu; exact G.psi_neg u hu.1.le hu.2
  have := hanti ⟨le_rfl, G.wb_pos.le⟩ ⟨G.wb_pos.le, le_rfl⟩ G.wb_pos
  rwa [G.y_good.2 _ le_rfl] at this

lemma y_convex : ConvexOn ℝ (Ici 0) G.y := by
  apply MonotoneOn.convexOn_of_deriv (convex_Ici 0) G.y_good.1.continuousOn
  · rw [interior_Ici]; intro u hu
    exact (G.y_hasDeriv u (by simp only [mem_Ioi] at hu; linarith)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]; exact G.psi_mono.mono Ioi_subset_Ici_self

/-- The generic solution class: `r F = r V + l₁ (F(w+h₁) - F) + l₂ (F(w+h₂) - F) + r (w - w̄) F'`. -/
def IsSolG (V : ℝ) (F : ℝ → ℝ) : Prop :=
  ContinuousOn F (Ici 0) ∧
  (∀ w, G.wb ≤ w → F w = F G.wb - (w - G.wb)) ∧
  (∀ w ∈ Ico 0 G.wb, DifferentiableWithinAt ℝ F (Ici 0) w ∧
    G.r * F w = G.r * V + G.l1 * (F (w + G.h1) - F w) + G.l2 * (F (w + G.h2) - F w)
      + G.r * (w - G.wb) * derivWithin F (Ici 0) w) ∧
  F 0 = 0

noncomputable def Fsol (V : ℝ) (w : ℝ) : ℝ := V * (1 - G.y w / G.y 0) - w

lemma Fsol_hasDeriv (V w : ℝ) (hw : -1 < w) :
    HasDerivAt (G.Fsol V) (-(V * deriv G.y w / G.y 0) - 1) w := by
  have h := (((G.y_hasDeriv w hw).div_const (G.y 0)).const_sub 1).const_mul V
  have h2 := h.sub (hasDerivAt_id w)
  have e : G.Fsol V = (fun y => V * (1 - G.y y / G.y 0)) - id := rfl
  rw [e]; exact h2.congr_deriv (by ring)

lemma Fsol_derivWithin (V w : ℝ) (hw : 0 ≤ w) :
    derivWithin (G.Fsol V) (Ici 0) w = -(V * deriv G.y w / G.y 0) - 1 := by
  rw [(G.Fsol_hasDeriv V w (by linarith)).differentiableAt.derivWithin (uniqueDiffOn_Ici 0 w hw)]
  exact (G.Fsol_hasDeriv V w (by linarith)).deriv

lemma Fsol_isSol (V : ℝ) : G.IsSolG V (G.Fsol V) := by
  have hy0 := G.y0_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Fsol
    exact ((continuous_const.mul (continuous_const.sub
      (G.y_good.1.div_const _))).sub continuous_id).continuousOn
  · intro w hw
    unfold Fsol
    rw [G.y_good.2 w hw, G.y_good.2 _ le_rfl]; ring
  · intro w hw
    refine ⟨(G.Fsol_hasDeriv V w (by linarith [hw.1])).differentiableAt.differentiableWithinAt, ?_⟩
    rw [G.Fsol_derivWithin V w hw.1]
    have hψ := G.psi_lt w (by linarith [hw.1]) hw.2
    have he : 0 < G.wb - w := by linarith [hw.2]
    have hr := G.hr
    rw [eq_div_iff (by positivity)] at hψ
    have hrwb := G.rwb
    unfold Fsol
    linear_combination (-(V / G.y 0)) * hψ - hrwb
  · unfold Fsol; rw [div_self hy0.ne']; ring

lemma Fsol_concave (V : ℝ) (hV : 0 ≤ V) : ConcaveOn ℝ (Ici 0) (G.Fsol V) := by
  have hy0 := G.y0_pos
  have hc : ConvexOn ℝ (Ici 0) (((fun w => (V / G.y 0) • G.y w) + id) + fun _ => -V) :=
    ((G.y_convex.smul (div_nonneg hV hy0.le)).add (convexOn_id (convex_Ici 0))).add
      (convexOn_const _ (convex_Ici 0))
  have hf : G.Fsol V = -(((fun w => (V / G.y 0) • G.y w) + id) + fun _ => -V) := by
    funext w
    simp only [Pi.neg_apply, Pi.add_apply, id, smul_eq_mul, Fsol]
    field_simp
    ring
  rw [hf]; exact hc.neg

lemma Fsol_deriv_ge (V : ℝ) (hV : 0 ≤ V) (w : ℝ) (hw : 0 ≤ w) :
    -1 ≤ derivWithin (G.Fsol V) (Ici 0) w := by
  rw [G.Fsol_derivWithin V w hw]
  have := G.psi_nonpos w hw
  have hy0 := G.y0_pos
  have : V * deriv G.y w / G.y 0 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith) hy0.le
  linarith

lemma Fsol_diffOn (V : ℝ) : DifferentiableOn ℝ (G.Fsol V) (Ici 0) := fun w hw =>
  (G.Fsol_hasDeriv V w (by simp only [mem_Ici] at hw; linarith)).differentiableAt.differentiableWithinAt

/-- Maximum principle for the homogeneous equation. -/
lemma maxp (D : ℝ → ℝ) (hc : ContinuousOn D (Ici 0)) (hext : ∀ w, G.wb ≤ w → D w = D G.wb)
    (hode : ∀ w ∈ Ico 0 G.wb, DifferentiableWithinAt ℝ D (Ici 0) w ∧
      G.r * D w = G.l1 * (D (w + G.h1) - D w) + G.l2 * (D (w + G.h2) - D w)
        + G.r * (w - G.wb) * derivWithin D (Ici 0) w)
    (h0 : D 0 = 0) : ∀ w, 0 ≤ w → D w ≤ 0 := by
  have hwb := G.wb_pos
  have hm := G.hm_pos
  have hr := G.hr
  have hl1 := G.hl1
  have hl2 := G.hl2
  obtain ⟨w0, hw0, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hwb.le)
    (hc.mono (Icc_subset_Ici_self : Icc (0:ℝ) G.wb ⊆ Ici 0))
  have hM : ∀ u, 0 ≤ u → D u ≤ D w0 := by
    intro u hu
    rcases le_total u G.wb with h | h
    · exact hmax ⟨hu, h⟩
    · rw [hext u h]; exact hmax ⟨hwb.le, le_rfl⟩
  suffices D w0 ≤ 0 by intro w hw; exact (hM w hw).trans this
  by_contra hpos
  push Not at hpos
  rcases eq_or_lt_of_le hw0.2 with heq | hlt
  · -- maximum at the threshold
    subst heq
    set M := D G.wb
    have hlim : ∀ᶠ u in 𝓝[Ici 0] G.wb, (G.l1 + G.l2) * M / (G.r + G.l1 + G.l2) < D u := by
      apply (hc G.wb (mem_Ici.2 hwb.le)).eventually_const_lt
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlim
    obtain ⟨δ, hδ, hδ'⟩ := hlim
    set x0 := max (max 0 (G.wb - G.hm)) (G.wb - δ / 2)
    have hx0 : x0 < G.wb := max_lt (max_lt hwb (by linarith)) (by linarith)
    have hx00 : 0 ≤ x0 := le_trans (le_max_left _ _) (le_max_left _ _)
    have hanti : StrictAntiOn D (Icc x0 G.wb) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      · exact hc.mono (fun u hu => mem_Ici.2 (le_trans hx00 hu.1))
      · rw [interior_Icc]
        intro u hu
        have hu0 : 0 < u := lt_of_le_of_lt hx00 hu.1
        have hode' := hode u ⟨hu0.le, hu.2⟩
        have hdiff := hode'.1.differentiableAt (Ici_mem_nhds hu0)
        rw [hdiff.derivWithin (uniqueDiffOn_Ici 0 u hu0.le)] at hode'
        have hub : G.wb - G.hm ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu.1.le
        have e1 : G.hm ≤ G.h1 := min_le_left _ _
        have e2 : G.hm ≤ G.h2 := min_le_right _ _
        rw [hext (u + G.h1) (by linarith), hext (u + G.h2) (by linarith)] at hode'
        have hDu : (G.l1 + G.l2) * M / (G.r + G.l1 + G.l2) < D u := by
          apply hδ' _ (mem_Ici.2 hu0.le)
          rw [Real.dist_eq, abs_lt]
          have : G.wb - δ / 2 ≤ x0 := le_max_right _ _
          constructor <;> linarith [hu.1, hu.2]
        rw [div_lt_iff₀ (by positivity)] at hDu
        have key : 0 < G.r * (u - G.wb) * deriv D u := by linarith [hode'.2]
        by_contra hcon; push Not at hcon
        have : G.r * (u - G.wb) * deriv D u ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hr.le (by linarith [hu.2])) hcon
        linarith
    have := hanti ⟨le_rfl, hx0.le⟩ ⟨hx0.le, le_rfl⟩ hx0
    have h2 : D x0 ≤ D G.wb := hmax ⟨hx00, hx0.le⟩
    linarith
  · -- interior maximum
    have hw00 : 0 < w0 := by
      rcases eq_or_lt_of_le hw0.1 with h | h
      · subst h; linarith
      · exact h
    have hode' := hode w0 ⟨hw0.1, hlt⟩
    have hdiff := hode'.1.differentiableAt (Ici_mem_nhds hw00)
    rw [hdiff.derivWithin (uniqueDiffOn_Ici 0 w0 hw0.1)] at hode'
    have hloc : IsLocalMax D w0 := by
      apply Filter.eventually_of_mem (Icc_mem_nhds hw00 hlt)
      intro u hu; exact hmax hu
    rw [hloc.hasDerivAt_eq_zero hdiff.hasDerivAt, mul_zero, add_zero] at hode'
    have a1 := hM (w0 + G.h1) (by linarith [G.hh1])
    have a2 := hM (w0 + G.h2) (by linarith [G.hh2])
    nlinarith [hode'.2]

lemma unique (V : ℝ) (F H : ℝ → ℝ) (hF : G.IsSolG V F) (hH : G.IsSolG V H) : EqOn H F (Ici 0) := by
  have key : ∀ A B : ℝ → ℝ, G.IsSolG V A → G.IsSolG V B → ∀ w, 0 ≤ w → (A - B) w ≤ 0 := by
    intro A B hA hB
    apply G.maxp (A - B) (hA.1.sub hB.1)
    · intro w hw; simp only [Pi.sub_apply]; rw [hA.2.1 w hw, hB.2.1 w hw]; ring
    · intro w hw
      obtain ⟨dA, eA⟩ := hA.2.2.1 w hw
      obtain ⟨dB, eB⟩ := hB.2.2.1 w hw
      refine ⟨dA.sub dB, ?_⟩
      rw [derivWithin_sub dA dB]
      simp only [Pi.sub_apply]
      linear_combination eA - eB
    · simp only [Pi.sub_apply]; rw [hA.2.2.2, hB.2.2.2]; ring
  intro w hw
  have h1 := key H F hH hF w hw
  have h2 := key F H hF hH w hw
  simp only [Pi.sub_apply] at h1 h2
  linarith

theorem main (V : ℝ) (hV : 0 ≤ V) :
    ∃ F : ℝ → ℝ, G.IsSolG V F ∧ (∀ H : ℝ → ℝ, G.IsSolG V H → EqOn H F (Ici 0)) ∧
      ConcaveOn ℝ (Ici 0) F ∧ DifferentiableOn ℝ F (Ici 0) ∧
      ∀ w : ℝ, 0 ≤ w → -1 ≤ derivWithin F (Ici 0) w :=
  ⟨G.Fsol V, G.Fsol_isSol V, fun H hH => G.unique V _ H (G.Fsol_isSol V) hH,
    G.Fsol_concave V hV, G.Fsol_diffOn V, G.Fsol_deriv_ge V hV⟩

end GP
end L4Gen

namespace DoubleMoralHazard.Baseline.L4Case2

open DoubleMoralHazard.Baseline

lemma betaO_pos (P : Params) (h : P.mu * P.p * P.Ru < P.c) : 0 < P.betaO := by
  unfold Params.betaO Params.beta
  have := P.mu_pos; have := P.p_lt_one
  apply div_pos _ (by linarith)
  rw [sub_pos, lt_div_iff₀ P.mu_pos]; linarith

noncomputable def G2 (P : Params) (h : P.mu * P.p * P.Ru < P.c) : L4Gen.GP :=
  ⟨P.r, P.mu * P.p, P.mu * (1 - P.p), P.Ru, P.betaO, P.r_pos, mul_pos P.mu_pos P.p_pos,
    mul_nonneg P.mu_pos.le (by linarith [P.p_lt_one]), P.Ru_pos, betaO_pos P h⟩

lemma wb_eq (P : Params) (h : P.mu * P.p * P.Ru < P.c) : (G2 P h).wb = P.wbar2 := by
  simp only [L4Gen.GP.wb, G2, Params.wbar2, Params.betaO, Params.beta]
  have := P.mu_pos; have := P.p_lt_one
  have h1 : (1 - P.p) ≠ 0 := by linarith
  field_simp
  ring

lemma iff_sol (P : Params) (h : P.mu * P.p * P.Ru < P.c) (F : ℝ → ℝ) :
    IsSol2 P F ↔ (G2 P h).IsSolG P.Vbar F := by
  unfold IsSol2 L4Gen.GP.IsSolG
  rw [wb_eq]
  simp only [G2]

lemma Vbar_nonneg (P : Params) : 0 ≤ P.Vbar := by
  unfold Params.Vbar
  exact div_nonneg (by linarith [P.effort_worthwhile]) P.r_pos.le

end DoubleMoralHazard.Baseline.L4Case2

open DoubleMoralHazard.Baseline Set in
theorem solution (P : Params) (hcase : P.mu * P.p * P.Ru < P.c ∧ P.c < P.mu * P.Ru) :
    ∃ F : ℝ → ℝ, IsSol2 P F ∧
      (∀ G : ℝ → ℝ, IsSol2 P G → EqOn G F (Ici 0)) ∧
      ConcaveOn ℝ (Ici 0) F ∧
      DifferentiableOn ℝ F (Ici 0) ∧
      ∀ w : ℝ, 0 ≤ w → -1 ≤ derivWithin F (Ici 0) w := by
  obtain ⟨F, hF, hU, hC, hD, hd⟩ := (L4Case2.G2 P hcase.1).main P.Vbar (L4Case2.Vbar_nonneg P)
  exact ⟨F, (L4Case2.iff_sol P hcase.1 F).2 hF,
    fun H hH => hU H ((L4Case2.iff_sol P hcase.1 H).1 hH), hC, hD, hd⟩
