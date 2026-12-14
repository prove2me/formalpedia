-- Prove2me | solution 1 for FracColorLocal.KrFree.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-14T00:51:08.968515+00:00
-- url     : https://prove2.me/submissions/3580ce12-32ed-4fcb-abc0-58b04fd7dfdd

import Mathlib
import Definitions.hex_8c.hex_b3.Def_FracColorLocal_KrFree_Shearer
import Definitions.hex_53.hex_24.Def_FracColorLocal_KrFree_Potential

open FracColorLocal.KrFree OAI.CliqueFreeIndependence.WeightedGraph MeasureTheory

noncomputable def w14_FracColorLocal_KrFree_lemma_4_1_K (τ d : ℝ) : ℝ := (1 - τ) / (1 + τ * (d - 1))
noncomputable def w14_FracColorLocal_KrFree_lemma_4_1_K' (τ d : ℝ) : ℝ := (1 - τ) * (-τ / (1 + τ * (d - 1)) ^ 2)
noncomputable def w14_FracColorLocal_KrFree_lemma_4_1_D (d : ℝ) : ℝ := ∫ τ in (0:ℝ)..1, w14_FracColorLocal_KrFree_lemma_4_1_K' τ d

theorem w14_FracColorLocal_KrFree_lemma_4_1_pos {τ d : ℝ} (hd : 0 < d) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) : 0 < 1 + τ * (d - 1) := by
  rcases eq_or_lt_of_le h1 with rfl | h
  · linarith
  · nlinarith [mul_nonneg h0 hd.le]

theorem w14_FracColorLocal_KrFree_lemma_4_1_contK {d : ℝ} (hd : 0 < d) :
    ContinuousOn (fun τ => w14_FracColorLocal_KrFree_lemma_4_1_K τ d) (Set.uIcc (0:ℝ) 1) := by
  unfold w14_FracColorLocal_KrFree_lemma_4_1_K
  refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
  intro τ hτ
  rw [Set.uIcc_of_le zero_le_one] at hτ
  exact (w14_FracColorLocal_KrFree_lemma_4_1_pos hd hτ.1 hτ.2).ne'

theorem w14_FracColorLocal_KrFree_lemma_4_1_contK' {d : ℝ} (hd : 0 < d) :
    ContinuousOn (fun τ => w14_FracColorLocal_KrFree_lemma_4_1_K' τ d) (Set.uIcc (0:ℝ) 1) := by
  unfold w14_FracColorLocal_KrFree_lemma_4_1_K'
  refine ContinuousOn.mul (by fun_prop) (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
  intro τ hτ
  rw [Set.uIcc_of_le zero_le_one] at hτ
  exact pow_ne_zero 2 (w14_FracColorLocal_KrFree_lemma_4_1_pos hd hτ.1 hτ.2).ne'

theorem w14_FracColorLocal_KrFree_lemma_4_1_rep {d : ℝ} (hd : 0 < d) : shearerF d = ∫ τ in (0:ℝ)..1, w14_FracColorLocal_KrFree_lemma_4_1_K τ d := by
  by_cases h1 : d = 1
  · subst h1
    have : ∀ τ : ℝ, w14_FracColorLocal_KrFree_lemma_4_1_K τ 1 = 1 - τ := by intro τ; simp [w14_FracColorLocal_KrFree_lemma_4_1_K]
    simp only [this]
    rw [intervalIntegral.integral_sub (by simp) (by simp)]
    simp [shearerF]
    norm_num
  · have hc : d - 1 ≠ 0 := sub_ne_zero.mpr h1
    set c := d - 1 with hcdef
    have hderiv : ∀ τ ∈ Set.uIcc (0:ℝ) 1,
        HasDerivAt (fun τ => -(τ / c) + (1 + 1 / c) / c * Real.log (1 + τ * c)) (w14_FracColorLocal_KrFree_lemma_4_1_K τ d) τ := by
      intro τ hτ
      rw [Set.uIcc_of_le zero_le_one] at hτ
      have hp := w14_FracColorLocal_KrFree_lemma_4_1_pos hd hτ.1 hτ.2
      have h1 : HasDerivAt (fun τ : ℝ => 1 + τ * c) c τ := by
        simpa using ((hasDerivAt_id τ).mul_const c).const_add 1
      have h2 := h1.log hp.ne'
      have h3 := ((hasDerivAt_id τ).div_const c).neg.add (h2.const_mul ((1 + 1 / c) / c))
      have hp2 : (1 + τ * c) ≠ 0 := hp.ne'
      have e : w14_FracColorLocal_KrFree_lemma_4_1_K τ d =
          -(1 / c) + (1 + 1 / c) / c * (c / (1 + τ * c)) := by
        unfold w14_FracColorLocal_KrFree_lemma_4_1_K
        rw [← hcdef]
        field_simp
        ring
      rw [e]
      exact h3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((w14_FracColorLocal_KrFree_lemma_4_1_contK hd).intervalIntegrable)]
    have hd1 : 1 + c = d := by rw [hcdef]; ring
    simp only [shearerF, hd.ne', h1, if_false, one_mul, zero_mul, add_zero, Real.log_one,
      mul_zero, zero_div, neg_zero, sub_zero, hd1]
    rw [← hcdef]
    field_simp
    ring

theorem w14_FracColorLocal_KrFree_lemma_4_1_hasDeriv {d : ℝ} (hd : 0 < d) :
    HasDerivAt (fun d => ∫ τ in (0:ℝ)..1, w14_FracColorLocal_KrFree_lemma_4_1_K τ d) (w14_FracColorLocal_KrFree_lemma_4_1_D d) d := by
  set m : ℝ := min 1 (d / 2) with hm
  have hm0 : 0 < m := lt_min one_pos (by linarith)
  have hs : Set.Ioi (d / 2) ∈ nhds d := Ioi_mem_nhds (by linarith)
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 1)
    (F := fun d τ => w14_FracColorLocal_KrFree_lemma_4_1_K τ d) (F' := fun d τ => w14_FracColorLocal_KrFree_lemma_4_1_K' τ d) (x₀ := d)
    (bound := fun _ => 1 / m ^ 2) hs
    (Filter.Eventually.of_forall (fun x =>
      (by unfold w14_FracColorLocal_KrFree_lemma_4_1_K; fun_prop : Measurable fun τ => w14_FracColorLocal_KrFree_lemma_4_1_K τ x).aestronglyMeasurable))
    ((w14_FracColorLocal_KrFree_lemma_4_1_contK hd).intervalIntegrable)
    ((by unfold w14_FracColorLocal_KrFree_lemma_4_1_K'; fun_prop : Measurable fun τ => w14_FracColorLocal_KrFree_lemma_4_1_K' τ d).aestronglyMeasurable)
    ?_ (by simp) ?_
  · exact key.2
  · refine Filter.Eventually.of_forall (fun τ hτ x hx => ?_)
    rw [Set.uIoc_of_le zero_le_one] at hτ
    have hx' : d / 2 < x := hx
    have hx0 : 0 < x := by linarith
    have hA : m ≤ 1 + τ * (x - 1) := by
      have h1 : m ≤ 1 := min_le_left _ _
      have h2 : m ≤ x := (min_le_right _ _).trans hx'.le
      nlinarith [hτ.1, hτ.2]
    have hA0 : 0 < 1 + τ * (x - 1) := lt_of_lt_of_le hm0 hA
    unfold w14_FracColorLocal_KrFree_lemma_4_1_K'
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_neg, abs_of_nonneg (by linarith [hτ.2] : (0:ℝ) ≤ 1 - τ),
      abs_of_pos hτ.1, abs_of_pos (by positivity : (0:ℝ) < (1 + τ * (x - 1)) ^ 2)]
    have h3 : (1 - τ) * τ ≤ 1 := by nlinarith [hτ.1, hτ.2]
    have h4 : m ^ 2 ≤ (1 + τ * (x - 1)) ^ 2 := by nlinarith
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hτ.1, hτ.2, sq_nonneg m]
  · refine Filter.Eventually.of_forall (fun τ hτ x hx => ?_)
    rw [Set.uIoc_of_le zero_le_one] at hτ
    have hx' : d / 2 < x := hx
    have hx0 : 0 < x := by linarith
    have hp := w14_FracColorLocal_KrFree_lemma_4_1_pos hx0 hτ.1.le hτ.2
    have h1 : HasDerivAt (fun x : ℝ => 1 + τ * (x - 1)) τ x := by
      simpa using (((hasDerivAt_id x).sub_const 1).const_mul τ).const_add 1
    have h2 := (h1.inv hp.ne').const_mul (1 - τ)
    unfold w14_FracColorLocal_KrFree_lemma_4_1_K w14_FracColorLocal_KrFree_lemma_4_1_K'
    simpa [div_eq_mul_inv] using h2

theorem w14_FracColorLocal_KrFree_lemma_4_1_deriv {d : ℝ} (hd : 0 < d) : HasDerivAt shearerF (w14_FracColorLocal_KrFree_lemma_4_1_D d) d := by
  refine (w14_FracColorLocal_KrFree_lemma_4_1_hasDeriv hd).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hd] with x hx
  exact w14_FracColorLocal_KrFree_lemma_4_1_rep hx

theorem w14_FracColorLocal_KrFree_lemma_4_1_Dneg {d : ℝ} (hd : 0 < d) : w14_FracColorLocal_KrFree_lemma_4_1_D d < 0 := by
  have h := intervalIntegral.intervalIntegral_pos_of_pos_on
    (f := fun τ => -w14_FracColorLocal_KrFree_lemma_4_1_K' τ d) ((w14_FracColorLocal_KrFree_lemma_4_1_contK' hd).neg.intervalIntegrable) ?_ zero_lt_one
  · rw [intervalIntegral.integral_neg] at h
    unfold w14_FracColorLocal_KrFree_lemma_4_1_D
    linarith
  · intro τ hτ
    have hp := w14_FracColorLocal_KrFree_lemma_4_1_pos hd hτ.1.le hτ.2.le
    unfold w14_FracColorLocal_KrFree_lemma_4_1_K'
    have : 0 < (1 - τ) * (τ / (1 + τ * (d - 1)) ^ 2) :=
      mul_pos (by linarith [hτ.2]) (div_pos hτ.1 (by positivity))
    have e : -((1 - τ) * (-τ / (1 + τ * (d - 1)) ^ 2)) = (1 - τ) * (τ / (1 + τ * (d - 1)) ^ 2) := by
      ring
    rw [e]; exact this

theorem w14_FracColorLocal_KrFree_lemma_4_1_tangent {d t : ℝ} (hd : 0 < d) (ht : 0 < t) :
    shearerF d + w14_FracColorLocal_KrFree_lemma_4_1_D d * (t - d) ≤ shearerF t := by
  rw [w14_FracColorLocal_KrFree_lemma_4_1_rep hd, w14_FracColorLocal_KrFree_lemma_4_1_rep ht]
  unfold w14_FracColorLocal_KrFree_lemma_4_1_D
  rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_add
    ((w14_FracColorLocal_KrFree_lemma_4_1_contK hd).intervalIntegrable)
    (((w14_FracColorLocal_KrFree_lemma_4_1_contK' hd).intervalIntegrable).mul_const _)]
  refine intervalIntegral.integral_mono_on zero_le_one
    (((w14_FracColorLocal_KrFree_lemma_4_1_contK hd).intervalIntegrable).add (((w14_FracColorLocal_KrFree_lemma_4_1_contK' hd).intervalIntegrable).mul_const _))
    ((w14_FracColorLocal_KrFree_lemma_4_1_contK ht).intervalIntegrable) ?_
  intro τ hτ
  have hp := w14_FracColorLocal_KrFree_lemma_4_1_pos hd hτ.1 hτ.2
  have hq := w14_FracColorLocal_KrFree_lemma_4_1_pos ht hτ.1 hτ.2
  unfold w14_FracColorLocal_KrFree_lemma_4_1_K w14_FracColorLocal_KrFree_lemma_4_1_K'
  have h1 : (0:ℝ) ≤ 1 - τ := by linarith [hτ.2]
  have e : (1 - τ) / (1 + τ * (t - 1)) -
      ((1 - τ) / (1 + τ * (d - 1)) + (1 - τ) * (-τ / (1 + τ * (d - 1)) ^ 2) * (t - d)) =
      (1 - τ) * (τ * (t - d)) ^ 2 / ((1 + τ * (t - 1)) * (1 + τ * (d - 1)) ^ 2) := by
    field_simp
    ring
  have : 0 ≤ (1 - τ) * (τ * (t - d)) ^ 2 / ((1 + τ * (t - 1)) * (1 + τ * (d - 1)) ^ 2) := by
    positivity
  linarith

theorem w14_FracColorLocal_KrFree_lemma_4_1_scalar_lower {a d q : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hq : q ^ 2 = -a * deriv shearerF d) :
    a * shearerF d + d * q ^ 2 ≤ scalarU a q := by
  have hD : deriv shearerF d = w14_FracColorLocal_KrFree_lemma_4_1_D d := (w14_FracColorLocal_KrFree_lemma_4_1_deriv hd).deriv
  rw [hD] at hq
  have hneg := w14_FracColorLocal_KrFree_lemma_4_1_Dneg hd
  have hq0 : q ≠ 0 := by
    rintro rfl
    nlinarith
  unfold scalarU
  rw [if_neg hq0]
  have : Nonempty {t : ℝ // 0 < t} := ⟨⟨1, one_pos⟩⟩
  refine le_ciInf (fun t => ?_)
  have h := w14_FracColorLocal_KrFree_lemma_4_1_tangent hd t.2
  have h2 := mul_le_mul_of_nonneg_left h ha.le
  rw [hq]
  nlinarith

theorem solution {V : Type*} [Fintype V] (G : SimpleGraph V) (u s : V → ℝ)
    (hu : ∀ v, 0 < u v) (hiso : ∀ v, ∃ y, G.Adj v y) (hs : ∀ v, 0 < s v) :
    phiPot G u s ≤
      potential G u (fun v => Real.sqrt (-u v * deriv shearerF (weightedDegree G s v))) := by
  classical
  have hnm : ∀ v, neighborMass G s v = ∑ y, if G.Adj v y then s y else 0 := by
    intro v
    simp [neighborMass, mass, neighbors, Finset.sum_filter]
  have hdpos : ∀ v, 0 < weightedDegree G s v := by
    intro v
    unfold weightedDegree
    refine div_pos ?_ (hs v)
    rw [hnm]
    obtain ⟨y, hy⟩ := hiso v
    refine Finset.sum_pos' (fun y _ => by split_ifs <;> [exact (hs y).le; exact le_rfl])
      ⟨y, Finset.mem_univ y, by simp [hy, hs y]⟩
  set q : V → ℝ := fun v => Real.sqrt (-u v * deriv shearerF (weightedDegree G s v)) with hq
  have hq2 : ∀ v, q v ^ 2 = -u v * deriv shearerF (weightedDegree G s v) := by
    intro v
    refine Real.sq_sqrt ?_
    have h1 : deriv shearerF (weightedDegree G s v) < 0 := by
      rw [(w14_FracColorLocal_KrFree_lemma_4_1_deriv (hdpos v)).deriv]
      exact w14_FracColorLocal_KrFree_lemma_4_1_Dneg (hdpos v)
    nlinarith [hu v]
  have hq0 : ∀ v, 0 ≤ q v := fun v => Real.sqrt_nonneg _
  have hvert : ∀ v, u v * shearerF (weightedDegree G s v) + weightedDegree G s v * q v ^ 2 ≤
      scalarU (u v) (q v) := fun v => w14_FracColorLocal_KrFree_lemma_4_1_scalar_lower (hu v) (hdpos v) (hq2 v)
  have hdq : ∀ v, weightedDegree G s v * q v ^ 2 =
      ∑ y, if G.Adj v y then s y / s v * q v ^ 2 else 0 := by
    intro v
    unfold weightedDegree
    rw [hnm, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    split_ifs <;> simp
  have hcross : crossMass G q Finset.univ Finset.univ ≤ ∑ v, weightedDegree G s v * q v ^ 2 := by
    have h1 : ∑ v, weightedDegree G s v * q v ^ 2 =
        ∑ v, ∑ y, if G.Adj v y then s y / s v * q v ^ 2 else 0 :=
      Finset.sum_congr rfl (fun v _ => hdq v)
    have h2 : ∑ v, weightedDegree G s v * q v ^ 2 =
        ∑ v, ∑ y, if G.Adj y v then s v / s y * q y ^ 2 else 0 := by
      rw [h1, Finset.sum_comm]
    have h3 : 2 * crossMass G q Finset.univ Finset.univ ≤
        (∑ v, ∑ y, if G.Adj v y then s y / s v * q v ^ 2 else 0) +
        ∑ v, ∑ y, if G.Adj y v then s v / s y * q y ^ 2 else 0 := by
      unfold crossMass
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum (fun v _ => ?_)
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum (fun y _ => ?_)
      by_cases h : G.Adj v y
      · have h' : G.Adj y v := h.symm
        simp only [h, h', if_true]
        have hsv := hs v
        have hsy := hs y
        have e : s y / s v * q v ^ 2 + s v / s y * q y ^ 2 - 2 * (q v * q y) =
            (s y * q v - s v * q y) ^ 2 / (s v * s y) := by
          field_simp
          ring
        have : 0 ≤ (s y * q v - s v * q y) ^ 2 / (s v * s y) := by positivity
        linarith
      · have h' : ¬ G.Adj y v := fun h'' => h h''.symm
        simp [h, h']
    linarith
  unfold phiPot potential potentialOn
  have hsum := Finset.sum_le_sum (fun v (_ : v ∈ Finset.univ) => hvert v)
  rw [Finset.sum_add_distrib] at hsum
  linarith
