-- Prove2me | solution 1 for OpaqueQueue.Equilibrium.unique_maximizer
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T20:19:09.011687+00:00
-- url     : https://prove2.me/submissions/84228b0b-aa18-4f97-af25-130e6fa017f2

import Mathlib
import Definitions.hex_5b.hex_71.Def_OpaqueQueue_Equilibrium_Model

open OpaqueQueue.Equilibrium Real Set Filter

namespace OpqUSolB

noncomputable def E (P : Params) (n : ℕ) : ℝ := Real.exp (v P n / P.θ)
noncomputable def L (P : Params) (n : ℕ) (y : ℝ) : ℝ := y * E P n + 1 - y

lemma E_pos (P : Params) (n : ℕ) : 0 < E P n := Real.exp_pos _

lemma L_pos (P : Params) (n : ℕ) (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) : 0 < L P n y := by
  unfold L
  have := E_pos P n
  rcases eq_or_lt_of_le hy.2 with h | h
  · rw [h]; linarith
  · nlinarith [hy.1]

lemma log_L_bound (P : Params) (n : ℕ) (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
    |Real.log (L P n y)| ≤ |v P n / P.θ| := by
  have hE := E_pos P n
  have hlogE : Real.log (E P n) = v P n / P.θ := by unfold E; exact Real.log_exp _
  have hL := L_pos P n y hy
  rw [← hlogE]
  rcases le_total 1 (E P n) with h | h
  · have h1 : 1 ≤ L P n y := by unfold L; nlinarith [hy.1]
    have h2 : L P n y ≤ E P n := by unfold L; nlinarith [hy.2]
    rw [abs_of_nonneg (Real.log_nonneg h1), abs_of_nonneg (Real.log_nonneg h)]
    exact Real.log_le_log hL h2
  · have h1 : L P n y ≤ 1 := by unfold L; nlinarith [hy.1]
    have h2 : E P n ≤ L P n y := by unfold L; nlinarith [hy.2]
    rw [abs_of_nonpos (Real.log_nonpos hL.le h1), abs_of_nonpos (Real.log_nonpos hE.le h)]
    exact neg_le_neg (Real.log_le_log hE h2)

lemma v_bound (P : Params) (hS : P.Standing) (n : ℕ) :
    |v P n / P.θ| ≤ (|P.R - P.p| + P.C / P.mu * n) / P.θ := by
  have hθ := hS.2.2.2.2
  rw [abs_div, abs_of_pos hθ]
  apply div_le_div_of_nonneg_right _ hθ.le
  unfold v
  have : 0 ≤ P.C / P.mu * (n : ℝ) := by
    have := hS.2.2.1; have := hS.2.1; positivity
  calc |P.R - P.p - P.C / P.mu * n| ≤ |P.R - P.p| + |P.C / P.mu * n| := abs_sub _ _
    _ = |P.R - P.p| + P.C / P.mu * n := by rw [abs_of_nonneg this]

/-- Results for a general prior `g`. -/
theorem general (P : Params) (hS : P.Standing) (g : ℕ → ℝ) (hg0 : ∀ n, 0 ≤ g n)
    (hgpos : 0 < g 0) (hgs : Summable g) (hgm : Summable (fun n : ℕ => (n : ℝ) * g n)) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (obj P g) ∧ ∃! x : ℝ, IsOptimal P g x := by
  have hθ := hS.2.2.2.2
  set u : ℕ → ℝ := fun n => g n * ((|P.R - P.p| + P.C / P.mu * n) / P.θ) with hu
  have hus : Summable u := by
    have : u = fun n => (|P.R - P.p| / P.θ) * g n + (P.C / P.mu / P.θ) * ((n : ℝ) * g n) := by
      funext n; simp only [hu]; ring
    rw [this]; exact (hgs.mul_left _).add (hgm.mul_left _)
  have hbound : ∀ n, ∀ y ∈ Icc (0:ℝ) 1, ‖g n * Real.log (L P n y)‖ ≤ u n := by
    intro n y hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg0 n)]
    exact mul_le_mul_of_nonneg_left ((log_L_bound P n y hy).trans (v_bound P hS n)) (hg0 n)
  have hsum : ∀ y ∈ Icc (0:ℝ) 1, Summable (fun n => g n * Real.log (L P n y)) :=
    fun y hy => Summable.of_norm_bounded hus (fun n => hbound n y hy)
  have hobj : ∀ y, obj P g y = P.θ * ∑' n, g n * Real.log (L P n y) := fun y => rfl
  have hLaff : ∀ n (x y a b : ℝ), a + b = 1 → L P n (a * x + b * y) = a * L P n x + b * L P n y := by
    intro n x y a b hab; unfold L
    have : b = 1 - a := by linarith
    subst this; ring
  -- termwise concavity
  have hterm : ∀ n, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a * (g n * Real.log (L P n x)) + b * (g n * Real.log (L P n y)) ≤
        g n * Real.log (L P n (a * x + b * y)) := by
    intro n x hx y hy a b ha hb hab
    have := strictConcaveOn_log_Ioi.concaveOn.2 (show L P n x ∈ Ioi 0 from L_pos P n x hx)
      (show L P n y ∈ Ioi 0 from L_pos P n y hy) ha hb hab
    simp only [smul_eq_mul] at this
    rw [hLaff n x y a b hab]
    have := mul_le_mul_of_nonneg_left this (hg0 n)
    linarith
  have hmem : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a * x + b * y ∈ Icc (0:ℝ) 1 := by
    intro x hx y hy a b ha hb hab
    have := (convex_Icc (0:ℝ) 1) hx hy ha hb hab
    simpa [smul_eq_mul] using this
  have hcomb : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, ∀ a b : ℝ,
      a * obj P g x + b * obj P g y =
        P.θ * ∑' n, (a * (g n * Real.log (L P n x)) + b * (g n * Real.log (L P n y))) := by
    intro x hx y hy a b
    rw [hobj, hobj, ((hsum x hx).mul_left a).tsum_add ((hsum y hy).mul_left b), tsum_mul_left,
      tsum_mul_left]
    ring
  have hconc : ConcaveOn ℝ (Icc (0 : ℝ) 1) (obj P g) := by
    refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    rw [hcomb x hx y hy, hobj]
    apply mul_le_mul_of_nonneg_left _ hθ.le
    exact (((hsum x hx).mul_left a).add ((hsum y hy).mul_left b)).tsum_le_tsum
      (fun n => hterm n x hx y hy a b ha hb hab) (hsum _ (hmem x hx y hy a b ha hb hab))
  -- strict concavity
  have hE0 : E P 0 ≠ 1 := by
    have : 0 < v P 0 / P.θ := by
      unfold v; simp only [Nat.cast_zero, mul_zero, sub_zero]
      exact div_pos (by linarith [hS.2.2.2.1]) hθ
    unfold E; intro h
    have := Real.add_one_lt_exp this.ne'
    linarith
  have hstrict : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, x ≠ y →
      (obj P g x + obj P g y) / 2 < obj P g ((1/2) * x + (1/2) * y) := by
    intro x hx y hy hxy
    have e : (obj P g x + obj P g y) / 2 = (1/2) * obj P g x + (1/2) * obj P g y := by ring
    rw [e, hcomb x hx y hy, hobj]
    apply mul_lt_mul_of_pos_left _ hθ
    refine Summable.tsum_lt_tsum (i := 0) (fun n => hterm n x hx y hy _ _ (by norm_num)
      (by norm_num) (by norm_num)) ?_ (((hsum x hx).mul_left _).add ((hsum y hy).mul_left _))
      (hsum _ (hmem x hx y hy _ _ (by norm_num) (by norm_num) (by norm_num)))
    have hne : L P 0 x ≠ L P 0 y := by
      unfold L; intro h
      apply hxy
      have : (x - y) * (E P 0 - 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h1 | h1
      · linarith
      · exact absurd (by linarith) hE0
    have := strictConcaveOn_log_Ioi.2 (show L P 0 x ∈ Ioi 0 from L_pos P 0 x hx)
      (show L P 0 y ∈ Ioi 0 from L_pos P 0 y hy) hne (by norm_num : (0:ℝ) < 1/2)
      (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    simp only [smul_eq_mul] at this
    rw [hLaff 0 x y _ _ (by norm_num)]
    have := mul_lt_mul_of_pos_left this hgpos
    linarith
  refine ⟨hconc, ?_⟩
  -- existence
  have hcont : ContinuousOn (obj P g) (Icc (0:ℝ) 1) := by
    have : ContinuousOn (fun y => ∑' n, g n * Real.log (L P n y)) (Icc (0:ℝ) 1) := by
      refine continuousOn_tsum (fun n => ?_) hus (fun n y hy => hbound n y hy)
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.log
      · unfold L; fun_prop
      · intro y hy; exact (L_pos P n y hy).ne'
    exact this.const_smul P.θ |>.congr (fun y _ => by simp [hobj, smul_eq_mul])
  obtain ⟨x, hx, hxmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hcont
  refine ⟨x, ⟨hx, fun y hy => hxmax hy⟩, ?_⟩
  rintro y ⟨hy, hymax⟩
  by_contra hne
  have h1 := hstrict x hx y hy (Ne.symm hne)
  have h2 := hymax _ (hmem x hx y hy (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num))
  have h4 : obj P g y ≤ obj P g x := hxmax hy
  linarith

end OpqUSolB

namespace OpqUSolB

lemma jp_bounds (P : Params) (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) (i : ℕ) :
    0 ≤ joinProb P q i ∧ joinProb P q i ≤ 1 := by
  have hL := L_pos P i q hq
  have hE := E_pos P i
  have e : joinProb P q i = q * E P i / L P i q := by
    unfold joinProb L E; congr 1; ring
  rw [e]
  constructor
  · exact div_nonneg (mul_nonneg hq.1 hE.le) hL.le
  · rw [div_le_one hL]; unfold L; linarith [hq.2]

lemma weight_nonneg (P : Params) (hS : P.Standing) (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) (k : ℕ) :
    0 ≤ weight P q k := by
  unfold weight
  have hρ : 0 < rho P := div_pos hS.1 hS.2.1
  exact mul_nonneg (pow_nonneg hρ.le _) (Finset.prod_nonneg (fun i _ => (jp_bounds P q hq i).1))

lemma weight_succ (P : Params) (q : ℝ) (k : ℕ) :
    weight P q (k + 1) = weight P q k * (rho P * joinProb P q k) := by
  unfold weight; rw [pow_succ, Finset.prod_range_succ]; ring

lemma summable_n_weight (P : Params) (hS : P.Standing) (q : ℝ) (hq : Admissible P q) :
    Summable (fun n : ℕ => (n : ℝ) * weight P q n) := by
  obtain ⟨hqI, hsum⟩ := hq
  have hρ : 0 < rho P := div_pos hS.1 hS.2.1
  have hθ := hS.2.2.2.2
  rcases eq_or_lt_of_le hqI.2 with h1 | h1
  · -- q = 1
    have hjp : ∀ i, joinProb P q i = 1 := by
      intro i; rw [h1]; unfold joinProb
      have := Real.exp_pos (v P i / P.θ)
      rw [show 1 - (1:ℝ) + 1 * Real.exp (v P i / P.θ) = Real.exp (v P i / P.θ) by ring,
        one_mul, div_self this.ne']
    have hw : ∀ k, weight P q k = rho P ^ k := by
      intro k; unfold weight; simp [hjp]
    have hsum' : Summable (fun k => rho P ^ k) := hsum.congr hw
    have hn : ‖rho P‖ < 1 := (summable_geometric_iff_norm_lt_one (ξ := rho P)).1 hsum'
    have := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hn
    refine this.congr (fun n => ?_)
    rw [hw, pow_one]
  · -- q < 1: ratio test
    set δ := (1 - q) / (4 * rho P) with hδ
    have hδpos : 0 < δ := div_pos (by linarith) (by positivity)
    have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ E P n ≤ δ := by
      set a := (P.R - P.p) / P.θ
      set c := P.C / P.mu / P.θ
      have hc : 0 < c := div_pos (div_pos hS.2.2.1 hS.2.1) hθ
      obtain ⟨N, hN⟩ := exists_nat_gt ((a - Real.log δ) / c)
      refine Filter.eventually_atTop.2 ⟨N + 1, fun n hn => ⟨by omega, ?_⟩⟩
      unfold E
      have hvn : v P n / P.θ = a - c * n := by
        unfold v; simp only [a, c]; field_simp
      rw [hvn, ← Real.exp_log hδpos]
      apply Real.exp_le_exp.2
      have : (N : ℝ) ≤ n := by exact_mod_cast (by omega : N ≤ n)
      have h2 : a - Real.log δ < c * n := by
        rw [div_lt_iff₀ hc] at hN; nlinarith
      linarith
    refine summable_of_ratio_norm_eventually_le (r := 1/2) (by norm_num) ?_
    filter_upwards [hev] with n ⟨hn1, hEn⟩
    have hw := weight_nonneg P hS q hqI n
    have hjp : joinProb P q n ≤ E P n / (1 - q) := by
      have hL := L_pos P n q hqI
      have e : joinProb P q n = q * E P n / L P n q := by
        unfold joinProb L E; congr 1; ring
      rw [e, div_le_div_iff₀ hL (by linarith)]
      have hE := E_pos P n
      unfold L
      nlinarith [mul_nonneg (mul_nonneg hqI.1 hE.le) hE.le, mul_nonneg hE.le (sq_nonneg (1 - q))]
    have hjp2 : rho P * joinProb P q n ≤ 1 / 4 := by
      calc rho P * joinProb P q n ≤ rho P * (E P n / (1 - q)) :=
            mul_le_mul_of_nonneg_left hjp hρ.le
        _ ≤ rho P * (δ / (1 - q)) := by
            apply mul_le_mul_of_nonneg_left _ hρ.le
            exact div_le_div_of_nonneg_right hEn (by linarith)
        _ = 1 / 4 := by rw [hδ]; field_simp
    have hjp0 : 0 ≤ rho P * joinProb P q n := mul_nonneg hρ.le (jp_bounds P q hqI n).1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, weight_succ,
      abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have hn : (1:ℝ) ≤ n := by exact_mod_cast hn1
    push_cast
    have : (↑n + 1) * (weight P q n * (rho P * joinProb P q n)) ≤ (↑n + 1) * (weight P q n * (1/4)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hjp2 hw) (by positivity)
    nlinarith

end OpqUSolB

open OpqUSolB in
theorem solution (P : Params) (hS : P.Standing) (q : ℝ) (hq : Admissible P q) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (obj P (stat P q)) ∧
      ∃! x : ℝ, IsOptimal P (stat P q) x := by
  have hqI := hq.1
  have hsum := hq.2
  set S := ∑' k, weight P q k with hSdef
  have hw0 : weight P q 0 = 1 := by simp [weight]
  have hS1 : 1 ≤ S := by
    rw [← hw0]
    exact hsum.le_tsum 0 (fun j _ => weight_nonneg P hS q hqI j)
  have hSpos : 0 < S := by linarith
  have hstat : ∀ n, stat P q n = weight P q n / S := fun n => rfl
  apply general P hS (stat P q)
  · intro n; rw [hstat]; exact div_nonneg (weight_nonneg P hS q hqI n) hSpos.le
  · rw [hstat, hw0]; exact one_div_pos.2 hSpos
  · exact (hsum.div_const S).congr (fun n => (hstat n).symm)
  · have := (summable_n_weight P hS q hq).div_const S
    refine this.congr (fun n => ?_)
    rw [hstat, mul_div_assoc]
