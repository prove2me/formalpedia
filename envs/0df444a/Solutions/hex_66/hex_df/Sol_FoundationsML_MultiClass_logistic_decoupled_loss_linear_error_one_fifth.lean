-- Prove2me | solution 1 for FoundationsML.MultiClass.logistic_decoupled_loss_linear_error_one_fifth
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:03:49.229731+00:00
-- url     : https://prove2.me/submissions/8eea35cf-1758-40d0-8686-58ee89a6ee18

import Mathlib

open Finset Filter Topology

namespace LSLAux

lemma tangent {ℓ : ℝ → ℝ} (hcv : ConvexOn ℝ Set.univ ℓ) (hd : Differentiable ℝ ℓ) (a b : ℝ) :
    ℓ a + deriv ℓ a * (b - a) ≤ ℓ b := by
  rcases lt_trichotomy a b with h | rfl | h
  · have := hcv.deriv_le_slope (Set.mem_univ a) (Set.mem_univ b) h (hd a)
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at this
    linarith
  · simp
  · have := hcv.slope_le_deriv (Set.mem_univ b) (Set.mem_univ a) h (hd a)
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at this
    linarith

lemma t_hasDeriv {ℓ : ℝ → ℝ} (hd2 : Differentiable ℝ (deriv ℓ)) (u : ℝ) :
    HasDerivAt (fun x => deriv ℓ x - deriv ℓ (-x))
      (deriv (deriv ℓ) u + deriv (deriv ℓ) (-u)) u := by
  have h2 : HasDerivAt (fun x => deriv ℓ (-x)) (deriv (deriv ℓ) (-u) * -1) u :=
    (hd2 (-u)).hasDerivAt.comp u (hasDerivAt_neg u)
  exact ((hd2 u).hasDerivAt.fun_sub h2).congr_deriv (by ring)

lemma t_bounds {ℓ : ℝ → ℝ} (hd2 : Differentiable ℝ (deriv ℓ)) {m M τ : ℝ}
    (hmM : ∀ u, |u| ≤ τ → m ≤ deriv (deriv ℓ) u ∧ deriv (deriv ℓ) u ≤ M)
    {x : ℝ} (hx0 : 0 ≤ x) (hxτ : x ≤ τ) :
    2 * m * x ≤ deriv ℓ x - deriv ℓ (-x) ∧ deriv ℓ x - deriv ℓ (-x) ≤ 2 * M * x := by
  rcases hx0.eq_or_lt with rfl | hx
  · simp
  have hcont : Continuous (fun x => deriv ℓ x - deriv ℓ (-x)) :=
    hd2.continuous.sub (hd2.continuous.comp continuous_neg)
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun x => deriv ℓ x - deriv ℓ (-x))
    (fun u => deriv (deriv ℓ) u + deriv (deriv ℓ) (-u)) hx hcont.continuousOn
    (fun u _ => t_hasDeriv hd2 u)
  simp only [neg_zero, sub_self, sub_zero] at hξeq
  have h1 := hmM ξ (by rw [abs_of_pos hξ.1]; linarith [hξ.2])
  have h2 := hmM (-ξ) (by rw [abs_neg, abs_of_pos hξ.1]; linarith [hξ.2])
  rw [eq_div_iff hx.ne'] at hξeq
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

lemma t_large {ℓ : ℝ → ℝ} (hpos : ∀ x, 0 < ℓ x) (hcv : ConvexOn ℝ Set.univ ℓ)
    (hd : Differentiable ℝ ℓ) (hbdd : BddBelow (Set.range fun x => ℓ x - x)) {T : ℝ} (hT : T < 1) :
    ∃ X, 0 ≤ X ∧ T < deriv ℓ X - deriv ℓ (-X) := by
  obtain ⟨C, hC⟩ := hbdd
  have hC' : ∀ x, C ≤ ℓ x - x := fun x => hC ⟨x, rfl⟩
  set K0 := 2 * ℓ 0 - C
  have hK0 : 0 < K0 := by have := hC' 0; have := hpos 0; simp at *; linarith
  set X := K0 / (1 - T) + 1
  have h1T : 0 < 1 - T := by linarith
  have hX : 0 < X := by positivity
  refine ⟨X, hX.le, ?_⟩
  have ta := tangent hcv hd X 0
  have tb := tangent hcv hd (-X) 0
  have hlX := hC' X
  have hp := hpos (-X)
  have key : X - K0 ≤ (deriv ℓ X - deriv ℓ (-X)) * X := by nlinarith
  have hKX : K0 < (1 - T) * X := by
    have : (1 - T) * X = K0 + (1 - T) := by
      simp only [X]; field_simp
    linarith
  nlinarith

lemma ident {n : ℕ} (p : Fin n → ℝ) (a : Fin n → Fin n → ℝ) (x D : Fin n → Fin 2 → ℝ) :
    ∑ s, p s * (-(∑ i, D s i * x s i) + ∑ z, a z s * ∑ i, D z i * x s i) =
    ∑ z, ∑ i, D z i * ∑ s, p s * (a z s - if z = s then 1 else 0) * x s i := by
  have h1 : ∀ z i, D z i * ∑ s, p s * (a z s - if z = s then 1 else 0) * x s i =
      ∑ s, p s * a z s * (D z i * x s i) - p z * (D z i * x z i) := by
    intro z i
    rw [mul_sum]
    have : ∀ s, D z i * (p s * (a z s - if z = s then 1 else 0) * x s i) =
        p s * a z s * (D z i * x s i) - if z = s then p s * (D z i * x s i) else 0 := by
      intro s; split_ifs <;> ring
    simp only [this, sum_sub_distrib, sum_ite_eq, mem_univ, if_true]
  simp only [h1, sum_sub_distrib]
  have h2 : ∀ s, p s * (-(∑ i, D s i * x s i) + ∑ z, a z s * ∑ i, D z i * x s i) =
      ∑ z, ∑ i, p s * a z s * (D z i * x s i) - ∑ i, p s * (D s i * x s i) := by
    intro s
    simp only [mul_add, mul_neg, mul_sum]
    ring_nf
  simp only [h2, sum_sub_distrib]
  rw [sum_comm (s := univ) (t := univ)]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm]

lemma gradient_zero (d : ℝ → ℝ) {c α r q : ℝ}
    (hr6 : α * c * (d (2 * r * c) - d (-(2 * r * c))) + (1 / 4 - α) * (d r - d (-r)) = α * c)
    (hq8 : (1 / 4 - α) * (d q - d (-q)) + 2 * c * α * (d (q * c) - d (-(q * c))) = 1 / 4 - α)
    (z : Fin 8) (i : Fin 2) :
    ∑ s, (![α, 1/4 - α, α, 1/4 - α, α, 1/4 - α, α, 1/4 - α] : Fin 8 → ℝ) s *
      (d (∑ j, (![![r, r], ![0, q], ![-r, r], ![-q, 0], ![-r, -r], ![0, -q], ![r, -r], ![q, 0]] :
          Fin 8 → Fin 2 → ℝ) z j *
        (![![c, c], ![0, 1], ![-c, c], ![-1, 0], ![-c, -c], ![0, -1], ![c, -c], ![1, 0]] :
          Fin 8 → Fin 2 → ℝ) s j) - if z = s then 1 else 0) *
      (![![c, c], ![0, 1], ![-c, c], ![-1, 0], ![-c, -c], ![0, -1], ![c, -c], ![1, 0]] :
          Fin 8 → Fin 2 → ℝ) s i = 0 := by
  fin_cases z <;> fin_cases i <;>
    simp [Fin.sum_univ_eight, Fin.sum_univ_two] <;> ring_nf at hr6 hq8 ⊢ <;>
    first | ring1 | linear_combination hr6 | linear_combination -hr6 | linear_combination hq8 | linear_combination -hq8

lemma realizable {c : ℝ} (hc0 : 0 < c) (hcc : c * c = 1 / 2) :
    ∀ s z : Fin 8, z ≠ s →
      ∑ i, (![![c, c], ![0, 1], ![-c, c], ![-1, 0], ![-c, -c], ![0, -1], ![c, -c], ![1, 0]] :
          Fin 8 → Fin 2 → ℝ) z i *
        (![![c, c], ![0, 1], ![-c, c], ![-1, 0], ![-c, -c], ![0, -1], ![c, -c], ![1, 0]] :
          Fin 8 → Fin 2 → ℝ) s i <
      ∑ i, (![![c, c], ![0, 1], ![-c, c], ![-1, 0], ![-c, -c], ![0, -1], ![c, -c], ![1, 0]] :
          Fin 8 → Fin 2 → ℝ) s i *
        (![![c, c], ![0, 1], ![-c, c], ![-1, 0], ![-c, -c], ![0, -1], ![c, -c], ![1, 0]] :
          Fin 8 → Fin 2 → ℝ) s i := by
  have hc1 : c < 1 := by nlinarith
  intro s z hzs
  fin_cases s <;> fin_cases z <;> simp [Fin.sum_univ_two] at hzs ⊢ <;> linarith

lemma config {ℓ : ℝ → ℝ} (hcv : ConvexOn ℝ Set.univ ℓ) (hd : Differentiable ℝ ℓ)
    {c α r q : ℝ} (hc0 : 0 < c) (hcc : c * c = 1 / 2) (hα : 0 < α) (hα20 : α ≤ 1 / 20)
    (hr6 : α * c * (deriv ℓ (2 * r * c) - deriv ℓ (-(2 * r * c))) +
      (1 / 4 - α) * (deriv ℓ r - deriv ℓ (-r)) = α * c)
    (hq8 : (1 / 4 - α) * (deriv ℓ q - deriv ℓ (-q)) +
      2 * c * α * (deriv ℓ (q * c) - deriv ℓ (-(q * c))) = 1 / 4 - α)
    (hq2r : 2 * r < q) :
    ∃ (x : Fin 8 → Fin 2 → ℝ) (p : Fin 8 → ℝ) (Wt : Fin 8 → Fin 2 → ℝ),
      (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1 ∧
      (∀ s z, z ≠ s → ∑ i, Wt z i * x s i < ∑ i, Wt s i * x s i) ∧
      ∃ V : Fin 8 → Fin 2 → ℝ,
        (∀ U : Fin 8 → Fin 2 → ℝ,
          ∑ s, p s * (-(∑ i, V s i * x s i) + ∑ z, ℓ (∑ i, V z i * x s i)) ≤
            ∑ s, p s * (-(∑ i, U s i * x s i) + ∑ z, ℓ (∑ i, U z i * x s i))) ∧
        ∀ g : Fin 8 → Fin 8, (∀ s z, ∑ i, V z i * x s i ≤ ∑ i, V (g s) i * x s i) →
          4 * α ≤ ∑ s, if g s = s then 0 else p s := by
  classical
  have hc1 : c < 1 := by nlinarith
  refine ⟨![![c, c], ![0, 1], ![-c, c], ![-1, 0], ![-c, -c], ![0, -1], ![c, -c], ![1, 0]],
    ![α, 1/4 - α, α, 1/4 - α, α, 1/4 - α, α, 1/4 - α],
    ![![c, c], ![0, 1], ![-c, c], ![-1, 0], ![-c, -c], ![0, -1], ![c, -c], ![1, 0]],
    ?_, ?_, ?_,
      ⟨![![r, r], ![0, q], ![-r, r], ![-q, 0], ![-r, -r], ![0, -q], ![r, -r], ![q, 0]], ?_, ?_⟩⟩
  · intro s; fin_cases s <;> simp <;> linarith
  · simp [Fin.sum_univ_eight]; ring
  · exact realizable hc0 hcc
  · intro U
    set x : Fin 8 → Fin 2 → ℝ :=
      ![![c, c], ![0, 1], ![-c, c], ![-1, 0], ![-c, -c], ![0, -1], ![c, -c], ![1, 0]] with hx
    set p : Fin 8 → ℝ := ![α, 1/4 - α, α, 1/4 - α, α, 1/4 - α, α, 1/4 - α] with hp
    set V : Fin 8 → Fin 2 → ℝ :=
      ![![r, r], ![0, q], ![-r, r], ![-q, 0], ![-r, -r], ![0, -q], ![r, -r], ![q, 0]] with hV
    have hp0 : ∀ s, 0 ≤ p s := by intro s; fin_cases s <;> simp [p] <;> linarith
    set D : Fin 8 → Fin 2 → ℝ := fun z i => U z i - V z i
    set a : Fin 8 → Fin 8 → ℝ := fun z s => deriv ℓ (∑ j, V z j * x s j)
    have hG : ∀ z i, ∑ s, p s * (a z s - if z = s then 1 else 0) * x s i = 0 :=
      fun z i => gradient_zero (deriv ℓ) hr6 hq8 z i
    have hzero : ∑ s, p s * (-(∑ i, D s i * x s i) + ∑ z, a z s * ∑ i, D z i * x s i) = 0 := by
      rw [ident]; simp [hG]
    have hDx : ∀ z s, ∑ i, D z i * x s i = ∑ i, U z i * x s i - ∑ i, V z i * x s i := by
      intro z s; simp only [D, sub_mul, sum_sub_distrib]
    have hle : ∑ s, p s * (-(∑ i, V s i * x s i) + ∑ z, ℓ (∑ i, V z i * x s i)) ≤
        ∑ s, p s * (-(∑ i, U s i * x s i) + ∑ z, ℓ (∑ i, U z i * x s i)) := by
      have : ∑ s, p s * (-(∑ i, V s i * x s i) + ∑ z, ℓ (∑ i, V z i * x s i)) =
          ∑ s, p s * (-(∑ i, V s i * x s i) + ∑ z, ℓ (∑ i, V z i * x s i)) +
          ∑ s, p s * (-(∑ i, D s i * x s i) + ∑ z, a z s * ∑ i, D z i * x s i) := by
        rw [hzero, add_zero]
      rw [this, ← sum_add_distrib]
      refine sum_le_sum fun s _ => ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (hp0 s)
      have ht : ∀ z, ℓ (∑ i, V z i * x s i) + a z s * ∑ i, D z i * x s i ≤ ℓ (∑ i, U z i * x s i) := by
        intro z
        rw [hDx]
        exact tangent hcv hd _ _
      have hsum := sum_le_sum fun z (_ : z ∈ univ) => ht z
      rw [sum_add_distrib] at hsum
      rw [hDx s s]
      linarith
    linarith
  · intro g hg
    have hne : ∀ s : Fin 8, s ∈ ({0, 2, 4, 6} : Finset (Fin 8)) → g s ≠ s := by
      intro s hs hgs
      have hcq : 2 * r * c < q * c := by nlinarith
      simp only [mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · have := hg 0 1; rw [hgs] at this; simp [Fin.sum_univ_two] at this; nlinarith
      · have := hg 2 1; rw [hgs] at this; simp [Fin.sum_univ_two] at this; nlinarith
      · have := hg 4 5; rw [hgs] at this; simp [Fin.sum_univ_two] at this; nlinarith
      · have := hg 6 5; rw [hgs] at this; simp [Fin.sum_univ_two] at this; nlinarith
    have h0 := hne 0 (by simp); have h2 := hne 2 (by simp)
    have h4 := hne 4 (by simp); have h6 := hne 6 (by simp)
    simp only [Fin.sum_univ_eight, if_neg h0, if_neg h2, if_neg h4, if_neg h6]
    have hb : ∀ s : Fin 8, 0 ≤ (if g s = s then 0 else
        (![α, 1/4 - α, α, 1/4 - α, α, 1/4 - α, α, 1/4 - α] : Fin 8 → ℝ) s) := by
      intro s; split_ifs
      · exact le_rfl
      · fin_cases s <;> simp <;> linarith
    have := hb 1; have := hb 3; have := hb 5; have := hb 7
    simp only [Matrix.cons_val] at *
    linarith


set_option maxHeartbeats 400000 in
lemma explicit (ℓ : ℝ → ℝ) (hpos : ∀ x, 0 < ℓ x) (hC2 : ContDiff ℝ 2 ℓ)
    (hsc : StrictConvexOn ℝ Set.univ ℓ)
    (hbdd : BddBelow (Set.range fun x => ℓ x - x)) (h0 : 0 < deriv (deriv ℓ) 0)
    (τ : ℝ) (hτ : 0 < τ)
    (hmM : ∀ u, |u| ≤ τ → Real.sqrt 2 / 2 * deriv (deriv ℓ) 0 ≤ deriv (deriv ℓ) u ∧
      deriv (deriv ℓ) u ≤ 2 * (Real.sqrt 2 / 2) * deriv (deriv ℓ) 0) :
    ∃ (x : Fin 8 → Fin 2 → ℝ) (p : Fin 8 → ℝ) (Wt : Fin 8 → Fin 2 → ℝ),
      (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1 ∧
      (∀ s z, z ≠ s → ∑ i, Wt z i * x s i < ∑ i, Wt s i * x s i) ∧
      ∃ V : Fin 8 → Fin 2 → ℝ,
        (∀ U : Fin 8 → Fin 2 → ℝ,
          ∑ s, p s * (-(∑ i, V s i * x s i) + ∑ z, ℓ (∑ i, V z i * x s i)) ≤
            ∑ s, p s * (-(∑ i, U s i * x s i) + ∑ z, ℓ (∑ i, U z i * x s i))) ∧
        ∀ g : Fin 8 → Fin 8, (∀ s z, ∑ i, V z i * x s i ≤ ∑ i, V (g s) i * x s i) →
          4 * min (τ * deriv (deriv ℓ) 0 / 5) (1 / 20) ≤ ∑ s, if g s = s then 0 else p s := by
  classical
  have hd : Differentiable ℝ ℓ := hC2.differentiable (by norm_num)
  have hC1 : ContDiff ℝ 1 (deriv ℓ) :=
    (contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1 + 1) ℓ from hC2)).2.2
  have hd2 : Differentiable ℝ (deriv ℓ) := hC1.differentiable (by norm_num)
  have hc2 : Continuous (deriv (deriv ℓ)) := hC1.continuous_deriv le_rfl
  have hcv : ConvexOn ℝ Set.univ ℓ := hsc.convexOn
  have hsm : StrictMono (deriv ℓ) := fun a b h =>
    hsc.strictMonoOn_deriv (fun x _ => hd x) (Set.mem_univ a) (Set.mem_univ b) h
  set t : ℝ → ℝ := fun x => deriv ℓ x - deriv ℓ (-x) with ht
  have htm : StrictMono t := fun a b h => by
    have h1 := hsm h; have h2 := hsm (neg_lt_neg h); simp only [ht]; linarith
  have htc : Continuous t := hd2.continuous.sub (hd2.continuous.comp continuous_neg)
  have ht0 : t 0 = 0 := by simp [ht]
  -- the constant c = 1/√2
  set c : ℝ := Real.sqrt 2 / 2 with hcdef
  have hc0 : 0 < c := by positivity
  have hcc : c * c = 1 / 2 := by
    have := Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num); simp only [hcdef]; nlinarith
  have hc1 : c < 1 := by nlinarith
  have hc2' : 1 < 2 * c := by nlinarith
  have hcu : c < 0.7072 := by nlinarith
  have hcl : 0.7071 < c := by nlinarith
  set L2 := deriv (deriv ℓ) 0
  obtain ⟨α, hαdef⟩ : ∃ α : ℝ, α = min (τ * L2 / 5) (1 / 20) := ⟨_, rfl⟩
  have hα : 0 < α := hαdef ▸ lt_min (by positivity) (by norm_num)
  have hα20 : α ≤ 1 / 20 := hαdef ▸ min_le_right _ _
  have hατ : α ≤ τ * L2 / 5 := hαdef ▸ min_le_left _ _
  -- solving the first-order equations (6) and (8)
  obtain ⟨r, hr0, hr6⟩ : ∃ r, 0 ≤ r ∧ α * c * t (2 * r * c) + (1 / 4 - α) * t r = α * c := by
    have hT : α * c / (α * c + (1 / 4 - α)) < 1 := by
      rw [div_lt_one (by nlinarith)]; linarith
    obtain ⟨X, hX0, hX⟩ := t_large hpos hcv hd hbdd hT
    replace hX : α * c / (α * c + (1 / 4 - α)) < t X := hX
    have hXt : α * c < α * c * t (2 * X * c) + (1 / 4 - α) * t X := by
      have h1 : t X ≤ t (2 * X * c) := htm.monotone (by nlinarith)
      rw [div_lt_iff₀ (by nlinarith)] at hX
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ α * c)
      nlinarith
    have hcont : ContinuousOn (fun r => α * c * t (2 * r * c) + (1 / 4 - α) * t r) (Set.Icc 0 X) :=
      ((continuous_const.mul (htc.comp (by fun_prop))).add (continuous_const.mul htc)).continuousOn
    obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc hX0 hcont
      ⟨by simp [ht0]; positivity, hXt.le⟩
    exact ⟨r, hr.1, hreq⟩
  obtain ⟨q, hq0, hq8⟩ : ∃ q, 0 ≤ q ∧ (1 / 4 - α) * t q + 2 * c * α * t (q * c) = 1 / 4 - α := by
    have hT : (1 / 4 - α) / (1 / 4 - α + 2 * c * α) < 1 := by
      rw [div_lt_one (by nlinarith)]; nlinarith
    obtain ⟨X, hX0, hX⟩ := t_large hpos hcv hd hbdd hT
    replace hX : (1 / 4 - α) / (1 / 4 - α + 2 * c * α) < t X := hX
    have hXt : 1 / 4 - α < (1 / 4 - α) * t (X / c) + 2 * c * α * t (X / c * c) := by
      have h1 : t X ≤ t (X / c) := htm.monotone (by rw [le_div_iff₀ hc0]; nlinarith)
      have h2 : X / c * c = X := by field_simp
      rw [h2]
      rw [div_lt_iff₀ (by nlinarith)] at hX
      have h3 := mul_le_mul_of_nonneg_left h1 (by nlinarith : (0:ℝ) ≤ 1 / 4 - α)
      nlinarith
    have hcont : ContinuousOn (fun q => (1 / 4 - α) * t q + 2 * c * α * t (q * c))
        (Set.Icc 0 (X / c)) :=
      ((continuous_const.mul htc).add (continuous_const.mul (htc.comp (by fun_prop)))).continuousOn
    obtain ⟨q, hq, hqeq⟩ := intermediate_value_Icc (by positivity) hcont
      ⟨by simp [ht0]; linarith, hXt.le⟩
    exact ⟨q, hq.1, hqeq⟩
  -- q > 2 r
  have hq2r : 2 * r < q := by
    have hA : 0 ≤ t (2 * r * c) := by rw [← ht0]; exact htm.monotone (by positivity)
    have htr0 : 0 ≤ t r := by rw [← ht0]; exact htm.monotone hr0
    have hα4 : 1 / 5 ≤ 1 / 4 - α := by linarith
    have htr : (1 / 4 - α) * t r ≤ α * c := by
      nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ α * c) hA]
    have htr5 : t r ≤ 5 * (α * c) := by nlinarith [mul_nonneg (sub_nonneg.2 hα4) htr0]
    have hD : 0 < 1 / 4 - α + 2 * c * α := by nlinarith
    have htq : 1 / 4 - α ≤ (1 / 4 - α + 2 * c * α) * t q := by
      have h1 : t (q * c) ≤ t q := htm.monotone (mul_le_of_le_one_right hq0 hc1.le)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 2 * c * α)
      have e : (1 / 4 - α + 2 * c * α) * t q = (1 / 4 - α) * t q + 2 * c * α * t q := by ring
      rw [e]; linarith
    have hrτ : r ≤ τ / 2 := by
      by_contra hcon
      push Not at hcon
      have h1 : 2 * (c * L2) * (τ / 2) ≤ t (τ / 2) :=
        (t_bounds hd2 hmM (by linarith only [hτ] : (0:ℝ) ≤ τ / 2) (by linarith only [hτ])).1
      have h2 := htm hcon
      have h3 : 5 * (α * c) ≤ 2 * (c * L2) * (τ / 2) := by
        have := mul_le_mul_of_nonneg_left hατ hc0.le
        have e : 2 * (c * L2) * (τ / 2) = 5 * (c * (τ * L2 / 5)) := by ring
        rw [e]; linarith only [this]
      linarith only [h1, h2, h3, htr5]
    have hrτ' : r ≤ τ := by linarith only [hrτ, hτ]
    have hb1 : 2 * (c * L2) * r ≤ t r := (t_bounds (m := c * L2) (M := 2 * c * L2) hd2 hmM hr0 hrτ').1
    have hb2 : t (2 * r) ≤ 2 * (2 * c * L2) * (2 * r) :=
      (t_bounds hd2 hmM (by linarith only [hr0] : (0:ℝ) ≤ 2 * r) (by linarith only [hrτ])).2
    have h4 : t (2 * r) ≤ 4 * t r := by linarith only [hb1, hb2]
    have hpoly : 4 * (α * c) * (1 / 4 - α + 2 * c * α) < (1 / 4 - α) * (1 / 4 - α) := by
      have e : 4 * (α * c) * (1 / 4 - α + 2 * c * α) = α * c - 4 * α * α * c + 4 * α * α := by
        linear_combination (8 * α * α) * hcc
      rw [e]
      nlinarith only [mul_pos hα (sub_pos.2 hcu), mul_nonneg (mul_nonneg hα.le hα.le) (sub_pos.2 hcl).le,
        mul_nonneg hα.le (sub_nonneg.2 hα20), hα20, hα]
    have hlt : t (2 * r) < t q := by
      by_contra hcon
      push Not at hcon
      have k1 := mul_le_mul_of_nonneg_left htr (by linarith only [hD] : (0:ℝ) ≤ 4 * (1 / 4 - α + 2 * c * α))
      have k2 := mul_le_mul_of_nonneg_left htq (by linarith only [hα4] : (0:ℝ) ≤ 1 / 4 - α)
      have k3 : t q ≤ 4 * t r := hcon.trans h4
      have k4 := mul_le_mul_of_nonneg_left k3
        (mul_nonneg (by linarith only [hα4] : (0:ℝ) ≤ 1 / 4 - α) hD.le)
      linarith only [k1, k2, k4, hpoly]
    exact htm.lt_iff_lt.1 hlt
  have hcfg := config hcv hd hc0 hcc hα hα20 hr6 hq8 hq2r
  rw [hαdef] at hcfg
  exact hcfg

end LSLAux

open LSLAux in
theorem solution :
    ∃ (x : Fin 8 → Fin 2 → ℝ) (p : Fin 8 → ℝ) (Wt : Fin 8 → Fin 2 → ℝ),
      (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1 ∧
      (∀ s z, z ≠ s → ∑ i, Wt z i * x s i < ∑ i, Wt s i * x s i) ∧
      ∃ V : Fin 8 → Fin 2 → ℝ,
        (∀ U : Fin 8 → Fin 2 → ℝ,
          ∑ s, p s * (-(∑ i, V s i * x s i) +
              ∑ z, Real.log (1 + Real.exp (∑ i, V z i * x s i))) ≤
            ∑ s, p s * (-(∑ i, U s i * x s i) +
              ∑ z, Real.log (1 + Real.exp (∑ i, U z i * x s i)))) ∧
        ∀ g : Fin 8 → Fin 8, (∀ s z, ∑ i, V z i * x s i ≤ ∑ i, V (g s) i * x s i) →
          1 / 5 ≤ ∑ s, if g s = s then 0 else p s := by
  set ℓ : ℝ → ℝ := fun y => Real.log (1 + Real.exp y) with hℓ
  have hne : ∀ y : ℝ, 1 + Real.exp y ≠ 0 := fun y => by positivity
  have hd1 : ∀ y, HasDerivAt ℓ (Real.exp y / (1 + Real.exp y)) y := fun y =>
    ((Real.hasDerivAt_exp y).const_add 1).log (hne y)
  have hdl : deriv ℓ = fun y => Real.exp y / (1 + Real.exp y) := funext fun y => (hd1 y).deriv
  have hd2 : ∀ y, HasDerivAt (fun y => Real.exp y / (1 + Real.exp y))
      (Real.exp y / (1 + Real.exp y) ^ 2) y := by
    intro y
    have := (Real.hasDerivAt_exp y).div ((Real.hasDerivAt_exp y).const_add 1) (hne y)
    refine this.congr_deriv ?_
    field_simp; ring
  have hddl : ∀ y, deriv (deriv ℓ) y = Real.exp y / (1 + Real.exp y) ^ 2 := by
    intro y; rw [hdl]; exact (hd2 y).deriv
  have hpos : ∀ y, 0 < ℓ y := fun y =>
    Real.log_pos (by linarith [Real.exp_pos y])
  have hC2 : ContDiff ℝ 2 ℓ :=
    (contDiff_const.add Real.contDiff_exp).log hne
  have hsc : StrictConvexOn ℝ Set.univ ℓ := by
    refine strictConvexOn_of_deriv2_pos convex_univ hC2.continuous.continuousOn fun y _ => ?_
    rw [Function.iterate_succ_apply, Function.iterate_one, hddl]
    positivity
  have hbdd : BddBelow (Set.range fun y => ℓ y - y) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, rfl⟩
    have : y ≤ ℓ y := by
      have h := Real.log_le_log (Real.exp_pos y) (by linarith [Real.exp_pos y] :
        Real.exp y ≤ 1 + Real.exp y)
      rwa [Real.log_exp] at h
    simp only; linarith
  have h00 : deriv (deriv ℓ) 0 = 1 / 4 := by rw [hddl]; norm_num
  have h0 : 0 < deriv (deriv ℓ) 0 := by rw [h00]; norm_num
  set c : ℝ := Real.sqrt 2 / 2 with hcdef
  have hcc : c * c = 1 / 2 := by
    have := Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num); simp only [hcdef]; nlinarith
  have hc0 : 0 < c := by positivity
  have hcu : c < 0.7072 := by nlinarith
  have hcl : 0.7071 < c := by nlinarith
  have hmM : ∀ u, |u| ≤ 1 → Real.sqrt 2 / 2 * deriv (deriv ℓ) 0 ≤ deriv (deriv ℓ) u ∧
      deriv (deriv ℓ) u ≤ 2 * (Real.sqrt 2 / 2) * deriv (deriv ℓ) 0 := by
    intro u hu
    rw [h00, hddl, ← hcdef]
    set y := Real.exp u with hy
    have hy0 : 0 < y := Real.exp_pos u
    have hyu : y ≤ 2.7183 := by
      have := Real.exp_le_exp.2 (abs_le.1 hu).2
      linarith [Real.exp_one_lt_d9]
    have hyl : 0.36 ≤ y := by
      have h1 := Real.exp_le_exp.2 (abs_le.1 hu).1
      rw [Real.exp_neg] at h1
      have h2 : (0.36 : ℝ) ≤ (Real.exp 1)⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
        linarith [Real.exp_one_lt_d9]
      linarith
    have hden : 0 < (1 + y) ^ 2 := by positivity
    constructor
    · rw [le_div_iff₀ hden]
      nlinarith [mul_nonneg (sub_nonneg.2 hyl) (sub_nonneg.2 hyu),
        mul_le_mul_of_nonneg_right hcu.le (sq_nonneg y), mul_le_mul_of_nonneg_right hcu.le hy0.le]
    · rw [div_le_iff₀ hden]
      nlinarith [sq_nonneg (1 - y)]
  obtain ⟨x, p, Wt, hp0, hp1, hreal, V, hmin, herr⟩ :=
    explicit ℓ hpos hC2 hsc hbdd h0 1 one_pos hmM
  refine ⟨x, p, Wt, hp0, hp1, hreal, V, hmin, fun g hg => ?_⟩
  have := herr g hg
  rw [h00] at this
  norm_num at this ⊢
  linarith
