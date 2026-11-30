-- Prove2me | solution 1 for SublinearPauli.Fidelity.hypercontractivity_p_two
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:08:28.493611+00:00
-- url     : https://prove2.me/submissions/695c9f7c-8aad-4c96-b17f-778c9ece568b

import Mathlib

/-- AM-GM type bound: x^e + y^e ≥ 2 for x,y>0, xy ≤ 1, e ≤ 0. -/
lemma hcAux_amgm (x y e : ℝ) (hx : 0 < x) (hy : 0 < y) (hxy : x * y ≤ 1) (he : e ≤ 0) :
    2 ≤ x ^ e + y ^ e := by
  set u := x ^ (e / 2)
  set v := y ^ (e / 2)
  have hu : x ^ e = u ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  have hv : y ^ e = v ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]; norm_num
  have huv : u * v = (x * y) ^ (e / 2) := (Real.mul_rpow hx.le hy.le).symm
  have h1 : 1 ≤ (x * y) ^ (e / 2) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (mul_pos hx hy) hxy (by linarith)
  rw [hu, hv]
  nlinarith [sq_nonneg (u - v)]

/-- h(t) = (1+t)^q - (1-t)^q - 2 q t ≥ 0 on [0,1] for q ∈ [0,1]. -/
lemma hcAux_h_nonneg (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ (1 + t) ^ q - (1 - t) ^ q - 2 * q * t := by
  let h : ℝ → ℝ := fun t => (1 + t) ^ q - (1 - t) ^ q - 2 * q * t
  have hcont : ContinuousOn h (Set.Icc 0 1) := by
    have c1 := Real.continuous_rpow_const hq0
    exact ((c1.comp (continuous_const.add continuous_id)).sub
      (c1.comp (continuous_const.sub continuous_id)) |>.sub (by fun_prop)).continuousOn
  have hderiv : ∀ x ∈ Set.Ioo (0:ℝ) 1, HasDerivAt h
      (q * (1 + x) ^ (q - 1) + q * (1 - x) ^ (q - 1) - 2 * q) x := by
    intro x hx
    have a1 : HasDerivAt (fun t : ℝ => (1 + t) ^ q) (1 * q * (1 + x) ^ (q - 1)) x := by
      apply HasDerivAt.rpow_const
      · exact (hasDerivAt_id x).const_add 1
      · left; linarith [hx.1]
    have a2 : HasDerivAt (fun t : ℝ => (1 - t) ^ q) ((-1) * q * (1 - x) ^ (q - 1)) x := by
      apply HasDerivAt.rpow_const
      · exact (hasDerivAt_id x).const_sub 1
      · left; linarith [hx.2]
    have a3 : HasDerivAt (fun t : ℝ => 2 * q * t) (2 * q * 1) x := (hasDerivAt_id x).const_mul _
    exact ((a1.sub a2).sub a3).congr_deriv (by ring)
  have hmono : MonotoneOn h (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont
    · intro x hx
      rw [interior_Icc] at hx
      exact (hderiv x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x hx).deriv]
      have hpos1 : 0 < 1 + x := by linarith [hx.1]
      have hpos2 : 0 < 1 - x := by linarith [hx.2]
      have := hcAux_amgm (1 + x) (1 - x) (q - 1) hpos1 hpos2 (by nlinarith [sq_nonneg x]) (by linarith)
      nlinarith
  have h0 : h 0 = 0 := by simp [h]
  have := hmono (Set.left_mem_Icc.2 zero_le_one) ⟨ht0, ht1⟩ ht0
  rw [h0] at this
  exact this

/-- g(t) = (1+t)^p + (1-t)^p - 2 - p(p-1) t² ≥ 0 on [0,1] for p ∈ [1,2]. -/
lemma hcAux_g_nonneg (p : ℝ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ (1 + t) ^ p + (1 - t) ^ p - 2 - p * (p - 1) * t ^ 2 := by
  let g : ℝ → ℝ := fun t => (1 + t) ^ p + (1 - t) ^ p - 2 - p * (p - 1) * t ^ 2
  have hcont : ContinuousOn g (Set.Icc 0 1) := by
    have c1 := Real.continuous_rpow_const (show (0:ℝ) ≤ p by linarith)
    exact ((((c1.comp (continuous_const.add continuous_id)).add
      (c1.comp (continuous_const.sub continuous_id))).sub continuous_const).sub
      (by fun_prop)).continuousOn
  have hderiv : ∀ x ∈ Set.Ioo (0:ℝ) 1, HasDerivAt g
      (p * ((1 + x) ^ (p - 1) - (1 - x) ^ (p - 1) - 2 * (p - 1) * x)) x := by
    intro x hx
    have a1 : HasDerivAt (fun t : ℝ => (1 + t) ^ p) (1 * p * (1 + x) ^ (p - 1)) x := by
      apply HasDerivAt.rpow_const
      · exact (hasDerivAt_id x).const_add 1
      · left; linarith [hx.1]
    have a2 : HasDerivAt (fun t : ℝ => (1 - t) ^ p) ((-1) * p * (1 - x) ^ (p - 1)) x := by
      apply HasDerivAt.rpow_const
      · exact (hasDerivAt_id x).const_sub 1
      · left; linarith [hx.2]
    have a3 : HasDerivAt (fun t : ℝ => p * (p - 1) * t ^ 2) (p * (p - 1) * (2 * x)) x := by
      have := (hasDerivAt_pow 2 x).const_mul (p * (p - 1))
      simpa using this
    exact (((a1.add a2).sub_const 2).sub a3).congr_deriv (by ring)
  have hmono : MonotoneOn g (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont
    · intro x hx
      rw [interior_Icc] at hx
      exact (hderiv x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x hx).deriv]
      have := hcAux_h_nonneg (p - 1) (by linarith) (by linarith) x hx.1.le hx.2.le
      exact mul_nonneg (by linarith) this
  have h0 : g 0 = 0 := by simp [g]; norm_num
  have := hmono (Set.left_mem_Icc.2 zero_le_one) ⟨ht0, ht1⟩ ht0
  rw [h0] at this
  exact this

lemma hcAux_tp_core (p : ℝ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 + (p - 1) * s ^ 2) ^ (p / 2) ≤ ((1 + s) ^ p + (1 - s) ^ p) / 2 := by
  have hb := rpow_one_add_le_one_add_mul_self (s := (p - 1) * s ^ 2)
    (by nlinarith [sq_nonneg s]) (p := p / 2) (by linarith) (by linarith)
  have hg := hcAux_g_nonneg p hp1 hp2 s hs0 hs1
  nlinarith

lemma hcAux_tp_abs (p : ℝ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (t : ℝ) (ht : |t| ≤ 1) :
    (1 + (p - 1) * t ^ 2) ^ (p / 2) ≤ (|1 + t| ^ p + |1 - t| ^ p) / 2 := by
  rcases le_total 0 t with h | h
  · have h1 : t ≤ 1 := by rw [abs_of_nonneg h] at ht; exact ht
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 + t), abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - t)]
    exact hcAux_tp_core p hp1 hp2 t h h1
  · have h1 : -t ≤ 1 := by rw [abs_of_nonpos h] at ht; exact ht
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 + t), abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - t)]
    have := hcAux_tp_core p hp1 hp2 (-t) (by linarith) h1
    have e : (-t) ^ 2 = t ^ 2 := by ring
    rw [e] at this
    have e2 : 1 + -t = 1 - t := by ring
    have e3 : 1 - -t = 1 + t := by ring
    rw [e2, e3] at this
    linarith

lemma hcAux_tp_ab (p : ℝ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (a b : ℝ) (hab : |b| ≤ |a|) :
    (a ^ 2 + (p - 1) * b ^ 2) ^ (p / 2) ≤ (|a + b| ^ p + |a - b| ^ p) / 2 := by
  have hp0 : 0 < p := by linarith
  rcases eq_or_ne a 0 with ha | ha
  · subst ha
    have hb : b = 0 := by simpa using hab
    subst hb
    simp [Real.zero_rpow (by linarith : p / 2 ≠ 0), Real.zero_rpow hp0.ne']
  · set t := b / a
    have hbt : b = a * t := by simp only [t]; field_simp
    have ht : |t| ≤ 1 := by
      rw [abs_div, div_le_one (abs_pos.2 ha)]; exact hab
    have key := hcAux_tp_abs p hp1 hp2 t ht
    have hA : 0 ≤ |a| ^ p := Real.rpow_nonneg (abs_nonneg _) _
    have e1 : a ^ 2 + (p - 1) * b ^ 2 = |a| ^ (2:ℝ) * (1 + (p - 1) * t ^ 2) := by
      rw [hbt, Real.rpow_two, sq_abs]; ring
    have hX : 0 ≤ 1 + (p - 1) * t ^ 2 := by nlinarith [sq_nonneg t]
    rw [e1, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) hX, ← Real.rpow_mul (abs_nonneg _)]
    have e2 : (2:ℝ) * (p / 2) = p := by ring
    rw [e2]
    have e3 : |a + b| ^ p = |a| ^ p * |1 + t| ^ p := by
      rw [← Real.mul_rpow (abs_nonneg _) (abs_nonneg _), ← abs_mul, hbt]; ring_nf
    have e4 : |a - b| ^ p = |a| ^ p * |1 - t| ^ p := by
      rw [← Real.mul_rpow (abs_nonneg _) (abs_nonneg _), ← abs_mul, hbt]; ring_nf
    rw [e3, e4]
    have := mul_le_mul_of_nonneg_left key hA
    linarith

lemma hcAux_tp_full (p : ℝ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (a b : ℝ) :
    a ^ 2 + (p - 1) * b ^ 2 ≤ ((|a + b| ^ p + |a - b| ^ p) / 2) ^ (2 / p) := by
  have hp0 : 0 < p := by linarith
  have hM : 0 ≤ (|a + b| ^ p + |a - b| ^ p) / 2 := by positivity
  -- get Y with X ≤ Y and Y^{p/2} ≤ M
  obtain ⟨Y, hXY, hY0, hYM⟩ : ∃ Y : ℝ, a ^ 2 + (p - 1) * b ^ 2 ≤ Y ∧ 0 ≤ Y ∧
      Y ^ (p / 2) ≤ (|a + b| ^ p + |a - b| ^ p) / 2 := by
    rcases le_total |b| |a| with h | h
    · exact ⟨_, le_rfl, by nlinarith [sq_nonneg a, sq_nonneg b], hcAux_tp_ab p hp1 hp2 a b h⟩
    · refine ⟨b ^ 2 + (p - 1) * a ^ 2, ?_, by nlinarith [sq_nonneg a, sq_nonneg b], ?_⟩
      · have : a ^ 2 ≤ b ^ 2 := by rw [← sq_abs a, ← sq_abs b]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
        nlinarith
      · have := hcAux_tp_ab p hp1 hp2 b a h
        rw [add_comm b a, abs_sub_comm b a] at this
        exact this
  calc a ^ 2 + (p - 1) * b ^ 2 ≤ Y := hXY
    _ = (Y ^ (p / 2)) ^ (2 / p) := by
      rw [← Real.rpow_mul hY0]; field_simp; simp
    _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hY0 _) hYM (by positivity)

/-- one-bit kernel -/
noncomputable def hcK (r : ℝ) (a b : Fin 2) : ℝ := if a = b then (1 + r) / 2 else (1 - r) / 2

lemma hcAux_onebit (p r : ℝ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hr : r ^ 2 ≤ p - 1) (f : Fin 2 → ℝ) :
    ∑ u : Fin 2, (∑ v : Fin 2, hcK r u v * f v) ^ 2 ≤
      (2 : ℝ) ^ (1 - 2 / p) * (∑ u, |f u| ^ p) ^ (2 / p) := by
  have hp0 : 0 < p := by linarith
  simp only [Fin.sum_univ_two, hcK]
  simp only [Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one, one_ne_zero, zero_ne_one]
  set a := (f 0 + f 1) / 2
  set b := (f 0 - f 1) / 2
  have h0 : f 0 = a + b := by simp [a, b]; ring
  have h1 : f 1 = a - b := by simp [a, b]; ring
  have key := hcAux_tp_full p hp1 hp2 a b
  rw [h0, h1]
  have eM : (|a + b| ^ p + |a - b| ^ p) = 2 * ((|a + b| ^ p + |a - b| ^ p) / 2) := by ring
  rw [eM, Real.mul_rpow (by norm_num) (by positivity), ← mul_assoc, ← Real.rpow_add (by norm_num)]
  have e2 : (1 - 2 / p + 2 / p) = (1:ℝ) := by ring
  rw [e2, Real.rpow_one]
  have hb2 : r ^ 2 * b ^ 2 ≤ (p - 1) * b ^ 2 := mul_le_mul_of_nonneg_right hr (sq_nonneg b)
  nlinarith

def HCP (p c : ℝ) {α : Type} [Fintype α] (K : α → α → ℝ) : Prop :=
  ∀ f : α → ℝ, ∑ u, (∑ v, K u v * f v) ^ 2 ≤ c * (∑ u, |f u| ^ p) ^ (2 / p)

lemma hcAux_minkowski {ι κ : Type} [Fintype κ] (s : Finset ι) (h : ι → κ → ℝ)
    (hh : ∀ i k, 0 ≤ h i k) (r : ℝ) (hr : 1 ≤ r) :
    (∑ k, (∑ i ∈ s, h i k) ^ r) ^ (1 / r) ≤ ∑ i ∈ s, (∑ k, (h i k) ^ r) ^ (1 / r) := by
  classical
  have hr0 : r ≠ 0 := by linarith
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hr0, Real.zero_rpow (inv_ne_zero hr0)]
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    have hL := Real.Lp_add_le (s := Finset.univ) (f := fun k => h j k)
      (g := fun k => ∑ i ∈ s, h i k) hr
    have e1 : ∀ k, |h j k + ∑ i ∈ s, h i k| = h j k + ∑ i ∈ s, h i k := fun k =>
      abs_of_nonneg (add_nonneg (hh j k) (Finset.sum_nonneg fun i _ => hh i k))
    have e2 : ∀ k, |h j k| = h j k := fun k => abs_of_nonneg (hh j k)
    have e3 : ∀ k, |∑ i ∈ s, h i k| = ∑ i ∈ s, h i k := fun k =>
      abs_of_nonneg (Finset.sum_nonneg fun i _ => hh i k)
    simp only [e1, e2, e3] at hL
    linarith

lemma hcAux_tensor {α β : Type} [Fintype α] [Fintype β] (p : ℝ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (K₁ : α → α → ℝ) (K₂ : β → β → ℝ) (c₁ c₂ : ℝ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (h₁ : HCP p c₁ K₁) (h₂ : HCP p c₂ K₂) :
    HCP p (c₁ * c₂) (fun x y : α × β => K₁ x.1 y.1 * K₂ x.2 y.2) := by
  intro F
  have hp0 : 0 < p := by linarith
  set r : ℝ := 2 / p with hrdef
  have hr1 : 1 ≤ r := by rw [hrdef, le_div_iff₀ hp0]; linarith
  have hr0 : 0 < r := by linarith
  set G : α → β → ℝ := fun a' b => ∑ b', K₂ b b' * F (a', b') with hG
  have hrw : ∀ x : α × β, ∑ y : α × β, K₁ x.1 y.1 * K₂ x.2 y.2 * F y =
      ∑ a', K₁ x.1 a' * G a' x.2 := by
    intro x
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a' _ => ?_
    simp only [hG, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    ring
  simp only [hrw]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  set T : ℝ := ∑ x : α × β, |F x| ^ p with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
  set S : α → ℝ := fun a' => ∑ b', |F (a', b')| ^ p with hS
  have hS0 : ∀ a', 0 ≤ S a' := fun a' => Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
  have hTS : T = ∑ a', S a' := by rw [hT, Fintype.sum_prod_type]
  -- step 1
  have step1 : ∀ b, ∑ a, (∑ a', K₁ a a' * G a' b) ^ 2 ≤ c₁ * (∑ a', |G a' b| ^ p) ^ r :=
    fun b => h₁ (fun a' => G a' b)
  -- key
  set hfun : α → β → ℝ := fun a' b => |G a' b| ^ p with hhfun
  have hh0 : ∀ a' b, 0 ≤ hfun a' b := fun a' b => Real.rpow_nonneg (abs_nonneg _) _
  have hpow : ∀ a' b, (hfun a' b) ^ r = G a' b ^ 2 := by
    intro a' b
    simp only [hhfun, hrdef]
    rw [← Real.rpow_mul (abs_nonneg _)]
    have : p * (2 / p) = (2:ℝ) := by field_simp
    rw [this, Real.rpow_two, sq_abs]
  have hmink := hcAux_minkowski (κ := β) Finset.univ hfun hh0 r hr1
  simp only [hpow] at hmink
  have hbound : ∀ a', (∑ b, G a' b ^ 2) ^ (1 / r) ≤ c₂ ^ (1 / r) * S a' := by
    intro a'
    have h2 := h₂ (fun b' => F (a', b'))
    have hG2 : ∑ b, G a' b ^ 2 ≤ c₂ * S a' ^ r := h2
    calc (∑ b, G a' b ^ 2) ^ (1 / r) ≤ (c₂ * S a' ^ r) ^ (1 / r) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => sq_nonneg _) hG2 (by positivity)
      _ = c₂ ^ (1 / r) * S a' := by
          rw [Real.mul_rpow hc₂ (Real.rpow_nonneg (hS0 a') _), ← Real.rpow_mul (hS0 a')]
          rw [mul_one_div_cancel hr0.ne', Real.rpow_one]
  have hsum : ∑ a', (∑ b, G a' b ^ 2) ^ (1 / r) ≤ c₂ ^ (1 / r) * T := by
    rw [hTS, Finset.mul_sum]
    exact Finset.sum_le_sum fun a' _ => hbound a'
  set A : ℝ := ∑ b, (∑ a', hfun a' b) ^ r with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun b _ =>
    Real.rpow_nonneg (Finset.sum_nonneg fun a' _ => hh0 a' b) _
  have hA1 : A ^ (1 / r) ≤ c₂ ^ (1 / r) * T := le_trans hmink hsum
  have hA2 : A ≤ c₂ * T ^ r := by
    have : A = (A ^ (1 / r)) ^ r := by
      rw [← Real.rpow_mul hA0, one_div_mul_cancel hr0.ne', Real.rpow_one]
    rw [this]
    calc (A ^ (1 / r)) ^ r ≤ (c₂ ^ (1 / r) * T) ^ r :=
          Real.rpow_le_rpow (Real.rpow_nonneg hA0 _) hA1 hr0.le
      _ = c₂ * T ^ r := by
          rw [Real.mul_rpow (Real.rpow_nonneg hc₂ _) hT0, ← Real.rpow_mul hc₂,
            one_div_mul_cancel hr0.ne', Real.rpow_one]
  calc ∑ b, ∑ a, (∑ a', K₁ a a' * G a' b) ^ 2 ≤ ∑ b, c₁ * (∑ a', |G a' b| ^ p) ^ r :=
        Finset.sum_le_sum fun b _ => step1 b
    _ = c₁ * A := by rw [hA, Finset.mul_sum]
    _ ≤ c₁ * (c₂ * T ^ r) := mul_le_mul_of_nonneg_left hA2 hc₁
    _ = c₁ * c₂ * T ^ r := by ring

lemma hcAux_transfer {α γ : Type} [Fintype α] [Fintype γ] (p c : ℝ) (e : α ≃ γ)
    (K : α → α → ℝ) (K' : γ → γ → ℝ) (hK : ∀ u v, K' (e u) (e v) = K u v)
    (h : HCP p c K) : HCP p c K' := by
  intro f'
  have h1 := h (fun u => f' (e u))
  have eL : ∑ u', (∑ v', K' u' v' * f' v') ^ 2 = ∑ u, (∑ v, K u v * f' (e v)) ^ 2 := by
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Equiv.sum_comp e]
    simp only [hK]
  have eR : ∑ u', |f' u'| ^ p = ∑ u, |f' (e u)| ^ p := (Equiv.sum_comp e (fun u' => |f' u'| ^ p)).symm
  rw [eL, eR]; exact h1

noncomputable def hcKn (r : ℝ) (n : ℕ) (u v : Fin n → Fin 2) : ℝ := ∏ i, hcK r (u i) (v i)

lemma hcAux_fin (p r : ℝ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hr : r ^ 2 ≤ p - 1) (n : ℕ) :
    HCP p ((2 : ℝ) ^ ((n : ℝ) * (1 - 2 / p))) (hcKn r n) := by
  have hp0 : 0 < p := by linarith
  induction n with
  | zero =>
    intro f
    simp only [hcKn, Finset.univ_eq_empty, Finset.prod_empty, one_mul, CharP.cast_eq_zero,
      zero_mul, Real.rpow_zero]
    rw [Fintype.sum_unique, Fintype.sum_unique, Fintype.sum_unique]
    rw [← Real.rpow_mul (abs_nonneg _)]
    have : p * (2 / p) = (2:ℝ) := by field_simp
    rw [this, Real.rpow_two, sq_abs]
  | succ n ih =>
    have h1 : HCP p ((2 : ℝ) ^ (1 - 2 / p)) (hcK r) := hcAux_onebit p r hp1 hp2 hr
    have ht := hcAux_tensor p hp1 hp2 (hcK r) (hcKn r n) _ _ (by positivity) (by positivity) h1 ih
    have hc : (2 : ℝ) ^ (1 - 2 / p) * (2 : ℝ) ^ ((n : ℝ) * (1 - 2 / p)) =
        (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * (1 - 2 / p)) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
    rw [hc] at ht
    refine hcAux_transfer p _ (Fin.consEquiv (fun _ => Fin 2)) _ _ ?_ ht
    intro u v
    simp only [hcKn, Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ]

theorem hcAux_general {ι : Type} [Fintype ι] [DecidableEq ι] (p r : ℝ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (hr : r ^ 2 ≤ p - 1) (f : (ι → Fin 2) → ℝ) :
    ∑ u : ι → Fin 2,
        (∑ v : ι → Fin 2, (∏ i, (if u i = v i then (1 + r) / 2 else (1 - r) / 2)) * f v) ^ 2 ≤
      (2 : ℝ) ^ ((Fintype.card ι : ℝ) * (1 - 2 / p)) * (∑ u, |f u| ^ p) ^ (2 / p) := by
  set σ := Fintype.equivFin ι
  have hfin := hcAux_fin p r hp1 hp2 hr (Fintype.card ι)
  have h := hcAux_transfer p _ (Equiv.arrowCongr σ.symm (Equiv.refl (Fin 2)))
    (hcKn r (Fintype.card ι)) (fun u v : ι → Fin 2 => ∏ i, hcK r (u i) (v i)) ?_ hfin f
  · exact h
  · intro u v
    simp only [hcKn, Equiv.arrowCongr_apply, Equiv.symm_symm, Equiv.coe_refl, Function.comp_apply,
      id]
    exact Equiv.prod_comp σ (fun j => hcK r (u j) (v j))

theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (p r : ℝ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (hr : r ^ 2 ≤ p - 1) (f : (ι → Fin 2) → ℝ) :
    ∑ u : ι → Fin 2,
        (∑ v : ι → Fin 2, (∏ i, (if u i = v i then (1 + r) / 2 else (1 - r) / 2)) * f v) ^ 2 ≤
      (2 : ℝ) ^ ((Fintype.card ι : ℝ) * (1 - 2 / p)) * (∑ u, |f u| ^ p) ^ (2 / p) :=
  hcAux_general p r hp1 hp2 hr f
