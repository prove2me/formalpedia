-- Prove2me | solution 1 for BourgainUnion.Euclidean.Route.energy_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:22:29.509443+00:00
-- url     : https://prove2.me/submissions/eab93b39-6a18-4b7f-9c28-955c51bd67f2

import Mathlib
import Definitions.hex_45.hex_59.Def_BourgainUnion_Euclidean_EmbeddingModel
import Theorems.hex_13.hex_37.Thm_BourgainUnion_Euclidean_claim_4_5
import Theorems.hex_2f.hex_ad.Thm_BourgainUnion_Euclidean_Route_heat_resolvent

set_option autoImplicit false
open scoped BigOperators ENNReal RealInnerProductSpace
noncomputable section
open BourgainUnion.Euclidean MeasureTheory Set


/-- weighted Minkowski for two summands -/
lemma eb_mink2 {ι : Type*} (T : Finset ι) (ν u v : ι → ℝ) (hν : ∀ i ∈ T, 0 ≤ ν i) :
    ∑ i ∈ T, ν i * (u i + v i) ^ 2 ≤
      (Real.sqrt (∑ i ∈ T, ν i * u i ^ 2) + Real.sqrt (∑ i ∈ T, ν i * v i ^ 2)) ^ 2 := by
  have hU : 0 ≤ ∑ i ∈ T, ν i * u i ^ 2 := Finset.sum_nonneg fun i hi => mul_nonneg (hν i hi) (sq_nonneg _)
  have hV : 0 ≤ ∑ i ∈ T, ν i * v i ^ 2 := Finset.sum_nonneg fun i hi => mul_nonneg (hν i hi) (sq_nonneg _)
  have hcs : ∑ i ∈ T, ν i * u i * v i ≤
      Real.sqrt (∑ i ∈ T, ν i * u i ^ 2) * Real.sqrt (∑ i ∈ T, ν i * v i ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq T (fun i => Real.sqrt (ν i) * u i)
      (fun i => Real.sqrt (ν i) * v i)
    have e1 : ∀ i ∈ T, Real.sqrt (ν i) * u i * (Real.sqrt (ν i) * v i) = ν i * u i * v i := by
      intro i hi
      have := Real.mul_self_sqrt (hν i hi)
      linear_combination u i * v i * this
    have e2 : ∀ i ∈ T, (Real.sqrt (ν i) * u i) ^ 2 = ν i * u i ^ 2 := by
      intro i hi; rw [mul_pow, Real.sq_sqrt (hν i hi)]
    have e3 : ∀ i ∈ T, (Real.sqrt (ν i) * v i) ^ 2 = ν i * v i ^ 2 := by
      intro i hi; rw [mul_pow, Real.sq_sqrt (hν i hi)]
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3] at h
    apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt hU, Real.sq_sqrt hV]; exact h
  have hexp : ∑ i ∈ T, ν i * (u i + v i) ^ 2 = ∑ i ∈ T, ν i * u i ^ 2 +
      2 * ∑ i ∈ T, ν i * u i * v i + ∑ i ∈ T, ν i * v i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hexp, add_sq, Real.sq_sqrt hU, Real.sq_sqrt hV]
  nlinarith

lemma eb_mink3 {ι : Type*} (T : Finset ι) (ν x u v y : ι → ℝ) (hν : ∀ i ∈ T, 0 ≤ ν i)
    (hx : ∀ i ∈ T, 0 ≤ x i) (hle : ∀ i ∈ T, x i ≤ u i + v i + y i) :
    ∑ i ∈ T, ν i * x i ^ 2 ≤
      (Real.sqrt (∑ i ∈ T, ν i * u i ^ 2) + Real.sqrt (∑ i ∈ T, ν i * v i ^ 2) +
        Real.sqrt (∑ i ∈ T, ν i * y i ^ 2)) ^ 2 := by
  have h1 : ∑ i ∈ T, ν i * x i ^ 2 ≤ ∑ i ∈ T, ν i * ((u i + v i) + y i) ^ 2 := by
    apply Finset.sum_le_sum; intro i hi
    apply mul_le_mul_of_nonneg_left _ (hν i hi)
    exact pow_le_pow_left₀ (hx i hi) (hle i hi) 2
  have h2 := eb_mink2 T ν (fun i => u i + v i) y hν
  have h3 := eb_mink2 T ν u v hν
  have h3' : Real.sqrt (∑ i ∈ T, ν i * (u i + v i) ^ 2) ≤
      Real.sqrt (∑ i ∈ T, ν i * u i ^ 2) + Real.sqrt (∑ i ∈ T, ν i * v i ^ 2) := by
    rw [Real.sqrt_le_left (by positivity)]; exact h3
  refine h1.trans (h2.trans ?_)
  apply pow_le_pow_left₀ (by positivity)
  linarith

lemma eb_int_t : ∫ t in Ioi (0:ℝ), Real.exp (-t) * t ^ ((2:ℝ) - 1) = 1 := by
  rw [← Real.Gamma_eq_integral (by norm_num), Real.Gamma_two]

lemma eb_int_sqrt : ∫ t in Ioi (0:ℝ), Real.exp (-t) * t ^ ((3/2:ℝ) - 1) = Real.sqrt Real.pi / 2 := by
  rw [← Real.Gamma_eq_integral (by norm_num)]
  have : (3/2:ℝ) = 1/2 + 1 := by norm_num
  rw [this, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring


section
variable {B : Type*} [Fintype B] [DecidableEq B]
    (G : ClusterDecomp.WGraph B) (hG : Loopless G) (s : B → ℝ) (hs : ∀ b, 0 < s b)

/-- resolvent kernel -/
def ebR (b c : B) : ℝ := ∫ t in Ioi (0:ℝ), Real.exp (-t) * heatMatrix G.w s t b c

include hG hs

lemma ebR_nonneg (b c : B) : 0 ≤ ebR G s b c := by
  apply setIntegral_nonneg measurableSet_Ioi
  intro t ht
  exact mul_nonneg (Real.exp_pos _).le ((claim_4_5.{_, 0} G hG s hs t (le_of_lt ht)).1 b c)

lemma ebR_row (b : B) : ∑ c, ebR G s b c = 1 := by
  have hint := (Route.heat_resolvent G hG s hs).1
  unfold ebR
  rw [← integral_finsetSum _ (fun c _ => hint b c)]
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t => Real.exp (-t))]
  · exact integral_exp_neg_Ioi_zero
  · intro t ht
    simp only
    rw [← Finset.mul_sum, (claim_4_5.{_, 0} G hG s hs t (le_of_lt ht)).2.1 b, mul_one]

lemma ebR_col (b : B) : ∑ c, ebR G s c b * s c = s b := by
  have hint := (Route.heat_resolvent G hG s hs).1
  unfold ebR
  have : ∀ c, (∫ t in Ioi (0:ℝ), Real.exp (-t) * heatMatrix G.w s t c b) * s c =
      ∫ t in Ioi (0:ℝ), Real.exp (-t) * heatMatrix G.w s t c b * s c := by
    intro c; rw [← integral_mul_const]
  simp_rw [this]
  rw [← integral_finsetSum _ (fun c _ => (hint c b).mul_const (s c))]
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t => Real.exp (-t) * s b)]
  · rw [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]
  · intro t ht
    simp only
    have h := (claim_4_5.{_, 0} G hG s hs t (le_of_lt ht)).2.2.2.1 b
    rw [← h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring

lemma ebR_resolvent : (laplacian G.w + Matrix.diagonal s) *
    Matrix.of (fun b c => ebR G s b c / s c) = 1 :=
  (Route.heat_resolvent G hG s hs).2

end


section
variable {β : Type*} [Fintype β] [DecidableEq β]

lemma eb_lap_form (w : β → β → ℝ) (hws : ∀ x y, w x y = w y x) (hw0 : ∀ x, w x x = 0)
    (x : β → H2) :
    (1/2) * ∑ b, ∑ b', w b b' * ‖x b - x b'‖ ^ 2 =
      ∑ b, ∑ b', laplacian w b b' * ⟪x b, x b'⟫ := by
  have hL : ∀ b b', laplacian w b b' = (if b = b' then ∑ j, w b j else 0) - w b b' := by
    intro b b'
    unfold laplacian
    by_cases h : b = b'
    · subst h; simp [hw0]
    · simp [h]
  have hR : ∑ b, ∑ b', laplacian w b b' * ⟪x b, x b'⟫ =
      ∑ b, (∑ j, w b j) * ‖x b‖ ^ 2 - ∑ b, ∑ b', w b b' * ⟪x b, x b'⟫ := by
    simp_rw [hL, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, real_inner_self_eq_norm_sq]
  rw [hR]
  have hexp : ∀ b b', w b b' * ‖x b - x b'‖ ^ 2 =
      w b b' * ‖x b‖ ^ 2 + w b b' * ‖x b'‖ ^ 2 - 2 * (w b b' * ⟪x b, x b'⟫) := by
    intro b b'; rw [norm_sub_sq_real]; ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hsym : ∑ b, ∑ b', w b b' * ‖x b'‖ ^ 2 = ∑ b, ∑ b', w b b' * ‖x b‖ ^ 2 := by
    rw [Finset.sum_comm]; simp_rw [hws]
  rw [hsym]
  have h2 : ∑ x_1, ∑ x_2, 2 * (w x_1 x_2 * ⟪x x_1, x x_2⟫) = 2 * ∑ b, ∑ b', w b b' * ⟪x b, x b'⟫ := by
    simp_rw [Finset.mul_sum]
  have h3 : ∑ b, (∑ j, w b j) * ‖x b‖ ^ 2 = ∑ b, ∑ b', w b b' * ‖x b‖ ^ 2 := by
    simp_rw [Finset.sum_mul]
  rw [h2, h3]; ring

lemma eb_cross {ι' : Type*} (A : Finset ι') (c : ι' → β → ℝ) (f : ι' → H2) (x : β → H2) :
    ∑ a ∈ A, ∑ b, c a b * ‖f a - x b‖ ^ 2 =
      ∑ a ∈ A, ∑ b, c a b * ‖f a‖ ^ 2 - 2 * ∑ b, ⟪∑ a ∈ A, c a b • f a, x b⟫ +
        ∑ b, (∑ a ∈ A, c a b) * ‖x b‖ ^ 2 := by
  have hexp : ∀ a b, c a b * ‖f a - x b‖ ^ 2 =
      c a b * ‖f a‖ ^ 2 - 2 * (c a b * ⟪f a, x b⟫) + c a b * ‖x b‖ ^ 2 := by
    intro a b; rw [norm_sub_sq_real]; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_inner, real_inner_smul_left,
    ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := A) (f := fun b a => c a b * ⟪f a, x b⟫),
    Finset.sum_comm (s := Finset.univ) (t := A) (f := fun b a => c a b * ‖x b‖ ^ 2)]

end

section
variable {β : Type*} [Fintype β] [DecidableEq β] {ι' : Type*}

lemma eb_MF (M Q : Matrix β β ℝ) (hMQ : M * Q = 1) (h : β → H2) (b : β) :
    ∑ b', M b b' • (∑ c, Q b' c • h c) = h b := by
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  have : ∀ c, ∑ b', M b b' * Q b' c = (M * Q) b c := fun c => by rw [Matrix.mul_apply]
  simp_rw [this, hMQ, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

lemma eb_quad (M : Matrix β β ℝ) (x : β → H2) :
    ∑ b, ∑ b', M b b' * ⟪x b, x b'⟫ = ∑ b, ⟪x b, ∑ b', M b b' • x b'⟫ := by
  simp_rw [inner_sum, real_inner_smul_right]

lemma eb_identity (w : β → β → ℝ) (hws : ∀ x y, w x y = w y x) (hw0 : ∀ x, w x x = 0)
    (A : Finset ι') (c : ι' → β → ℝ) (Q : Matrix β β ℝ)
    (hMQ : (laplacian w + Matrix.diagonal (fun b => ∑ a ∈ A, c a b)) * Q = 1)
    (hrow : ∀ b, ∑ b', Q b b' * (∑ a ∈ A, c a b') = 1)
    (hcol : ∀ b', ∑ b, (∑ a ∈ A, c a b) * Q b b' = 1)
    (f : ι' → H2) :
    (1/2) * ∑ b, ∑ b', w b b' *
        ‖(∑ c', Q b c' • ∑ a ∈ A, c a c' • f a) - (∑ c', Q b' c' • ∑ a ∈ A, c a c' • f a)‖ ^ 2 +
      ∑ a ∈ A, ∑ b, c a b * ‖f a - ∑ c', Q b c' • ∑ a ∈ A, c a c' • f a‖ ^ 2 =
    (1/2) * ∑ a ∈ A, ∑ a' ∈ A, (∑ b, ∑ b', c a b * Q b b' * c a' b') * ‖f a - f a'‖ ^ 2 := by
  set s : β → ℝ := fun b => ∑ a ∈ A, c a b with hs
  set h : β → H2 := fun b => ∑ a ∈ A, c a b • f a with hh
  set F : β → H2 := fun b => ∑ c', Q b c' • h c' with hF
  change (1/2) * ∑ b, ∑ b', w b b' * ‖F b - F b'‖ ^ 2 + ∑ a ∈ A, ∑ b, c a b * ‖f a - F b‖ ^ 2 = _
  rw [eb_lap_form w hws hw0 F, eb_cross A c f F]
  -- quadratic form of M
  have hM : ∑ b, ∑ b', (laplacian w + Matrix.diagonal s) b b' * ⟪F b, F b'⟫ =
      ∑ b, ∑ b', laplacian w b b' * ⟪F b, F b'⟫ + ∑ b, s b * ‖F b‖ ^ 2 := by
    simp_rw [Matrix.add_apply, add_mul, Finset.sum_add_distrib, Matrix.diagonal_apply, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, real_inner_self_eq_norm_sq]
  have hM2 : ∑ b, ∑ b', (laplacian w + Matrix.diagonal s) b b' * ⟪F b, F b'⟫ =
      ∑ b, ⟪h b, F b⟫ := by
    rw [eb_quad]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [eb_MF _ Q hMQ h b, real_inner_comm]
  -- omega marginals
  have hωrow : ∀ a, ∑ a' ∈ A, (∑ b, ∑ b', c a b * Q b b' * c a' b') = ∑ b, c a b := by
    intro a
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    have : ∀ b', ∑ a' ∈ A, c a b * Q b b' * c a' b' = c a b * (Q b b' * s b') := by
      intro b'; rw [show s b' = ∑ a' ∈ A, c a' b' from rfl, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [Finset.sum_congr rfl fun b' _ => this b', ← Finset.mul_sum,
      show ∑ b', Q b b' * s b' = 1 from hrow b, mul_one]
  have hωcol : ∀ a', ∑ a ∈ A, (∑ b, ∑ b', c a b * Q b b' * c a' b') = ∑ b', c a' b' := by
    intro a'
    rw [Finset.sum_comm]
    have : ∀ b, ∑ a ∈ A, ∑ b', c a b * Q b b' * c a' b' = ∑ b', s b * Q b b' * c a' b' := by
      intro b; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b' _ => ?_
      rw [show s b = ∑ a ∈ A, c a b from rfl, Finset.sum_mul, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun b _ => this b, Finset.sum_comm]
    exact Finset.sum_congr rfl fun b' _ => by
      rw [← Finset.sum_mul, show (∑ b, s b * Q b b') = 1 from hcol b', one_mul]
  have hωin : ∑ a ∈ A, ∑ a' ∈ A, (∑ b, ∑ b', c a b * Q b b' * c a' b') * ⟪f a, f a'⟫ =
      ∑ b, ⟪h b, F b⟫ := by
    simp only [hF, hh, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ => ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun a' _ => ?_
    ring
  -- expand the right side
  have hR : (1/2) * ∑ a ∈ A, ∑ a' ∈ A, (∑ b, ∑ b', c a b * Q b b' * c a' b') * ‖f a - f a'‖ ^ 2 =
      (1/2) * ∑ a ∈ A, (∑ a' ∈ A, (∑ b, ∑ b', c a b * Q b b' * c a' b')) * ‖f a‖ ^ 2 +
      (1/2) * ∑ a' ∈ A, (∑ a ∈ A, (∑ b, ∑ b', c a b * Q b b' * c a' b')) * ‖f a'‖ ^ 2 -
      ∑ a ∈ A, ∑ a' ∈ A, (∑ b, ∑ b', c a b * Q b b' * c a' b') * ⟪f a, f a'⟫ := by
    have e : ∀ a a', (∑ b, ∑ b', c a b * Q b b' * c a' b') * ‖f a - f a'‖ ^ 2 =
        (∑ b, ∑ b', c a b * Q b b' * c a' b') * ‖f a‖ ^ 2 +
        (∑ b, ∑ b', c a b * Q b b' * c a' b') * ‖f a'‖ ^ 2 -
        2 * ((∑ b, ∑ b', c a b * Q b b' * c a' b') * ⟪f a, f a'⟫) := by
      intro a a'; rw [norm_sub_sq_real]; ring
    simp_rw [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_comm (s := A) (t := A)
      (f := fun a a' => (∑ b, ∑ b', c a b * Q b b' * c a' b') * ‖f a'‖ ^ 2)]
    simp_rw [← Finset.sum_mul]
    ring
  rw [hR, hωin]
  simp only [hωrow, hωcol]
  have key1 : ∑ b, (∑ a ∈ A, c a b) * ‖F b‖ ^ 2 = ∑ b, s b * ‖F b‖ ^ 2 := rfl
  have key2 : ∑ b, ⟪∑ a ∈ A, c a b • f a, F b⟫ = ∑ b, ⟪h b, F b⟫ := rfl
  have key3 : ∑ a ∈ A, (∑ b, c a b) * ‖f a‖ ^ 2 = ∑ a ∈ A, ∑ b, c a b * ‖f a‖ ^ 2 := by
    simp_rw [Finset.sum_mul]
  rw [key1, key2, key3]
  have hMM := hM.symm.trans hM2
  linarith [hMM]

end

section marg
variable {β : Type*} [Fintype β] {ι' : Type*}

/-- flattened sum over (a, b, b', a') -/
lemma eb_flat (A : Finset ι') (g : ι' → β → β → ι' → ℝ) :
    ∑ q ∈ A ×ˢ (Finset.univ ×ˢ (Finset.univ ×ˢ A)), g q.1 q.2.1 q.2.2.1 q.2.2.2 =
      ∑ a ∈ A, ∑ b, ∑ b', ∑ a' ∈ A, g a b b' a' := by
  simp only [Finset.sum_product]

lemma eb_marg_U (A : Finset ι') (c : ι' → β → ℝ) (s : β → ℝ) (hs : ∀ b, 0 < s b)
    (hsdef : ∀ b, s b = ∑ a ∈ A, c a b) (P : Matrix β β ℝ) (hrow : ∀ b, ∑ b', P b b' = 1)
    (u : ι' → β → ℝ) :
    ∑ a ∈ A, ∑ b, ∑ b', ∑ a' ∈ A, c a b * P b b' * c a' b' / s b' * u a b ^ 2 =
      ∑ a ∈ A, ∑ b, c a b * u a b ^ 2 := by
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have : ∀ b', ∑ a' ∈ A, c a b * P b b' * c a' b' / s b' * u a b ^ 2 =
      c a b * u a b ^ 2 * P b b' := by
    intro b'
    have h1 : ∑ a' ∈ A, c a b * P b b' * c a' b' / s b' * u a b ^ 2 =
        c a b * P b b' * u a b ^ 2 / s b' * ∑ a' ∈ A, c a' b' := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, ← hsdef, div_mul_cancel₀ _ (hs b').ne']; ring
  rw [Finset.sum_congr rfl fun b' _ => this b', ← Finset.mul_sum, hrow, mul_one]

lemma eb_marg_Y (A : Finset ι') (c : ι' → β → ℝ) (s : β → ℝ) (hs : ∀ b, 0 < s b)
    (hsdef : ∀ b, s b = ∑ a ∈ A, c a b) (P : Matrix β β ℝ)
    (hcol : ∀ b', ∑ b, P b b' * s b = s b') (y : ι' → β → ℝ) :
    ∑ a ∈ A, ∑ b, ∑ b', ∑ a' ∈ A, c a b * P b b' * c a' b' / s b' * y a' b' ^ 2 =
      ∑ a' ∈ A, ∑ b', c a' b' * y a' b' ^ 2 := by
  set K : β → ℝ := fun b' => ∑ a' ∈ A, c a' b' / s b' * y a' b' ^ 2 with hK
  have h1 : ∀ a b, ∑ b', ∑ a' ∈ A, c a b * P b b' * c a' b' / s b' * y a' b' ^ 2 =
      c a b * ∑ b', P b b' * K b' := by
    intro a b; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b' _ => ?_
    simp only [hK, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← hsdef]
  have h2 : ∑ b, s b * ∑ b', P b b' * K b' = ∑ b', s b' * K b' := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [← hcol b', Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h2]
  simp only [hK, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
  field_simp [(hs b').ne']

lemma eb_marg_V (A : Finset ι') (c : ι' → β → ℝ) (s : β → ℝ) (hs : ∀ b, 0 < s b)
    (hsdef : ∀ b, s b = ∑ a ∈ A, c a b) (P : Matrix β β ℝ) (v : β → β → ℝ) :
    ∑ a ∈ A, ∑ b, ∑ b', ∑ a' ∈ A, c a b * P b b' * c a' b' / s b' * v b b' ^ 2 =
      ∑ b, ∑ b', s b * P b b' * v b b' ^ 2 := by
  have h1 : ∀ a b, ∑ b', ∑ a' ∈ A, c a b * P b b' * c a' b' / s b' * v b b' ^ 2 =
      c a b * ∑ b', P b b' * v b b' ^ 2 := by
    intro a b; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b' _ => ?_
    have : ∑ a' ∈ A, c a b * P b b' * c a' b' / s b' * v b b' ^ 2 =
        c a b * P b b' * v b b' ^ 2 / s b' * ∑ a' ∈ A, c a' b' := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this, ← hsdef, div_mul_cancel₀ _ (hs b').ne']; ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← hsdef, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => by ring

end marg

section omega
variable {β : Type*} [Fintype β] [DecidableEq β] {ι' : Type*} [PseudoMetricSpace ι']

lemma eb_gamma_integrable (r : ℝ) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (r - 1)) (Ioi 0) :=
  Real.GammaIntegral_convergent hr

lemma eb_int_one : ∫ t in Ioi (0:ℝ), Real.exp (-t) * t ^ ((1:ℝ) - 1) = 1 := by
  rw [← Real.Gamma_eq_integral (by norm_num), Real.Gamma_one]

lemma eb_omega_bound (G : ClusterDecomp.WGraph β) (hG : Loopless G) (s : β → ℝ)
    (hs : ∀ b, 0 < s b) (A : Finset ι') (e : β → ι') (c : ι' → β → ℝ) (hc : ∀ a b, 0 ≤ c a b)
    (hsdef : ∀ b, s b = ∑ a ∈ A, c a b) (z : β → H2)
    (hz : ∀ b b', dist (z b) (z b') = dist (e b) (e b')) :
    ∑ a ∈ A, ∑ a' ∈ A, (∑ b, ∑ b', c a b * (ebR G s b b' / s b') * c a' b') * dist a a' ^ 2 ≤
      4 * (∑ a ∈ A, ∑ b, c a b * dist a (e b) ^ 2) +
        2 * ((1/2) * ∑ b, ∑ b', G.w b b' * dist (e b) (e b') ^ 2) +
        2 * Real.sqrt (2 * Real.pi * ((1/2) * ∑ b, ∑ b', G.w b b' * dist (e b) (e b') ^ 2) *
          (∑ a ∈ A, ∑ b, c a b * dist a (e b) ^ 2)) := by
  set J := ∑ a ∈ A, ∑ b, c a b * dist a (e b) ^ 2 with hJ
  set I := (1/2) * ∑ b, ∑ b', G.w b b' * dist (e b) (e b') ^ 2 with hI
  have hJ0 : 0 ≤ J := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (hc a b) (sq_nonneg _)
  have hI0 : 0 ≤ I := mul_nonneg (by norm_num) (Finset.sum_nonneg fun b _ =>
    Finset.sum_nonneg fun b' _ => mul_nonneg (G.nonneg b b') (sq_nonneg _))
  set T := A ×ˢ ((Finset.univ : Finset β) ×ˢ ((Finset.univ : Finset β) ×ˢ A)) with hT
  set P := heatMatrix G.w s with hP
  let κ : ι' × β × β × ι' → ℝ := fun q =>
    c q.1 q.2.1 * c q.2.2.2 q.2.2.1 / s q.2.2.1 * dist q.1 q.2.2.2 ^ 2
  let Φ : ℝ → ℝ := fun t => ∑ q ∈ T, κ q * (Real.exp (-t) * P t q.2.1 q.2.2.1)
  have hint := (Route.heat_resolvent G hG s hs).1
  have hΦint : IntegrableOn Φ (Ioi 0) :=
    integrable_finsetSum T fun q _ => (hint q.2.1 q.2.2.1).const_mul (κ q)
  have hΦ : ∫ t in Ioi (0:ℝ), Φ t = ∑ q ∈ T, κ q * ebR G s q.2.1 q.2.2.1 := by
    simp only [Φ]
    rw [integral_finsetSum T fun q _ => (hint q.2.1 q.2.2.1).const_mul (κ q)]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [integral_const_mul]; rfl
  have hLHS : ∑ a ∈ A, ∑ a' ∈ A, (∑ b, ∑ b', c a b * (ebR G s b b' / s b') * c a' b') *
      dist a a' ^ 2 = ∑ q ∈ T, κ q * ebR G s q.2.1 q.2.2.1 := by
    rw [hT, eb_flat A (fun a b b' a' => κ (a, b, b', a') * ebR G s b b')]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun a' _ => ?_
    simp only [κ]; ring
  -- pointwise bound
  let g : ℝ → ℝ := fun t => 4 * J * (Real.exp (-t) * t ^ ((1:ℝ) - 1)) +
    2 * I * (Real.exp (-t) * t ^ ((2:ℝ) - 1)) +
    4 * Real.sqrt (2 * I * J) * (Real.exp (-t) * t ^ ((3/2:ℝ) - 1))
  have hgint : IntegrableOn g (Ioi 0) :=
    (((eb_gamma_integrable 1 one_pos).const_mul _).add
      ((eb_gamma_integrable 2 two_pos).const_mul _)).add
      ((eb_gamma_integrable (3/2) (by norm_num)).const_mul _)
  have hgval : ∫ t in Ioi (0:ℝ), g t = 4 * J + 2 * I + 2 * Real.sqrt (2 * Real.pi * I * J) := by
    simp only [g]
    have i1 : IntegrableOn (fun t : ℝ => 4 * J * (Real.exp (-t) * t ^ ((1:ℝ) - 1))) (Ioi 0) :=
      (eb_gamma_integrable 1 one_pos).const_mul _
    have i2 : IntegrableOn (fun t : ℝ => 2 * I * (Real.exp (-t) * t ^ ((2:ℝ) - 1))) (Ioi 0) :=
      (eb_gamma_integrable 2 two_pos).const_mul _
    have i3 : IntegrableOn (fun t : ℝ =>
        4 * Real.sqrt (2 * I * J) * (Real.exp (-t) * t ^ ((3/2:ℝ) - 1))) (Ioi 0) :=
      (eb_gamma_integrable (3/2) (by norm_num)).const_mul _
    have i12 : IntegrableOn (fun t : ℝ => 4 * J * (Real.exp (-t) * t ^ ((1:ℝ) - 1)) +
        2 * I * (Real.exp (-t) * t ^ ((2:ℝ) - 1))) (Ioi 0) := i1.add i2
    rw [integral_add i12 i3, integral_add i1 i2,
      integral_const_mul, integral_const_mul, integral_const_mul, eb_int_one, eb_int_t,
      eb_int_sqrt]
    have : Real.sqrt (2 * Real.pi * I * J) = Real.sqrt (2 * I * J) * Real.sqrt Real.pi := by
      rw [← Real.sqrt_mul (by positivity)]; ring_nf
    rw [this]; ring
  have hpt : ∀ t ∈ Ioi (0:ℝ), Φ t ≤ g t := by
    intro t ht
    have ht0 : (0:ℝ) ≤ t := le_of_lt ht
    obtain ⟨hP0, hProw, -, hPcol, hspread⟩ := claim_4_5.{_, 0} G hG s hs t ht0
    let ν : ι' × β × β × ι' → ℝ := fun q =>
      c q.1 q.2.1 * P t q.2.1 q.2.2.1 * c q.2.2.2 q.2.2.1 / s q.2.2.1
    have hν : ∀ q ∈ T, 0 ≤ ν q := fun q _ =>
      div_nonneg (mul_nonneg (mul_nonneg (hc _ _) (hP0 _ _)) (hc _ _)) (hs _).le
    have hΦt : Φ t = Real.exp (-t) * ∑ q ∈ T, ν q * dist q.1 q.2.2.2 ^ 2 := by
      simp only [Φ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by simp only [κ, ν]; ring
    have hmink := eb_mink3 T ν (fun q => dist q.1 q.2.2.2) (fun q => dist q.1 (e q.2.1))
      (fun q => dist (e q.2.1) (e q.2.2.1)) (fun q => dist (e q.2.2.1) q.2.2.2) hν
      (fun q _ => dist_nonneg) (fun q _ => dist_triangle4 _ _ _ _)
    have hU : ∑ q ∈ T, ν q * dist q.1 (e q.2.1) ^ 2 = J := by
      rw [hT, eb_flat A (fun a b b' a' => ν (a, b, b', a') * dist a (e b) ^ 2)]
      rw [eb_marg_U A c s hs hsdef (P t) hProw (fun a b => dist a (e b)), hJ]
    have hY : ∑ q ∈ T, ν q * dist (e q.2.2.1) q.2.2.2 ^ 2 = J := by
      rw [hT, eb_flat A (fun a b b' a' => ν (a, b, b', a') * dist (e b') a' ^ 2)]
      rw [eb_marg_Y A c s hs hsdef (P t) hPcol (fun a' b' => dist (e b') a')]
      rw [hJ]
      simp_rw [dist_comm (e _)]
    have hV : ∑ q ∈ T, ν q * dist (e q.2.1) (e q.2.2.1) ^ 2 ≤ 2 * t * I := by
      rw [hT, eb_flat A (fun a b b' a' => ν (a, b, b', a') * dist (e b) (e b') ^ 2)]
      rw [eb_marg_V A c s hs hsdef (P t) (fun b b' => dist (e b) (e b'))]
      have h := hspread H2 z
      simp_rw [← dist_eq_norm, hz] at h
      exact h
    rw [hU, hY] at hmink
    have hsqV : Real.sqrt (∑ q ∈ T, ν q * dist (e q.2.1) (e q.2.2.1) ^ 2) ≤
        Real.sqrt (2 * t * I) := Real.sqrt_le_sqrt hV
    have hS : ∑ q ∈ T, ν q * dist q.1 q.2.2.2 ^ 2 ≤
        (2 * Real.sqrt J + Real.sqrt (2 * t * I)) ^ 2 := by
      refine hmink.trans ?_
      apply pow_le_pow_left₀ (by positivity); linarith
    have hexpand : (2 * Real.sqrt J + Real.sqrt (2 * t * I)) ^ 2 =
        4 * J + 2 * I * t + 4 * Real.sqrt (2 * I * J) * Real.sqrt t := by
      have h1 : Real.sqrt J * Real.sqrt (2 * t * I) = Real.sqrt (2 * I * J) * Real.sqrt t := by
        rw [← Real.sqrt_mul hJ0, ← Real.sqrt_mul (by positivity)]; ring_nf
      have h2 := Real.sq_sqrt hJ0
      have h3 := Real.sq_sqrt (show 0 ≤ 2 * t * I by positivity)
      nlinarith [h1, h2, h3]
    rw [hΦt]
    simp only [g]
    have e1 : t ^ ((1:ℝ) - 1) = 1 := by norm_num
    have e2 : t ^ ((2:ℝ) - 1) = t := by norm_num
    have e3 : t ^ ((3/2:ℝ) - 1) = Real.sqrt t := by
      rw [Real.sqrt_eq_rpow]; norm_num
    rw [e1, e2, e3]
    have hexp := (Real.exp_pos (-t)).le
    have := mul_le_mul_of_nonneg_left (hS.trans hexpand.le) hexp
    linarith
  rw [hLHS, ← hΦ, ← hgval]
  exact setIntegral_mono_on hΦint hgint measurableSet_Ioi hpt

end omega

theorem solution {X : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    (A B : Finset X) (hAB : Disjoint A B) (hA : A.Nonempty)
    (z : X → H2) (hz : ∀ b ∈ B, ∀ b' ∈ B, dist (z b) (z b') = dist b b')
    (w : X → X → ℝ) (hw : ∀ x y, 0 ≤ w x y) (hws : ∀ x y, w x y = w y x)
    (c : X → X → ℝ) (hc : ∀ x y, 0 ≤ c x y) (hpos : ∀ b ∈ B, 0 < ∑ a ∈ A, c a b)
    (f : X → H2) (hf : LipOn 1 f (A : Set X)) :
    ∃ F : X → H2, Set.EqOn F f (A : Set X) ∧
      (∀ b ∈ B, F b ∈ convexHull ℝ (f '' (A : Set X))) ∧
      (1/2) * ∑ b ∈ B, ∑ b' ∈ B, w b b' * ‖F b - F b'‖ ^ 2 +
          ∑ a ∈ A, ∑ b ∈ B, c a b * ‖F a - F b‖ ^ 2 ≤
        (1/2) * ∑ b ∈ B, ∑ b' ∈ B, w b b' * dist b b' ^ 2 +
          2 * ∑ a ∈ A, ∑ b ∈ B, c a b * dist a b ^ 2 +
          Real.sqrt (2 * Real.pi * ((1/2) * ∑ b ∈ B, ∑ b' ∈ B, w b b' * dist b b' ^ 2) *
            (∑ a ∈ A, ∑ b ∈ B, c a b * dist a b ^ 2)) := by
  classical
  -- the subtype of B
  let β := {x // x ∈ B}
  let wβ : β → β → ℝ := fun b b' => if b = b' then 0 else w b b'
  let G : ClusterDecomp.WGraph β := ⟨wβ, fun u v => by
      simp only [wβ]; by_cases h : u = v
      · subst h; rfl
      · rw [if_neg h, if_neg (Ne.symm h), hws], fun u v => by
      simp only [wβ]; split_ifs
      · exact le_refl _
      · exact hw _ _⟩
  have hG : Loopless G := fun b => by simp [G, wβ]
  let sβ : β → ℝ := fun b => ∑ a ∈ A, c a b
  have hsβ : ∀ b, 0 < sβ b := fun b => hpos b b.2
  let cβ : X → β → ℝ := fun a b => c a b
  let Q : Matrix β β ℝ := Matrix.of fun b b' => ebR G sβ b b' / sβ b'
  have hMQ : (laplacian wβ + Matrix.diagonal (fun b => ∑ a ∈ A, cβ a b)) * Q = 1 :=
    ebR_resolvent G hG sβ hsβ
  have hrow : ∀ b, ∑ b', Q b b' * (∑ a ∈ A, cβ a b') = 1 := by
    intro b
    rw [← ebR_row G hG sβ hsβ b]
    refine Finset.sum_congr rfl fun b' _ => ?_
    simp only [Q, Matrix.of_apply]
    exact div_mul_cancel₀ _ (hsβ b').ne'
  have hcol : ∀ b', ∑ b, (∑ a ∈ A, cβ a b) * Q b b' = 1 := by
    intro b'
    have h := ebR_col G hG sβ hsβ b'
    simp only [Q, Matrix.of_apply]
    have : ∑ b, (∑ a ∈ A, cβ a b) * (ebR G sβ b b' / sβ b') =
        (∑ b, ebR G sβ b b' * sβ b) / sβ b' := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun b _ => by simp only [sβ, cβ]; ring
    rw [this, h, div_self (hsβ b').ne']
  have hQ0 : ∀ b b', 0 ≤ Q b b' := fun b b' =>
    div_nonneg (ebR_nonneg G hG sβ hsβ b b') (hsβ b').le
  let Fβ : β → H2 := fun b => ∑ c', Q b c' • ∑ a ∈ A, cβ a c' • f a
  refine ⟨fun x => if hx : x ∈ B then Fβ ⟨x, hx⟩ else f x, ?_, ?_, ?_⟩
  · intro a ha
    have : a ∉ B := Finset.disjoint_left.mp hAB ha
    simp only [dif_neg this]
  · intro b hb
    simp only [dif_pos hb]
    have hconv := convex_convexHull ℝ (f '' (A : Set X))
    have hg : ∀ c' : β, ∑ a ∈ A, (cβ a c' / sβ c') • f a ∈ convexHull ℝ (f '' (A : Set X)) := by
      intro c'
      refine hconv.sum_mem (fun a _ => div_nonneg (hc _ _) (hsβ c').le) ?_
        (fun a ha => subset_convexHull ℝ _ ⟨a, ha, rfl⟩)
      rw [← Finset.sum_div]; exact div_self (hsβ c').ne'
    have hF : Fβ ⟨b, hb⟩ = ∑ c', ebR G sβ ⟨b, hb⟩ c' • ∑ a ∈ A, (cβ a c' / sβ c') • f a := by
      refine Finset.sum_congr rfl fun c' _ => ?_
      simp only [Q, Matrix.of_apply, Finset.smul_sum, smul_smul]
      exact Finset.sum_congr rfl fun a _ => by congr 1; ring
    rw [hF]
    exact hconv.sum_mem (fun c' _ => ebR_nonneg G hG sβ hsβ _ _) (ebR_row G hG sβ hsβ _)
      (fun c' _ => hg c')
  · -- energy
    have hL1 : ∑ b ∈ B, ∑ b' ∈ B, w b b' *
        ‖(fun x => if hx : x ∈ B then Fβ ⟨x, hx⟩ else f x) b -
          (fun x => if hx : x ∈ B then Fβ ⟨x, hx⟩ else f x) b'‖ ^ 2 =
        ∑ b : β, ∑ b' : β, wβ b b' * ‖Fβ b - Fβ b'‖ ^ 2 := by
      rw [← Finset.sum_coe_sort B]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_coe_sort B]
      refine Finset.sum_congr rfl fun b' _ => ?_
      simp only [dif_pos b.2, dif_pos b'.2, wβ]
      split_ifs with h
      · subst h; simp
      · rfl
    have hL2 : ∑ a ∈ A, ∑ b ∈ B, c a b *
        ‖(fun x => if hx : x ∈ B then Fβ ⟨x, hx⟩ else f x) a -
          (fun x => if hx : x ∈ B then Fβ ⟨x, hx⟩ else f x) b‖ ^ 2 =
        ∑ a ∈ A, ∑ b : β, cβ a b * ‖f a - Fβ b‖ ^ 2 := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [← Finset.sum_coe_sort B]
      refine Finset.sum_congr rfl fun b _ => ?_
      have : a ∉ B := Finset.disjoint_left.mp hAB ha
      simp only [dif_pos b.2, dif_neg this, cβ]
    rw [hL1, hL2]
    have hid := eb_identity wβ (fun u v => G.symm u v) hG A cβ Q hMQ hrow hcol f
    rw [hid]
    -- Lipschitz bound
    have hω : ∀ a ∈ A, ∀ a' ∈ A, (∑ b, ∑ b', cβ a b * Q b b' * cβ a' b') * ‖f a - f a'‖ ^ 2 ≤
        (∑ b, ∑ b', cβ a b * (ebR G sβ b b' / sβ b') * cβ a' b') * dist a a' ^ 2 := by
      intro a ha a' ha'
      have h0 : 0 ≤ ∑ b, ∑ b', cβ a b * Q b b' * cβ a' b' := Finset.sum_nonneg fun b _ =>
        Finset.sum_nonneg fun b' _ => mul_nonneg (mul_nonneg (hc _ _) (hQ0 _ _)) (hc _ _)
      have hl : ‖f a - f a'‖ ≤ dist a a' := by
        rw [← dist_eq_norm]; simpa using hf a ha a' ha'
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hl 2) h0
    have hbound := eb_omega_bound G hG sβ hsβ A (fun b : β => (b : X)) cβ (fun _ _ => hc _ _)
      (fun _ => rfl) (fun b => z b) (fun b b' => hz b b.2 b' b'.2)
    have hJ : ∑ a ∈ A, ∑ b : β, cβ a b * dist a (b : X) ^ 2 =
        ∑ a ∈ A, ∑ b ∈ B, c a b * dist a b ^ 2 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_coe_sort B]
    have hI : (1/2) * ∑ b : β, ∑ b' : β, G.w b b' * dist (b : X) (b' : X) ^ 2 =
        (1/2) * ∑ b ∈ B, ∑ b' ∈ B, w b b' * dist b b' ^ 2 := by
      congr 1
      rw [← Finset.sum_coe_sort B]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_coe_sort B]
      refine Finset.sum_congr rfl fun b' _ => ?_
      simp only [G, wβ]
      split_ifs with h
      · subst h; simp
      · rfl
    rw [hJ, hI] at hbound
    have hsum := Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun a' ha' => hω a ha a' ha'
    simp only [Q, Matrix.of_apply] at hsum ⊢
    linarith [hsum, hbound]
