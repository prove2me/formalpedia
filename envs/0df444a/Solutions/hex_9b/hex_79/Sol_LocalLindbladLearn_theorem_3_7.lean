-- Prove2me | solution 1 for LocalLindbladLearn.theorem_3_7
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-14T06:09:37.052673+00:00
-- url     : https://prove2.me/submissions/c87664f3-b384-42eb-8fa2-afc3f89dfdcf

import Mathlib
import Definitions.hex_b0.hex_4e.Def_LocalLindbladLearn_Recovery
import Definitions.hex_2a.hex_29.Def_LocalLindbladLearn_Algorithm1
import Definitions.hex_83.hex_b0.Def_LindbladTolerant_Testing_PauliLib
import Definitions.hex_dc.hex_ef.Def_LocalLindbladLearn_PTM
import Definitions.hex_8d.hex_70.Def_ArbLindbladLearn_IsLindbladCoeffs
import Definitions.hex_6d.hex_8b.Def_ArbLindbladLearn_Supplement_IsKLocal
import Definitions.hex_53.hex_d9.Def_ArbLindbladLearn_Supplement_LocalStrengthLE

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal Topology
open LindbladTolerant.Testing ArbLindbladLearn ArbLindbladLearn.Supplement
open LocalLindbladLearn LindbladTolerant.Testing.PL
noncomputable section



namespace FiniteBern
private lemma exp_neg_bound {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (-y) ≤ -y + 1 + y ^ 2 / 2 := by
  have hq : 0 ≤ -y + 1 + y ^ 2 / 2 := by nlinarith [sq_nonneg (y - 1)]
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  calc
    1 ≤ (-y + 1 + y ^ 2 / 2) * (1 + y + y ^ 2 / 2) := by
      nlinarith only [sq_nonneg (y ^ 2)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.quadratic_le_exp_of_nonneg hy) hq

private lemma exp_near {x : ℝ} (hx : x ≤ 1) : Real.exp x ≤ x + 1 + x ^ 2 := by
  rcases le_total 0 x with h|h
  · calc
      _ ≤ (2 + x) / (2 - x) := Real.exp_le_two_add_div_two_sub h (by linarith)
      _ ≤ _ := by
        rw [div_le_iff₀ (by linarith : 0 < 2 - x)]
        nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx)]
  · have hh := exp_neg_bound (neg_nonneg.mpr h)
    rw [neg_neg, neg_sq] at hh
    linarith [sq_nonneg x]

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

private lemma mgf (p F : I → J → ℝ) (v : I → ℝ) (B t : ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (h1 : ∀ i, ∑ j, p i j = 1)
    (hb : ∀ i j, |F i j| ≤ B) (hv : ∀ i, ∑ j, p i j * (F i j)^2 ≤ v i)
    (ht : |t| * B ≤ 1) :
    (∑ f : I → J, (∏ i, p i (f i)) * Real.exp (t *
      ((∑ i, F i (f i)) - ∑ i, ∑ j, p i j * F i j))) ≤
      Real.exp (t^2 * ∑ i, v i) := by
  let m := fun i => ∑ j, p i j * F i j
  have row (i : I) : (∑ j, p i j * Real.exp (t * F i j)) ≤ Real.exp (t * m i + t ^ 2 * v i) := by
    calc
      _ ≤ ∑ j, p i j * (t * F i j + 1 + (t * F i j) ^ 2) := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (exp_near ?_) (hp i j)
        exact (le_abs_self _).trans (by rw [abs_mul]; exact
          (mul_le_mul_of_nonneg_left (hb i j) (abs_nonneg t)).trans ht)
      _ = t * m i + 1 + t ^ 2 * ∑ j, p i j * (F i j)^2 := by
        simp only [mul_add, mul_one, mul_pow, Finset.sum_add_distrib, h1, m, Finset.mul_sum]
        simp_rw [mul_left_comm (p i _) t, mul_left_comm (p i _) (t^2)]
      _ ≤ _ := by
        refine le_trans ?_ (Real.add_one_le_exp _)
        linarith [mul_le_mul_of_nonneg_left (hv i) (sq_nonneg t)]
  have hprod := Finset.prod_le_prod (s := Finset.univ)
    (fun i _ => Finset.sum_nonneg (fun j _ => mul_nonneg (hp i j) (Real.exp_pos (t * F i j)).le))
    (fun i _ => row i)
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, ← Real.exp_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum] at hprod
  calc
    _ = (∑ f : I → J, ∏ i, p i (f i) * Real.exp (t * F i (f i))) * Real.exp (-(t * ∑ i, m i)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum, mul_assoc, ← Real.exp_add,
        mul_sub, sub_eq_add_neg]
    _ ≤ Real.exp (t * (∑ i, m i) + t^2 * ∑ i, v i) * Real.exp (-(t * ∑ i, m i)) :=
      mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem tail (p F : I → J → ℝ) (v : I → ℝ) (B u : ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (h1 : ∀ i, ∑ j, p i j = 1)
    (hb : ∀ i j, |F i j| ≤ B) (hv : ∀ i, ∑ j, p i j * (F i j)^2 ≤ v i)
    (hB : 0 < B) (hu : 0 < u) :
    (∑ f : I → J, if u ≤ |(∑ i, F i (f i)) - ∑ i, ∑ j, p i j * F i j|
      then ∏ i, p i (f i) else 0) ≤ 2 * Real.exp (-(u^2) / (4 * ((∑ i, v i) + B * u))) := by
  let V := ∑ i, v i
  have hV : 0 ≤ V := Finset.sum_nonneg fun i _ =>
    (Finset.sum_nonneg fun j _ => mul_nonneg (hp i j) (sq_nonneg _)).trans (hv i)
  let t := u / (2 * (V + B * u))
  have ht : 0 < t := by unfold t; positivity
  have hB' : |t| * B ≤ 1 := by
    rw [abs_of_pos ht]
    unfold t
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hneg : |-t| * B ≤ 1 := by rwa [abs_neg]
  let S := fun f : I → J => (∑ i, F i (f i)) - ∑ i, ∑ j, p i j * F i j
  let P := fun f : I → J => ∏ i, p i (f i)
  have hmg := add_le_add (mgf p F v B t hp h1 hb hv hB') (mgf p F v B (-t) hp h1 hb hv hneg)
  rw [neg_sq, ← two_mul, ← Finset.sum_add_distrib] at hmg
  apply le_of_mul_le_mul_left _ (Real.exp_pos (t*u))
  rw [Finset.mul_sum]
  refine le_trans ?_ (hmg.trans ?_)
  · refine Finset.sum_le_sum fun f _ => ?_
    change Real.exp (t*u) * (if u ≤ |S f| then P f else 0) ≤
      P f * Real.exp (t*S f) + P f * Real.exp (-t*S f)
    have hP : 0 ≤ P f := Finset.prod_nonneg fun i _ => hp i _
    split
    next h =>
      rw [mul_comm]
      rcases le_abs.mp h with he | he
      · exact le_add_of_le_of_nonneg
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hP) (by positivity)
      · exact le_add_of_nonneg_of_le (by positivity)
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hP)
    · rw [mul_zero]; positivity
  · rw [mul_left_comm, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    change t^2 * V ≤ t * u + -(u^2) / (4 * (V + B * u))
    refine (mul_le_mul_of_nonneg_left (show V ≤ V + B*u by nlinarith) (sq_nonneg t)).trans_eq ?_
    unfold t
    have : 0 < V + B*u := by positivity
    field_simp
    ring
end FiniteBern

namespace LEuler

section Approx
open NormedSpace Filter
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [NormOneClass A]

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
lemma powers (x y : A) (r : ℝ) (hr : 1 ≤ r) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (m : ℕ) :
    ‖x^m - y^m‖ ≤ (m:ℝ) * ‖x-y‖ * r^m := by
  have h0 : 0 ≤ r := by linarith
  induction m with
  | zero => simp
  | succ m ih =>
    have hpow : ‖y^m‖ ≤ r^m := (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hy _)
    have hpow' : ‖y^m‖ ≤ r^m*r := hpow.trans (le_mul_of_one_le_right (by positivity) hr)
    calc
      ‖x^(m+1) - y^(m+1)‖ = ‖(x^m-y^m)*x + y^m*(x-y)‖ := by
        rw [pow_succ, pow_succ, sub_mul, mul_sub]
        abel_nf
      _ ≤ ‖x^m-y^m‖*‖x‖ + ‖y^m‖*‖x-y‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ (m * ‖x-y‖ * r^m)*r + r^m*r*‖x-y‖ := by gcongr
      _ = _ := by rw [pow_succ]; push_cast; ring

omit [CompleteSpace A] [NormOneClass A] in
lemma slope_lim (f : ℝ → A) (B : A) (hf : f 0 = 1) (hd : HasDerivAt f B 0) :
    Tendsto (fun m : ℕ => (m:ℝ) • (f (1/m) - 1)) atTop (𝓝 B) := by
  have h : Tendsto (fun m : ℕ => 1/(m:ℝ)) atTop (𝓝[≠] (0:ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_one_div_atTop_nhds_zero_nat, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with m hm
    exact ne_of_gt (by positivity : 0 < 1/(m:ℝ))
  simpa [Function.comp_def, hf] using hd.tendsto_slope_zero.comp h

omit [CompleteSpace A] in
lemma small_step (f : ℝ → A) (B : A)
    (hs : Tendsto (fun m : ℕ => (m:ℝ) • (f (1/m) - 1)) atTop (𝓝 B)) :
    ∀ᶠ m : ℕ in atTop, ‖f (1/m)‖ ≤ Real.exp ((‖B‖ + 1) / m) := by
  filter_upwards [eventually_gt_atTop 0, hs.norm.eventually (gt_mem_nhds
    (show ‖B‖ < ‖B‖ + 1 by linarith))] with m hm h
  change ‖(m:ℝ) • (f (1/m) - 1)‖ < ‖B‖ + 1 at h
  rw [norm_smul, Real.norm_natCast, mul_comm] at h
  have h' := (lt_div_iff₀ (by positivity : (0:ℝ) < m)).mpr h
  calc
    ‖f (1/m)‖ ≤ ‖f (1/m) - 1‖ + 1 := by simpa using norm_add_le (f (1/m) - 1) 1
    _ ≤ _ := (add_le_add_left h'.le _).trans (Real.add_one_le_exp _)

/-- A first-order consistent matrix step converges to the exponential under subdivision. -/
lemma limit [NormedAlgebra ℚ A] (f : ℝ → A) (B : A) (hf : f 0 = 1) (hd : HasDerivAt f B 0) :
    Tendsto (fun m : ℕ => (f (1/m))^m) atTop (𝓝 (exp B)) := by
  let g := fun t : ℝ => exp (t • B)
  have hs := slope_lim f B hf hd
  have hg := slope_lim g B (by simp [g]) (by
    simpa [g] using hasDerivAt_exp_smul_const B (0:ℝ))
  have he : Tendsto (fun m : ℕ => (m:ℝ) * ‖f (1/m) - g (1/m)‖ * Real.exp (‖B‖+1))
      atTop (𝓝 0) := by
    simpa only [← smul_sub, sub_sub_sub_cancel_right, sub_self, norm_zero, zero_mul,
      norm_smul, Real.norm_natCast] using ((hs.sub hg).norm.mul_const (Real.exp (‖B‖+1)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [eventually_gt_atTop 0, small_step f B hs, small_step g B hg] with m hm h1 h2
  have hm' : (m:ℝ) ≠ 0 := by positivity
  have hx : (g (1/m))^m = exp B := by
    unfold g
    rw [← exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_one_div, div_self hm', one_smul]
  have h := powers (f (1/m)) (g (1/m)) _ (Real.one_le_exp (by positivity)) h1 h2 m
  rw [hx, ← Real.exp_nat_mul, mul_div_cancel₀ _ hm'] at h
  exact h
end Approx

section Structure
open LindbladTolerant.Testing.PL
open scoped Kronecker
variable {n : ℕ}

abbrev NonId (n : ℕ) := {a : Pauli n // a ≠ 0}

def jump (c : Coeffs n) : Super (Qubits n) (Qubits n) :=
  ∑ a : NonId n, ∑ b : NonId n, c.γ a b • leftRight (pauliMatrix a) (pauliMatrix b)

def drift (c : Coeffs n) : Op (Qubits n) :=
  (∑ a : NonId n, (-(Complex.I * (c.h a : ℂ))) • pauliMatrix a) +
    ∑ a : NonId n, ∑ b : NonId n, c.γ a b • ((-(1 / 2 : ℂ)) • (pauliMatrix b * pauliMatrix a))

lemma drift_adj (c : Coeffs n) (hc : IsLindbladCoeffs c) :
    (drift c)ᴴ =
    (∑ a : NonId n, (Complex.I * (c.h a : ℂ)) • pauliMatrix a) +
      ∑ a : NonId n, ∑ b : NonId n, c.γ a b • ((-(1/2:ℂ)) • (pauliMatrix b * pauliMatrix a)) := by
  simp only [drift, Matrix.conjTranspose_add, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_mul, (pauliMatrix_isHermitian _).eq, star_div₀, star_one, star_ofNat,
    star_mul', star_neg]
  apply congrArg₂ (· + ·)
  · simp
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show star (c.γ j i) = c.γ i j from hc.isHermitian.apply i j]

def left : Op (Qubits n) →ₗ[ℂ] Super (Qubits n) (Qubits n) where
  toFun X := leftRight X 1
  map_add' X Y := by ext; simp [leftRight, add_mul]
  map_smul' z X := by ext; simp [leftRight, mul_assoc]

def right : Op (Qubits n) →ₗ[ℂ] Super (Qubits n) (Qubits n) where
  toFun X := leftRight 1 X
  map_add' X Y := by ext; simp [leftRight, mul_add]
  map_smul' z X := by ext; simp [leftRight, mul_left_comm]

lemma gen_split (c : Coeffs n) (hc : IsLindbladCoeffs c) :
    gen c = leftRight (drift c) 1 + leftRight 1 (drift c)ᴴ + jump c := by
  change _ = left (drift c) + right (drift c)ᴴ + jump c
  rw [drift_adj c hc]
  have e (f : Pauli n → Super (Qubits n) (Qubits n)) :
      (∑ a ∈ Finset.univ.filter (fun a : Pauli n => a ≠ 0), f a) =
      ∑ a : NonId n, f a := Finset.sum_subtype _ (by simp) _
  simp only [gen, drift, jump, e, map_add, map_sum, map_smul]
  rw [add_add_add_comm, add_assoc]
  apply congrArg₂ (· + ·)
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_sub, neg_smul, neg_smul, sub_neg_eq_add, neg_smul]
    rfl
  · simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← smul_add, ← smul_add, ← smul_add, neg_smul, neg_add_eq_sub]
    rfl

variable {α : Type} [Fintype α] [DecidableEq α]

def liftOp (X : Op (Qubits n × α)) : Super (Qubits n) (Qubits n) →ₗ[ℂ] Op (Qubits n × α) where
  toFun g := tensorId g X
  map_add' g h := by
    ext i j
    simp [tensorId, add_mul, Finset.sum_add_distrib]
  map_smul' z g := by
    ext i j
    simp [tensorId, Finset.mul_sum, mul_assoc]

omit [Fintype α] [DecidableEq α] in
lemma lift_mul (g h : Super (Qubits n) (Qubits n)) (X : Op (Qubits n × α)) :
    liftOp X (g * h) = liftOp (liftOp X h) g := by
  ext i j
  simp only [liftOp, LinearMap.coe_mk, AddHom.coe_mk, tensorId, Matrix.mul_apply,
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  simpa only [Fintype.sum_prod_type] using
    (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun a b : Qubits n × Qubits n => g (i.1, j.1) b *
        (h b a * X (a.1,i.2) (a.2,j.2))))

omit [Fintype α] [DecidableEq α] in
lemma lift_id (X : Op (Qubits n × α)) : liftOp X 1 = X := by
  ext i j
  simp [liftOp, tensorId, Matrix.one_apply, Prod.mk.injEq, ite_and]

lemma lift_lr (X : Op (Qubits n × α)) (A B : Op (Qubits n)) :
    liftOp X (leftRight A B) = (A ⊗ₖ 1) * X * (B ⊗ₖ 1) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  change tensorId _ X _ _ = _
  simp [tensorId, leftRight, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma jump_pos (c : Coeffs n) (hc : IsLindbladCoeffs c)
    (X : Op (Qubits n × α)) (hX : X.PosSemidef) : (liftOp X (jump c)).PosSemidef := by
  let G := Matrix.of (fun a b : NonId n => c.γ a b)
  let Q (a : NonId n) := pauliMatrix a.val ⊗ₖ (1 : Op α)
  let Y := Matrix.of fun (i : Qubits n × α) (j : NonId n × (Qubits n × α)) => Q j.1 i j.2
  have hg : G.PosSemidef := hc
  have hq (a : NonId n) : (Q a)ᴴ = Q a := by
    unfold Q
    rw [Matrix.conjTranspose_kronecker, (pauliMatrix_isHermitian _).eq, Matrix.conjTranspose_one]
  have h : liftOp X (jump c) = Y * (G ⊗ₖ X) * Yᴴ := by
    simp only [jump, map_sum, map_smul, lift_lr]
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Fintype.sum_prod_type (α₁ := NonId n), Matrix.conjTranspose_apply, G, Y, Matrix.of_apply,
      Matrix.kronecker_apply, Finset.sum_mul, Finset.mul_sum]
    conv_rhs =>
      arg 2
      ext b
      rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
    rw [show star (Q b j s) = Q b s j from Matrix.IsHermitian.apply (hq b) s j]
    unfold Q
    ring
  rw [h]
  exact (hg.kronecker hX).mul_mul_conjTranspose_same _

def step (c : Coeffs n) (s : ℝ) : Super (Qubits n) (Qubits n) :=
  1 + s • gen c + (s^2) • leftRight (drift c) (drift c)ᴴ

lemma lift_step (c : Coeffs n) (hc : IsLindbladCoeffs c) (s : ℝ)
    (X : Op (Qubits n × α)) :
    liftOp X (step c s) =
      (1 + s • (drift c ⊗ₖ 1)) * X * (1 + s • (drift c ⊗ₖ 1))ᴴ + s • liftOp X (jump c) := by
  simp only [step, gen_split c hc, ← Complex.coe_smul, map_add, map_smul, lift_id,
    lift_lr, Matrix.one_kronecker_one, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_kronecker, Complex.star_def,
    Complex.conj_ofReal, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, Complex.ofReal_mul, sq]
  abel

lemma lift_pos (c : Coeffs n) (hc : IsLindbladCoeffs c) (s : ℝ) (hs : 0 ≤ s)
    (X : Op (Qubits n × α)) (hX : X.PosSemidef) :
    (liftOp X (step c s)).PosSemidef := by
  rw [lift_step c hc]
  exact (hX.mul_mul_conjTranspose_same _).add ((jump_pos c hc X hX).smul hs)

lemma lift_pow_pos (c : Coeffs n) (hc : IsLindbladCoeffs c) (s : ℝ) (hs : 0 ≤ s)
    (X : Op (Qubits n × α)) (hX : X.PosSemidef) (m : ℕ) :
    (liftOp X (step c s ^ m)).PosSemidef := by
  induction m with
  | zero => simpa only [pow_zero, lift_id] using hX
  | succ m ih =>
    rw [pow_succ', lift_mul]
    exact lift_pos c hc s hs _ ih

open scoped Matrix.Norms.Operator in
lemma step_limit (c : Coeffs n) (t : ℝ) :
    Filter.Tendsto (fun m : ℕ => step c (t * (1 / (m : ℝ))) ^ m)
      Filter.atTop (𝓝 (evolution (gen c) t)) := by
  have hd : HasDerivAt (fun r : ℝ => step c (t*r)) (t • gen c) 0 := by
    have h := (hasDerivAt_id' (0:ℝ)).const_mul t
    simpa [step, Pi.pow_apply] using!
      ((h.smul_const (gen c)).const_add 1).add ((h.pow 2).smul_const (leftRight (drift c) (drift c)ᴴ))
  have h := limit _ _ (by simp [step]) hd
  simpa only [evolution, Complex.coe_smul] using! h

open scoped MatrixOrder Matrix.Norms.L2Operator in
lemma amp_positive (c : Coeffs n) (hc : IsLindbladCoeffs c) (t : ℝ) (ht : 0 ≤ t)
    {β : Type} [Fintype β] [DecidableEq β] (X : Op (Qubits n × β)) (hX : X.PosSemidef) :
    (tensorId (evolution (gen c) t) X).PosSemidef := by
  have H := (liftOp X).continuous_of_finiteDimensional.continuousAt.tendsto.comp (step_limit c t)
  apply Matrix.nonneg_iff_posSemidef.mp
  exact ge_of_tendsto H (.of_forall fun m => (lift_pow_pos c hc _ (by positivity) X hX m).nonneg)

end Structure
end LEuler

namespace LocalDynamics
variable {n k : ℕ}
def applyLinear (g : Super (Qubits n) (Qubits n)) : Op (Qubits n) →ₗ[ℂ] Op (Qubits n) where
  toFun := applySuper g
  map_add' x y := by
    ext i j : 1
    simp only [applySuper, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' z x := by
    ext i j : 1
    simp only [applySuper, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum, mul_left_comm]

def act (X : Op (Qubits n)) : Super (Qubits n) (Qubits n) →ₗ[ℂ] Op (Qubits n) where
  toFun g := applySuper g X
  map_add' g h := by
    ext i j : 1
    simp only [applySuper, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r g := by
    ext i j : 1
    simp only [applySuper, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum, mul_assoc]

lemma act_lr (A B X : Op (Qubits n)) : act X (leftRight A B) = A * X * B := by
  change applySuper _ _ = _
  ext i j : 1
  simp only [applySuper, leftRight, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_right_comm]

lemma act_mul (g h : Super (Qubits n) (Qubits n)) (X : Op (Qubits n)) :
    act X (g * h) = act (act X h) g := by
  ext i j : 1
  simp only [act, LinearMap.coe_mk, AddHom.coe_mk, applySuper, Matrix.mul_apply,
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  simpa only [Fintype.sum_prod_type] using
    (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun a b : Qubits n × Qubits n => g (i, j) b * (h b a * X a.1 a.2)))

lemma act_id (X : Op (Qubits n)) : act X 1 = X := by
  ext i j : 1
  simp [act, applySuper, Matrix.one_apply, Prod.mk.injEq, ite_and]

lemma trace_gen (c : Coeffs n) (X : Op (Qubits n)) :
    (act X (gen c)).trace = 0 := by
  simp only [gen, map_add, map_sum, map_smul, map_sub, act_lr, Matrix.mul_one, Matrix.one_mul,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sum, Matrix.trace_sub, smul_eq_mul]
  refine (congrArg₂ (· + ·) (show _ = (0 : ℂ) from ?_) (show _ = (0 : ℂ) from ?_)).trans (zero_add _)
  · apply Finset.sum_eq_zero
    intro a _
    rw [Matrix.trace_mul_comm, sub_self, mul_zero]
  · apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    rw [Matrix.trace_mul_comm (_ * X) _, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm X]
    ring

def response (X : Op (Qubits n)) : Super (Qubits n) (Qubits n) →ₗ[ℂ] ℂ where
  toFun g := (act X g).trace
  map_add' _ _ := by rw [map_add, Matrix.trace_add]
  map_smul' _ _ := by rw [map_smul, Matrix.trace_smul]; rfl

open scoped Matrix.Norms.Operator in
lemma trace_evolution (c : Coeffs n) (t : ℝ) (X : Op (Qubits n)) :
    (applyLinear (evolution (gen c) t) X).trace = X.trace := by
  let z := (t : ℂ) • gen c
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) z).map (response X)
    (response X).continuous_of_finiteDimensional
  change response X (NormedSpace.exp z) = _
  refine h.tsum_eq.symm.trans ?_
  rw [tsum_eq_single 0]
  · simp only [Function.comp_apply, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul]
    change (act X 1).trace = _
    rw [act_id]
  · intro m hm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    simp only [Function.comp_apply, map_smul, pow_succ', z, Matrix.smul_mul, smul_eq_mul]
    change _ * (_ * (act X (gen c * _)).trace) = 0
    rw [act_mul, trace_gen, mul_zero, mul_zero]
open scoped Matrix.Norms.L2Operator in
lemma pauli_opNorm (a : Pauli n) : opNorm (pauliMatrix a) = 1 := by
  rw [opNorm, Matrix.l2_opNorm_toEuclideanCLM]
  have h : ‖pauliMatrix a‖ * ‖pauliMatrix a‖ = 1 := by
    rw [← CStarRing.norm_star_mul_self, Matrix.star_eq_conjTranspose,
      (pauliMatrix_isHermitian a).eq, pauliMatrix_mul_self, norm_one]
  nlinarith [norm_nonneg (pauliMatrix a)]

def LocalOp (S : Finset (Fin n)) (X : Op (Qubits n)) : Prop :=
  ∀ p : Pauli n, Disjoint (support p) S → Commute X (pauliMatrix p)

lemma pauli_commutes (a b : Pauli n) (h : Disjoint (support a) (support b)) :
    Commute (pauliMatrix a) (pauliMatrix b) := by
  rw [pauliMatrix_eq_prodMat, pauliMatrix_eq_prodMat]
  show _ * _ = _ * _
  rw [prodMat_mul, prodMat_mul]
  congr 1
  funext i
  by_cases ha : a i = 0
  · rw [ha, onePauli_zero, Matrix.one_mul, Matrix.mul_one]
  · have hb : b i = 0 := by
      by_contra hb
      exact Finset.disjoint_left.mp h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
    rw [hb, onePauli_zero, Matrix.one_mul, Matrix.mul_one]

lemma pauli_local (a : Pauli n) : LocalOp (support a) (pauliMatrix a) :=
  fun b h => pauli_commutes a b h.symm

lemma adj_lr (A B : Op (Qubits n)) : (leftRight A B)ᴴ = leftRight Aᴴ Bᴴ := by
  ext i j : 1
  simp only [leftRight, Matrix.conjTranspose_apply, star_mul']

lemma adj_part (c : Coeffs n) (T : Finset (Fin n)) (X : Op (Qubits n)) :
    act X (gen (coordPart c T))ᴴ =
    (∑ a ∈ Finset.univ.filter (fun a : Pauli n => a ≠ 0),
      if support a = T then
        (star (-(Complex.I * (c.h a : ℂ)))) • (pauliMatrix a * X - X * pauliMatrix a)
      else 0) +
    ∑ a ∈ Finset.univ.filter (fun a : Pauli n => a ≠ 0),
      ∑ b ∈ Finset.univ.filter (fun b : Pauli n => b ≠ 0),
        if support a ∪ support b = T then
          star (c.γ a b) • (pauliMatrix a * X * pauliMatrix b -
          (1 / 2 : ℂ) • (pauliMatrix a * pauliMatrix b * X + X * (pauliMatrix a * pauliMatrix b)))
        else 0 := by
  simp only [gen, coordPart, Matrix.conjTranspose_add, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, adj_lr, Matrix.conjTranspose_one,
    Matrix.conjTranspose_mul, (pauliMatrix_isHermitian _).eq, map_add, map_sum, map_sub,
    map_smul, act_lr, Matrix.one_mul, Matrix.mul_one, star_div₀, star_one, star_ofNat]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro a _
    split <;> simp
  · apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    split <;> simp

lemma part_disjoint (c : Coeffs n) {S T : Finset (Fin n)} {X : Op (Qubits n)}
    (hX : LocalOp S X) (hd : Disjoint T S) :
    act X (gen (coordPart c T))ᴴ = 0 := by
  rw [adj_part]
  refine (congrArg₂ (· + ·) (show _ = (0 : Op (Qubits n)) from ?_)
    (show _ = (0 : Op (Qubits n)) from ?_)).trans (zero_add _)
  · apply Finset.sum_eq_zero
    intro a _
    split
    · rename_i ha
      rw [(hX a (ha.symm ▸ hd)).eq, sub_self, smul_zero]
    · rfl
  · apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    split
    · rename_i h
      rw [← h, Finset.disjoint_union_left] at hd
      have ha := (hX a hd.1).eq
      have hb := (hX b hd.2).eq
      rw [← Matrix.mul_assoc X, ha, Matrix.mul_assoc (pauliMatrix a) X, hb,
        ← Matrix.mul_assoc]
      module
    · rfl


lemma part_local (c : Coeffs n) {S : Finset (Fin n)} (T : Finset (Fin n))
    {X : Op (Qubits n)} (hX : LocalOp S X) :
    LocalOp (S ∪ T) (act X (gen (coordPart c T))ᴴ) := by
  intro p hp
  rw [Finset.disjoint_union_right] at hp
  have h := hX p hp.1
  rw [adj_part]
  apply Commute.add_left
  · apply Commute.sum_left
    intro a _
    split
    · rename_i ha
      have h' := pauli_commutes a p (by rw [ha]; exact hp.2.symm)
      exact ((h'.mul_left h).sub_left (h.mul_left h')).smul_left _
    · exact Commute.zero_left _
  · apply Commute.sum_left
    intro a _
    apply Commute.sum_left
    intro b _
    split
    · rename_i hab
      have hd := hp.2.symm
      rw [← hab, Finset.disjoint_union_left] at hd
      have ha := pauli_commutes a p hd.1
      have hb := pauli_commutes b p hd.2
      have hc := ha.mul_left hb
      exact (((ha.mul_left h).mul_left hb).sub_left
        (((hc.mul_left h).add_left (h.mul_left hc)).smul_left _)).smul_left _
    · exact Commute.zero_left _

lemma part_large (c : Coeffs n) (hloc : IsKLocal k c) {T : Finset (Fin n)}
    (ht : k < T.card) (X : Op (Qubits n)) :
    act X (gen (coordPart c T))ᴴ = 0 := by
  rw [adj_part]
  refine (congrArg₂ (· + ·) (show _ = (0 : Op (Qubits n)) from ?_)
    (show _ = (0 : Op (Qubits n)) from ?_)).trans (zero_add _)
  · apply Finset.sum_eq_zero
    intro a ha
    split
    · rename_i hs
      have hz : c.h a = 0 := by
        by_contra hn
        exact ht.not_ge (hs ▸ hloc.1 a (Finset.mem_filter.mp ha).2 hn)
      simp [hz]
    · rfl
  · apply Finset.sum_eq_zero
    intro a ha
    apply Finset.sum_eq_zero
    intro b hb
    split
    · rename_i hs
      have hz : c.γ a b = 0 := by
        by_contra hn
        exact ht.not_ge (hs ▸ hloc.2 a b (Finset.mem_filter.mp ha).2
          (Finset.mem_filter.mp hb).2 hn)
      simp [hz]
    · rfl

lemma part_sum (c : Coeffs n) : ∑ T, gen (coordPart c T) = gen c := by
  simp only [gen, coordPart, Finset.sum_add_distrib]
  apply congrArg₂ (· + ·)
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_eq_single_of_mem (support a) (Finset.mem_univ _)]
    · simp
    · intro T _ h
      simp [Ne.symm h]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_eq_single_of_mem (support a ∪ support b) (Finset.mem_univ _)]
    · simp
    · intro T _ h
      simp [Ne.symm h]

open scoped Matrix.Norms.L2Operator in
lemma ind_eq (g : Super (Qubits n) (Qubits n)) :
    indNorm g = ‖(applyLinear g).toContinuousLinearMap‖ := by
  let F := (applyLinear g).toContinuousLinearMap
  have h : 0 ≤ ‖F‖ ∧ ∀ A, opNorm (applySuper g A) ≤ ‖F‖ * opNorm A := by
    refine ⟨norm_nonneg _, fun A => ?_⟩
    simp only [opNorm, Matrix.l2_opNorm_toEuclideanCLM]
    exact F.le_opNorm A
  unfold indNorm
  refine le_antisymm (csInf_le ⟨0, fun _ hx => hx.1⟩ h) (le_csInf ⟨‖F‖, h⟩ ?_)
  intro r hr
  apply F.opNorm_le_bound hr.1
  intro A
  have hA := hr.2 A
  simp only [opNorm, Matrix.l2_opNorm_toEuclideanCLM] at hA
  exact hA

open scoped Matrix.Norms.L2Operator in
lemma ind_bound (g : Super (Qubits n) (Qubits n)) (A : Op (Qubits n)) :
    opNorm (act A g) ≤ indNorm g * opNorm A := by
  rw [ind_eq]
  simp only [opNorm, Matrix.l2_opNorm_toEuclideanCLM]
  exact (applyLinear g).toContinuousLinearMap.le_opNorm A

open scoped Matrix.Norms.L2Operator in
lemma ind_nn (g : Super (Qubits n) (Qubits n)) : 0 ≤ indNorm g := by
  rw [ind_eq]
  exact norm_nonneg _

lemma overlap_bound (c : Coeffs n) (S : Finset (Fin n)) {lam : ℝ}
    (hlam : LocalStrengthLE c lam) :
    ∑ T ∈ Finset.univ.filter (fun T => ¬Disjoint T S),
      indNorm (gen (coordPart c T))ᴴ ≤ S.card * lam := by
  let f (T : Finset (Fin n)) := indNorm (gen (coordPart c T))ᴴ
  calc
    _ ≤ ∑ T, ∑ i ∈ S, if i ∈ T then f T else 0 := by
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro T _
      split
      · rename_i h
        obtain ⟨i, hi, hi'⟩ := Finset.not_disjoint_iff.mp h
        have he : f T = if i ∈ T then f T else 0 := by rw [if_pos hi]
        exact he.le.trans (Finset.single_le_sum (f := fun i => if i ∈ T then f T else 0)
          (fun _ _ => by split <;> first | exact ind_nn _ | exact le_rfl) hi')
      · exact Finset.sum_nonneg fun i _ => by split <;> first | exact ind_nn _ | exact le_rfl
    _ ≤ ∑ _ ∈ S, lam := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.sum_filter]
      exact hlam i
    _ = _ := by simp

def pathFactor (k : ℕ) (lam : ℝ) (s r : ℕ) : ℝ :=
  ∏ i ∈ Finset.range r, ((s + i + 1 : ℕ) : ℝ) * (k * lam)

lemma path_succ (k : ℕ) (lam : ℝ) (s r : ℕ) :
    pathFactor k lam s (r+1) = pathFactor k lam (s+1) r * ((s+1 : ℕ) * (k * lam)) := by
  rw [pathFactor, pathFactor, Finset.prod_range_succ']
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [show s + (i + 1) + 1 = s + 1 + i + 1 by omega]

lemma path_zero (k : ℕ) (lam : ℝ) (r : ℕ) :
    pathFactor k lam 0 r = (r.factorial : ℝ) * ((k : ℝ) * lam) ^ r := by
  rw [pathFactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  simp only [zero_add, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]

lemma path_nn (k : ℕ) (lam : ℝ) (h : 0 ≤ lam) (s r : ℕ) : 0 ≤ pathFactor k lam s r := by
  unfold pathFactor
  exact Finset.prod_nonneg fun _ _ => by positivity

lemma op_sum {ι : Type} (s : Finset ι) (F : ι → Op (Qubits n)) :
    opNorm (∑ i ∈ s, F i) ≤ ∑ i ∈ s, opNorm (F i) := by
  simp only [opNorm, map_sum]
  exact norm_sum_le _ _

lemma growth (c : Coeffs n) (hloc : IsKLocal k c) (lam : ℝ) (h : 0 ≤ lam)
    (hlam : LocalStrengthLE c lam) (r s : ℕ) (S : Finset (Fin n)) (X : Op (Qubits n))
    (hX : LocalOp S X) (hs : S.card ≤ (s+1) * k) :
    opNorm (act X ((gen c)ᴴ ^ r)) ≤ pathFactor k lam s r * opNorm X := by
  induction r generalizing s S X with
  | zero => simp [act_id, pathFactor]
  | succ r ih =>
    let U := Finset.univ.filter (fun T => ¬Disjoint T S)
    let F (T : Finset (Fin n)) := act X (gen (coordPart c T))ᴴ
    let G (T : Finset (Fin n)) := indNorm (gen (coordPart c T))ᴴ
    let M := pathFactor k lam (s+1) r
    have hM : 0 ≤ M := path_nn k lam h _ _
    have hX' : 0 ≤ opNorm X := norm_nonneg _
    have he : act X (gen c)ᴴ = ∑ T ∈ U, F T := by
      rw [← part_sum c, Matrix.conjTranspose_sum, map_sum]
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro T _ ht
      have hd : Disjoint T S := by
        by_contra hn
        exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
      exact part_disjoint c hX hd
    have hf (T : Finset (Fin n)) :
        opNorm (applyLinear ((gen c)ᴴ ^ r) (F T)) ≤ M * (G T * opNorm X) := by
      by_cases ht : T.card ≤ k
      · have hs' : (S ∪ T).card ≤ (s+1+1) * k := by
          rw [Nat.add_mul, Nat.one_mul]
          exact (Finset.card_union_le S T).trans (Nat.add_le_add hs ht)
        exact (ih (s+1) (S ∪ T) (F T) (part_local c T hX) hs').trans
          (mul_le_mul_of_nonneg_left (ind_bound _ _) hM)
      · have hz : F T = 0 := part_large c hloc (lt_of_not_ge ht) X
        rw [hz, map_zero, opNorm, map_zero, norm_zero]
        exact mul_nonneg hM (mul_nonneg (ind_nn _) hX')
    have hsum : ∑ T ∈ U, G T ≤ (↑(s+1 : ℕ) : ℝ) * (k * lam) := by
      refine (overlap_bound c S hlam).trans ?_
      rw [← mul_assoc, ← Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) h
    rw [pow_succ, act_mul, he, path_succ]
    change opNorm (applyLinear ((gen c)ᴴ ^ r) (∑ T ∈ U, F T)) ≤ _
    rw [map_sum]
    refine (op_sum _ _).trans ((Finset.sum_le_sum (fun T _ => hf T)).trans ?_)
    rw [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc M]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum hX') hM

lemma pauli_growth (c : Coeffs n) (hloc : IsKLocal k c) (lam : ℝ) (h : 0 ≤ lam)
    (hlam : LocalStrengthLE c lam) (v : Pauli n) (hv : weight v ≤ k) (r : ℕ) :
    opNorm (act (pauliMatrix v) ((gen c)ᴴ ^ r)) ≤
      (r.factorial : ℝ) * ((k : ℝ) * lam)^r := by
  simpa only [path_zero, pauli_opNorm, mul_one] using
    growth c hloc lam h hlam r 0 (support v) (pauliMatrix v) (pauli_local v) (by simpa [weight] using hv)

open scoped MatrixOrder

lemma dual_trace (g : Super (Qubits n) (Qubits n)) (A X : Op (Qubits n)) :
    (Aᴴ * act X g).trace = ((act A gᴴ)ᴴ * X).trace := by
  have left : (Aᴴ * act X g).trace =
      ∑ i : Qubits n × Qubits n, ∑ r : Qubits n × Qubits n,
        star (A i.1 i.2) * (g i r * X r.1 r.2) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, act, LinearMap.coe_mk, AddHom.coe_mk, applySuper, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [left, Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, act, LinearMap.coe_mk, AddHom.coe_mk, applySuper, Finset.sum_mul,
    star_sum, star_mul', star_star]
  rw [Finset.sum_comm]
  simp only [mul_assoc, mul_left_comm]

lemma adj_unital (g : Super (Qubits n) (Qubits n))
    (ht : ∀ X : Op (Qubits n), (applySuper g X).trace = X.trace) :
    act (1 : Op (Qubits n)) gᴴ = 1 := by
  suffices (act (1 : Op (Qubits n)) gᴴ)ᴴ = 1 by
    simpa using congrArg Matrix.conjTranspose this
  ext i j : 1
  have h := dual_trace g 1 (Matrix.single j i 1)
  rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.trace_mul_single] at h
  have he := ht (Matrix.single j i 1)
  change (act (Matrix.single j i 1) g).trace = _ at he
  rw [he] at h
  rw [← Matrix.one_mul (Matrix.single j i (1 : ℂ)), Matrix.trace_mul_single] at h
  simpa using h.symm

lemma kraus_adjoint (g : Super (Qubits n) (Qubits n))
    (h : ∀ X : Op (Qubits n × Qubits n), X.PosSemidef → (tensorId g X).PosSemidef) :
    ∃ K : Qubits n × Qubits n → Op (Qubits n),
      ∀ A : Op (Qubits n), act A gᴴ = ∑ l, (K l)ᴴ * A * K l := by
  let v (p : Qubits n × Qubits n) : ℂ := if p.1 = p.2 then 1 else 0
  let C := tensorId g (Matrix.vecMulVec v (star v))
  have hC : 0 ≤ C := (h _ (Matrix.posSemidef_vecMulVec_self_star v)).nonneg
  let R := CFC.sqrt C
  have hR : R * Rᴴ = C := by
    have hz : Rᴴ = R := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)).1
    rw [hz]
    exact CFC.sqrt_mul_sqrt_self _ hC
  let K (l : Qubits n × Qubits n) : Op (Qubits n) := fun i r => R (i, r) l
  have he (i j r s : Qubits n) : g (i,j) (r,s) = ∑ l, K l i r * star (K l j s) := by
    change _ = (R * Rᴴ) (i, r) (j, s)
    rw [hR]
    simp [C, tensorId, Matrix.vecMulVec, v, mul_ite]
  refine ⟨K, fun A => ?_⟩
  ext r s : 1
  simp only [act, LinearMap.coe_mk, AddHom.coe_mk, applySuper, Matrix.conjTranspose_apply,
    he, star_sum, Finset.sum_mul, star_mul', star_star, Matrix.sum_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Qubits n)))
    (t := (Finset.univ : Finset (Qubits n × Qubits n)))]
  simp only [mul_left_comm, mul_comm]

open scoped Matrix.Norms.L2Operator in
lemma norm_kraus {ι : Type} [Fintype ι] (K : ι → Op (Qubits n))
    (hu : ∑ l, (K l)ᴴ * K l = 1) (A : Op (Qubits n)) :
    opNorm (∑ l, (K l)ᴴ * A * K l) ≤ opNorm A := by
  let B := ∑ l, (K l)ᴴ * A * K l
  let D := ∑ l, (K l)ᴴ * (Aᴴ * A) * K l
  let F (l : ι) := A * K l - K l * B
  have hs : Bᴴ * B ≤ D := by
    have he : ∑ l, (F l)ᴴ * F l = D - Bᴴ * B := by
      have hex (l : ι) : (F l)ᴴ * F l = (K l)ᴴ * (Aᴴ * A) * K l -
          ((K l)ᴴ * A * K l)ᴴ * B - Bᴴ * ((K l)ᴴ * A * K l) +
          Bᴴ * ((K l)ᴴ * K l) * B := by
        simp only [F, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose]
        noncomm_ring
      simp only [hex, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Matrix.sum_mul,
        ← Matrix.mul_sum, ← Matrix.conjTranspose_sum, hu, Matrix.mul_one]
      change D - Bᴴ * B - Bᴴ * B + Bᴴ * B = _
      abel
    rw [← sub_nonneg, ← he]
    exact Finset.sum_nonneg fun l _ => (Matrix.posSemidef_conjTranspose_mul_self _).nonneg
  have hstar (X : Op (Qubits n)) : ‖Xᴴ * X‖ = ‖X‖ * ‖X‖ := CStarRing.norm_star_mul_self
  let r := ‖A‖ * ‖A‖
  have hr : 0 ≤ r := by unfold r; positivity
  have ha : Aᴴ * A ≤ algebraMap ℝ (Op (Qubits n)) r :=
    (CStarAlgebra.norm_le_iff_le_algebraMap _ hr
      (Matrix.posSemidef_conjTranspose_mul_self A).nonneg).mp (hstar A).le
  have hd : D ≤ algebraMap ℝ (Op (Qubits n)) r := by
    have hf (l : ι) := (Matrix.nonneg_iff_posSemidef.mp
      (sub_nonneg.mpr ha)).conjTranspose_mul_mul_same (K l)
    have hp := Finset.sum_nonneg (s := Finset.univ) fun l _ => (hf l).nonneg
    simp only [Matrix.mul_sub, Matrix.sub_mul, Algebra.algebraMap_eq_smul_one,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Finset.sum_sub_distrib,
      ← Finset.smul_sum, hu] at hp
    rw [Algebra.algebraMap_eq_smul_one]
    exact sub_nonneg.mp hp
  have hh := (CStarAlgebra.norm_le_iff_le_algebraMap _ hr
    (Matrix.posSemidef_conjTranspose_mul_self B).nonneg).mpr (hs.trans hd)
  rw [hstar] at hh
  change ‖B‖ * ‖B‖ ≤ ‖A‖ * ‖A‖ at hh
  rw [opNorm, opNorm, Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_toEuclideanCLM]
  change ‖B‖ ≤ ‖A‖
  nlinarith [norm_nonneg B, norm_nonneg A]

lemma contraction (g : Super (Qubits n) (Qubits n))
    (hp : ∀ X : Op (Qubits n × Qubits n), X.PosSemidef → (tensorId g X).PosSemidef)
    (ht : ∀ X : Op (Qubits n), (applySuper g X).trace = X.trace) (A : Op (Qubits n)) :
    opNorm (applySuper gᴴ A) ≤ opNorm A := by
  obtain ⟨K, hK⟩ := kraus_adjoint _ hp
  have hu := adj_unital _ ht
  rw [hK] at hu
  simp only [Matrix.mul_one] at hu
  change opNorm (act A gᴴ) ≤ _
  rw [hK]
  exact norm_kraus K hu A


lemma adjoint_contractive (c : Coeffs n) (hc : IsLindbladCoeffs c) (t : ℝ) (ht : 0 ≤ t)
    (A : Op (Qubits n)) : opNorm (applySuper (evolution (gen c) t)ᴴ A) ≤ opNorm A :=
  contraction _ (LEuler.amp_positive c hc t ht) (trace_evolution c t) A

lemma trace_bound (A : Op (Qubits n)) : ‖A.trace‖ ≤ (2 : ℝ)^n * opNorm A := by
  have h (i : Qubits n) : ‖A i i‖ ≤ opNorm A := by
    have hs : ‖WithLp.toLp 2 (Pi.single i (1 : ℂ) : Qubits n → ℂ)‖ = 1 := by
      change ‖EuclideanSpace.single i (1 : ℂ)‖ = 1
      simp
    have he := (Matrix.toEuclideanCLM (n := Qubits n) (𝕜 := ℂ) A).le_opNorm
      (WithLp.toLp 2 (Pi.single i (1 : ℂ) : Qubits n → ℂ))
    rw [hs, mul_one, Matrix.toEuclideanCLM_toLp, Matrix.mulVec_single_one] at he
    exact (PiLp.norm_apply_le (WithLp.toLp 2 (A.col i)) i).trans he
  unfold Matrix.trace
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => h i)).trans ?_)
  simp [Qubits]

open scoped Matrix.Norms.L2Operator in
lemma paired (A : Op (Qubits n)) (w : Pauli n) :
    |((Aᴴ * pauliMatrix w).trace / (2 : ℂ)^n).re| ≤ opNorm A := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_div, norm_pow, Complex.norm_ofNat, div_le_iff₀ (by positivity), mul_comm]
  refine (trace_bound _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h := pauli_opNorm w
  rw [opNorm, Matrix.l2_opNorm_toEuclideanCLM] at h
  rw [opNorm, opNorm, Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_toEuclideanCLM]
  refine (norm_mul_le _ _).trans ?_
  rw [h, mul_one, ← Matrix.star_eq_conjTranspose, norm_star]

def readout (v w : Pauli n) : Super (Qubits n) (Qubits n) →ₗ[ℂ] ℂ where
  toFun g := (pauliMatrix v * act (pauliMatrix w) g).trace / (2 : ℂ)^n
  map_add' g h := by rw [map_add, Matrix.mul_add, Matrix.trace_add, add_div]
  map_smul' r g := by
    rw [map_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_div_assoc]
    rfl

def responseAt (c : Coeffs n) (v w : Pauli n) (r : ℕ) (t : ℝ) : ℝ :=
  (readout v w (gen c ^ r * evolution (gen c) t)).re

open scoped Matrix.Norms.Operator in
lemma response_derivative (c : Coeffs n) (v w : Pauli n) (r : ℕ) (t : ℝ) :
    HasDerivAt (responseAt c v w r) (responseAt c v w (r+1) t) t := by
  have he : HasDerivAt (evolution (gen c)) (gen c * evolution (gen c) t) t := by
    change HasDerivAt (fun s : ℝ => NormedSpace.exp ((s : ℂ) • gen c))
      (gen c * NormedSpace.exp ((t : ℂ) • gen c)) t
    simpa only [Complex.coe_smul] using! hasDerivAt_exp_smul_const' (gen c) t
  have hd := he.const_mul (gen c ^ r)
  rw [← Matrix.mul_assoc, ← pow_succ] at hd
  have hp := ((readout v w).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hp

lemma iter_eq (c : Coeffs n) (v w : Pauli n) (r : ℕ) :
    iteratedDeriv r (fun t : ℝ => ptmR c t v w) = responseAt c v w r := by
  induction r with
  | zero =>
    funext t
    rw [iteratedDeriv_zero, responseAt, pow_zero, Matrix.one_mul]
    rfl
  | succ r ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun t => (response_derivative c v w r t).deriv

lemma bound (c : Coeffs n) (hc : IsLindbladCoeffs c) (hloc : IsKLocal k c)
    (lam : ℝ) (h : 0 ≤ lam) (hlam : LocalStrengthLE c lam)
    (v w : Pauli n) (hvw : (v, w) ∈ Tk n k) (r : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    |responseAt c v w r t| ≤ (r.factorial : ℝ) * ((k : ℝ) * lam)^r := by
  have hv : weight v ≤ k :=
    (Finset.card_le_card (Finset.subset_union_left (s₁ := support v) (s₂ := support w))).trans
      (Finset.mem_filter.mp hvw).2
  have he := dual_trace (gen c ^ r * evolution (gen c) t) (pauliMatrix v) (pauliMatrix w)
  rw [(pauliMatrix_isHermitian v).eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_pow,
    act_mul (evolution (gen c) t)ᴴ] at he
  unfold responseAt
  change |((pauliMatrix v * act (pauliMatrix w) _).trace / (2 : ℂ)^n).re| ≤ _
  rw [he]
  exact (paired _ w).trans ((adjoint_contractive c hc t ht _).trans
    (pauli_growth c hloc lam h hlam v hv r))

end LocalDynamics

open LocalDynamics

namespace Endpoint
open Polynomial
open Polynomial.Chebyshev

lemma node_zero (q : ℕ) (T : ℝ) : chebNode q T 0 = 0 := by
  simp [chebNode]

lemma node_mem (q i : ℕ) {T : ℝ} (hT : 0 < T) :
    chebNode q T i ∈ Set.Icc 0 T := by
  change T / 2 * (1 - node q i) ∈ Set.Icc 0 T
  have h : node q i ∈ Set.Icc (-1) 1 := node_mem_Icc
  constructor
  · exact mul_nonneg (by positivity) (sub_nonneg.mpr h.2)
  · nlinarith [h.1]

lemma node_strict (q : ℕ) {T : ℝ} (hT : 0 < T) :
    StrictMonoOn (chebNode q T) (Finset.range (q+1)) := by
  intro i hi j hj hij
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left (strictAntiOn_node q hi hj hij) 1)
    (show (0:ℝ) < T / 2 by positivity)

lemma weight_eval (q i : ℕ) (T : ℝ) :
    lagDeriv0 q T i = eval 0 (derivative (Lagrange.basis (Finset.range (q+1))
      (chebNode q T) i)) := by
  rw [← Polynomial.deriv, lagDeriv0]
  simp only [Lagrange.basis, Lagrange.basisDivisor, eval_prod, eval_mul, eval_C,
    eval_sub, eval_X, div_eq_mul_inv, mul_comm]

lemma interp_deriv (q : ℕ) (T : ℝ) (f : ℝ → ℝ) :
    eval 0 (derivative (Lagrange.interpolate (Finset.range (q+1))
      (chebNode q T) (fun i => f (chebNode q T i)))) =
    endpointRule q T f := by
  simp only [endpointRule, weight_eval, Lagrange.interpolate_apply, map_sum, derivative_C_mul,
    eval_finsetSum, eval_mul, eval_C]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- One application of Rolle's theorem per consecutive pair of zeros. -/
lemma interlace {q : ℕ} {f f' : ℝ → ℝ}
    (hd : ∀ x : ℝ, 0 ≤ x → HasDerivWithinAt f (f' x) (Set.Ici 0) x)
    (v : ℕ → ℝ) (hv : ∀ i ≤ q+1, 0 ≤ v i ∧ f (v i) = 0)
    (hs : ∀ i < q+1, v i < v (i+1)) :
    ∃ w : ℕ → ℝ, (∀ i ≤ q, 0 < w i ∧ f' (w i) = 0) ∧
      ∀ i < q, w i < w (i+1) := by
  have hex : ∀ i : ℕ, ∃ x : ℝ, i ≤ q → x ∈ Set.Ioo (v i) (v (i+1)) ∧ f' x = 0 := by
    intro i
    by_cases hi : i ≤ q
    · have hn := (hv i (by omega)).1
      have hh := exists_hasDerivAt_eq_zero (f := f) (f' := f') (hs i (by omega))
        (fun x hx => ((hd x (hn.trans hx.1)).continuousWithinAt.mono
          (fun y hy => hn.trans hy.1)))
        ((hv i (by omega)).2.trans (hv (i+1) (by omega)).2.symm)
        (fun x hx => (hd x (hn.trans hx.1.le)).hasDerivAt (Ici_mem_nhds (hn.trans_lt hx.1)))
      obtain ⟨x, hx, he⟩ := hh
      exact ⟨x, fun _ => ⟨hx,he⟩⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose w hw using hex
  refine ⟨w, fun i hi => ⟨(hv i (by omega)).1.trans_lt (hw i hi).1.1, (hw i hi).2⟩, ?_⟩
  exact fun i hi => (hw i hi.le).1.2.trans (hw (i+1) hi).1.1

lemma repeated (q : ℕ) (g : ℕ → ℝ → ℝ)
    (hd : ∀ k < q, ∀ x : ℝ, 0 ≤ x → HasDerivWithinAt (g k) (g (k+1) x) (Set.Ici 0) x)
    (v : ℕ → ℝ) (hv : ∀ i ≤ q, 0 ≤ v i ∧ g 0 (v i) = 0)
    (hs : ∀ i < q, v i < v (i+1)) : ∃ x : ℝ, 0 ≤ x ∧ g q x = 0 := by
  induction q generalizing g v with
  | zero => exact ⟨v 0, hv 0 le_rfl⟩
  | succ q ih =>
    obtain ⟨w, hw, hs'⟩ := interlace (hd 0 (by omega)) v hv hs
    exact ih (fun k => g (k+1)) (fun k hk => hd (k+1) (by omega)) w
      (fun i hi => ⟨(hw i hi).1.le, (hw i hi).2⟩) hs'

lemma double_zero (q : ℕ) (g : ℕ → ℝ → ℝ)
    (hd : ∀ k ≤ q, ∀ x : ℝ, 0 ≤ x → HasDerivWithinAt (g k) (g (k+1) x) (Set.Ici 0) x)
    (v : ℕ → ℝ) (hv : ∀ i ≤ q, 0 ≤ v i ∧ g 0 (v i) = 0)
    (hs : ∀ i < q, v i < v (i+1)) (h0 : g 1 0 = 0) :
    ∃ x : ℝ, 0 ≤ x ∧ g (q+1) x = 0 := by
  cases q with
  | zero => exact ⟨0, le_rfl, h0⟩
  | succ q =>
    obtain ⟨w, hw, hs'⟩ := interlace (hd 0 (by omega)) v hv hs
    apply repeated (q+1) (fun k => g (k+1)) (fun k hk => hd (k+1) (by omega))
      (Nat.casesOn · (0:ℝ) w)
    · rintro (_|i) hi
      · exact ⟨le_rfl, h0⟩
      · exact ⟨(hw i (by omega)).1.le, (hw i (by omega)).2⟩
    · rintro (_|i) hi
      · exact (hw 0 (by omega)).1
      · exact hs' i (by omega)

lemma nodal_iter (q : ℕ) (v : ℕ → ℝ) :
    derivative^[q+1] (Lagrange.nodal (Finset.range (q+1)) v) = C ((q+1).factorial : ℝ) := by
  let w := Lagrange.nodal (Finset.range (q+1)) v
  have hw : w.degree = ↑(q+1) := by simp [w, Lagrange.degree_nodal]
  have hm : w.Monic := Lagrange.nodal_monic
  have hdeg : (w - X^(q+1)).degree < ↑(q+1) := by
    rw [← hw]
    exact degree_sub_lt_left (by simpa using hw) hm.ne_zero (by simp [hm.leadingCoeff])
  have h := iterate_derivative_eq_zero_of_degree_lt (k := q+1) hdeg
  rw [iterate_derivative_sub, sub_eq_zero, iterate_derivative_X_pow_eq_C_mul] at h
  rw [Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one] at h
  exact h

lemma bound_nodal {q : ℕ} {T : ℝ} (hT : 0 < T) :
    let w := Lagrange.nodal (Finset.range (q+1)) (chebNode q T)
    eval 0 (derivative w) ≠ 0 ∧ |eval 0 (derivative w)| ≤ T ^ q := by
  let s := Finset.range (q+1)
  let v := chebNode q T
  have hz : 0 ∈ s := by simp [s]
  have h0 : v 0 = 0 := node_zero q T
  have he := Lagrange.eval_nodal_derivative_eval_node_eq (v := v) hz
  rw [h0, Lagrange.eval_nodal] at he
  dsimp only
  rw [he]
  constructor
  · apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    have hi' := Finset.mem_erase.mp hi
    change (0:ℝ) - v i ≠ 0
    rw [sub_ne_zero, ← h0]
    exact ((node_strict q hT).injOn.ne hz hi'.2 hi'.1.symm)
  · rw [Finset.abs_prod]
    calc
      _ ≤ ∏ _ ∈ s.erase 0, T := Finset.prod_le_prod (fun _ _ => abs_nonneg _) (by
        intro i _
        rw [zero_sub, abs_neg, abs_of_nonneg (node_mem q i hT).1]
        exact (node_mem q i hT).2)
      _ = _ := by rw [Finset.prod_const, Finset.card_erase_of_mem hz]; simp [s]

lemma rule_error (q : ℕ) (K : ℝ) (hK : 0 < K) (F : ℕ → ℝ → ℝ)
    (hd : ∀ k ≤ q, ∀ x : ℝ, 0 ≤ x → HasDerivWithinAt (F k) (F (k+1) x) (Set.Ici 0) x)
    (hmax : ∀ x : ℝ, 0 ≤ x → |F (q+1) x| ≤ (q+1).factorial * K ^ (q+1)) :
    |F 1 0 - endpointRule q (1/(2*K)) (F 0)| ≤ K / 2^q := by
  let T := 1 / (2*K)
  have hT : 0 < T := by unfold T; positivity
  let s := Finset.range (q+1)
  let v := chebNode q T
  let p := Lagrange.interpolate s v (fun i => F 0 (v i))
  let w := Lagrange.nodal s v
  let c := (F 1 0 - eval 0 (derivative p)) / eval 0 (derivative w)
  let g : ℕ → ℝ → ℝ := fun k x =>
    F k x - eval x (derivative^[k] p) - c * eval x (derivative^[k] w)
  have hj : Set.InjOn v s := (node_strict q hT).injOn
  have hpd : derivative^[q+1] p = 0 := by
    apply iterate_derivative_eq_zero_of_degree_lt
    simpa [p, s] using Lagrange.degree_interpolate_lt (fun i => F 0 (v i)) hj
  have hw : derivative^[q+1] w = C ((q+1).factorial : ℝ) := nodal_iter q v
  have hgd : ∀ k ≤ q, ∀ x : ℝ, 0 ≤ x →
      HasDerivWithinAt (g k) (g (k+1) x) (Set.Ici 0) x := by
    intro k hk x hx
    simp only [g, Function.iterate_succ_apply']
    exact ((hd k hk x hx).sub ((derivative^[k] p).hasDerivAt x).hasDerivWithinAt).sub
      (((derivative^[k] w).hasDerivAt x).hasDerivWithinAt.const_mul c)
  have hv : ∀ i ≤ q, 0 ≤ v i ∧ g 0 (v i) = 0 := by
    intro i hi
    have hi' : i ∈ s := Finset.mem_range_succ_iff.mpr hi
    refine ⟨(node_mem q i hT).1, ?_⟩
    simp only [g, Function.iterate_zero_apply, p, w, Lagrange.eval_interpolate_at_node _ hj hi',
      Lagrange.eval_nodal_at_node hi', sub_self, mul_zero]
  have hs : ∀ i < q, v i < v (i+1) := fun i hi =>
    node_strict q hT (Finset.mem_range_succ_iff.mpr hi.le) (Finset.mem_range_succ_iff.mpr hi)
      (Nat.lt_succ_self i)
  obtain ⟨hne, hprod⟩ := bound_nodal (q := q) hT
  have hc : c * eval 0 (derivative w) = F 1 0 - eval 0 (derivative p) := div_mul_cancel₀ _ hne
  have h0 : g 1 0 = 0 := by simp only [g, Function.iterate_one, hc, sub_self]
  obtain ⟨x, hx, hEq⟩ := double_zero q g hgd v hv hs h0
  simp only [g, hpd, hw, eval_zero, eval_C, sub_zero, sub_eq_zero] at hEq
  have hval := hmax x hx
  rw [hEq, abs_mul, Nat.abs_cast] at hval
  rw [← interp_deriv, ← hc, abs_mul]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (q+1).factorial)
  rw [mul_right_comm]
  exact (mul_le_mul hval hprod (abs_nonneg _) (by positivity)).trans (by
    unfold T
    rw [pow_succ, div_pow, one_pow, mul_pow]
    field_simp
    exact le_rfl)

end Endpoint

lemma local_interpolation {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (Λ ε : ℝ) (hΛ : 0 < Λ)
    (hε : 0 < ε) (c : Coeffs n) (hc : IsLindbladCoeffs c)
    (hloc : IsKLocal k c) (hstr : LocalStrengthLE c Λ) (v w : Pauli n) (hvw : (v, w) ∈ Tk n k) :
    |ptmL c v w - endpointRule (alg1q k Λ ε) (alg1T k Λ) (fun t => ptmR c t v w)| ≤ ε / 2 := by
  let q := alg1q k Λ ε
  let K := (k : ℝ) * Λ
  have hK : 0 < K := by unfold K; positivity
  have hr := Endpoint.rule_error q K hK (responseAt c v w)
    (fun r _ t _ => (response_derivative c v w r t).hasDerivWithinAt)
    (fun t ht => bound c hc hloc Λ hΛ.le hstr v w hvw (q+1) t ht)
  have hz : responseAt c v w 1 0 = ptmL c v w := by
    rw [responseAt, pow_one, evolution, Complex.ofReal_zero, zero_smul,
      NormedSpace.exp_zero, Matrix.mul_one]
    rfl
  have hf : responseAt c v w 0 = (fun t => ptmR c t v w) := by
    rw [← iter_eq, iteratedDeriv_zero]
  have hT : alg1T k Λ = 1/(2*K) := by rw [alg1T, mul_assoc]
  rw [hz, hf, ← hT] at hr
  refine hr.trans ?_
  have hq : Real.logb 2 (2*K/ε) ≤ (q : ℝ) := by
    unfold q alg1q
    rw [mul_assoc (2:ℝ)]
    exact Nat.le_ceil _
  have he := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) (by positivity)).mp hq
  rw [Real.rpow_natCast, div_le_iff₀ hε] at he
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

namespace PauliShadow
open LindbladTolerant.Testing.PL
variable {n : ℕ}

def inVal (p : Fin 4) (s : Fin 6) : ℝ :=
  if p = 0 then 1 else if p = inputLetter s then inputSign s else 0

def scale (p : Fin 4) : ℝ := if p ≠ 0 then 3 else 1

def outVal (p : Fin 4) (B : Fin 3) (o : Bool) : ℝ :=
  if p ≠ 0 then 3 * outcomeValue o * (if basisLetter B = p then 1 else 0) else 1

lemma input_trace (p : Fin 4) (s : Fin 6) :
    (onePauli p * inputState s).trace = (inVal p s : ℂ) := by
  have h : inputLetter s ≠ 0 := by revert s; decide
  rw [inputState, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_add, Matrix.trace_smul, onePauli_zero, Matrix.mul_one, trace_onePauli,
    onePauli_mul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, phase_trace_factor]
  unfold inVal
  split_ifs <;> first | grind | norm_num

lemma scale_prod (p : Pauli n) : ∏ i, scale (p i) = 3 ^ weight p := by
  simp only [scale, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  rfl

lemma record_factor (v w : Pauli n) (s : Fin n → Fin 6) (B : Fin n → Fin 3) (o : Qubits n) :
    Rhat v w (s, B, o) =
      (∏ i, scale (w i) * inVal (w i) (s i)) * (∏ i, outVal (v i) (B i) (o i)) := by
  have ht : (pauliMatrix w * productInput s).trace.re = ∏ i, inVal (w i) (s i) := by
    change (prodMat (fun i => onePauli (w i)) * prodMat (fun i => inputState (s i))).trace.re = _
    rw [prodMat_mul, trace_prodMat]
    simp only [input_trace, ← Complex.ofReal_prod, Complex.ofReal_re]
  rw [Finset.prod_mul_distrib, scale_prod, Rhat, ht]
  unfold outVal
  conv_rhs => rhs; rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  rfl

set_option maxHeartbeats 1400000 in
lemma input_moment (p : Fin 4) (m : ℕ) (hm : m = 1 ∨ m = 2) :
    ∑ s : Fin 6, (((scale p * inVal p s)^m : ℝ) : ℂ) • inputState s =
    if m = 1 then (3 : ℂ) • onePauli p else ((3 : ℂ) * scale p) • onePauli 0 := by
  ext x y : 1
  rcases hm with rfl | rfl <;> fin_cases p <;>
    simp (config := {decide := true}) [Fin.sum_univ_succ, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.add_apply, inputState, inVal, inputLetter, inputSign, scale, Fin.ext_iff] <;> ring

set_option maxHeartbeats 1400000 in
lemma output_moment (p : Fin 4) (m : ℕ) (hm : m = 1 ∨ m = 2) :
    ∑ b : Fin 3, ∑ o : Bool, ((outVal p b o ^ m : ℝ) : ℂ) • outcomeProjector b o =
    if m = 1 then (3 : ℂ) • onePauli p else ((3 : ℂ) * scale p) • onePauli 0 := by
  ext x y : 1
  rcases hm with rfl | rfl <;> fin_cases p <;>
    simp (config := {decide := true}) [Fin.sum_univ_succ, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.add_apply, outcomeProjector, outVal, outcomeValue, basisLetter, scale, Fin.ext_iff] <;> ring
def inputWeight (m : ℕ) (w : Pauli n) (s : Fin n → Fin 6) : ℝ :=
  ∏ i, (scale (w i) * inVal (w i) (s i)) ^ m

def outputWeight (m : ℕ) (v : Pauli n) (B : Fin n → Fin 3) (o : Qubits n) : ℝ :=
  ∏ i, (outVal (v i) (B i) (o i)) ^ m

def tensorMoment (m : ℕ) (v : Pauli n) : Op (Qubits n) :=
  prodMat (fun i => if m = 1 then (3 : ℂ) • onePauli (v i)
    else ((3 : ℂ) * scale (v i)) • onePauli 0)

lemma first (v : Pauli n) : tensorMoment 1 v = ((3 : ℂ)^n) • pauliMatrix v := by
  simp only [tensorMoment, if_true, prodMat_smul (fun _ => (3 : ℂ)),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl

lemma second (v : Pauli n) :
    tensorMoment 2 v = ((3 : ℂ)^n * (3 : ℂ)^weight v) • (1 : Op (Qubits n)) := by
  simp only [tensorMoment, OfNat.ofNat_ne_one, if_false, prodMat_smul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, onePauli_zero, prodMat_one,
    ← Complex.ofReal_prod, scale_prod, Complex.ofReal_pow, Complex.ofReal_ofNat]

lemma input_sum (w : Pauli n) (m : ℕ) (hm : m = 1 ∨ m = 2) :
    (∑ s, (inputWeight m w s : ℂ) • productInput s) = tensorMoment m w := by
  unfold tensorMoment
  simp_rw [← input_moment _ m hm]
  ext x y : 1
  simp only [prodMat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, inputWeight,
    Complex.ofReal_prod, productInput]
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

lemma output_sum (v : Pauli n) (m : ℕ) (hm : m = 1 ∨ m = 2) :
    (∑ B, ∑ o, (outputWeight m v B o : ℂ) • measurementProjector B o) = tensorMoment m v := by
  unfold tensorMoment
  simp_rw [← output_moment _ m hm]
  ext x y : 1
  simp only [prodMat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, outputWeight,
    Complex.ofReal_prod, measurementProjector]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro B _
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

lemma moment (g : Super (Qubits n) (Qubits n)) (t : ℝ) (v w : Pauli n)
    (m : ℕ) (hm : m = 1 ∨ m = 2) :
    shadowExpect g t (fun r => Rhat v w r ^ m) =
      ((6 : ℝ)^n)⁻¹ * ((3 : ℝ)^n)⁻¹ *
      (tensorMoment m v * applyLinear (evolution g t) (tensorMoment m w)).trace.re := by
  rw [← input_sum w m hm, ← output_sum v m hm, map_sum, Matrix.mul_sum]
  simp only [shadowExpect, Fintype.sum_prod_type, recordProb, Matrix.trace_sum, Complex.re_sum,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_smul, Matrix.sum_mul]
  simp only [Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro B _
  rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro o _
  have h : Rhat v w (s, B, o) ^ m = inputWeight m w s * outputWeight m v B o := by
    rw [record_factor, mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]
    rfl
  rw [h, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  change _ = _ * (_ * (_ * (measurementProjector B o * applySuper (evolution g t) (productInput s)).trace.re))
  ring
lemma second_moment (c : Coeffs n) (t : ℝ) (v w : Pauli n) :
    shadowExpect (gen c) t (fun r => Rhat v w r ^ 2) = (3 : ℝ) ^ (weight v + weight w) := by
  rw [moment _ _ _ _ 2 (Or.inr rfl), second, second, map_smul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.trace_smul, Matrix.trace_smul, trace_evolution, Matrix.trace_one]
  simp only [Qubits, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat, smul_eq_mul]
  have h (a : ℕ) : (3 : ℂ)^a = (((3 : ℝ)^a : ℝ) : ℂ) := by norm_cast
  have h₂ : (2 : ℂ)^n = (((2 : ℝ)^n : ℝ) : ℂ) := by norm_cast
  simp only [h, h₂, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [show (6 : ℝ)^n = 2^n * 3^n by rw [← mul_pow]; norm_num, pow_add]
  field_simp

lemma mass_one (c : Coeffs n) (t : ℝ) :
    ∑ r, recordProb (gen c) t r = 1 := by
  have hz : ∀ r : ShadowRecord n, Rhat 0 0 r = 1 := by
    rintro ⟨s, B, o⟩
    simp [record_factor, scale, inVal, outVal]
  simpa [shadowExpect, hz, weight, support] using second_moment c t 0 0

lemma mean (g : Super (Qubits n) (Qubits n)) (t : ℝ) (v w : Pauli n) :
    shadowExpect g t (Rhat v w) = (ptmC (evolution g t) v w).re := by
  have h := moment g t v w 1 (Or.inl rfl)
  simp only [pow_one, first, map_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul] at h
  rw [h, ptmC]
  have h₃ : (3 : ℂ)^n = (((3 : ℝ)^n : ℝ) : ℂ) := by norm_cast
  have h₂ : (2 : ℂ)^n = (((2 : ℝ)^n : ℝ) : ℂ) := by norm_cast
  rw [h₃, h₂, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.div_ofReal_re]
  change _ * (_ * (_ * (pauliMatrix v * applySuper (evolution g t) (pauliMatrix w)).trace.re)) = _
  rw [show (6 : ℝ)^n = 2^n * 3^n by rw [← mul_pow]; norm_num]
  field_simp

end PauliShadow

namespace PauliShadow
variable {n : ℕ}

lemma product_mass {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] (p : I → J → ℝ)
    (h : ∀ i, ∑ j, p i j = 1) :
    ∑ f : I → J, ∏ i, p i (f i) = 1 := by
  rw [← Fintype.prod_sum (κ := fun _ : I => J) p]
  simp [h]

lemma product_marginal {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] (p : I → J → ℝ)
    (h : ∀ i, ∑ j, p i j = 1) (a : I) (F : J → ℝ) :
    ∑ f : I → J, (∏ i, p i (f i)) * F (f a) = ∑ j, p a j * F j := by
  classical
  let G (i : I) (j : J) := p i j * (if i = a then F j else 1)
  calc
    _ = ∑ f : I → J, ∏ i, G i (f i) := by
      apply Finset.sum_congr rfl
      intro f _
      unfold G
      rw [Finset.prod_mul_distrib]
      simp
    _ = ∏ i, ∑ j, G i j := (Fintype.prod_sum (κ := fun _ : I => J) G).symm
    _ = _ := by
      rw [Finset.prod_eq_single_of_mem a (Finset.mem_univ _)]
      · simp [G]
      · intro i _ hi
        simp [G, hi, h]

lemma data_mass (c : Coeffs n) (q N : ℕ) (T : ℝ) :
    ∑ D, alg1DataProb (gen c) q T N D = 1 := by
  unfold alg1DataProb
  refine product_mass (fun j : Fin q => fun f : Fin N → ShadowRecord n =>
    ∏ i, recordProb (gen c) (chebNode q T (j.val+1)) (f i)) (fun j => ?_)
  exact product_mass (fun _ : Fin N => recordProb (gen c) (chebNode q T (j.val+1)))
    (fun _ => mass_one c _)

lemma data_mean (c : Coeffs n) (q N : ℕ) (T : ℝ) (v w : Pauli n) (j : Fin q) (m : Fin N) :
    ∑ D, alg1DataProb (gen c) q T N D * Rhat v w (D j m) =
      ptmR c (chebNode q T (j.val + 1)) v w := by
  let p (j : Fin q) (s : ShadowRecord n) :=
    recordProb (gen c) (chebNode q T (j.val + 1)) s
  let P (j : Fin q) (f : Fin N → ShadowRecord n) := ∏ i, p j (f i)
  have hP (j : Fin q) : ∑ f, P j f = 1 :=
    product_mass (fun _ : Fin N => p j) (fun _ => mass_one c _)
  rw [show (∑ D, alg1DataProb (gen c) q T N D * Rhat v w (D j m)) =
      ∑ f, P j f * Rhat v w (f m) from product_marginal P hP j (fun f => Rhat v w (f m))]
  exact (product_marginal (fun _ : Fin N => p j) (fun _ => mass_one c _) m
    (Rhat v w)).trans (mean (gen c) _ v w)

lemma at_zero (c : Coeffs n) (v w : Pauli n) :
    ptmR c 0 v w = if v = w then 1 else 0 := by
  simp only [ptmR, ptmC, evolution, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero]
  have hi : applySuper (1 : Super (Qubits n) (Qubits n)) (pauliMatrix w) = pauliMatrix w :=
    act_id _
  rw [hi, LindbladTolerant.Testing.PL.trace_pauli_mul]
  split <;> simp

lemma estimator_mean (c : Coeffs n) (q N : ℕ) (hN : 1 ≤ N) (T : ℝ) (v w : Pauli n) :
    alg1Expect (gen c) q T N (fun D => alg1Estimate T D v w) =
      endpointRule q T (fun t => ptmR c t v w) := by
  rw [endpointRule, Finset.sum_range_succ', ← Fin.sum_univ_eq_sum_range, add_comm]
  have hz : chebNode q T 0 = 0 := by simp [chebNode]
  rw [hz, at_zero, alg1Expect]
  simp only [alg1Estimate, mul_add, Finset.sum_add_distrib]
  apply congrArg₂ (· + ·)
  · rw [← Finset.sum_mul, data_mass, one_mul]
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
    have h (m : Fin N) :
        (∑ D, alg1DataProb (gen c) q T N D *
          (lagDeriv0 q T (j.val + 1) * (1 / (N : ℝ) * Rhat v w (D j m)))) =
        lagDeriv0 q T (j.val + 1) * (1 / (N : ℝ) * ptmR c (chebNode q T (j.val + 1)) v w) := by
      rw [← data_mean c q N T v w j m, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro D _
      ring
    simp_rw [h]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn : (N : ℝ) ≠ 0 := by positivity
    field_simp

end PauliShadow

set_option linter.unusedVariables false in
lemma local_bias {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (hk : 1 ≤ k) (Λ ε : ℝ) (hΛ : 0 < Λ)
    (hε : 0 < ε) (hεk : ε < k * Λ) (c : Coeffs n) (hc : IsLindbladCoeffs c)
    (hloc : IsKLocal k c) (hstr : LocalStrengthLE c Λ) (N : ℕ) (hN : 1 ≤ N) (v w : Pauli n)
    (hvw : (v, w) ∈ Tk n k) :
    |alg1Expect (gen c) (alg1q k Λ ε) (alg1T k Λ) N
        (fun D => alg1Estimate (alg1T k Λ) D v w) - ptmL c v w| ≤ ε / 2 := by
  rw [PauliShadow.estimator_mean _ _ _ hN, abs_sub_comm]
  exact local_interpolation k hk Λ ε hΛ hε c hc hloc hstr v w hvw

namespace LocalCounting


variable {n k : ℕ}

lemma supported_count (A : Finset (Pauli n × Pauli n)) (T : Finset (Fin n))
    (h : ∀ p ∈ A, pairSupport p.1 p.2 ⊆ T) :
    A.card ≤ 16^T.card := by
  have he : A ⊆ localLabels T ×ˢ localLabels T := by
    intro p hp
    have hs := h p hp
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.subset_union_left.trans hs⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_right.trans hs⟩⟩
  have hT : (localLabels T).card = 4 ^ T.card := PL.card_support_subset T
  refine (Finset.card_le_card he).trans ?_
  rw [Finset.card_product, hT, ← mul_pow]
  exact le_rfl

lemma tk_count (n k : ℕ) (hn : 1 ≤ n) :
    ((Tk n k).card : ℝ) ≤ Real.exp 16 * (n : ℝ)^k := by
  let S (p : Pauli n × Pauli n) := pairSupport p.1 p.2
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by positivity
  calc
    _ = ∑ p ∈ Tk n k, (1 : ℝ) := by simp
    _ = ∑ T, ∑ p ∈ Tk n k with S p = T, (1 : ℝ) :=
      (Finset.sum_fiberwise (Tk n k) S (fun _ => (1 : ℝ))).symm
    _ ≤ ∑ T : Finset (Fin n), (16 / (n : ℝ))^T.card * (n : ℝ)^k := by
      apply Finset.sum_le_sum
      intro T _
      by_cases ht : T.card ≤ k
      · have h := supported_count ((Tk n k).filter (fun p => S p = T)) T (by
          intro p hp
          exact (show S p = T from (Finset.mem_filter.mp hp).2).subset)
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        refine (show (((Tk n k).filter fun p => S p = T).card : ℝ) ≤ 16 ^ T.card by
          exact_mod_cast h).trans ?_
        rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn₁ ht) (by positivity)
      · have he : ((Tk n k).filter (fun p => S p = T)) = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro p hp
          obtain ⟨hp', he⟩ := Finset.mem_filter.mp hp
          exact ht (he ▸ (show (S p).card ≤ k from (Finset.mem_filter.mp hp').2))
        rw [he, Finset.sum_empty]
        positivity
    _ = (1 + 16 / (n : ℝ))^n * (n : ℝ)^k := by
      rw [← Finset.sum_mul]
      have he := Finset.prod_one_add (s := (Finset.univ : Finset (Fin n)))
        (f := fun _ => 16 / (n : ℝ))
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.powerset_univ] at he
      rw [he]
    _ ≤ _ := by
      have h : 1 + 16 / (n : ℝ) ≤ Real.exp (16 / (n : ℝ)) := by
        rw [add_comm]
        exact Real.add_one_le_exp _
      refine mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ (by positivity) h n).trans ?_) (by positivity)
      rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hn₀.ne']


end LocalCounting

section
open Polynomial Polynomial.Chebyshev
namespace EndpointWeights

def weight (q i : ℕ) : ℝ :=
  eval 1 (derivative (Lagrange.basis (Finset.range (q+1)) (node q) i))

lemma sign {q i : ℕ} (hi : i ≤ q) : 0 ≤ (-1)^i * weight q i := by
  have hi' : i ∈ Finset.range (q+1) := Finset.mem_range_succ_iff.mpr hi
  rw [weight, Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hi',
    ← Lagrange.nodal_erase_eq_nodal_div hi', derivative_C_mul, Lagrange.derivative_nodal,
    eval_mul, eval_C, eval_finsetSum, ← mul_assoc]
  refine mul_nonneg ?_ (Finset.sum_nonneg fun j _ => ?_)
  · have hp := inv_pos.mpr (zero_lt_prod_node_sub_node hi)
    rw [mul_inv, ← inv_pow, inv_neg_one, ← Finset.prod_inv_distrib] at hp
    exact hp.le
  · rw [Lagrange.eval_nodal]
    exact Finset.prod_nonneg fun a _ => sub_nonneg.mpr (node_mem_Icc (n:=q) (i:=a)).2

lemma rescale (q i : ℕ) (R : ℝ) (hR : 0 < R) :
    lagDeriv0 q R i = weight q i * (-(2 / R)) := by
  let p := Lagrange.basis (Finset.range (q+1)) (node q) i
  have affine : HasDerivAt (fun t : ℝ => 1 - (2/R) * t) (-(2 / R)) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul (2/R)).const_sub 1)
  have he : (fun t : ℝ => ∏ j ∈ (Finset.range (q + 1)).erase i,
      (t - chebNode q R j) / (chebNode q R i - chebNode q R j)) =
      (fun x => eval x p) ∘ (fun t : ℝ => 1 - (2/R) * t) := by
    funext t
    simp only [Function.comp_apply, p, Lagrange.basis, Lagrange.basisDivisor, eval_prod,
      eval_mul, eval_C, eval_sub, eval_X]
    refine Finset.prod_congr rfl fun j _ => ?_
    change (t - R / 2 * (1 - node q j)) /
      (R / 2 * (1 - node q i) - R / 2 * (1 - node q j)) = _
    rw [show R / 2 * (1 - node q i) - R / 2 * (1 - node q j) =
      -(R / 2) * (node q i - node q j) by ring, div_eq_mul_inv, mul_inv]
    field_simp
    ring
  rw [lagDeriv0, he, ((p.hasDerivAt _).comp 0 affine).deriv]
  simp [weight, p]

lemma abs_weight {q i : ℕ} (hi : i ≤ q) (R : ℝ) (hR : 0 < R) :
    |lagDeriv0 q R i| = (2/R) * ((-1)^i * weight q i) := by
  rw [rescale q i R hR, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2/R)]
  conv_rhs => rw [← abs_of_nonneg (sign hi)]
  simp [abs_mul, mul_comm]

def test (q : ℕ) : ℝ[X] :=
  T ℝ q - C (1 / (2 * (q : ℝ)^2)) * ((1 + X) * derivative (T ℝ q))

lemma test_degree {q : ℕ} (hq : 0 < q) : (test q).degree < ↑(Finset.range (q+1)).card := by
  rw [Finset.card_range]
  apply lt_of_le_of_lt degree_le_natDegree
  rw [Nat.cast_lt]
  apply Nat.lt_succ_of_le
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · simp
  · refine (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_mul_le).trans ?_
    have hx : (1 + X : ℝ[X]).natDegree ≤ 1 :=
      le_trans (natDegree_add_le _ _) (by simp)
    simp [natDegree_derivative]
    omega

lemma test_left {q : ℕ} (hq : 0 < q) : eval (node q 0) (test q) = 0 := by
  rw [node_eq_one, test, eval_sub, eval_mul, eval_C, eval_mul,
    eval_add, eval_one, eval_X, derivative_T_eval_one]
  simp
  field_simp
  ring

lemma test_rest {q i : ℕ} (hi : i ∈ Finset.Icc 1 q) :
    eval (node q i) (test q) = (-1)^i := by
  obtain ⟨hi, hiq⟩ := Finset.mem_Icc.mp hi
  have hq : q ≠ 0 := by omega
  rw [test, eval_sub, eval_T_real_node (Finset.mem_Iic.mpr hiq), eval_mul, eval_mul,
    eval_add, eval_one, eval_X]
  rcases eq_or_lt_of_le hiq with rfl | h
  · simp [node_eq_neg_one hq]
  · have hh := (isLocalExtr_T_real hq hi h).deriv_eq_zero
    rw [Polynomial.deriv] at hh
    have h0 : eval (node q i) (derivative (T ℝ q)) = 0 := hh
    simp [h0]

lemma test_derivative {q : ℕ} (hq : 0 < q) :
    eval 1 (derivative (test q)) = (4 * (q:ℝ)^2 - 1) / 6 := by
  have h₂ := iterate_derivative_T_eval_one_recurrence (R:=ℝ) q 1
  norm_num [Function.iterate_succ_apply', derivative_T_eval_one] at h₂
  rw [test, derivative_sub, derivative_C_mul, derivative_mul, derivative_add, derivative_one,
    derivative_X, zero_add, one_mul, eval_sub, derivative_T_eval_one, eval_mul, eval_C,
    eval_add, derivative_T_eval_one, eval_mul, eval_add, eval_X, eval_one]
  push_cast
  field_simp
  linarith

lemma interpolate_deriv {q : ℕ} (hq : 0 < q) :
    (∑ i ∈ Finset.Icc 1 q, (-1)^i * weight q i) = (4 * (q:ℝ)^2 - 1) / 6 := by
  rw [← test_derivative hq]
  have he := Lagrange.eq_interpolate (strictAntiOn_node q).injOn (test_degree hq)
  conv_rhs => rw [he]
  simp only [Lagrange.interpolate_apply, map_sum, derivative_C_mul, eval_finsetSum, eval_mul,
    eval_C]
  rw [← Finset.add_sum_erase _ _ (by simp : 0 ∈ Finset.range (q+1)), test_left hq,
    zero_mul, zero_add]
  have hs : (Finset.range (q+1)).erase 0 = Finset.Icc 1 q := by ext; simp; omega
  rw [hs]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [test_rest hi]
  rfl

end EndpointWeights

open EndpointWeights

lemma lweight_bound (q : ℕ) (hq : 0 < q) (K : ℝ) (hK : 0 < K) :
    chebW q (1 / K) = 1 / (1 / K) * ((4 * (q : ℝ) ^ 2 - 1) / 3) ∧
      chebW q (1 / K) ≤ 4 / 3 * (q : ℝ) ^ 2 * K := by
  have he : chebW q (1/K) = 1 / (1/K) * ((4 * (q:ℝ)^2 - 1) / 3) := by
    unfold chebW
    rw [Finset.sum_congr rfl (fun i hi =>
      abs_weight (Finset.mem_Icc.mp hi).2 (1/K) (by positivity)),
      ← Finset.mul_sum, interpolate_deriv hq]
    ring
  refine ⟨he, ?_⟩
  rw [he, one_div, one_div, inv_inv]
  nlinarith

end

noncomputable section


namespace LocalSampling
open PauliShadow
variable {n k q N : ℕ}

lemma one_square (a : Fin 4) : onePauli a * onePauli a = 1 := by
  rw [onePauli_mul, mulPhase_self, mulLabel_self, onePauli_zero, one_smul]

lemma project (a : Fin 4) (z : ℝ) (hz : z = 1 ∨ z = -1) :
    let P := (1 / 2 : ℂ) • (onePauli 0 + (z : ℂ) • onePauli a)
    Pᴴ * P = P ∧ P * Pᴴ = P := by
  dsimp only
  rcases hz with rfl | rfl <;>
    simp [onePauli_zero, Matrix.conjTranspose_smul, (onePauli_isHermitian a).eq,
      Matrix.add_mul, Matrix.mul_add,
      one_square] <;> module

lemma input_psd (s : Fin n → Fin 6) : (productInput s).PosSemidef := by
  let A (i : Fin n) := inputState (s i)
  have he : (prodMat A)ᴴ * prodMat A = prodMat A := by
    rw [prodMat_conjTranspose, prodMat_mul]
    congr 1
    funext i
    have hz (u : Fin 6) : inputSign u = 1 ∨ inputSign u = -1 := by
      fin_cases u <;> simp [inputSign]
    exact (project _ _ (hz (s i))).1
  change (prodMat A).PosSemidef
  exact he ▸ Matrix.posSemidef_conjTranspose_mul_self (prodMat A)

lemma measurement_id (B : Fin n → Fin 3) (o : Qubits n) :
    measurementProjector B o * (measurementProjector B o)ᴴ = measurementProjector B o := by
  let A (i : Fin n) := outcomeProjector (B i) (o i)
  change prodMat A * (prodMat A)ᴴ = prodMat A
  rw [prodMat_conjTranspose, prodMat_mul]
  congr 1
  funext i
  have hz (u : Bool) : outcomeValue u = 1 ∨ outcomeValue u = -1 := by
    cases u <;> simp [outcomeValue]
  exact (project _ _ (hz (o i))).2

lemma prob_nn (c : Coeffs n) (hc : IsLindbladCoeffs c)
    (t : ℝ) (ht : 0 ≤ t) (r : ShadowRecord n) : 0 ≤ recordProb (gen c) t r := by
  have hp := (LEuler.amp_positive c hc t ht _
    ((input_psd r.1).submatrix (Prod.fst (β := Unit)))).submatrix (fun i => (i, ()))
  have hX : (applySuper (evolution (gen c) t) (productInput r.1)).PosSemidef := hp
  have h := (hX.conjTranspose_mul_mul_same (measurementProjector r.2.1 r.2.2)).trace_nonneg
  rw [Matrix.trace_mul_cycle, measurement_id] at h
  exact mul_nonneg (by positivity) (Complex.nonneg_iff.mp h).1

lemma shot_bound (v w : Pauli n) (hvw : (v,w) ∈ Tk n k) (r : ShadowRecord n) :
    |Rhat v w r| ≤ (3 : ℝ)^(2*k) := by
  have hi (a : Fin 4) (u : Fin 6) : |scale a * inVal a u| ≤ scale a := by
    have hs (u : Fin 6) : |inputSign u| = 1 := by fin_cases u <;> simp [inputSign]
    rw [abs_mul]
    unfold scale inVal
    split_ifs <;> norm_num [hs]
  have ho (a : Fin 4) (b : Fin 3) (o : Bool) : |outVal a b o| ≤ scale a := by
    unfold scale outVal outcomeValue
    split_ifs <;> norm_num
  have hv : weight v ≤ k := (Finset.card_le_card
    (Finset.subset_union_left (s₁ := support v) (s₂ := support w))).trans (Finset.mem_filter.mp hvw).2
  have hw : weight w ≤ k := (Finset.card_le_card
    (Finset.subset_union_right (s₁ := support v) (s₂ := support w))).trans (Finset.mem_filter.mp hvw).2
  obtain ⟨s,B,o⟩ := r
  rw [record_factor, abs_mul, Finset.abs_prod, Finset.abs_prod]
  have h₁ := Finset.prod_le_prod (s := Finset.univ) (fun _ _ => abs_nonneg _)
    (fun i _ => hi (w i) (s i))
  have h₂ := Finset.prod_le_prod (s := Finset.univ) (fun _ _ => abs_nonneg _)
    (fun i _ => ho (v i) (B i) (o i))
  rw [scale_prod] at h₁ h₂
  refine (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma data_nn (c : Coeffs n) (hc : IsLindbladCoeffs c) (T : ℝ) (hT : 0 < T)
    (D : Alg1Data n q N) : 0 ≤ alg1DataProb (gen c) q T N D :=
  Finset.prod_nonneg fun j _ => Finset.prod_nonneg fun _ _ =>
    prob_nn c hc _ (Endpoint.node_mem q (j.val+1) hT).1 _


lemma cheb_sum (q : ℕ) (T : ℝ) :
    ∑ j : Fin q, |lagDeriv0 q T (j.val + 1)| = chebW q T := by
  rw [chebW, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, add_comm 1]
  exact Fin.sum_univ_eq_sum_range (fun j => |lagDeriv0 q T (j+1)|) q

lemma fluctuation (c : Coeffs n) (hc : IsLindbladCoeffs c)
    (v w : Pauli n) (hvw : (v,w) ∈ Tk n k) (q N : ℕ) (hN : 1 ≤ N)
    (T W u : ℝ) (hT : 0 < T) (hW : 0 < W) (hu : 0 < u) (hWu : u ≤ W)
    (hw : chebW q T ≤ W) :
    alg1Pr (gen c) q T N (fun D => u ≤ |alg1Estimate T D v w -
      alg1Expect (gen c) q T N (fun ds => alg1Estimate T ds v w)|) ≤
      2 * Real.exp (-(N * u^2) / (8 * ((3 : ℝ)^(2*k) * W^2))) := by
  classical
  let a (j : Fin q) := lagDeriv0 q T (j.val + 1)
  let t (j : Fin q) := chebNode q T (j.val + 1)
  let M := (3 : ℝ)^(2*k)
  let P (i : Fin q × Fin N) := recordProb (gen c) (t i.1)
  let F (i : Fin q × Fin N) (r : ShadowRecord n) := a i.1 * Rhat v w r
  let V (i : Fin q × Fin N) := (a i.1)^2 * M
  let C₀ := lagDeriv0 q T 0 * (if v = w then 1 else 0)
  let μ := alg1Expect (gen c) q T N (fun D => alg1Estimate T D v w)
  have hn : 0 < (N : ℝ) := by positivity
  have hm : 0 < M := by unfold M; positivity
  have hp (i : Fin q × Fin N) (r : ShadowRecord n) : 0 ≤ P i r :=
    prob_nn c hc _ (Endpoint.node_mem q (i.1.val+1) hT).1 _
  have h₁ (i : Fin q × Fin N) : ∑ r, P i r = 1 := mass_one c _
  have ha : ∑ j, |a j| ≤ W := (cheb_sum q T).le.trans hw
  have hb (i : Fin q × Fin N) (r : ShadowRecord n) : |F i r| ≤ W * M := by
    have h : |a i.1| ≤ W := (Finset.single_le_sum (f := fun j => |a j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i.1)).trans ha
    unfold F
    rw [abs_mul]
    exact mul_le_mul h (shot_bound v w hvw r) (abs_nonneg _) hW.le
  have hv (i : Fin q × Fin N) : ∑ r, P i r * (F i r)^2 ≤ V i := by
    have he : ∑ r, P i r * (Rhat v w r)^2 = (3 : ℝ)^(weight v + weight w) :=
      second_moment c (t i.1) v w
    have hv : weight v ≤ k := (Finset.card_le_card
      (Finset.subset_union_left (s₁ := support v) (s₂ := support w))).trans (Finset.mem_filter.mp hvw).2
    have hw' : weight w ≤ k := (Finset.card_le_card
      (Finset.subset_union_right (s₁ := support v) (s₂ := support w))).trans (Finset.mem_filter.mp hvw).2
    simp only [F, mul_pow, mul_left_comm (P i _) ((a i.1)^2), ← Finset.mul_sum, he]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (sq_nonneg _)
  have hV : ∑ i, V i ≤ N * (W^2 * M) := by
    have h := (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (f := fun j => |a j|) (fun _ _ => abs_nonneg _)).trans (pow_le_pow_left₀ (by positivity) ha 2)
    simp only [sq_abs] at h
    simp only [V, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hm.le) hn.le
  have hs (D : Alg1Data n q N) :
      ∑ i, F i (D i.1 i.2) = N * (alg1Estimate T D v w - C₀) := by
    rw [Fintype.sum_prod_type, alg1Estimate, add_sub_cancel_left, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [F, ← Finset.mul_sum, a]
    field_simp
  have hm' : ∑ i, ∑ r, P i r * F i r = N * (μ - C₀) := by
    have hcoord (i : Fin q × Fin N) : ∑ r, P i r * F i r =
        ∑ D : Alg1Data n q N, alg1DataProb (gen c) q T N D * F i (D i.1 i.2) := by
      have h : ∑ r, P i r * Rhat v w r = ptmR c (t i.1) v w := mean (gen c) _ v w
      simp only [F, mul_left_comm _ (a i.1), ← Finset.mul_sum, h, data_mean, t]
    simp_rw [hcoord]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hs]
    simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ (N : ℝ),
      ← Finset.mul_sum, ← Finset.sum_mul, data_mass, one_mul]
    rfl
  have ht := FiniteBern.tail P F V (W*M) (N*u) hp h₁ hb hv (by positivity) (by positivity)
  have he : alg1Pr (gen c) q T N (fun D => u ≤ |alg1Estimate T D v w - μ|) =
      ∑ f : Fin q × Fin N → ShadowRecord n,
        if N*u ≤ |(∑ i, F i (f i)) - ∑ i, ∑ r, P i r * F i r| then ∏ i, P i (f i) else 0 := by
    unfold alg1Pr
    refine Fintype.sum_equiv (Equiv.curry (Fin q) (Fin N) (ShadowRecord n)).symm _ _ ?_
    intro D
    change _ = if N*u ≤ |(∑ i, F i (D i.1 i.2)) - ∑ i, ∑ r, P i r * F i r|
      then ∏ i, P i (D i.1 i.2) else 0
    rw [hs, hm', ← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_pos hn,
      if_congr (mul_le_mul_iff_right₀ hn) rfl rfl, Fintype.prod_prod_type]
    rfl
  refine he.le.trans (ht.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)))
  have hv₀ : 0 ≤ ∑ i, V i := Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) hm.le
  have hh : 4 * ((∑ i, V i) + W*M*(N*u)) ≤ 8 * (M*W^2) * N := by
    nlinarith only [hV, mul_le_mul_of_nonneg_left hWu (show 0 ≤ W*M*N by positivity)]
  change -(↑N * u)^2 / _ ≤ -(↑N * u^2) / (8 * (M*W^2))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ (N:ℝ)*u^2 by positivity)]


def logs (n k : ℕ) (δ : ℝ) := (k : ℝ) * Real.logb 2 n + Real.logb 2 (2/δ)

lemma logs_one (n k : ℕ) (hn : 1 ≤ n) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1) :
    1 ≤ logs n k δ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) hn'
  have h' : 1 ≤ Real.logb 2 (2/δ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one,
      le_div_iff₀ hδ]
    linarith
  exact le_add_of_nonneg_of_le (by positivity) h'

lemma union_size (n k : ℕ) (hn : 1 ≤ n) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1) :
    (Tk n k).card * (2 * Real.exp (-(20 * logs n k δ))) ≤ δ := by
  have hL := logs_one n k hn δ hδ hδ'
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h : (k : ℝ) * Real.log n + Real.log (2/δ) ≤ logs n k δ := by
    have h₂ : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
    have hi : (k : ℝ) * Real.log n + Real.log (2/δ) = logs n k δ * Real.log 2 := by
      unfold logs Real.logb
      have hz : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      field_simp
    rw [hi]
    exact mul_le_of_le_one_right (by linarith) h₂
  have h₀ := Real.exp_le_exp.mpr
    (show 16 + ((k : ℝ) * Real.log n + Real.log (2/δ)) ≤ 20 * logs n k δ by linarith)
  rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_log (by positivity : (0:ℝ)<n),
    Real.exp_log (by positivity : (0:ℝ)<2/δ)] at h₀
  have h₁ := LocalCounting.tk_count n k hn
  refine (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans ?_
  rw [Real.exp_neg, ← div_eq_mul_inv, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hδ] at h₀
  linarith

lemma algq_pos (k : ℕ) (Λ ε : ℝ) (hε : 0 < ε) (hεk : ε < k * Λ) :
    1 ≤ alg1q k Λ ε := by
  apply Nat.ceil_pos.mpr
  apply Real.logb_pos (by norm_num)
  rw [lt_div_iff₀ hε]
  nlinarith

lemma N_bounds (n k : ℕ) (hn : 1 ≤ n) (Λ ε δ : ℝ) (hε : 0 < ε) (hεk : ε < k * Λ)
    (hδ : 0 < δ) (hδ' : δ < 1) (q : ℕ) (hq : 1 ≤ q) :
    let Z := (3 : ℝ)^(2*k) * ((k:ℝ)*Λ)^2 * (q:ℝ)^4 / ε^2 * logs n k δ
    let N := alg1N 8192 n k Λ ε δ q
    1 ≤ N ∧ 8192 * Z ≤ N ∧ (N : ℝ) ≤ 8193 * Z := by
  intro Z N
  have hl := logs_one n k hn δ hδ hδ'
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hZ : 1 ≤ Z := by
    apply one_le_mul_of_one_le_of_one_le _ hl
    rw [one_le_div (by positivity)]
    have hm : 1 ≤ (3:ℝ)^(2*k) := one_le_pow₀ (by norm_num)
    exact ((pow_le_pow_left₀ hε.le hεk.le 2).trans (le_mul_of_one_le_left
      (sq_nonneg _) hm)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hq'))
  have he : N = ⌈8192 * Z⌉₊ := by
    unfold N alg1N Z logs
    congr 1
    ring
  rw [he]
  refine ⟨Nat.ceil_pos.mpr (by linarith), Nat.le_ceil _, ?_⟩
  linarith [Nat.ceil_lt_add_one (show 0 ≤ 8192 * Z by linarith)]

lemma prefactor (n k q N : ℕ) (Λ ε δ : ℝ) (hε : 0 < ε) (hεk : ε < k * Λ)
    (hq : 1 ≤ q) (hL : 1 ≤ logs n k δ)
    (hN : 8192 * ((3 : ℝ)^(2*k) * ((k:ℝ)*Λ)^2 * (q:ℝ)^4 / ε^2 * logs n k δ) ≤ N) :
    -(N * (ε / 2)^2) / (8 * ((3 : ℝ)^(2*k) * (3 * (q:ℝ)^2 * (k * Λ))^2))
      ≤ -(20 * logs n k δ) := by
  have hK := lt_trans hε hεk
  rw [div_le_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ (by positivity)] at hN
  have h₀ : 0 ≤ (3 : ℝ)^(2*k) * ((k:ℝ)*Λ)^2 * (q:ℝ)^4 * logs n k δ := by
    have : 0 < logs n k δ := by linarith
    positivity
  linarith only [h₀,hN]


lemma uniform_bias_tail (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (Λ ε δ : ℝ) (hΛ : 0 < Λ) (hε : 0 < ε) (hδ : 0 < δ) (hδ' : δ < 1) (hεk : ε < k * Λ)
    (c : Coeffs n) (hc : IsLindbladCoeffs c) (hloc : IsKLocal k c) (hstr : LocalStrengthLE c Λ) :
    let q := alg1q k Λ ε
    let T := alg1T k Λ
    let N := alg1N 8192 n k Λ ε δ q
    alg1Pr (gen c) q T N
      (fun D => ∃ p ∈ Tk n k, ε ≤ |alg1Estimate T D p.1 p.2 - ptmL c p.1 p.2|) ≤ δ := by
  classical
  intro q T N
  let W := 3 * (q:ℝ)^2 * (k * Λ)
  have hq : 1 ≤ q := algq_pos k Λ ε hε hεk
  have hN := N_bounds n k hn Λ ε δ hε hεk hδ hδ' q hq
  have hT : 0 < T := by unfold T alg1T; positivity
  have hW : 0 < W := by unfold W; positivity
  have hw : chebW q T ≤ W := by
    have h := (lweight_bound q hq (2 * k * Λ) (by positivity)).2
    unfold W
    refine h.trans ?_
    have h' : 0 ≤ (q:ℝ)^2 * k * Λ := by positivity
    linarith only [h']
  have hu : ε/2 ≤ W := by
    have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
    have hh : (1:ℝ) ≤ 3 * (q : ℝ)^2 := by nlinarith
    exact (show ε/2 ≤ k * Λ by linarith).trans (le_mul_of_one_le_left (by positivity) hh)
  let bad (p : Pauli n × Pauli n) (D : Alg1Data n q N) :=
    ε ≤ |alg1Estimate T D p.1 p.2 - ptmL c p.1 p.2|
  let P := alg1DataProb (gen c) q T N
  have hp (D : Alg1Data n q N) : 0 ≤ P D := data_nn c hc T hT D
  have one (p : Pauli n × Pauli n) (h : p ∈ Tk n k) :
      (∑ D, if bad p D then P D else 0) ≤ 2 * Real.exp (-(20 * logs n k δ)) := by
    let μ := alg1Expect (gen c) q T N (fun ds => alg1Estimate T ds p.1 p.2)
    have hμ : |μ - ptmL c p.1 p.2| ≤ ε / 2 :=
      local_bias hn k hk Λ ε hΛ hε hεk c hc hloc hstr N hN.1 p.1 p.2 h
    have hf := fluctuation c hc p.1 p.2 h q N hN.1 T W (ε/2) hT hW (by positivity) hu hw
    refine le_trans ?_ (hf.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (prefactor n k q N Λ ε δ hε hεk hq
        (logs_one n k hn δ hδ hδ') hN.2.1)) (by norm_num)))
    unfold alg1Pr
    apply Finset.sum_le_sum
    intro D _
    have hi (hh : bad p D) : ε/2 ≤ |alg1Estimate T D p.1 p.2 - μ| := by
      unfold bad at hh
      linarith [abs_sub_le (alg1Estimate T D p.1 p.2) μ (ptmL c p.1 p.2)]
    change (if bad p D then P D else 0) ≤
      if ε/2 ≤ |alg1Estimate T D p.1 p.2 - μ| then P D else 0
    by_cases h' : bad p D
    · rw [if_pos h', if_pos (hi h')]
    · rw [if_neg h']
      split <;> first | exact hp D | exact le_rfl
  calc
    _ ≤ ∑ D, ∑ p ∈ Tk n k, if bad p D then P D else 0 := by
      unfold alg1Pr
      apply Finset.sum_le_sum
      intro D _
      have hn' (p) (_ : p ∈ Tk n k) : 0 ≤ if bad p D then P D else 0 := by
        split <;> first | exact hp D | exact le_rfl
      split
      · rename_i he
        obtain ⟨p, hmem, hb⟩ := he
        have hh := Finset.single_le_sum (f := fun p => if bad p D then P D else 0) hn' hmem
        rw [if_pos (show bad p D from hb)] at hh
        exact hh
      · exact Finset.sum_nonneg hn'
    _ ≤ ∑ _ ∈ Tk n k, 2 * Real.exp (-(20 * logs n k δ)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum one
    _ ≤ δ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact union_size n k hn δ hδ hδ'


lemma sample_count (n k q N : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hq : 1 ≤ q) (hN : 1 ≤ N) :
    (alg1Cost n k q N : ℝ) ≤
      (2 + 6 * Real.exp 16) * (k : ℝ) * (n : ℝ)^k * (q * (N : ℝ)) := by
  have hqN : 1 ≤ q * N := Nat.mul_pos hq hN
  have a (p : Pauli n × Pauli n) (h : p ∈ Tk n k) :
      q * N * (weight p.1 + weight p.2 + 1) + q + (q + 1) ≤ 6 * k * (q * N) := by
    have hv : weight p.1 ≤ k := (Finset.card_le_card (Finset.subset_union_left
      (s₁ := support p.1) (s₂ := support p.2))).trans (Finset.mem_filter.mp h).2
    have hw : weight p.2 ≤ k := (Finset.card_le_card (Finset.subset_union_right
      (s₁ := support p.1) (s₂ := support p.2))).trans (Finset.mem_filter.mp h).2
    have h₁ := Nat.mul_le_mul_left (q*N) (show weight p.1 + weight p.2 + 1 ≤ 3*k by omega)
    have h₂ : q ≤ q*N := Nat.le_mul_of_pos_right _ hN
    have h₃ : q*N ≤ k*(q*N) := Nat.le_mul_of_pos_left _ hk
    nlinarith
  have h : alg1Cost n k q N ≤ n * (q*N) + (Tk n k).card * (6*k*(q*N)) := by
    unfold alg1Cost
    apply Nat.add_le_add_left
    simpa using Finset.sum_le_sum a
  have he : (alg1Cost n k q N : ℝ) ≤ (n : ℝ) * (q*N) +
      (Tk n k).card * (6*(k:ℝ)*(q*N)) := by exact_mod_cast h
  have hkn : (n : ℝ) ≤ 2 * k * (n:ℝ)^k := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact (le_self_pow₀ hn' (by omega : k ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) (by linarith))
  exact he.trans ((add_le_add (mul_le_mul_of_nonneg_right hkn (by positivity))
    (mul_le_mul_of_nonneg_right (LocalCounting.tk_count n k hn) (by positivity))).trans
      (le_of_eq (by ring)))

lemma time_bound (q N : ℕ) (T : ℝ) (hT : 0 < T) :
    alg1TotalTime q T N ≤ (q : ℝ) * N * T := by
  unfold alg1TotalTime
  calc
    _ ≤ ∑ _ : Fin q, (N:ℝ) * T := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (Endpoint.node_mem q (j.val+1) hT).2 (by positivity)
    _ = _ := by simp [mul_assoc]

def resources : ℝ := 8193 * (2 + 6 * Real.exp 16)

lemma resources_ge : 8193 ≤ resources := by
  unfold resources
  linarith [Real.exp_pos 16]

end LocalSampling

open LocalSampling

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∃ C' : ℝ, 0 < C' ∧
      ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → ∀ Λ ε δ : ℝ, 0 < Λ → 0 < ε → ε < 1 → 0 < δ → δ < 1 →
        ε < k * Λ → ∀ c : Coeffs n, IsLindbladCoeffs c → IsKLocal k c → LocalStrengthLE c Λ →
        let q := alg1q k Λ ε
        let T := alg1T k Λ
        let N := alg1N C n k Λ ε δ q
        let L := (k : ℝ) * Real.logb 2 n + Real.logb 2 (2 / δ)
        alg1Pr (gen c) q T N
            (fun D => ∃ p ∈ Tk n k, ε ≤ |alg1Estimate T D p.1 p.2 - ptmL c p.1 p.2|) ≤ δ ∧
          (alg1Experiments q N : ℝ) ≤
            C' * (q : ℝ) ^ 5 * (Λ ^ 2 / ε ^ 2) * (3 : ℝ) ^ (2 * k) * (k : ℝ) ^ 2 * L ∧
          alg1TotalTime q T N ≤
            C' * (q : ℝ) ^ 5 * (Λ / ε ^ 2) * (3 : ℝ) ^ (2 * k) * (k : ℝ) * L ∧
          (alg1Cost n k q N : ℝ) ≤
            C' * (q : ℝ) ^ 5 * (Λ ^ 2 / ε ^ 2) * (3 : ℝ) ^ (2 * k) * (k : ℝ) ^ 3 *
              (n : ℝ) ^ k * L := by
  refine ⟨8192, by norm_num, resources, by linarith [resources_ge], ?_⟩
  intro n k hn hk Λ ε δ hΛ hε _ hδ hδ' hεk c hc hloc hstr q T N L
  have hq : 1 ≤ q := algq_pos k Λ ε hε hεk
  have hN := N_bounds n k hn Λ ε δ hε hεk hδ hδ' q hq
  have hT : 0 < T := by unfold T alg1T; positivity
  have hL : 1 ≤ L := logs_one n k hn δ hδ hδ'
  have hLp : 0 < L := by linarith
  let Z := (3 : ℝ)^(2*k) * ((k:ℝ)*Λ)^2 * (q:ℝ)^4 / ε^2 * L
  have hx : (q : ℝ) * N ≤ (q : ℝ) * (8193 * Z) :=
    mul_le_mul_of_nonneg_left hN.2.2 (by positivity)
  have hy : (q : ℝ) * N ≤ (q : ℝ) * (resources * Z) :=
    hx.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right resources_ge
      (by unfold Z; positivity)) (by positivity))
  refine ⟨uniform_bias_tail n k hn hk Λ ε δ hΛ hε hδ hδ' hεk c hc hloc hstr, ?_, ?_, ?_⟩
  · rw [alg1Experiments, Nat.cast_mul]
    refine hy.trans (le_of_eq ?_)
    unfold Z
    ring
  · refine (time_bound q N T hT).trans
      ((mul_le_mul_of_nonneg_right hy hT.le).trans ?_)
    have hr : 0 < resources := by linarith [resources_ge]
    unfold Z T alg1T
    field_simp
    nlinarith
  · refine (sample_count n k q N hn hk hq hN.1).trans
      ((mul_le_mul_of_nonneg_left hx (by positivity)).trans (le_of_eq ?_))
    unfold resources Z
    ring

end
