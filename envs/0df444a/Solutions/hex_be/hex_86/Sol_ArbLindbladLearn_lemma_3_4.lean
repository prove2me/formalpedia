-- Prove2me | solution 1 for ArbLindbladLearn.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-14T06:02:10.236215+00:00
-- url     : https://prove2.me/submissions/749c4ead-3265-4fd7-a526-9565766e4bf6

import Definitions.hex_5d.hex_59.Def_ArbLindbladLearn_signal
import Definitions.hex_b2.hex_72.Def_ArbLindbladLearn_StrengthLE
import Mathlib
import Definitions.hex_83.hex_b0.Def_LindbladTolerant_Testing_PauliLib
import Definitions.hex_f4.hex_8e.Def_ArbLindbladLearn_gen
import Definitions.hex_8d.hex_70.Def_ArbLindbladLearn_IsLindbladCoeffs

set_option autoImplicit false
open scoped ComplexOrder Matrix Topology
open LindbladTolerant.Testing ArbLindbladLearn
noncomputable section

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

lemma evolution_positive (c : Coeffs n) (hc : IsLindbladCoeffs c) (t : ℝ) (ht : 0 ≤ t)
    (X : Op (Qubits n)) (hX : X.PosSemidef) :
    (applySuper (evolution (gen c) t) X).PosSemidef := by
  exact (amp_positive c hc t ht _ (hX.submatrix (Prod.fst (β := Unit)))).submatrix
    (fun i => (i, ()))

end Structure
end LEuler

namespace LocalDynamics
variable {n : ℕ}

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

end LocalDynamics

namespace BellBound
open LocalDynamics LindbladTolerant.Testing.PL
variable {n : ℕ}

def amp (A B : Op (Qubits n)) : Super (Qubits n) (Qubits n) →ₗ[ℂ] ℂ where
  toFun g := bellForm (choiJ g) (bellVec A) (bellVec B)
  map_add' g h := by
    simp only [bellForm, choiJ, Matrix.add_apply, add_div, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' z g := by
    simp only [bellForm, choiJ, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring


open scoped Matrix.Norms.L2Operator in
lemma pauli_opNorm (a : Pauli n) : opNorm (pauliMatrix a) = 1 := by
  rw [opNorm, Matrix.l2_opNorm_toEuclideanCLM]
  have h : ‖pauliMatrix a‖ * ‖pauliMatrix a‖ = 1 := by
    rw [← CStarRing.norm_star_mul_self, Matrix.star_eq_conjTranspose,
      (pauliMatrix_isHermitian a).eq, pauliMatrix_mul_self, norm_one]
  nlinarith [norm_nonneg (pauliMatrix a)]

lemma column_bound (A : Op (Qubits n)) (s : Qubits n) :
    (∑ r, ‖A r s‖ ^ 2) ≤ opNorm A ^ 2 := by
  have hs : ‖WithLp.toLp 2 (Pi.single s (1 : ℂ) : Qubits n → ℂ)‖ = 1 := by
    change ‖EuclideanSpace.single s (1:ℂ)‖ = 1
    simp
  have h := (Matrix.toEuclideanCLM (n := Qubits n) (𝕜 := ℂ) A).le_opNorm
    (WithLp.toLp 2 (Pi.single s (1 : ℂ) : Qubits n → ℂ))
  rw [hs, mul_one, Matrix.toEuclideanCLM_toLp, Matrix.mulVec_single_one] at h
  have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [EuclideanSpace.norm_sq_eq] at hh
  exact hh

lemma op_nonneg (A : Op (Qubits n)) : 0 ≤ opNorm A := norm_nonneg _

lemma entry (A : Op (Qubits n)) (i j : Qubits n) : ‖A i j‖ ≤ opNorm A := by
  apply le_of_sq_le_sq _ (op_nonneg _)
  exact le_trans (Finset.single_le_sum (f := fun r => ‖A r j‖ ^ 2)
    (fun r _ => sq_nonneg _) (Finset.mem_univ i)) (column_bound A j)

open scoped Matrix.Norms.L2Operator in
lemma sandwich_bound (A B : Op (Qubits n)) (i j : Qubits n) :
    opNorm (A * Matrix.single i j 1 * Bᴴ) ≤ opNorm A * opNorm B := by
  have ht (r s : Qubits n) : ‖(Matrix.single r s 1 : Op (Qubits n))‖ ^ 2 =
      ‖(Matrix.single s s 1 : Op (Qubits n))‖ := by
    rw [sq, ← CStarRing.norm_star_mul_self, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, one_mul]
  have hu : ‖(Matrix.single i j 1 : Op (Qubits n))‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [ht i j, one_pow]
    nlinarith [ht j j, sq_nonneg (‖(Matrix.single j j 1 : Op (Qubits n))‖ - 1)]
  simp only [opNorm, Matrix.l2_opNorm_toEuclideanCLM]
  refine (norm_mul_le _ _).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose]
  exact mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hu)) (norm_nonneg _)

lemma sandwich (A B : Op (Qubits n)) (i j r s : Qubits n) :
    (A * Matrix.single r s 1 * Bᴴ : Op (Qubits n)) i j = A i r * star (B j s) := by
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and]

lemma amp_eq (A B : Op (Qubits n)) (g : Super (Qubits n) (Qubits n)) :
    amp A B g = (∑ r, ∑ s, star (applySuper gᴴ (A * Matrix.single r s 1 * Bᴴ) r s)) /
      ((2:ℂ)^n)^2 := by
  change bellForm (choiJ g) (bellVec A) (bellVec B) = _
  have h : (Real.sqrt ((2 : ℝ) ^ n) : ℂ) ^ 2 = (2 : ℂ)^n := by
    exact_mod_cast Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2^n)
  have h' : (Real.sqrt ((2 : ℝ) ^ n) : ℂ) ≠ 0 := by positivity
  simp only [bellForm, bellVec, choiJ, Fintype.sum_prod_type, applySuper,
    Matrix.conjTranspose_apply, sandwich, star_sum, star_mul', star_star, star_div₀,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  rw [show star (Real.sqrt ((2:ℝ)^n) : ℂ) = (Real.sqrt ((2:ℝ)^n) : ℂ) by simp]
  field_simp
  rw [h]
  ring

lemma strength_nonneg (c : Coeffs n) {Λ : ℝ} (hΛ : StrengthLE c Λ) : 0 ≤ Λ := by
  have h := hΛ (pauliMatrix 0)
  rw [pauli_opNorm, mul_one] at h
  exact (op_nonneg _).trans h

lemma adj_power (c : Coeffs n) {Λ : ℝ} (hΛ : StrengthLE c Λ) (X : Op (Qubits n)) (r : ℕ) :
    opNorm (act X ((gen c)ᴴ ^ r)) ≤ opNorm X * Λ^r := by
  induction r with
  | zero => simp [act_id]
  | succ r ih =>
    rw [pow_succ', act_mul]
    exact (hΛ _).trans ((mul_le_mul_of_nonneg_left ih (strength_nonneg c hΛ)).trans
      (by rw [pow_succ]; exact le_of_eq (by ring)))

lemma adj_bound (c : Coeffs n) (hc : IsLindbladCoeffs c) {Λ : ℝ} (hΛ : StrengthLE c Λ)
    (A B : Op (Qubits n)) (i j : Qubits n) (r : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ‖star (applySuper (gen c ^ r * evolution (gen c) t)ᴴ (A * Matrix.single i j 1 * Bᴴ) i j)‖
      ≤ opNorm A * opNorm B * Λ^r := by
  rw [norm_star, Matrix.conjTranspose_mul, Matrix.conjTranspose_pow]
  refine (entry _ _ _).trans ?_
  change opNorm (act _ _) ≤ _
  rw [act_mul]
  exact (contraction _ (LEuler.amp_positive c hc t ht) (trace_evolution c t) _).trans
    ((adj_power c hΛ _ _).trans
      (mul_le_mul_of_nonneg_right (sandwich_bound A B i j) (pow_nonneg (strength_nonneg c hΛ) _)))

lemma amp_bound (c : Coeffs n) (hc : IsLindbladCoeffs c) {Λ : ℝ} (hΛ : StrengthLE c Λ)
    (A B : Op (Qubits n)) (r : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ‖amp A B (gen c ^ r * evolution (gen c) t)‖ ≤ opNorm A * opNorm B * Λ^r := by
  rw [amp_eq, norm_div, norm_pow, norm_pow, Complex.norm_ofNat,
    div_le_iff₀ (by positivity : 0 < ((2:ℝ)^n)^2)]
  have h : ∀ i j : Qubits n,
      ‖star (applySuper (gen c ^ r * evolution (gen c) t)ᴴ (A * Matrix.single i j 1 * Bᴴ) i j)‖
      ≤ opNorm A * opNorm B * Λ^r := fun i j => adj_bound c hc hΛ A B i j r t ht
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => h i j)).trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_qubits]
  exact le_of_eq (by ring)

def term (c : Coeffs n) (A B : Op (Qubits n)) (r : ℕ) (t : ℝ) :=
  amp A B (gen c ^ r * evolution (gen c) t)

open scoped Matrix.Norms.Operator in
lemma term_diff (c : Coeffs n) (A B : Op (Qubits n)) (r : ℕ) (t : ℝ) :
    HasDerivAt (term c A B r) (term c A B (r+1) t) t := by
  have he : HasDerivAt (fun x => gen c ^ r * evolution (gen c) x)
      (gen c ^ (r+1) * evolution (gen c) t) t := by
    have e := (hasDerivAt_exp_smul_const' (gen c) t).const_mul (gen c ^ r)
    simpa only [evolution, Complex.coe_smul, pow_succ, Matrix.mul_assoc] using! e
  exact ((amp A B).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t he

lemma iter_eq (c : Coeffs n) (A B : Op (Qubits n)) (r : ℕ) :
    iteratedDeriv r (signal c A B) = term c A B r := by
  induction r with
  | zero =>
    funext t
    rw [iteratedDeriv_zero, term, pow_zero, Matrix.one_mul]
    rfl
  | succ r ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun t => (term_diff c A B r t).deriv

end BellBound
open BellBound

theorem solution {n : ℕ} (c : Coeffs n) (hc : IsLindbladCoeffs c) (Λ : ℝ)
    (hΛ : StrengthLE c Λ) (A B : Op (Qubits n)) (r : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ‖iteratedDeriv r (fun s => signal c A B s) t‖ ≤ opNorm A * opNorm B * Λ ^ r := by
  rw [iter_eq]
  exact amp_bound c hc hΛ A B r t ht
