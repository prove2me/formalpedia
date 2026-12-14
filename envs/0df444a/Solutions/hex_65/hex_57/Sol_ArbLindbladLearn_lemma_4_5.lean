-- Prove2me | solution 1 for ArbLindbladLearn.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-14T06:19:54.530868+00:00
-- url     : https://prove2.me/submissions/45e22e41-d3a0-4e5c-9d85-60c86b5a078e

import Definitions.hex_5d.hex_59.Def_ArbLindbladLearn_signal
import Definitions.hex_b2.hex_72.Def_ArbLindbladLearn_StrengthLE
import Mathlib
import Definitions.hex_83.hex_b0.Def_LindbladTolerant_Testing_PauliLib
import Definitions.hex_f4.hex_8e.Def_ArbLindbladLearn_gen
import Definitions.hex_8d.hex_70.Def_ArbLindbladLearn_IsLindbladCoeffs
import Definitions.hex_c1.hex_44.Def_ArbLindbladLearn_snapshot
import Definitions.hex_9f.hex_78.Def_ArbLindbladLearn_Stab
open scoped Kronecker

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

end LocalDynamics
namespace StabilizerMoment
open LindbladTolerant.Testing.PL
variable {n : ℕ}

lemma unitL {U : Op (Qubits n)} (h : IsClifford U) : Uᴴ * U = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp h.1

lemma unitR {U : Op (Qubits n)} (h : IsClifford U) : U * Uᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp h.1

lemma signed {U : Op (Qubits n)} (h : IsClifford U) (p : Pauli n) :
    ∃ b : Pauli n × Bool, U * pauliMatrix p * Uᴴ =
      if b.2 then pauliMatrix b.1 else -pauliMatrix b.1 := by
  obtain ⟨q, z, hz⟩ := h.2 p
  have hh : (z ^ 2) • (1 : Op (Qubits n)) = 1 := by
    calc
      _ = (z • pauliMatrix q) * (z • pauliMatrix q) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauliMatrix_mul_self, sq]
      _ = _ := by
        rw [← hz, Matrix.mul_assoc (U * pauliMatrix p), Matrix.mul_assoc U, ← Matrix.mul_assoc Uᴴ,
          ← Matrix.mul_assoc Uᴴ, unitL h, Matrix.one_mul, ← Matrix.mul_assoc (pauliMatrix p),
          pauliMatrix_mul_self, Matrix.one_mul, unitR h]
  have hs : z^2 = 1 := by
    simpa using congrArg (fun A => A (fun _ => false) (fun _ => false)) hh
  rcases sq_eq_one_iff.mp hs with rfl | rfl
  · exact ⟨(q, true), by simp [hz]⟩
  · exact ⟨(q, false), by simp [hz]⟩

lemma stab_finite (n : ℕ) : (Stab n).Finite := by
  let F (f : Pauli n → Pauli n × Bool) :=
    ∑ p, pauliCoefficient (zeroProj n) p •
      (if (f p).2 then pauliMatrix (f p).1 else -pauliMatrix (f p).1)
  apply (Set.finite_range F).subset
  rintro _ ⟨U, hU, rfl⟩
  choose f hf using signed hU
  refine ⟨f, ?_⟩
  unfold F
  simp_rw [← hf]
  conv_rhs => rw [pauli_expansion (zeroProj n), Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by rw [Matrix.mul_smul, Matrix.smul_mul]

lemma cliff_mul {U V : Op (Qubits n)} (hU : IsClifford U) (hV : IsClifford V) :
    IsClifford (U * V) := by
  refine ⟨Submonoid.mul_mem _ hU.1 hV.1, ?_⟩
  intro p
  obtain ⟨q, z, hz⟩ := hV.2 p
  obtain ⟨r, w, hw⟩ := hU.2 q
  refine ⟨r, z * w, ?_⟩
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc U, ← Matrix.mul_assoc,
    Matrix.mul_assoc U, hz, Matrix.mul_smul, Matrix.smul_mul, hw, smul_smul]

def sgn (w a : Fin 4) : ℂ := if w = 0 ∨ a = 0 ∨ w = a then 1 else -1

lemma one_term (w a : Fin 4) :
    onePauli w * onePauli a * onePauli w = sgn w a • onePauli a := by
  fin_cases w <;> fin_cases a <;> ext i j <;> cases i <;> cases j <;>
    simp [sgn, onePauli, Matrix.mul_apply]

def phase (w a : Pauli n) := ∏ i, sgn (w i) (a i)

lemma conjugate (w a : Pauli n) :
    pauliMatrix w * pauliMatrix a * pauliMatrix w = phase w a • pauliMatrix a := by
  simp only [pauliMatrix_eq_prodMat, prodMat_mul, one_term, prodMat_smul, phase]

lemma cliff_pauli (p : Pauli n) : IsClifford (pauliMatrix p) := by
  have he := (pauliMatrix_isHermitian p).eq
  constructor
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, he, pauliMatrix_mul_self]
  · exact fun a => ⟨a, phase p a, by rw [he, conjugate]⟩

lemma phase_sign (w a : Pauli n) : phase w a = 1 ∨ phase w a = -1 := by
  apply sq_eq_one_iff.mp
  rw [phase, ← Finset.prod_pow]
  exact Finset.prod_eq_one fun i _ => by unfold sgn; split <;> norm_num

lemma stab_nonempty (n : ℕ) : (Stab n).Nonempty :=
  ⟨_, _, cliff_pauli 0, rfl⟩

local instance stab_type (n : ℕ) : Fintype (Stab n) := (stab_finite n).fintype

lemma count_pos (n : ℕ) : ((Stab n).ncard : ℂ) ≠ 0 := by
  exact_mod_cast ((Set.ncard_pos (stab_finite n)).mpr (stab_nonempty n)).ne'

def avg (n : ℕ) : ((Stab n) → ℂ) →ₗ[ℂ] ℂ where
  toFun F := ((Stab n).ncard : ℂ)⁻¹ * ∑ φ, F φ
  map_add' F G := by simp [Finset.sum_add_distrib, mul_add]
  map_smul' z F := by simp [← Finset.mul_sum, mul_left_comm]

lemma avg_one (n : ℕ) : avg n (fun _ => 1) = 1 := by
  simp [avg]
  exact inv_mul_cancel₀ (count_pos _)

lemma avg_apply {ι : Type} (F : Op (Qubits n) → Op ι) (i j : ι) :
    stabAvg F i j = avg n (fun φ => F φ.val i j) := by
  rw [stabAvg, ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]
  simp [avg, Matrix.sum_apply]

def action {U : Op (Qubits n)} (hU : IsClifford U) (φ : Stab n) : Stab n := by
  refine ⟨U * φ.val * Uᴴ, ?_⟩
  obtain ⟨V,hV,he⟩ := φ.property
  exact ⟨U*V, cliff_mul hU hV, by rw [he, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]⟩

lemma avg_action {U : Op (Qubits n)} (hU : IsClifford U) (F : Op (Qubits n) → ℂ) :
    avg n (fun φ => F (U * φ.val)) = avg n (fun φ => F (φ.val * U)) := by
  have h : Function.Injective (action hU) := by
    intro φ ψ he
    have e := congrArg (fun x : Stab n => Uᴴ * x.val * U) he
    apply Subtype.ext
    simpa only [action, ← Matrix.mul_assoc, unitL hU, Matrix.one_mul,
      Matrix.mul_assoc _ Uᴴ U, Matrix.mul_one] using e
  let e := Equiv.ofBijective (action hU) ⟨h, Finite.surjective_of_injective h⟩
  simp only [avg, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  refine Finset.sum_equiv e (by simp) ?_
  intro φ _
  change F (U * φ.val) = F (U * φ.val * Uᴴ * U)
  rw [Matrix.mul_assoc _ Uᴴ U, unitL hU, Matrix.mul_one]

end StabilizerMoment
namespace StabilizerMoment
open LindbladTolerant.Testing.PL
variable {n : ℕ}

def rot (p : Pauli n) (z : ℂ) : Op (Qubits n) :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (1 + z • pauliMatrix p)

lemma rotate (p : Pauli n) (z : ℂ) (hz : star z = -z) (hz2 : z * z = -1)
    (A : Op (Qubits n)) :
    rot p z * A * (rot p z)ᴴ =
    (1/2 : ℂ) • (A + z • (pauliMatrix p * A) - z • (A * pauliMatrix p) +
      pauliMatrix p * A * pauliMatrix p) := by
  have h : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1/2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [rot, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    (pauliMatrix_isHermitian _).eq, Matrix.conjTranspose_one, star_inv₀, hz, Complex.star_def,
    Complex.conj_ofReal, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, h]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul]
  congr 1
  simp only [smul_add, smul_smul, neg_mul, hz2, neg_neg, one_smul]
  module

lemma cliff_rot (p : Pauli n) (z : ℂ) (hz : star z = -z) (hz2 : z * z = -1) :
    IsClifford (rot p z) := by
  constructor
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      ← Matrix.mul_one (rot p z), Matrix.conjTranspose_mul, Matrix.conjTranspose_one, Matrix.one_mul, rotate p z hz hz2,
      Matrix.one_mul, Matrix.mul_one, pauliMatrix_mul_self]
    module
  intro a
  have hh := conjugate p a
  have h : pauliMatrix p * pauliMatrix a = phase p a • (pauliMatrix a * pauliMatrix p) := by
    rw [← Matrix.smul_mul, ← hh, Matrix.mul_assoc _ (pauliMatrix p) (pauliMatrix p),
      pauliMatrix_mul_self, Matrix.mul_one]
  rw [rotate p z hz hz2, hh, h]
  rcases phase_sign p a with hs | hs
  · refine ⟨a, 1, ?_⟩
    rw [hs]
    module
  · refine ⟨fun j => mulLabel (a j) (p j), -z * ∏ j, mulPhase (a j) (p j), ?_⟩
    rw [hs, pauliMatrix_mul]
    module

end StabilizerMoment

namespace StabilizerMoment
open LindbladTolerant.Testing.PL
variable {n : ℕ}

lemma avg_add (F G : Stab n → ℂ) :
    avg n (fun x => F x + G x) = avg n F + avg n G := map_add (avg n) F G

lemma avg_sub (F G : Stab n → ℂ) :
    avg n (fun x => F x - G x) = avg n F - avg n G := map_sub (avg n) F G

lemma avg_mul (c : ℂ) (F : Stab n → ℂ) :
    avg n (fun x => c * F x) = c * avg n F := map_smul (avg n) c F

lemma avg_sum {ι : Type} [Fintype ι] (F : ι → Stab n → ℂ) :
    avg n (fun x => ∑ i, F i x) = ∑ i, avg n (F i) := by
  rw [← map_sum]
  exact congrArg _ (funext fun _ => (Finset.sum_apply _ _ _).symm)

lemma avg_rotate (p : Pauli n) (z : ℂ) (hz : star z = -z) (hz2 : z * z = -1)
    (F : Op (Qubits n) → ℂ) (k : ℕ) (hf : ∀ (a : ℂ) X, F (a • X) = a^k * F X) :
    avg n (fun φ => F (φ.val + z • (pauliMatrix p * φ.val))) =
    avg n (fun φ => F (φ.val + z • (φ.val * pauliMatrix p))) := by
  have h := avg_action (cliff_rot p z hz hz2) F
  simp only [rot, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, hf, avg_mul] at h
  exact mul_left_cancel₀ (pow_ne_zero k (inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2)).ne' : (Real.sqrt 2 : ℂ) ≠ 0))) h

lemma transfer (F : Op (Qubits n) → ℂ) (k : ℕ) (hf : ∀ (a : ℂ) X, F (a • X) = a^k * F X)
    (D : Op (Qubits n) → Op (Qubits n) → ℂ)
    (hadd : ∀ X Y Z, D X (Y + Z) = D X Y + D X Z)
    (hsmul : ∀ X (a : ℂ) Y, D X (a • Y) = a * D X Y)
    (b : ℂ)
    (hr : ∀ X Y, F (X + Complex.I • Y) - F (X + (-Complex.I) • Y) =
      (2 * Complex.I) * D X Y + b * F Y)
    (A : Op (Qubits n)) :
    avg n (fun φ => D φ.val (A * φ.val)) = avg n (fun φ => D φ.val (φ.val * A)) := by
  have hp (p : Pauli n) :
      avg n (fun φ => D φ.val (pauliMatrix p * φ.val)) =
      avg n (fun φ => D φ.val (φ.val * pauliMatrix p)) := by
    have h := congrArg₂ (· - ·) (avg_rotate p Complex.I (by simp) (by simp) F k hf)
      (avg_rotate p (-Complex.I) (by simp) (by simp) F k hf)
    rw [← avg_sub, ← avg_sub] at h
    simp only [hr, avg_add, avg_mul, avg_action (cliff_pauli p) F] at h
    exact mul_left_cancel₀ (by simp : (2 : ℂ) * Complex.I ≠ 0) (add_right_cancel h)
  have hs (X : Op (Qubits n)) (f : Pauli n → Op (Qubits n)) :
      D X (∑ p, f p) = ∑ p, D X (f p) := by
    let L : Op (Qubits n) →ₗ[ℂ] ℂ := ⟨⟨D X, hadd X⟩, hsmul X⟩
    exact map_sum L f _
  rw [pauli_expansion A]
  simp only [Matrix.sum_mul, Matrix.mul_sum, hs, Matrix.smul_mul, Matrix.mul_smul,
    hsmul, avg_sum, avg_mul, hp]

end StabilizerMoment

namespace StabilizerMoment
open LindbladTolerant.Testing.PL
variable {n : ℕ}

lemma first_transfer (i j : Qubits n) (A : Op (Qubits n)) :
    avg n (fun φ => (A * φ.val) i j) = avg n (fun φ => (φ.val * A) i j) := by
  apply transfer (fun X => X i j) 1 (by intros; simp)
    (fun _ Y => Y i j) (by intros; simp) (by intros; simp) 0 _ A
  intros
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma second_transfer (i j k l : Qubits n) (A : Op (Qubits n)) :
    avg n (fun φ => (A * φ.val) i j * φ.val k l + φ.val i j * (A * φ.val) k l) =
    avg n (fun φ => (φ.val * A) i j * φ.val k l + φ.val i j * (φ.val * A) k l) := by
  apply transfer (fun X => X i j * X k l) 2 (by intros; simp; ring)
    (fun X Y => Y i j * X k l + X i j * Y k l) (by intros; simp; ring)
    (by intros; simp; ring) 0 _ A
  intros
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma third_transfer (i j k l r s : Qubits n) (A : Op (Qubits n)) :
    avg n (fun φ => (A * φ.val) i j * φ.val k l * φ.val r s +
      φ.val i j * (A * φ.val) k l * φ.val r s + φ.val i j * φ.val k l * (A * φ.val) r s) =
    avg n (fun φ => (φ.val * A) i j * φ.val k l * φ.val r s +
      φ.val i j * (φ.val * A) k l * φ.val r s + φ.val i j * φ.val k l * (φ.val * A) r s) := by
  apply transfer (fun X => X i j * X k l * X r s) 3 (by intros; simp; ring)
    (fun X Y => Y i j * X k l * X r s + X i j * Y k l * X r s + X i j * X k l * Y r s)
    (by intros; simp; ring) (by intros; simp; ring) (2 * Complex.I^3) _ A
  intros
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma single_left (X : Op (Qubits n)) (a b i j : Qubits n) :
    (Matrix.single a b (1:ℂ) * X) i j = if i = a then X b j else 0 := by
  by_cases h : i = a
  · subst i; simp [Matrix.mul_apply, Matrix.single_apply]
  · simp [Matrix.mul_apply, h, Ne.symm h]

lemma single_right (X : Op (Qubits n)) (a b i j : Qubits n) :
    (X * Matrix.single a b (1:ℂ)) i j = (if b = j then (1:ℂ) else 0) * X i a := by
  by_cases h : b = j
  · subst j; simp [Matrix.mul_apply, Matrix.single_apply]
  · simp [Matrix.mul_apply, h]

lemma rank_one (φ : Stab n) :
    ∃ u : Qubits n → ℂ, ∀ k l, φ.val k l = u k * star (u l) := by
  obtain ⟨U, _, hu⟩ := φ.property
  let a : Qubits n := fun _ => false
  refine ⟨fun k => U k a, fun k l => ?_⟩
  rw [hu]
  simp [zeroProj, outer, basisVec, Matrix.mul_apply, a, mul_ite, ite_mul]

lemma trace_one (φ : Stab n) : ∑ i, φ.val i i = 1 := by
  change φ.val.trace = 1
  obtain ⟨U,hU,hu⟩ := φ.property
  rw [hu, Matrix.trace_mul_cycle, unitL hU, Matrix.one_mul]
  simp [zeroProj, outer, basisVec, Matrix.trace, Matrix.diag]

lemma dimension (n : ℕ) : (Fintype.card (Qubits n) : ℂ) = 2^n := by
  exact_mod_cast card_qubits (n := n)

lemma exchange (φ : Stab n) (i j k l : Qubits n) :
    φ.val k j * φ.val i l = φ.val i j * φ.val k l := by
  obtain ⟨u,hu⟩ := rank_one φ
  simp only [hu]
  ring

def delta (i j : Qubits n) : ℂ := if i = j then 1 else 0

lemma single_right' (X : Op (Qubits n)) (a b i j : Qubits n) :
    (X * Matrix.single a b (1:ℂ)) i j = delta b j * X i a := single_right X a b i j

lemma mean₁ (i j : Qubits n) :
    (2:ℂ)^n * avg n (fun φ => φ.val i j) = delta i j := by
  have h := Finset.sum_congr (rfl : (Finset.univ : Finset (Qubits n)) = _) (fun z _ => first_transfer z j (Matrix.single z i 1))
  rw [← avg_sum, ← avg_sum] at h
  simp only [single_left, single_right', if_true, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, dimension, ← Finset.mul_sum, trace_one, mul_one, avg_mul] at h
  rw [h, show (fun _ : Stab n => delta i j) = (fun _ => delta i j * 1) by simp,
    avg_mul, avg_one, mul_one]

lemma idempotent (φ : Stab n) (j k : Qubits n) :
    ∑ i, φ.val i j * φ.val k i = φ.val k j := by
  simp_rw [exchange φ k j]
  rw [← Finset.mul_sum, trace_one, mul_one]

lemma mean₂ (i j k l : Qubits n) :
    ((2:ℂ)^n + 1) * avg n (fun φ => φ.val i j * φ.val k l) =
      delta i j * avg n (fun φ => φ.val k l) + delta i l * avg n (fun φ => φ.val k j) := by
  have h := Finset.sum_congr (rfl : (Finset.univ : Finset (Qubits n)) = _) (fun z _ =>
    second_transfer z j k l (Matrix.single z i 1))
  rw [← avg_sum, ← avg_sum] at h
  simp only [single_left, single_right', if_true, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, dimension, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ] at h
  simp only [← Finset.sum_mul, ← Finset.mul_sum, trace_one, mul_one, exchange _ i j k l,
    mul_left_comm _ (delta _ _)] at h
  simp only [idempotent, avg_add, avg_mul] at h
  rw [add_mul, one_mul]
  exact h

lemma mean₃ (i j k l r s : Qubits n) :
    ((2:ℂ)^n + 2) * avg n (fun φ => φ.val i j * φ.val k l * φ.val r s) =
      delta i j * avg n (fun φ => φ.val k l * φ.val r s) +
      delta i l * avg n (fun φ => φ.val k j * φ.val r s) +
      delta i s * avg n (fun φ => φ.val k l * φ.val r j) := by
  have h := Finset.sum_congr (rfl : (Finset.univ : Finset (Qubits n)) = _) (fun z _ =>
    third_transfer z j k l r s (Matrix.single z i 1))
  rw [← avg_sum, ← avg_sum] at h
  simp only [single_left, single_right', if_true, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, dimension, mul_ite, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ] at h
  have hs (φ : Stab n) :
      φ.val r j * φ.val k l * φ.val i s = φ.val i j * φ.val k l * φ.val r s := by
    obtain ⟨u,hu⟩ := rank_one φ
    simp only [hu]
    ring
  have he (φ : Stab n) :
      ∑ z, φ.val z j * φ.val k l * φ.val r z = φ.val k l * φ.val r j := by
    simp_rw [mul_comm _ (φ.val k l), mul_assoc (φ.val k l)]
    rw [← Finset.mul_sum, idempotent]
  simp only [← Finset.sum_mul, ← Finset.mul_sum, trace_one, mul_one, exchange _ i j k l, hs,
    mul_left_comm _ (delta _ _)] at h
  simp only [he, idempotent, mul_assoc (delta _ _), avg_add, avg_mul] at h
  rw [add_mul, two_mul, ← add_assoc]
  exact h

end StabilizerMoment
namespace StabilizerMoment
open scoped ComplexOrder
variable {n : ℕ}

lemma scaled₂ (i j k l : Qubits n) :
    ((2:ℂ)^n * (2^n + 1)) * avg n (fun φ => φ.val i j * φ.val k l) =
      delta i j * delta k l + delta i l * delta k j := by
  rw [mul_assoc, mean₂, mul_add, mul_left_comm _ (delta i j), mean₁,
    mul_left_comm _ (delta i l), mean₁]

end StabilizerMoment
open StabilizerMoment

namespace ProcessShadow
open LindbladTolerant.Testing.PL
variable {n : ℕ}

def mirror : Super (Qubits n) (Qubits n) →+* Super (Qubits n) (Qubits n) where
  toFun g := fun x y => star (g x.swap y.swap)
  map_one' := by
    ext x y
    simp [Matrix.one_apply]
  map_mul' g h := by
    ext x y
    simp only [Matrix.mul_apply, star_sum, star_mul']
    exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun i => by simp)
  map_zero' := by ext; simp
  map_add' g h := by ext; exact star_add _ _

lemma mirror_apply (g : Super (Qubits n) (Qubits n)) (i j : Qubits n × Qubits n) :
    mirror g i j = star (g i.swap j.swap) := rfl

lemma mirror_smul (z : ℂ) (g : Super (Qubits n) (Qubits n)) :
    mirror (z • g) = star z • (mirror g) := by
  ext
  simp only [mirror_apply, Matrix.smul_apply, smul_eq_mul, star_mul']

lemma mirror_lr (A B : Op (Qubits n)) :
    mirror (leftRight A B) = leftRight Bᴴ Aᴴ := by
  ext
  simp [mirror_apply, leftRight, mul_comm]

lemma mirror_gen (c : Coeffs n) (hc : IsLindbladCoeffs c) : mirror (gen c) = gen c := by
  simp only [gen, map_add, map_sum, mirror_smul, map_sub, mirror_lr, Matrix.conjTranspose_one,
    Matrix.conjTranspose_mul, (pauliMatrix_isHermitian _).eq]
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← neg_sub (leftRight (pauliMatrix i) 1) (leftRight 1 (pauliMatrix i)),
      smul_neg, ← neg_smul]
    simp
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    have hg : star (c.γ j i) = c.γ i j :=
      hc.isHermitian.apply ⟨i, (Finset.mem_filter.mp hi).2⟩ ⟨j, (Finset.mem_filter.mp hj).2⟩
    rw [hg, star_div₀, star_one, star_ofNat, add_comm]

open scoped Matrix.Norms.Operator in
lemma mirror_evol (c : Coeffs n) (hc : IsLindbladCoeffs c) (t : ℝ) :
    mirror (evolution (gen c) t) = evolution (gen c) t := by
  have hm : Continuous (mirror (n:=n)) := by
    apply continuous_matrix
    intro i j
    change Continuous (fun g : Super (Qubits n) (Qubits n) => star (g i.swap j.swap))
    fun_prop
  have he := NormedSpace.map_exp mirror hm ((t:ℂ) • gen c)
  rw [mirror_smul, mirror_gen c hc, Complex.star_def, Complex.conj_ofReal] at he
  exact he

lemma hermitian (φ : Stab n) : φ.valᴴ = φ.val := by
  obtain ⟨u,h⟩ := rank_one φ
  ext i j
  rw [Matrix.conjTranspose_apply, h, h, star_mul', star_star, mul_comm]

lemma hermitian_apply (g : Super (Qubits n) (Qubits n)) (hg : mirror g = g) (φ : Stab n) :
    (applySuper g φ.val)ᴴ = applySuper g φ.val := by
  ext i j
  simp only [Matrix.conjTranspose_apply, applySuper, star_sum, star_mul']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  have h : star (g (j,i) (a,b)) = g (i,j) (b,a) := by
    exact congrArg (fun A => A (i,j) (b,a)) hg
  have h' : star (φ.val a b) = φ.val b a := by
    exact congrArg (fun A => A b a) (hermitian φ)
  rw [h, h']

lemma real_trace (c : Coeffs n) (hc : IsLindbladCoeffs c) (t : ℝ) (ψ φ : Stab n) :
    (((applySuper (evolution (gen c) t) ψ.val * φ.val).trace.re : ℝ) : ℂ) =
      (applySuper (evolution (gen c) t) ψ.val * φ.val).trace := by
  have he : star (applySuper (evolution (gen c) t) ψ.val * φ.val).trace =
      (applySuper (evolution (gen c) t) ψ.val * φ.val).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hermitian,
      hermitian_apply _ (mirror_evol c hc t), Matrix.trace_mul_comm]
  exact Complex.conj_eq_iff_re.mp he

lemma corr (i j k l : Qubits n) :
    (2:ℂ)^n * avg n (fun φ => φ.val i j * shadowS φ.val k l) = delta i l * delta k j := by
  have he (φ : Stab n) : φ.val i j * shadowS φ.val k l =
      ((2:ℂ)^n+1) * (φ.val i j * φ.val k l) - delta k l * φ.val i j := by
    simp only [shadowS, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, delta]
    ring
  simp only [he, avg_sub, avg_mul]
  rw [mul_sub, ← mul_assoc, scaled₂, mul_left_comm _ (delta k l), mean₁]
  ring

lemma corr_est (X : Op (Qubits n)) (k l : Qubits n) :
    (2:ℂ)^n * avg n (fun φ => (X * φ.val).trace * shadowS φ.val k l) = X k l := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul,
    mul_assoc, avg_sum, avg_mul, Finset.mul_sum, mul_left_comm ((2:ℂ)^n) (X _ _), corr]
  simp [delta, mul_ite]

lemma corr_channel (g : Super (Qubits n) (Qubits n)) (i j k l : Qubits n) :
    (2:ℂ)^n * avg n (fun ψ => applySuper g ψ.val k l * shadowS ψ.valᵀ i j) =
      g (k,l) (i,j) := by
  have h (ψ : Stab n) : shadowS ψ.valᵀ i j = shadowS ψ.val j i := by
    simp [shadowS, Matrix.one_apply, eq_comm]
  simp only [h, applySuper, Finset.sum_mul,
    mul_assoc, avg_sum, avg_mul, Finset.mul_sum, mul_left_comm ((2:ℂ)^n) (g _ _), corr]
  simp [delta, mul_ite]

local instance stab_type' (n : ℕ) : Fintype (Stab n) := (stab_finite n).fintype

lemma expectation (c : Coeffs n) (hc : IsLindbladCoeffs c) (t : ℝ)
    {ι : Type} (F : Op (Qubits n) → Op (Qubits n) → Op ι) (x y : ι) :
    shadowExpect c t F x y =
      avg n (fun ψ => (2:ℂ)^n * avg n (fun φ =>
        (applySuper (evolution (gen c) t) ψ.val * φ.val).trace * F ψ.val φ.val x y)) := by
  simp only [shadowExpect, ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype,
    Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, shadowWeight, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_ofNat, real_trace c hc, avg, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma conditional (X : Op (Qubits n)) (ψ : Stab n) (i j k l : Qubits n) :
    (2:ℂ)^n * avg n (fun φ =>
      (X * φ.val).trace * snapshot ψ.val φ.val (i,k) (j,l)) = X k l * shadowS ψ.valᵀ i j := by
  have h (φ : Stab n) :
      (X * φ.val).trace * snapshot ψ.val φ.val (i,k) (j,l) =
      shadowS ψ.valᵀ i j * ((X * φ.val).trace * shadowS φ.val k l) :=
    mul_left_comm _ _ _
  simp only [h, avg_mul]
  rw [mul_left_comm, corr_est, mul_comm]

end ProcessShadow
open ProcessShadow

-- Hermiticity preservation suffices for the identity at all real times.
set_option linter.unusedVariables false in
theorem unbiased {n : ℕ} (c : Coeffs n) (hc : IsLindbladCoeffs c) (t : ℝ) (ht : 0 ≤ t) :
    shadowExpect c t (fun ψ φ => snapshot ψ φ) = choiJ (evolution (gen c) t) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rw [expectation c hc]
  simp only [conditional]
  exact (eq_div_iff (by positivity : (2:ℂ)^n ≠ 0)).mpr
    ((mul_comm _ _).trans (corr_channel _ i j k l))
namespace ShadowVariance
variable {n : ℕ}

def contract (A : Op (Qubits n)) : (Qubits n → Qubits n → ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∑ j, ∑ i, A j i * f i j
  map_add' f g := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.mul_sum, mul_left_comm]

lemma cmul (A : Op (Qubits n)) (z : ℂ) (f : Qubits n → Qubits n → ℂ) :
    contract A (fun i j => z * f i j) = z * contract A f := map_smul (contract A) z f

lemma cmul' (A : Op (Qubits n)) (z : ℂ) (f : Qubits n → Qubits n → ℂ) :
    contract A (fun i j => f i j * z) = contract A f * z := by
  simp only [contract, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, mul_assoc]

lemma cadd (A : Op (Qubits n)) (f g : Qubits n → Qubits n → ℂ) :
    contract A (fun i j => f i j + g i j) = contract A f + contract A g :=
  map_add (contract A) f g

lemma cavg (A : Op (Qubits n)) (f : Qubits n → Qubits n → Stab n → ℂ) :
    contract A (fun i j => avg n (f i j)) =
      avg n (fun φ => contract A (fun i j => f i j φ)) := by
  simp only [contract, LinearMap.coe_mk, AddHom.coe_mk, avg_sum, avg_mul]

lemma ct (A X : Op (Qubits n)) :
    contract A (fun i j => X i j) = (A * X).trace := rfl

lemma ctl (A X : Op (Qubits n)) (c : ℂ) :
    contract A (fun i j => c * X i j) = c * (A * X).trace := cmul A c (fun i j => X i j)

lemma ctr (A X : Op (Qubits n)) (c : ℂ) :
    contract A (fun i j => X i j * c) = (A * X).trace * c := cmul' A c (fun i j => X i j)

lemma cd (A : Op (Qubits n)) : contract A (fun i j => delta i j) = A.trace := by
  simp [contract, delta, Matrix.trace, Matrix.diag, mul_ite]

lemma cδ (A X : Op (Qubits n)) (k l : Qubits n) :
    contract A (fun i j => delta k j * X i l) = (A * X) k l := by
  simp [contract, delta, Matrix.mul_apply, mul_ite]

lemma tr1 (A : Op (Qubits n)) :
    (2:ℂ)^n * avg n (fun φ => (A * φ.val).trace) = A.trace := by
  have h := congrArg (contract A) (funext fun i => funext fun j => mean₁ i j)
  simpa only [cmul, cavg, ct, cd] using h

lemma tr2a (A : Op (Qubits n)) (k l : Qubits n) :
    ((2:ℂ)^n + 1) * avg n (fun φ => φ.val k l * (A * φ.val).trace) =
    delta k l * avg n (fun φ => (A * φ.val).trace) + avg n (fun φ => (A * φ.val) k l) := by
  have h := congrArg (contract A) (funext fun i => funext fun j => mean₂ k l i j)
  simp only [cadd, cmul, cavg, ct, ctl] at h
  simp only [← avg_mul, cavg, cδ] at h
  simpa only [avg_mul] using h

lemma tr2 (A X : Op (Qubits n)) :
    ((2:ℂ)^n * (2^n + 1)) * avg n (fun φ => (X * φ.val).trace * (A * φ.val).trace) =
    X.trace * A.trace + (X * A).trace := by
  have h := congrArg (contract X) (funext fun k => funext fun l => tr2a A k l)
  simp only [cadd, cmul, cmul', cavg, ct, ctr, cd, ← Matrix.mul_assoc] at h
  rw [mul_assoc, h, mul_add, mul_left_comm _ (X.trace), tr1, tr1]

lemma tr3a (A : Op (Qubits n)) (k l r s : Qubits n) :
    ((2:ℂ)^n + 2) * avg n (fun φ => φ.val k l * φ.val r s * (A * φ.val).trace) =
    delta k l * avg n (fun φ => φ.val r s * (A * φ.val).trace) +
    delta k s * avg n (fun φ => φ.val r l * (A * φ.val).trace) +
    avg n (fun φ => φ.val r s * (A * φ.val) k l) := by
  have h := congrArg (contract A) (funext fun i => funext fun j => mean₃ k l r s i j)
  simp only [cadd, cmul, cavg, ctl] at h
  simp only [← avg_mul, cavg, mul_left_comm (delta k _) (_ : ℂ), cmul, cδ] at h
  simpa only [mul_left_comm _ (delta k _), avg_mul] using h

lemma tr3b (A : Op (Qubits n)) (k l : Qubits n) :
    ((2:ℂ)^n + 2) * avg n (fun φ => φ.val k l * (A * φ.val).trace * (A * φ.val).trace) =
    delta k l * avg n (fun φ => (A * φ.val).trace * (A * φ.val).trace) +
    2 * avg n (fun φ => (A * φ.val) k l * (A * φ.val).trace) := by
  have h := congrArg (contract A) (funext fun r => funext fun s => tr3a A k l r s)
  simp only [cadd, cmul, cavg, cmul', ctl, ctr] at h
  have hf (φ : Stab n) : (A * φ.val).trace * (A * φ.val) k l =
      (A * φ.val) k l * (A * φ.val).trace := mul_comm _ _
  simp only [← avg_mul, cavg, ← mul_assoc, cmul', cδ, hf] at h
  simp only [mul_assoc ((2:ℂ)^n + 2), mul_assoc (delta k l), avg_mul] at h
  rw [two_mul, ← add_assoc]
  exact h

lemma tr3 (A X : Op (Qubits n)) :
    ((2:ℂ)^n * (2^n + 1) * (2^n + 2)) *
      avg n (fun φ => (X * φ.val).trace * (A * φ.val).trace ^ 2) =
    X.trace * (A.trace * A.trace + (A * A).trace) +
    2 * ((X * A).trace * A.trace + (X * A * A).trace) := by
  have h := congrArg (contract X) (funext fun k => funext fun l => tr3b A k l)
  simp only [cadd, cmul, cavg, cmul', ctr, cd, ← Matrix.mul_assoc] at h
  simp only [sq, ← mul_assoc]
  rw [mul_assoc _ (2^n+2), h, mul_add, mul_left_comm _ X.trace, tr2,
    mul_left_comm _ 2, tr2]
end ShadowVariance


namespace ShadowVariance
open scoped MatrixOrder
variable {n : ℕ}

lemma state_pos (φ : Stab n) : φ.val.PosSemidef := by
  obtain ⟨u,hu⟩ := rank_one φ
  have hv : φ.val = Matrix.vecMulVec u (star u) := Matrix.ext fun i j => hu i j
  rw [hv]
  exact Matrix.posSemidef_vecMulVec_self_star u

lemma state_le (φ : Stab n) : φ.val ≤ 1 := by
  have h : φ.val * φ.val = φ.val := by
    ext k j
    rw [Matrix.mul_apply]
    simpa only [mul_comm (φ.val k _)] using idempotent φ j k
  have hh := (Matrix.posSemidef_conjTranspose_mul_self (1-φ.val)).nonneg
  rw [Matrix.conjTranspose_sub, hermitian, Matrix.conjTranspose_one,
    Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, h,
    sub_self, sub_zero] at hh
  exact sub_nonneg.mp hh

lemma trace_pos {X Y : Op (Qubits n)} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ (X * Y).trace := by
  let R := CFC.sqrt X
  have hR : Rᴴ * R = X := by
    have hz : Rᴴ = R := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).1
    rw [hz]
    exact CFC.sqrt_mul_sqrt_self _ hX.nonneg
  have h := (hY.mul_mul_conjTranspose_same R).trace_nonneg
  rw [Matrix.trace_mul_cycle, hR] at h
  exact h

lemma trace_bound {X Y : Op (Qubits n)} (hX : X.PosSemidef) (ht : X.trace = 1)
    (hY : Y ≤ (2:ℂ) • (1 : Op (Qubits n))) : (X * Y).trace ≤ 2 := by
  have h := trace_pos hX (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hY))
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub,
    Matrix.trace_smul, ht, smul_eq_mul, mul_one] at h
  exact sub_nonneg.mp h

open scoped Matrix.Norms.L2Operator in
lemma gram (A : Op (Qubits n)) (hA : opNorm A ≤ Real.sqrt 2) :
    Aᴴ * A ≤ (2:ℂ) • (1 : Op (Qubits n)) := by
  rw [opNorm, Matrix.l2_opNorm_toEuclideanCLM] at hA
  have hn : ‖Aᴴ * A‖ ≤ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hA 2
    rw [Real.sq_sqrt (by norm_num), sq] at h
    exact CStarRing.norm_star_mul_self.le.trans h
  have hh := (CStarAlgebra.norm_le_iff_le_algebraMap _ (by norm_num : (0:ℝ) ≤ 2)
      (Matrix.posSemidef_conjTranspose_mul_self A).nonneg).mp hn
  simpa only [map_ofNat, ofNat_smul_eq_nsmul, two_smul, one_add_one_eq_two] using hh

open scoped Matrix.Norms.L2Operator in
lemma gram' (A : Op (Qubits n)) (hA : opNorm A ≤ Real.sqrt 2) :
    A * Aᴴ ≤ (2:ℂ) • (1 : Op (Qubits n)) := by
  have h : opNorm Aᴴ ≤ Real.sqrt 2 := by
    simp only [opNorm, Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.star_eq_conjTranspose,
      norm_star] at hA ⊢
    exact hA
  simpa using gram Aᴴ h

lemma image_le (A : Op (Qubits n)) (hA : opNorm A ≤ Real.sqrt 2) (ψ : Stab n) :
    A * ψ.val * Aᴴ ≤ (2:ℂ) • (1 : Op (Qubits n)) := by
  have h := ((Matrix.nonneg_iff_posSemidef.mp
    (sub_nonneg.mpr (state_le ψ))).mul_mul_conjTranspose_same A).nonneg
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul] at h
  exact (sub_nonneg.mp h).trans (gram' A hA)

lemma image_tr (A : Op (Qubits n)) (hA : opNorm A ≤ Real.sqrt 2) (ψ : Stab n) :
    (A * ψ.val * Aᴴ).trace ≤ 2 := by
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
  exact trace_bound (state_pos ψ) (trace_one ψ) (gram A hA)

lemma image_sq (A : Op (Qubits n)) (ψ : Stab n) :
    let M := A * ψ.val * Aᴴ
    M * M = M.trace • M := by
  let X := Aᴴ * A
  have h : ψ.val * X * ψ.val = (X * ψ.val).trace • ψ.val := by
    ext i j
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    obtain ⟨u,hu⟩ := rank_one ψ
    simp only [hu]
    ring
  dsimp only
  rw [Matrix.trace_mul_cycle]
  calc
    _ = A * (ψ.val * X * ψ.val) * Aᴴ := by unfold X; simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.mul_smul, Matrix.smul_mul]

end ShadowVariance


namespace ShadowVariance
variable {n : ℕ}

lemma bell_pair (A X Y : Op (Qubits n)) :
    bellForm (Xᵀ ⊗ₖ Y) (bellVec A) (bellVec A) = (A * X * Aᴴ * Y).trace / (2:ℂ)^n := by
  have hd : (Real.sqrt ((2:ℝ)^n) : ℂ)^2 = (2:ℂ)^n := by
    exact_mod_cast Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2^n)
  simp only [bellForm, bellVec, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply, star_div₀, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.sum_div]
  rw [Finset.sum_comm]
  have order (f : Qubits n → Qubits n → Qubits n → Qubits n → ℂ) :
      (∑ k, ∑ i, ∑ j, ∑ l, f k i j l) = ∑ l, ∑ k, ∑ i, ∑ j, f k i j l := by
    rw [Finset.sum_comm (f := fun l k => ∑ i, ∑ j, f k i j l)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm (f := fun l i => ∑ j, f k i j l)]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [order]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.conj_ofReal,
    div_mul_eq_mul_div, div_mul_div_comm, ← sq, hd]
  ring

lemma sample_id (A : Op (Qubits n)) (hA : (Aᴴ * A).trace / (2:ℂ)^n = 1)
    (ψ φ : Stab n) :
    snapEst A ψ.val φ.val =
    ((((2:ℝ)^n+1)^2 * ((A * ψ.val * Aᴴ) * φ.val).trace.re -
      (2^n+1) * ((A * Aᴴ * φ.val).trace.re + (A * ψ.val * Aᴴ).trace.re)) / 2^n + 1) := by
  have h : shadowS ψ.valᵀ = (shadowS ψ.val)ᵀ := by simp [shadowS]
  rw [snapEst, snapshot, h, bell_pair]
  have hh := (div_eq_iff (by positivity : (2:ℂ)^n ≠ 0)).mp hA
  rw [one_mul, Matrix.trace_mul_comm] at hh
  have he : (A * shadowS ψ.val * Aᴴ * shadowS φ.val).trace =
      ((2:ℂ)^n+1)^2 * ((A * ψ.val * Aᴴ) * φ.val).trace -
      (2^n+1) * ((A * Aᴴ * φ.val).trace + (A * ψ.val * Aᴴ).trace) + (2:ℂ)^n := by
    simp only [shadowS, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hh]
    ring
  rw [he, add_div, div_self (by positivity)]
  have he' : (2:ℂ)^n = ((2:ℝ)^n : ℝ) := by push_cast; rfl
  rw [he', ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_pow]
  simp only [Complex.add_re, Complex.sub_re, Complex.div_ofReal_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

lemma elementary {d a b m : ℝ} (hd : 1 ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hb' : b ≤ 2)
    (hm : 0 ≤ m) (hm' : m ≤ 2) :
    (((d+1)^2 * a - (d+1)*(b+m)) / d + 1)^2 ≤
      3/2 * ((d+1)^2/d)^2 * a^2 + 51 := by
  let y := ((d+1)^2/d)*a
  let z := (d+1)*(b+m)/d
  have hd' : 0 < d := by linarith
  have hy : 0 ≤ y := by unfold y; positivity
  have hz : 0 ≤ z := by unfold z; positivity
  have hz' : z ≤ 8 := by
    apply (div_le_iff₀ hd').mpr
    nlinarith [mul_le_mul_of_nonneg_left (show b+m ≤ 4 by linarith) (by linarith : 0 ≤ d+1)]
  rw [sub_div, ← div_mul_eq_mul_div, mul_assoc (3/2), ← mul_pow]
  change (y-z+1)^2 ≤ 3/2 * y^2 + 51
  nlinarith [sq_nonneg (y-2), mul_nonneg hy hz, mul_nonneg hz (sub_nonneg.mpr hz')]

end ShadowVariance


namespace ShadowVariance
variable {n : ℕ}
local instance typeStab (n : ℕ) : Fintype (Stab n) := (stab_finite n).fintype

def mean (n : ℕ) (f : Stab n → ℝ) : ℝ := ((Stab n).ncard : ℝ)⁻¹ * ∑ φ, f φ

lemma mean_cast (f : Stab n → ℝ) :
    (mean n f : ℂ) = avg n (fun φ => (f φ : ℂ)) := by
  simp [mean, avg]

lemma mean_mono {f g : Stab n → ℝ} (h : ∀ φ, f φ ≤ g φ) : mean n f ≤ mean n g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun φ _ => h φ) (by positivity)

lemma mean_mul (a : ℝ) (f : Stab n → ℝ) : mean n (fun φ => a * f φ) = a * mean n f := by
  simp [mean, ← Finset.mul_sum, mul_left_comm]

lemma mean_add (f g : Stab n → ℝ) :
    mean n (fun φ => f φ + g φ) = mean n f + mean n g := by
  simp [mean, Finset.sum_add_distrib, mul_add]

lemma mean_const (a : ℝ) : mean n (fun _ => a) = a := by
  apply Complex.ofReal_injective
  rw [mean_cast, show (fun _ : Stab n => (a:ℂ)) = (fun _ => a * (1:ℂ)) by simp,
    avg_mul, avg_one, mul_one]

lemma ofre {z : ℂ} (hz : 0 ≤ z) : (z.re : ℂ) = z :=
  Complex.ext rfl (Complex.nonneg_iff.mp hz).2

lemma rn {z : ℂ} (hz : 0 ≤ z) : 0 ≤ z.re := (Complex.nonneg_iff.mp hz).1

lemma rb {z : ℂ} (hz : z ≤ 2) : z.re ≤ 2 := by
  simpa using (Complex.le_def.mp hz).1

lemma normal {X : Op (Qubits n)} (hX : X.PosSemidef) (htr : X.trace = 1) :
    (2:ℝ)^n * mean n (fun φ => (X * φ.val).trace.re) = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, mean_cast]
  simp only [Complex.ofReal_pow, Complex.ofReal_ofNat, ofre (trace_pos hX (state_pos _)),
    tr1, htr, Complex.ofReal_one]

lemma cube {X M : Op (Qubits n)} (hX : X.PosSemidef) (htr : X.trace = 1)
    (hM : M.PosSemidef) (hs : M * M = M.trace • M)
    (ht : M.trace ≤ 2) (hb : (X*M).trace ≤ 2) :
    (2:ℝ)^n * (2^n+1) * (2^n+2) *
      mean n (fun φ => (X * φ.val).trace.re * (M * φ.val).trace.re^2) ≤ 24 := by
  have he :
      (2:ℝ)^n * (2^n+1) * (2^n+2) *
        mean n (fun φ => (X * φ.val).trace.re * (M * φ.val).trace.re^2) =
      2 * M.trace.re^2 + 4 * (X * M).trace.re * M.trace.re := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_mul, mean_cast,
      Complex.ofReal_ofNat, Complex.ofReal_one, ofre (trace_pos hX (state_pos _)),
      ofre (trace_pos hM (state_pos _)), ofre hM.trace_nonneg,
      ofre (trace_pos hX hM), tr3, htr, Matrix.mul_assoc X M M, hs, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul]
    ring
  rw [he]
  have h := rn hM.trace_nonneg
  have ht' := rb ht
  have h' := mul_le_mul_of_nonneg_right (rb hb) h
  nlinarith

lemma numeric {d t : ℝ} (hd : 1 ≤ d)
    (ht : d*(d+1)*(d+2)*t ≤ 24) :
    d * (3/2 * ((d+1)^2/d)^2 * t) ≤ 109 := by
  have hd' : 0 < d := by linarith
  have hr : 3 * (d+1)^3 ≤ 8 * (d^2 * (d+2)) := by
    nlinarith [mul_nonneg (show 0 ≤ d-1 by linarith) (show 0 ≤ 5*d^2 + 12*d + 3 by positivity)]
  have hh : d * (3/2 * ((d+1)^2/d)^2 * t) =
      (3 * (d+1)^3 / (2 * d^2 * (d+2))) * (d*(d+1)*(d+2)*t) := by field_simp
  rw [hh]
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
  have h : 3 * (d+1)^3 / (2 * d^2 * (d+2)) ≤ 4 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  linarith

lemma point {X : Op (Qubits n)} (hX : X.PosSemidef) (htr : X.trace = 1)
    (A : Op (Qubits n)) (hA : (Aᴴ * A).trace / (2:ℂ)^n = 1)
    (hA2 : opNorm A ≤ Real.sqrt 2) (ψ : Stab n) :
    (2:ℝ)^n * mean n (fun φ => (X * φ.val).trace.re * (snapEst A ψ.val φ.val)^2) ≤ 160 := by
  let M := A * ψ.val * Aᴴ
  have hM := (state_pos ψ).mul_mul_conjTranspose_same A
  have ht := image_tr A hA2 ψ
  have hc := cube hX htr hM (image_sq A ψ) ht (trace_bound hX htr (image_le A hA2 ψ))
  have hd : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  let c : ℝ := 3/2 * (((2:ℝ)^n+1)^2/2^n)^2
  have hh (φ : Stab n) :
      (X * φ.val).trace.re * (snapEst A ψ.val φ.val)^2 ≤
      c * ((X * φ.val).trace.re * (M * φ.val).trace.re^2) +
      51 * (X * φ.val).trace.re := by
    rw [sample_id A hA]
    have hb : (A * Aᴴ * φ.val).trace ≤ 2 := by
      rw [Matrix.trace_mul_comm]
      exact trace_bound (state_pos φ) (trace_one φ) (gram' A hA2)
    have h := elementary hd (rn (trace_pos hM (state_pos φ)))
      (rn (trace_pos (Matrix.posSemidef_self_mul_conjTranspose A) (state_pos φ)))
      (rb hb) (rn hM.trace_nonneg) (rb ht)
    exact (mul_le_mul_of_nonneg_left h (rn (trace_pos hX (state_pos φ)))).trans
      (le_of_eq (by unfold c M; ring))
  refine (mul_le_mul_of_nonneg_left (mean_mono hh) (by positivity : 0 ≤ (2:ℝ)^n)).trans ?_
  rw [mean_add, mean_mul, mean_mul, mul_add, mul_left_comm _ 51, normal hX htr]
  exact (add_le_add (numeric hd hc) le_rfl).trans (by norm_num)

end ShadowVariance


namespace ShadowVariance
variable {n : ℕ}
local instance typeStab₂ (n : ℕ) : Fintype (Stab n) := (stab_finite n).fintype

def test (A : Op (Qubits n)) : Op (Qubits n × Qubits n) →ₗ[ℂ] ℂ where
  toFun X := bellForm X (bellVec A) (bellVec A)
  map_add' X Y := by simp [bellForm, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' z X := by
    simp only [bellForm, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma exact_mean (c : Coeffs n) (hc : IsLindbladCoeffs c) (t : ℝ) (ht : 0 ≤ t)
    (A : Op (Qubits n)) :
    shadowExpect c t (fun ψ φ => snapEst A ψ φ) = witnessSignal c A t := by
  let L := Complex.reCLM.toLinearMap.comp ((test A).restrictScalars ℝ)
  change shadowExpect c t (fun ψ φ => L (snapshot ψ φ)) = L (choiJ (evolution (gen c) t))
  rw [← unbiased c hc t ht]
  simp only [shadowExpect, ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype,
    map_sum, map_smul]

lemma shadow_mean (c : Coeffs n) (t : ℝ) (F : Op (Qubits n) → Op (Qubits n) → ℝ) :
    shadowExpect c t F = mean n (fun ψ => (2:ℝ)^n * mean n (fun φ =>
      (applySuper (evolution (gen c) t) ψ.val * φ.val).trace.re * F ψ.val φ.val)) := by
  simp only [shadowExpect, ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype,
    smul_eq_mul, shadowWeight, mean, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end ShadowVariance
open ShadowVariance

theorem solution {n : ℕ} (c : Coeffs n) (hc : IsLindbladCoeffs c) (t : ℝ) (ht : 0 ≤ t)
    (A : Op (Qubits n)) (hA : (Aᴴ * A).trace / (2 : ℂ) ^ n = 1)
    (hA2 : opNorm A ≤ Real.sqrt 2) :
    shadowExpect c t (fun ψ φ => snapEst A ψ φ) = witnessSignal c A t ∧
      shadowExpect c t (fun ψ φ => snapEst A ψ φ ^ 2) ≤ 160 := by
  refine ⟨exact_mean c hc t ht A, ?_⟩
  rw [shadow_mean, ← mean_const (n := n) 160]
  apply mean_mono
  intro ψ
  have hp := LEuler.evolution_positive c hc t ht ψ.val (state_pos ψ)
  have htr : (applySuper (evolution (gen c) t) ψ.val).trace = 1 :=
    (LocalDynamics.trace_evolution c t ψ.val).trans (trace_one ψ)
  exact point hp htr A hA hA2 ψ
