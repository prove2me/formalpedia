-- Prove2me | solution 1 for LindbladStructLearn.Gibbs.alg18g_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:00:59.651585+00:00
-- url     : https://prove2.me/submissions/6e29fe12-798c-43c9-8103-141e8272ba71

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Theorems.hex_ca.hex_dc.Thm_LindbladStructLearn_Gibbs_gibbs_bounds

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
noncomputable section

namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Stmt.comp_length (st : Stmt) (base : ℕ) : (st.comp base).length = st.len := by
  induction st generalizing base with
  | ins i => rfl
  | seq a b iha ihb => simp [Stmt.comp, Stmt.len, iha, ihb]
  | loop x y b ih => simp [Stmt.comp, Stmt.len, ih]
  | ite x y a b iha ihb => simp [Stmt.comp, Stmt.len, iha, ihb]; try ring
end LindbladStructLearn.Mach
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma tens_mul {n : ℕ} (a b : Fin n → Op Bool) :
    tens a * tens b = tens (fun i => a i * b i) := by
  ext x z
  simp only [tens, Matrix.mul_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp [Finset.prod_mul_distrib]
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma tens_trace {n : ℕ} (a : Fin n → Op Bool) :
    (tens a).trace = ∏ i, (a i).trace := by
  simp only [Matrix.trace, Matrix.diag, tens]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma ntr_tens {n : ℕ} (a : Fin n → Op Bool) :
    ntr (tens a) = ∏ i, (a i).trace / 2 := by
  rw [ntr, tens_trace, Finset.prod_div_distrib]
  simp
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma pauliMatrix_eq_tens {n : ℕ} (p : Pauli n) :
    pauliMatrix p = tens (fun i => onePauli (p i)) := rfl
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma onePauli_zero : onePauli 0 = 1 := by
  ext x y; cases x <;> cases y <;> simp [onePauli]
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma trace_onePauli_mul (a c : Fin 4) :
    (onePauli a * onePauli c).trace = if a = c then 2 else 0 := by
  fin_cases a <;> fin_cases c <;>
    simp [onePauli, Matrix.trace, Matrix.mul_apply] <;> norm_num
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma Stmt2.comp_length (st : Stmt2) (base : ℕ) : (st.comp base).length = st.len := by
  induction st generalizing base with
  | ins i => rfl
  | seq a b iha ihb => simp [Stmt2.comp, Stmt2.len, iha, ihb]
  | loop x y b ih => simp [Stmt2.comp, Stmt2.len, ih]
  | ite x y a b iha ihb => simp [Stmt2.comp, Stmt2.len, iha, ihb]; try ring
  | iteR r a b iha ihb => simp [Stmt2.comp, Stmt2.len, iha, ihb]; try ring
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

lemma loop_rule2 {x y : ℕ} {b : Stmt2} (Inv : ℕ → MState → Prop) (T cost : ℕ)
    (hstep : ∀ j < T, ∀ s, Inv j s → ¬ s.core.ptrs x ≤ s.core.ptrs y ∧
      ∃ s1 m, Exec2 b (tick s) s1 m ∧ m ≤ cost ∧ Inv (j + 1) (tick s1))
    (hend : ∀ s, Inv T s → s.core.ptrs x ≤ s.core.ptrs y) :
    ∀ s, Inv 0 s → ∃ sT m, Inv T sT ∧ Exec2 (.loop x y b) s (tick sT) m ∧ m ≤ T * (cost + 2) + 1 := by
  suffices H : ∀ r j, j + r = T → ∀ s, Inv j s →
      ∃ sT m, Inv T sT ∧ Exec2 (.loop x y b) s (tick sT) m ∧ m ≤ r * (cost + 2) + 1 by
    intro s hs; exact H T 0 (by ring) s hs
  intro r
  induction r with
  | zero =>
    intro j hj s hs
    simp only [add_zero] at hj; subst hj
    exact ⟨s, 1, hs, Exec2.loopDone (hend s hs), by simp⟩
  | succ r ih =>
    intro j hj s hs
    obtain ⟨hc, s1, m, hb, hm, hinv⟩ := hstep j (by omega) s hs
    obtain ⟨sT, m', hT, he, hm'⟩ := ih (j + 1) (by omega) (tick s1) hinv
    refine ⟨sT, m + m' + 2, hT, Exec2.loopStep hc hb he, ?_⟩
    nlinarith
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.mono {st : Stmt2} {s : MState} {Q Q' : MState → Prop} {c c' : ℕ} (h : Runs st s Q c)
    (hQ : ∀ s', Q s' → Q' s') (hc : c ≤ c') : Runs st s Q' c' := by
  obtain ⟨s', m, he, hm, hq⟩ := h
  exact ⟨s', m, he, hm.trans hc, hQ s' hq⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

lemma Runs.loop {x y : ℕ} {b : Stmt2} (Inv : ℕ → MState → Prop) (T cost : ℕ)
    (hstep : ∀ j < T, ∀ s, Inv j s → ¬ s.core.ptrs x ≤ s.core.ptrs y ∧
      Runs b (tick s) (fun s1 => Inv (j + 1) (tick s1)) cost)
    (hend : ∀ s, Inv T s → s.core.ptrs x ≤ s.core.ptrs y) (s : MState) (h0 : Inv 0 s) :
    Runs (.loop x y b) s (fun s' => ∃ sT, Inv T sT ∧ s' = tick sT) (T * (cost + 2) + 1) := by
  obtain ⟨sT, m, hT, he, hm⟩ := loop_rule2 Inv T cost (fun j hj s hs => by
    obtain ⟨hc, s1, m, he, hm, hi⟩ := hstep j hj s hs
    exact ⟨hc, s1, m, he, hm, hi⟩) hend s h0
  exact ⟨tick sT, m, he, hm, sT, hT, rfl⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma FrP.mono {s t : MState} {S S' : Set ℕ} (h : FrP s t S) (hS : S ⊆ S') : FrP s t S' :=
  ⟨h.intMem, h.mem, h.regs, fun q hq => h.ptrs q (fun h' => hq (hS h')), h.output, h.durations⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma pauliMatrix_zero : pauliMatrix (0 : Pauli n) = 1 := by
  rw [pauliMatrix_eq_tens]
  simp only [Pi.zero_apply, onePauli_zero]
  ext x y
  simp only [tens, Matrix.one_apply]
  rw [Finset.prod_boole]
  simp [funext_iff]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma ntr_pauli_eq' (Q R : Pauli n) : ntr (pauliMatrix Q * pauliMatrix R) = if Q = R then 1 else 0 := by
  rw [pauliMatrix_eq_tens, pauliMatrix_eq_tens, tens_mul, ntr_tens]
  simp only [trace_onePauli_mul]
  by_cases h : Q = R
  · rw [if_pos h]; subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, Q i ≠ R i := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_neg hi]; simp)
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma PB.mono {X : Op (Qubits n)} {m m' : ℕ} {B B' : ℝ} (h : PB X m B) (hm : m ≤ m') (hB : B ≤ B') :
    PB X m' B' := by
  obtain ⟨c, hX, hb, hs⟩ := h
  exact ⟨c, hX, hb.trans hB, fun R hR => (hs R hR).trans hm⟩
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
theorem taylor_tail (f : ℂ → ℂ) (R M : ℝ) (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 R))
    (hM : ∀ w ∈ Metric.sphere (0 : ℂ) R, ‖f w‖ ≤ M) (s : ℂ) (hs : ‖s‖ < R) (m : ℕ) :
    ‖f s - ∑ j ∈ Finset.range m, ((j.factorial : ℂ))⁻¹ * iteratedDeriv j f 0 * s ^ j‖ ≤
      M * (‖s‖ / R) ^ m / (1 - ‖s‖ / R) := by
  have hball : DifferentiableOn ℂ f (Metric.ball 0 R) := hf.mono Metric.ball_subset_closedBall
  have hcl : DiffContOnCl ℂ f (Metric.ball (0 : ℂ) R) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hR.ne']; exact hf
  have hsb : s ∈ Metric.ball (0 : ℂ) R := by simpa using hs
  have h1 := Complex.hasSum_taylorSeries_on_ball hball hsb
  set a : ℕ → ℂ := fun j => ((j.factorial : ℂ))⁻¹ * iteratedDeriv j f 0 * s ^ j with ha
  have h2 : HasSum a (f s) := by
    have e : a = fun j => ((j.factorial : ℂ))⁻¹ • (s - 0) ^ j • iteratedDeriv j f 0 := by
      funext j; simp only [ha, sub_zero, smul_eq_mul]; ring
    rw [e]; exact h1
  have h3 := (hasSum_nat_add_iff' m).2 h2
  set q : ℝ := ‖s‖ / R with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by rw [hq, div_lt_one hR]; exact hs
  have hM0 : 0 ≤ M := by
    have hw : ((R : ℂ)) ∈ Metric.sphere (0 : ℂ) R := by
      simp [abs_of_pos hR]
    exact (norm_nonneg _).trans (hM _ hw)
  have hg : HasSum (fun j : ℕ => M * q ^ m * q ^ j) (M * q ^ m * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one hq0 hq1).mul_left _
  have hb : ∀ j : ℕ, ‖a (j + m)‖ ≤ M * q ^ m * q ^ j := by
    intro j
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (j + m) hR hcl hM
    simp only [ha, norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
    have hfac : (0 : ℝ) < ((j + m).factorial : ℝ) := by positivity
    calc ((j + m).factorial : ℝ)⁻¹ * ‖iteratedDeriv (j + m) f 0‖ * ‖s‖ ^ (j + m)
        ≤ ((j + m).factorial : ℝ)⁻¹ * (((j + m).factorial : ℝ) * M / R ^ (j + m)) * ‖s‖ ^ (j + m) := by
          gcongr
      _ = M * q ^ m * q ^ j := by
          rw [hq, div_pow, div_pow, pow_add, pow_add]; field_simp
  have := h3.norm_le_of_bounded hg hb
  rw [div_eq_mul_inv]
  exact this
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
lemma qcoef_eq (nc zc : ℕ → ℂ) (j : ℕ) :
    qcoef nc zc j = nc j - ∑ i ∈ Finset.range j, qcoef nc zc i * zc (j - i) := by
  rw [qcoef, Finset.sum_range (fun i => qcoef nc zc i * zc (j - i))]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
lemma qcoef_unique (nc zc a : ℕ → ℂ) (hz : zc 0 = 1)
    (h : ∀ j, nc j = ∑ i ∈ Finset.range (j + 1), a i * zc (j - i)) : ∀ j, a j = qcoef nc zc j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rw [qcoef_eq, h j, Finset.sum_range_succ, Nat.sub_self, hz, mul_one]
    have : ∑ i ∈ Finset.range j, qcoef nc zc i * zc (j - i) = ∑ i ∈ Finset.range j, a i * zc (j - i) :=
      Finset.sum_congr rfl fun i hi => by rw [ih i (Finset.mem_range.1 hi)]
    rw [this]; ring
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
theorem quot_coef (N Z : ℂ → ℂ) (hN : ContDiff ℂ ⊤ N) (hZ : ContDiff ℂ ⊤ Z) (hZ0 : Z 0 = 1) (j : ℕ) :
    ((j.factorial : ℂ))⁻¹ * iteratedDeriv j (fun w => N w / Z w) 0 =
      qcoef (fun i => ((i.factorial : ℂ))⁻¹ * iteratedDeriv i N 0)
        (fun i => ((i.factorial : ℂ))⁻¹ * iteratedDeriv i Z 0) j := by
  set f : ℂ → ℂ := fun w => N w / Z w with hf
  refine qcoef_unique _ _ (fun i => ((i.factorial : ℂ))⁻¹ * iteratedDeriv i f 0) (by simp [hZ0]) ?_ j
  intro j
  have hev : N =ᶠ[nhds 0] (f * Z) := by
    have hc : ∀ᶠ w in nhds (0 : ℂ), Z w ≠ 0 :=
      hZ.continuous.continuousAt.eventually_ne (by rw [hZ0]; exact one_ne_zero)
    filter_upwards [hc] with w hw
    simp only [hf, Pi.mul_apply]; field_simp
  have hfc : ContDiffAt ℂ (j : WithTop ℕ∞) f 0 := by
    have := (hN.contDiffAt (x := 0)).div (hZ.contDiffAt (x := 0)) (by rw [hZ0]; exact one_ne_zero)
    exact this.of_le le_top
  have hZc : ContDiffAt ℂ (j : WithTop ℕ∞) Z 0 := (hZ.contDiffAt).of_le le_top
  rw [hev.iteratedDeriv_eq, iteratedDeriv_mul hfc hZc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [Nat.cast_choose ℂ hij]
  have h1 : ((i.factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h2 : (((j - i).factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h3 : ((j.factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  field_simp
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma ntr_pauliMatrix (R : Pauli n) : ntr (pauliMatrix R) = if R = 0 then 1 else 0 := by
  have := ntr_pauli_eq' R 0
  rwa [pauliMatrix_zero, mul_one] at this
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma ntr_one' : ntr (1 : Op (Qubits n)) = 1 := by
  rw [← pauliMatrix_zero, ntr_pauliMatrix, if_pos rfl]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma m1 (k : ℕ) : (t1 k).length = PRE18a.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma m2 (k : ℕ) : (t2 k).length = 1 := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (Q : ι → Pauli n)
lemma Aop_affine (c0 c1 : ι → ℂ) (w : ℂ) (S : Finset ι) :
    Aop Q (fun i => c0 i + w * c1 i) S = Aop Q c0 S + w • Aop Q c1 S := by
  unfold Aop
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_smul, mul_smul]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (Q : ι → Pauli n)
lemma Aop_scale (c : ι → ℂ) (w : ℂ) (S : Finset ι) :
    Aop Q (fun i => w * c i) S = w • Aop Q c S := by
  have := Aop_affine Q 0 c w S
  simp only [Pi.zero_apply, zero_add] at this
  rw [this]; unfold Aop; simp
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (Q : ι → Pauli n)
lemma ntrX_differentiable (X B C : Op (Qubits n)) :
    Differentiable ℂ (fun w : ℂ => ntr (X * NormedSpace.exp (B + w • C))) := by
  let _ : NormedRing (Op (Qubits n)) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Op (Qubits n)) := Matrix.linftyOpNormedAlgebra
  let Lc := LinearMap.toContinuousLinearMap (ntrL X)
  intro w
  have h1 : DifferentiableAt ℂ (fun w : ℂ => B + w • C) w := by fun_prop
  have h2 : DifferentiableAt ℂ NormedSpace.exp (B + w • C) :=
    (NormedSpace.exp_analytic (𝕂 := ℂ) (B + w • C)).differentiableAt
  exact Lc.differentiableAt.comp w (h2.comp w h1)
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (Q : ι → Pauli n)
lemma Zf_affine_differentiable (c0 c1 : ι → ℂ) (X : Op (Qubits n)) (S : Finset ι) :
    Differentiable ℂ (fun w : ℂ => Zf Q (fun i => c0 i + w * c1 i) X S) := by
  unfold Zf
  simp_rw [Aop_affine]
  exact ntrX_differentiable X _ _
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (Q : ι → Pauli n)
lemma iteratedDeriv_ntr_exp (X A : Op (Qubits n)) (j : ℕ) :
    iteratedDeriv j (fun w : ℂ => ntr (X * NormedSpace.exp (w • A))) =
      fun w => ntr (X * A ^ j * NormedSpace.exp (w • A)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext w
    let _ : NormedRing (Op (Qubits n)) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℂ (Op (Qubits n)) := Matrix.linftyOpNormedAlgebra
    let Lc := LinearMap.toContinuousLinearMap (ntrL (X * A ^ j))
    have h := (hasDerivAt_exp_smul_const' (𝕂 := ℂ) A w)
    have h2 : HasDerivAt (fun u : ℂ => Lc (NormedSpace.exp (u • A))) (Lc (A * NormedSpace.exp (w • A))) w :=
      Lc.hasFDerivAt.comp_hasDerivAt w h
    have e : (fun w : ℂ => ntr (X * A ^ j * NormedSpace.exp (w • A))) =
        (fun w => Lc (NormedSpace.exp (w • A))) := rfl
    rw [e, h2.deriv]
    show ntr (X * A ^ j * (A * NormedSpace.exp (w • A))) = _
    rw [pow_succ]; simp only [mul_assoc]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (Q : ι → Pauli n)
lemma iteratedDeriv_Zf_scale (c : ι → ℂ) (X : Op (Qubits n)) (S : Finset ι) (j : ℕ) :
    iteratedDeriv j (fun w : ℂ => Zf Q (fun i => w * c i) X S) 0 = ntr (X * Aop Q c S ^ j) := by
  unfold Zf
  simp_rw [Aop_scale]
  rw [iteratedDeriv_ntr_exp]
  simp [NormedSpace.exp_zero]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
lemma Zf_line_contDiff (Q : ι → Pauli n) (z : ι → ℂ) (X : Op (Qubits n)) (S : Finset ι) :
    ContDiff ℂ ⊤ (fun w : ℂ => Zf Q (fun i => w * z i) X S) := by
  have h := Zf_affine_differentiable Q 0 z X S
  simp only [Pi.zero_apply, zero_add] at h
  exact h.contDiff
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
lemma Zf_line_zero (Q : ι → Pauli n) (z : ι → ℂ) (X : Op (Qubits n)) (S : Finset ι) :
    Zf Q (fun i => (0 : ℂ) * z i) X S = ntr X := by
  unfold Zf Aop; simp [NormedSpace.exp_zero]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
theorem trunc_bound (P : Pauli n) (hP : P ≠ 0) (Q : ι → Pauli n) (z : ι → ℂ) (S : Finset ι) (Δ : ℕ)
    (hdeg : ∀ o ∈ insert none (S.map Function.Embedding.some),
      (((insert none (S.map Function.Embedding.some)).filter (ovl (Qo P Q) o)).erase o).card ≤ Δ)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ : (Real.exp ρ - 1) * Real.exp 2 * ((Δ : ℝ) + 2) ≤ 1)
    (R : ℝ) (hR : 1 < R) (hz : ∀ i ∈ S, R * ‖z i‖ ≤ ρ) (m : ℕ) :
    ‖Eline P Q z S 1 - ∑ j ∈ Finset.range m, acoef P Q z S j‖ ≤
      Real.exp 4 * ((Δ : ℝ) + 1) * (Real.exp ρ - 1) * (1 / R) ^ m / (1 - 1 / R) := by
  have hR0 : 0 < R := by linarith
  have hgb : ∀ w : ℂ, ‖w‖ ≤ R → Zf Q (fun i => w * z i) 1 S ≠ 0 ∧
      ‖Eline P Q z S w‖ ≤ Real.exp 4 * ((Δ : ℝ) + 1) * (Real.exp ρ - 1) := by
    intro w hw
    have := gibbs_bounds P hP Q (fun i => w * z i) S Δ hdeg ρ hρ0 (fun i hi => by
      rw [norm_mul]; exact le_trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _)) (hz i hi)) hρ
    have e : Zf Q (fun i => w * z i) (1 : Op (Qubits n)) S = Zf Q (fun i => w * z i) 1 S := rfl
    exact ⟨this.1, this.2⟩
  have hdiff : DifferentiableOn ℂ (Eline P Q z S) (Metric.closedBall 0 R) := by
    intro w hw
    have hw' : ‖w‖ ≤ R := by simpa using hw
    have h1 := (Zf_line_contDiff Q z (pauliMatrix P) S).differentiable (by simp) w
    have h2 := (Zf_line_contDiff Q z 1 S).differentiable (by simp) w
    exact (h1.div h2 (hgb w hw').1).differentiableWithinAt
  have ht := taylor_tail (Eline P Q z S) R _ hR0 hdiff
    (fun w hw => (hgb w (by simp at hw; rw [hw])).2) 1 (by simpa using hR) m
  have e1 : ∀ j ∈ Finset.range m, ((j.factorial : ℂ))⁻¹ * iteratedDeriv j (Eline P Q z S) 0 * 1 ^ j =
      acoef P Q z S j := fun j _ => by rw [one_pow, mul_one]; rfl
  rw [Finset.sum_congr rfl e1] at ht
  simp only [norm_one] at ht
  calc _ ≤ _ := ht
    _ = _ := by ring
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
lemma Eline_one (P : Pauli n) (Q : ι → Pauli n) (u : ι → ℂ) (S : Finset ι) :
    Eline P Q u S 1 = Egb P Q u S := by
  unfold Eline Egb; simp only [one_mul]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
lemma acoef_eq (P : Pauli n) (Q : ι → Pauli n) (u : ι → ℂ) (S : Finset ι) (j : ℕ) :
    acoef P Q u S j = qcoef (fun i => ((i.factorial : ℂ))⁻¹ * ntr (pauliMatrix P * Aop Q u S ^ i))
      (fun i => ((i.factorial : ℂ))⁻¹ * ntr (1 * Aop Q u S ^ i)) j := by
  unfold acoef Eline
  rw [quot_coef _ _ (Zf_line_contDiff Q u _ S) (Zf_line_contDiff Q u _ S)
    (by rw [Zf_line_zero, ntr_one'])]
  congr 1
  · funext i; rw [iteratedDeriv_Zf_scale]
  · funext i; rw [iteratedDeriv_Zf_scale]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
lemma acoef_zero (P : Pauli n) (hP : P ≠ 0) (Q : ι → Pauli n) (u : ι → ℂ) (S : Finset ι) :
    acoef P Q u S 0 = 0 := by
  rw [acoef_eq, qcoef_eq]; simp [ntr_pauliMatrix, hP]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
lemma acoef_one (P : Pauli n) (hP : P ≠ 0) (Q : ι → Pauli n) (u : ι → ℂ) (S : Finset ι) :
    acoef P Q u S 1 = linP P Q u S := by
  rw [acoef_eq, qcoef_eq]
  simp only [Finset.range_one, Finset.sum_singleton]
  rw [qcoef_eq]; simp [ntr_pauliMatrix, hP, linP]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
theorem second_order (P : Pauli n) (hP : P ≠ 0) (Q : ι → Pauli n) (u : ι → ℂ) (S : Finset ι) (Δ : ℕ)
    (hdeg : ∀ o ∈ insert none (S.map Function.Embedding.some),
      (((insert none (S.map Function.Embedding.some)).filter (ovl (Qo P Q) o)).erase o).card ≤ Δ)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ : (Real.exp ρ - 1) * Real.exp 2 * ((Δ : ℝ) + 2) ≤ 1)
    (R : ℝ) (hR : 1 < R) (hu : ∀ i ∈ S, R * ‖u i‖ ≤ ρ) :
    ‖Egb P Q u S - linP P Q u S‖ ≤
      Real.exp 4 * ((Δ : ℝ) + 1) * (Real.exp ρ - 1) * (1 / R) ^ 2 / (1 - 1 / R) := by
  have h := trunc_bound P hP Q u S Δ hdeg ρ hρ0 hρ R hR hu 2
  rw [Finset.sum_range_succ, Finset.sum_range_one, acoef_zero P hP, acoef_one P hP, zero_add,
    Eline_one] at h
  exact h
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
lemma Aop_add_smul (Q : ι → Pauli n) (z e : ι → ℂ) (t : ℂ) (S : Finset ι) :
    Aop Q (fun i => z i + t * e i) S = Aop Q z S + t • Aop Q e S := Aop_affine Q z e t S
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
lemma Aop_congr (Q : ι → Pauli n) (z z' : ι → ℂ) (S : Finset ι) (h : ∀ i ∈ S, z i = z' i) :
    Aop Q z S = Aop Q z' S := by
  unfold Aop; exact Finset.sum_congr rfl fun i hi => by rw [h i hi]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
theorem lip_bound (P : Pauli n) (hP : P ≠ 0) (Q : ι → Pauli n) (S : Finset ι) (Δ : ℕ)
    (hdeg : ∀ o ∈ insert none (S.map Function.Embedding.some),
      (((insert none (S.map Function.Embedding.some)).filter (ovl (Qo P Q) o)).erase o).card ≤ Δ)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ : (Real.exp ρ - 1) * Real.exp 2 * ((Δ : ℝ) + 2) ≤ 1)
    (Z0 : ℝ) (hZ0 : 0 < Z0) (hR : 1 < ρ / (5 * Z0)) (z z' : ι → ℂ)
    (hz : ∀ i ∈ S, ‖z i‖ ≤ Z0) (hz' : ∀ i ∈ S, ‖z' i‖ ≤ Z0) (L : ℝ) (hL0 : 0 ≤ L)
    (hL : ∀ i ∈ S, ‖z' i - z i‖ ≤ L) :
    ‖(Egb P Q z' S - linP P Q z' S) - (Egb P Q z S - linP P Q z S)‖ ≤
      Real.exp 4 * ((Δ : ℝ) + 1) * (Real.exp ρ - 1) * (1 / (ρ / (5 * Z0))) ^ 2 /
        (1 - 1 / (ρ / (5 * Z0))) * (L / (2 * Z0)) := by
  set Rs := ρ / (5 * Z0) with hRs
  set Mb := Real.exp 4 * ((Δ : ℝ) + 1) * (Real.exp ρ - 1) * (1 / Rs) ^ 2 / (1 - 1 / Rs) with hMb
  have hRs0 : 0 < Rs := by linarith
  have hMb0 : 0 ≤ Mb := by
    have h1 : 0 ≤ Real.exp ρ - 1 := by linarith [Real.add_one_le_exp ρ]
    have h2 : 0 < 1 - 1 / Rs := by rw [sub_pos, div_lt_one hRs0]; exact hR
    rw [hMb]; positivity
  have h5 : 5 * Z0 * Rs = ρ := by rw [hRs]; field_simp
  rcases eq_or_lt_of_le hL0 with hL0' | hLpos
  · have heq : ∀ i ∈ S, z' i = z i := fun i hi => by
      have := hL i hi; rw [← hL0'] at this
      exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
    have e1 : Egb P Q z' S = Egb P Q z S := by unfold Egb Zf; rw [Aop_congr Q z' z S heq]
    have e2 : linP P Q z' S = linP P Q z S := by unfold linP; rw [Aop_congr Q z' z S heq]
    rw [e1, e2, sub_self, norm_zero, ← hL0']; simp
  set L' := min L (2 * Z0) with hL'
  have hL'0 : 0 < L' := lt_min hLpos (by linarith)
  have hL'2 : L' ≤ 2 * Z0 := min_le_right _ _
  have hL'L : L' ≤ L := min_le_left _ _
  have hcoord : ∀ i ∈ S, ‖z' i - z i‖ ≤ L' := fun i hi =>
    le_min (hL i hi) (by have := norm_sub_le (z' i) (z i); linarith [hz i hi, hz' i hi])
  set e : ι → ℂ := fun i => z' i - z i with he
  set r : ℝ := 4 * Z0 / L' with hr
  have hr2 : 2 ≤ r := by rw [hr, le_div_iff₀ hL'0]; linarith
  have hr0 : 0 < r := by linarith
  set h : ℂ → ℂ := fun t => Egb P Q (fun i => z i + t * e i) S - linP P Q (fun i => z i + t * e i) S
    with hh
  have hcpl : ∀ t : ℂ, ‖t‖ ≤ r → ∀ i ∈ S, ‖z i + t * e i‖ ≤ 5 * Z0 := by
    intro t ht i hi
    calc ‖z i + t * e i‖ ≤ ‖z i‖ + ‖t‖ * ‖e i‖ := by rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ Z0 + r * L' := by gcongr; exact hz i hi; exact hcoord i hi
      _ = 5 * Z0 := by rw [hr]; field_simp; ring
  have hnz : ∀ t : ℂ, ‖t‖ ≤ r → Zf Q (fun i => z i + t * e i) 1 S ≠ 0 := by
    intro t ht
    refine (gibbs_bounds P hP Q _ S Δ hdeg ρ hρ0 (fun i hi => ?_) hρ).1
    have := hcpl t ht i hi
    have : 5 * Z0 ≤ ρ := by nlinarith
    linarith
  have hdiff : DifferentiableOn ℂ h (Metric.closedBall 0 r) := by
    intro t ht
    have ht' : ‖t‖ ≤ r := by simpa using ht
    have h1 := Zf_affine_differentiable Q z e (pauliMatrix P) S t
    have h2 := Zf_affine_differentiable Q z e 1 S t
    have h3 : DifferentiableAt ℂ (fun t : ℂ => linP P Q (fun i => z i + t * e i) S) t := by
      have : (fun t : ℂ => linP P Q (fun i => z i + t * e i) S) =
          fun t => linP P Q z S + t * linP P Q e S := by
        funext t; unfold linP; rw [Aop_add_smul, mul_add, mul_smul_comm, ntr_add, ntr_smul]
      rw [this]; fun_prop
    exact ((h1.div h2 (hnz t ht')).sub h3).differentiableWithinAt
  have hbd : ∀ t ∈ Metric.sphere (0 : ℂ) r, ‖h t‖ ≤ Mb := by
    intro t ht
    have ht' : ‖t‖ ≤ r := by simp at ht; rw [ht]
    refine second_order P hP Q _ S Δ hdeg ρ hρ0 hρ Rs hR (fun i hi => ?_)
    have := hcpl t ht' i hi
    calc Rs * ‖z i + t * e i‖ ≤ Rs * (5 * Z0) := by gcongr
      _ = ρ := by linarith
  have htt := taylor_tail h r Mb hr0 hdiff hbd 1 (by simp; linarith) 1
  simp only [Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, inv_one,
    iteratedDeriv_zero, one_mul, pow_zero, mul_one, norm_one, one_pow] at htt
  have e1 : h 1 = Egb P Q z' S - linP P Q z' S := by
    simp only [hh, he, one_mul, add_sub_cancel]
  have e0 : h 0 = Egb P Q z S - linP P Q z S := by
    simp only [hh, zero_mul, add_zero]
  rw [e1, e0] at htt
  rw [pow_one] at htt
  refine htt.trans ?_
  have hq : 1 / r ≤ 1 / 2 := by gcongr
  have hq0 : 0 < 1 - 1 / r := by linarith
  calc Mb * (1 / r) / (1 - 1 / r) ≤ Mb * (1 / r) / (1 / 2) := by
        gcongr; linarith
    _ = Mb * (L' / (2 * Z0)) := by rw [hr]; field_simp; ring
    _ ≤ Mb * (L / (2 * Z0)) := by gcongr
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.zero (j : ℕ) : WordRep (ι := ι) j (fun _ => 0) := ⟨fun _ => 0, fun _ => by simp⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.add {j : ℕ} {F G : Finset ι → ℂ} (hF : WordRep j F) (hG : WordRep j G) :
    WordRep j (fun Y => F Y + G Y) := by
  obtain ⟨c, hc⟩ := hF; obtain ⟨d, hd⟩ := hG
  exact ⟨fun w => c w + d w, fun Y => by beta_reduce; rw [hc, hd, Finset.sum_add_distrib]⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.neg {j : ℕ} {F : Finset ι → ℂ} (hF : WordRep j F) : WordRep j (fun Y => -F Y) := by
  obtain ⟨c, hc⟩ := hF
  exact ⟨fun w => -c w, fun Y => by beta_reduce; rw [hc, Finset.sum_neg_distrib]⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.sub {j : ℕ} {F G : Finset ι → ℂ} (hF : WordRep j F) (hG : WordRep j G) :
    WordRep j (fun Y => F Y - G Y) := by
  have := hF.add hG.neg; simpa [sub_eq_add_neg] using this
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.mul {i j : ℕ} {F G : Finset ι → ℂ} (hF : WordRep i F) (hG : WordRep j G) :
    WordRep (i + j) (fun Y => F Y * G Y) := by
  obtain ⟨c, hc⟩ := hF; obtain ⟨d, hd⟩ := hG
  refine ⟨fun w => c (fun l => w (Fin.castAdd j l)) * d (fun l => w (Fin.natAdd i l)), fun Y => ?_⟩
  beta_reduce
  rw [hc, hd, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij' (fun p _ => Fin.append p.1 p.2)
    (fun w _ => ((fun l => w (Fin.castAdd j l)), (fun l => w (Fin.natAdd i l)))) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
    intro l
    refine Fin.addCases (fun a => ?_) (fun b => ?_) l
    · rw [Fin.append_left]; exact hp.1 a
    · rw [Fin.append_right]; exact hp.2 b
  · intro w hw
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hw ⊢
    exact ⟨fun l => hw _, fun l => hw _⟩
  · intro p _
    ext l <;> simp
  · intro w _
    exact Fin.append_castAdd_natAdd
  · intro p _
    simp
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (T : Finset V) (root : V)
  (b : ℕ)
variable {adj T root b}
@[simp] lemma toFinset_snoc (l : List V) (f : V) : (l ++ [f]).toFinset = insert f l.toFinset := by
  ext x; simp [or_comm]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ)
lemma recOf_mem (rA : ℤ) (S : List ℤ) (f : ℤ) (hf : f ∈ insert (0 : ℤ) S.toFinset) : recOf rA f ∈ rA :: S := by
  unfold recOf
  split_ifs with h
  · exact List.mem_cons_self
  · rcases Finset.mem_insert.1 hf with h' | h'
    · exact absurd h' h
    · exact List.mem_cons_of_mem _ (List.mem_toFinset.1 h')
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ)
lemma sitesL_length (im : ℤ → ℤ) (q : ℤ) : (sitesL im q).length = (im q).toNat := by
  simp [sitesL]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ)
lemma siteEnt_length (im : ℤ → ℤ) (SC SB x : ℤ) : (siteEnt im SC SB x).length = (im (SC + x)).toNat := by
  simp [siteEnt]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ)
lemma deg_adjZ {n : ℕ} (im : ℤ → ℤ) (k d : ℕ) (rA SC SB : ℤ) (S : List ℤ) (hS0 : ∀ q ∈ S, 0 < q)
    (hrecK : ∀ q ∈ rA :: S, 0 ≤ im q ∧ im q ≤ k)
    (hsite : ∀ q ∈ rA :: S, ∀ x ∈ sitesL im q, 0 ≤ x ∧ x < n)
    (hidx : ∀ x : ℤ, 0 ≤ x → x < n → ∀ t, t ∈ siteEnt im SC SB x ↔ t ∈ S ∧ x ∈ sitesL im t)
    (hcnt : ∀ x : ℤ, 0 ≤ x → x < n → 0 ≤ im (SC + x) ∧ im (SC + x) ≤ d) :
    ∀ i ∈ insert (0 : ℤ) S.toFinset,
      (((insert (0 : ℤ) S.toFinset).filter (adjZ im rA i)).erase i).card ≤ k * d + 1 := by
  intro i hi
  have hri := recOf_mem rA S i hi
  set Ls := (sitesL im (recOf rA i)).flatMap (siteEnt im SC SB) with hLs
  have hsub : (((insert (0 : ℤ) S.toFinset).filter (adjZ im rA i)).erase i) ⊆ insert 0 Ls.toFinset := by
    intro j hj
    obtain ⟨_, hj⟩ := Finset.mem_erase.1 hj
    obtain ⟨hjT, s, hs1, hs2⟩ := Finset.mem_filter.1 hj
    rcases Finset.mem_insert.1 hjT with rfl | hjS
    · exact Finset.mem_insert_self _ _
    · have hjS' := List.mem_toFinset.1 hjS
      have hj0 : j ≠ 0 := (hS0 j hjS').ne'
      rw [recOf, if_neg hj0] at hs2
      obtain ⟨h0, hn⟩ := hsite _ hri s hs1
      exact Finset.mem_insert_of_mem
        (List.mem_toFinset.2 (List.mem_flatMap.2 ⟨s, hs1, (hidx s h0 hn j).2 ⟨hjS', hs2⟩⟩))
  have hlen : Ls.length ≤ k * d := by
    rw [hLs, List.length_flatMap]
    have h1 : ∀ x ∈ (sitesL im (recOf rA i)).map (fun x => (siteEnt im SC SB x).length), x ≤ d := by
      intro x hx
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
      obtain ⟨h0, hn⟩ := hsite _ hri s hs
      rw [siteEnt_length]
      have := hcnt s h0 hn
      omega
    have h2 := List.sum_le_card_nsmul _ d h1
    rw [List.length_map, sitesL_length, smul_eq_mul] at h2
    have h3 : (im (recOf rA i)).toNat ≤ k := by have := hrecK _ hri; omega
    calc _ ≤ (im (recOf rA i)).toNat * d := h2
      _ ≤ k * d := Nat.mul_le_mul_right _ h3
  calc _ ≤ (insert 0 Ls.toFinset).card := Finset.card_le_card hsub
    _ ≤ Ls.toFinset.card + 1 := Finset.card_insert_le _ _
    _ ≤ Ls.length + 1 := by have := List.toFinset_card_le Ls; omega
    _ ≤ k * d + 1 := by omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval Wt Tm recP)
variable {s0 : MState} {n k d m : ℕ} {rA SC SB LCb NLb W STK : ℤ} {β : ℝ} {S : List ℤ}
lemma DH.recK (H : DH s0 n k d m rA SC SB LCb NLb W STK β S) :
    ∀ q ∈ rA :: S, 0 ≤ s0.intMem q ∧ s0.intMem q ≤ k := fun q hq => by
  obtain ⟨⟨h1, h2, -, -⟩, -⟩ := H.hrec q hq; exact ⟨h1, h2⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval Wt Tm recP)
variable {s0 : MState} {n k d m : ℕ} {rA SC SB LCb NLb W STK : ℤ} {β : ℝ} {S : List ℤ}
lemma DH.deg (H : DH s0 n k d m rA SC SB LCb NLb W STK β S) :
    ∀ i ∈ insert (0 : ℤ) S.toFinset,
      (((insert (0 : ℤ) S.toFinset).filter (adjZ s0.intMem rA i)).erase i).card ≤ k * d + 1 :=
  deg_adjZ (n := n) s0.intMem k d rA SC SB S H.hS0 H.recK H.hsite H.hidx H.hcnt
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Supplement.H511
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement
variable {n k : ℕ}
open Classical in
theorem alg5_conv_loc (F : (HIdx n k → ℂ) → (HIdx n k → ℂ)) (lam : HIdx n k → ℂ) (C ε : ℝ)
    (hε : 0 < ε) (hC0 : 0 ≤ C) (hC : C < 1 / 20)
    (hinf : ∀ P, ‖lam P‖ ≤ 1) (hF0 : F lam = 0)
    (hlin : ∀ x : HIdx n k → ℂ, (∀ Q, ‖x Q‖ ≤ 2 * ‖lam Q‖) → ∀ P,
      ‖F x P - (x P - lam P)‖ ≤ C * ‖x - lam‖)
    (Fhat : ℕ → (HIdx n k → ℂ) → (HIdx n k → ℂ))
    (hFhat : ∀ j < ⌈Real.logb 2 (1 / ε)⌉₊, (∀ Q, ‖alg5Iter Fhat j Q‖ ≤ 2 * ‖lam Q‖) →
      ‖F (alg5Iter Fhat j) - Fhat j (alg5Iter Fhat j)‖ ≤ ε / 20) :
    ‖alg5Iter Fhat ⌈Real.logb 2 (1 / ε)⌉₊ - lam‖ ≤ ε := by
  set T := ⌈Real.logb 2 (1 / ε)⌉₊ with hT
  have hεj : ∀ j < T, ε ≤ 1 / 2 ^ j := by
    intro j hj
    have h1 : (j : ℝ) < Real.logb 2 (1 / ε) := Nat.lt_ceil.1 hj
    have h2 : (2 : ℝ) ^ (j : ℝ) < 2 ^ Real.logb 2 (1 / ε) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h1
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast] at h2
    rw [le_div_iff₀ (by positivity)]
    have := (lt_div_iff₀ hε).1 h2
    linarith
  have inv : ∀ j ≤ T, ‖alg5Iter Fhat j - lam‖ ≤ 1 / 2 ^ j ∧
      ∀ P, ‖alg5Iter Fhat j P‖ ≤ 2 * ‖lam P‖ := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [alg5Iter, zero_sub, norm_neg, pow_zero, div_one, Pi.zero_apply, norm_zero]
      refine ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 hinf, fun P => by positivity⟩
    | succ j ih =>
      intro hj
      obtain ⟨h1, h2⟩ := ih (by omega)
      set x := alg5Iter Fhat j with hx
      have hlin := hlin x h2
      have hest := hFhat j (by omega) h2
      have hεj' := hεj j (by omega)
      set e : ℝ := 1 / 2 ^ j with he
      have hepos : 0 < e := by positivity
      have hy : ∀ P, ‖(x - Fhat j x) P - lam P‖ ≤ e / 10 := by
        intro P
        have hP1 := hlin P
        have hP2 : ‖F x P - Fhat j x P‖ ≤ ε / 20 := (norm_le_pi_norm (F x - Fhat j x) P).trans hest
        have : (x - Fhat j x) P - lam P = -(F x P - (x P - lam P)) + (F x P - Fhat j x P) := by
          simp only [Pi.sub_apply]; ring
        rw [this]
        refine (norm_add_le _ _).trans ?_
        rw [norm_neg]
        have : C * ‖x - lam‖ ≤ C * e := mul_le_mul_of_nonneg_left h1 hC0
        nlinarith
      have hy' : ∀ P, ‖x P - Fhat j x P - lam P‖ ≤ e / 10 := fun P => by simpa using hy P
      have hstep : alg5Iter Fhat (j + 1) = roundVec (e / 4) (x - Fhat j x) := by
        simp only [alg5Iter, hx, he]
      have he2 : 1 / (2 : ℝ) ^ (j + 1) = e / 2 := by rw [he, pow_succ]; field_simp
      rw [hstep, he2]
      constructor
      · apply (pi_norm_le_iff_of_nonneg (by positivity)).2
        intro P
        simp only [Pi.sub_apply, roundVec]
        split_ifs with hr
        · rw [zero_sub, norm_neg]
          have := norm_sub_norm_le (lam P) (x P - Fhat j x P)
          have h3 := hy' P
          rw [norm_sub_rev] at h3
          linarith
        · have := hy' P; linarith
      · intro P
        simp only [roundVec]
        split_ifs with hr
        · simp
        · push Not at hr
          have h3 := hy' P
          have hr' : e / 4 < ‖x P - Fhat j x P‖ := by simpa using hr
          have h4 := norm_sub_norm_le (x P - Fhat j x P) (lam P)
          show ‖x P - Fhat j x P‖ ≤ 2 * ‖lam P‖
          linarith
  have hfin := (inv T le_rfl).1
  refine hfin.trans ?_
  have h1 : Real.logb 2 (1 / ε) ≤ (T : ℝ) := Nat.le_ceil _
  have h2 : (2 : ℝ) ^ Real.logb 2 (1 / ε) ≤ 2 ^ (T : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
  rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast] at h2
  rw [div_le_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left h2 hε.le
  rw [mul_one_div_cancel hε.ne'] at this
  linarith
end LindbladStructLearn.Supplement.H511
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513 LindbladStructLearn.Supplement
variable {n k : ℕ}
lemma norm_zc (β : ℝ) (hβ : 0 ≤ β) (x : HIdx n k → ℂ) (Q : HIdx n k) : ‖zc β x Q‖ = β * ‖x Q‖ := by
  simp [zc, norm_mul, Complex.norm_real, abs_of_nonneg hβ]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513 LindbladStructLearn.Supplement
variable {n k : ℕ}
lemma card_through_le (lam : HIdx n k → ℂ) (d : ℕ) (hdeg : deg (hamVec lam) ≤ d) (i : Fin n) :
    ((Finset.univ.filter (fun Q : HIdx n k => lam Q ≠ 0)).filter (fun Q => i ∈ support Q.1)).card ≤ d := by
  classical
  have h1 : (Finset.univ.filter fun P : Pauli n × Pauli n =>
      P.1 ≠ 0 ∧ i ∈ pairSupport P ∧ hamVec lam P ≠ 0).card ≤ d := by
    refine le_trans ?_ hdeg
    unfold deg
    exact Finset.le_sup (f := fun i : Fin n => (Finset.univ.filter fun P : Pauli n × Pauli n =>
      P.1 ≠ 0 ∧ i ∈ pairSupport P ∧ hamVec lam P ≠ 0).card) (Finset.mem_univ i)
  refine le_trans (Finset.card_le_card_of_injOn (fun Q => (Q.1, (0 : Pauli n))) ?_ ?_) h1
  · intro Q hQ
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hQ ⊢
    refine ⟨Q.2.1, ?_, ?_⟩
    · simp [pairSupport, hQ.2]
    · unfold hamVec
      rw [dif_pos ⟨rfl, Q.2.1, Q.2.2⟩]
      exact hQ.1
  · intro a _ b _ h
    exact Subtype.ext (congrArg Prod.fst h)
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513 LindbladStructLearn.Supplement
variable {n k : ℕ}
lemma hdeg18 (hk : 1 ≤ k) (lam : HIdx n k → ℂ) (d : ℕ) (hdeg : deg (hamVec lam) ≤ d) (P : HIdx n k)
    (S : Finset (HIdx n k)) (hS : ∀ Q ∈ S, lam Q ≠ 0) :
    ∀ o ∈ insert none (S.map Function.Embedding.some),
      (((insert none (S.map Function.Embedding.some)).filter (ovl (Qo P.1 Qh) o)).erase o).card ≤ k * d := by
  classical
  set A := Finset.univ.filter (fun Q : HIdx n k => lam Q ≠ 0) with hA
  have hSA : S ⊆ A := fun Q hQ => by simp [hA, hS Q hQ]
  
  have hthr : ∀ i : Fin n, (S.filter (fun Q => i ∈ support Q.1)).card ≤ d := fun i =>
    le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hSA)) (card_through_le lam d hdeg i)
  have hov : ∀ (R : Pauli n) (Q : HIdx n k), ¬ Disjoint (support R) (support Q.1) →
      ∃ i ∈ support R, i ∈ support Q.1 := fun R Q h => by
    rw [Finset.not_disjoint_iff] at h; exact h
  intro o ho
  rcases o with _ | Q0
  ·
    have hsub : ((insert none (S.map Function.Embedding.some)).filter (ovl (Qo P.1 Qh) none)).erase none ⊆
        ((support P.1).biUnion (fun i => S.filter (fun Q => i ∈ support Q.1))).map Function.Embedding.some := by
      intro o h
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_insert, Finset.mem_map,
        Function.Embedding.some_apply] at h
      obtain ⟨hne, hmem, hovl⟩ := h
      rcases hmem with rfl | ⟨Q, hQ, rfl⟩
      · exact absurd rfl hne
      · obtain ⟨i, hi1, hi2⟩ := hov P.1 Q hovl
        simp only [Finset.mem_map, Finset.mem_biUnion, Finset.mem_filter, Function.Embedding.some_apply,
          Option.some.injEq]
        exact ⟨Q, ⟨i, hi1, hQ, hi2⟩, rfl⟩
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_map]
    refine (Finset.card_biUnion_le).trans ?_
    calc ∑ i ∈ support P.1, (S.filter (fun Q => i ∈ support Q.1)).card ≤ ∑ _i ∈ support P.1, d :=
          Finset.sum_le_sum fun i _ => hthr i
      _ = (support P.1).card * d := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ k * d := Nat.mul_le_mul_right _ P.2.2
  ·
    have hQ0 : Q0 ∈ S := by
      simp only [Finset.mem_insert, Finset.mem_map, Function.Embedding.some_apply] at ho
      rcases ho with h | ⟨Q, hQ, h⟩
      · exact absurd h (by simp)
      · rw [← Option.some.inj h]; exact hQ
    have hsub : ((insert none (S.map Function.Embedding.some)).filter (ovl (Qo P.1 Qh) (some Q0))).erase (some Q0) ⊆
        insert none (((support Q0.1).biUnion
          (fun i => (S.filter (fun Q => i ∈ support Q.1)).erase Q0)).map Function.Embedding.some) := by
      intro o h
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_insert, Finset.mem_map,
        Function.Embedding.some_apply] at h
      obtain ⟨hne, hmem, hovl⟩ := h
      rcases hmem with rfl | ⟨Q, hQ, rfl⟩
      · exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem ?_
        have hQne : Q ≠ Q0 := fun h => hne (by rw [h])
        obtain ⟨i, hi1, hi2⟩ := hov Q0.1 Q hovl
        simp only [Finset.mem_map, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_filter,
          Function.Embedding.some_apply, Option.some.injEq]
        exact ⟨Q, ⟨i, hi1, hQne, hQ, hi2⟩, rfl⟩
    refine (Finset.card_le_card hsub).trans ?_
    refine (Finset.card_insert_le _ _).trans ?_
    rw [Finset.card_map]
    have hb : ((support Q0.1).biUnion (fun i => (S.filter (fun Q => i ∈ support Q.1)).erase Q0)).card ≤
        (support Q0.1).card * (d - 1) := by
      refine (Finset.card_biUnion_le).trans ?_
      calc ∑ i ∈ support Q0.1, ((S.filter (fun Q => i ∈ support Q.1)).erase Q0).card
          ≤ ∑ _i ∈ support Q0.1, (d - 1) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hm : Q0 ∈ S.filter (fun Q => i ∈ support Q.1) := Finset.mem_filter.2 ⟨hQ0, hi⟩
            rw [Finset.card_erase_of_mem hm]
            have := hthr i; omega
        _ = (support Q0.1).card * (d - 1) := by rw [Finset.sum_const, smul_eq_mul]
    have hc : (support Q0.1).card ≤ k := Q0.2.2
    have hc1 : 1 ≤ (support Q0.1).card := by
      rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero]
      intro h0; apply Q0.2.1; funext i
      by_contra hi
      have : i ∈ support Q0.1 := by simp only [support, Finset.mem_filter, Finset.mem_univ, true_and]; exact hi
      rw [h0] at this; simp at this
    have hd1 : 1 ≤ d := by
      obtain ⟨i, hi⟩ := Finset.card_pos.1 (by omega : 0 < (support Q0.1).card)
      have hm : Q0 ∈ S.filter (fun Q => i ∈ support Q.1) := Finset.mem_filter.2 ⟨hQ0, hi⟩
      have := Finset.card_pos.2 ⟨Q0, hm⟩
      have := hthr i; omega
    have h2 : (support Q0.1).card * (d - 1) ≤ k * (d - 1) := Nat.mul_le_mul_right _ hc
    have h3 : k * d = k * (d - 1) + k := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega]
      ring
    omega
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
lemma exp_sub_one_le (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) : Real.exp ρ - 1 ≤ ρ + ρ ^ 2 := by
  have := Real.abs_exp_sub_one_sub_id_le (x := ρ) (by rw [abs_of_nonneg h0]; exact h1)
  have := (abs_le.1 this).2
  linarith
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
lemma exp_two_le : Real.exp 2 ≤ 7.39 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [e]
  have h0 : 0 < Real.exp 1 := Real.exp_pos 1
  nlinarith
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
lemma rho18_ok (D : ℝ) (hD : 0 ≤ D) :
    (Real.exp (1 / (8 * (D + 2))) - 1) * Real.exp 2 * (D + 2) ≤ 1 := by
  set ρ := 1 / (8 * (D + 2)) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ 1 / 16 := by
    rw [hρ, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h1 := exp_sub_one_le ρ hρ0 (by linarith)
  have h2 : Real.exp ρ - 1 ≤ 17 / 16 * ρ := by nlinarith
  have h3 : ρ * (D + 2) = 1 / 8 := by rw [hρ]; field_simp
  have h4 := exp_two_le
  have h5 : 0 ≤ Real.exp ρ - 1 := by linarith [Real.add_one_le_exp ρ]
  have h6 : (Real.exp ρ - 1) * (D + 2) ≤ 17 / 16 * (1 / 8) := by
    rw [← h3]; nlinarith
  have h7 : 0 ≤ (Real.exp ρ - 1) * (D + 2) := by positivity
  calc (Real.exp ρ - 1) * Real.exp 2 * (D + 2) = ((Real.exp ρ - 1) * (D + 2)) * Real.exp 2 := by ring
    _ ≤ (17 / 16 * (1 / 8)) * 7.39 := mul_le_mul h6 h4 (Real.exp_pos 2).le (by norm_num)
    _ ≤ 1 := by norm_num
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
lemma Rt18_gt (D β : ℝ) (hD : 0 ≤ D) (hβ0 : 0 < β)
    (hβ : β ≤ 1 / (1000 * Real.exp 6 * (2 * D + 1) ^ 8)) : 1 < 1 / (8 * (D + 2)) / (2 * β) := by
  have hu : 1 ≤ 2 * D + 1 := by linarith
  have hu8 : 1 ≤ (2 * D + 1) ^ 8 := one_le_pow₀ hu
  have he6 : 1 ≤ Real.exp 6 := by rw [Real.one_le_exp_iff]; norm_num
  have hden : (2 * D + 1) * 1000 ≤ 1000 * Real.exp 6 * (2 * D + 1) ^ 8 := by
    have : 2 * D + 1 ≤ (2 * D + 1) ^ 8 := by
      calc 2 * D + 1 = (2 * D + 1) ^ 1 := (pow_one _).symm
        _ ≤ (2 * D + 1) ^ 8 := pow_le_pow_right₀ hu (by norm_num)
    nlinarith
  have hb : β * ((2 * D + 1) * 1000) ≤ 1 := by
    have h := (le_div_iff₀ (by positivity)).1 hβ
    nlinarith
  rw [lt_div_iff₀ (by positivity), one_mul, lt_div_iff₀ (by positivity)]
  nlinarith
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
set_option maxHeartbeats 1000000 in
lemma C18_lt (D β : ℝ) (hD : 1 ≤ D) (hβ0 : 0 < β)
    (hβ : β ≤ 1 / (1000 * Real.exp 6 * (2 * D + 1) ^ 8)) :
    1 < 1 / (8 * (D + 2)) / (5 * (2 * β)) ∧
    Real.exp 4 * (D + 1) * (Real.exp (1 / (8 * (D + 2))) - 1) * (1 / (1 / (8 * (D + 2)) / (5 * (2 * β)))) ^ 2 /
      (1 - 1 / (1 / (8 * (D + 2)) / (5 * (2 * β)))) / (4 * β) < 1 / 20 := by
  set u := 2 * D + 1 with hu
  set ρ := 1 / (8 * (D + 2)) with hρ
  have hu3 : 3 ≤ u := by linarith
  have hu8 : 0 < u ^ 8 := by positivity
  have he6 : Real.exp 6 = Real.exp 4 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
  have he2 : 1 ≤ Real.exp 2 := by rw [Real.one_le_exp_iff]; norm_num
  have he4 : 0 < Real.exp 4 := Real.exp_pos 4
  have hb : β * (1000 * Real.exp 6 * u ^ 8) ≤ 1 := by
    have h := (le_div_iff₀ (by positivity)).1 hβ; linarith
  have hinvR : 1 / (ρ / (5 * (2 * β))) = 80 * β * (D + 2) := by rw [hρ]; field_simp; ring
  
  have hD2u : D + 2 ≤ u := by linarith
  have hu7 : 81 ≤ u ^ 8 := by
    calc (81 : ℝ) = 3 ^ 4 := by norm_num
      _ ≤ u ^ 4 := pow_le_pow_left₀ (by norm_num) hu3 4
      _ ≤ u ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hu8u : u ≤ u ^ 8 := by
    calc u = u ^ 1 := (pow_one u).symm
      _ ≤ u ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hbu : β * (1000 * u) ≤ 1 := by
    have : β * (1000 * u) ≤ β * (1000 * Real.exp 6 * u ^ 8) := by
      apply mul_le_mul_of_nonneg_left _ hβ0.le
      have h6 : 1 ≤ Real.exp 6 := by rw [Real.one_le_exp_iff]; norm_num
      nlinarith
    linarith
  have hR1 : 80 * β * (D + 2) ≤ 1 / 2 := by nlinarith
  have hRpos : 0 < 80 * β * (D + 2) := by positivity
  have hX : ρ / (5 * (2 * β)) = 1 / (80 * β * (D + 2)) := by rw [← hinvR, one_div_one_div]
  refine ⟨?_, ?_⟩
  · rw [hX, lt_div_iff₀ hRpos]; linarith
  · rw [hinvR]
    set a := 80 * β * (D + 2) with ha
    have hρ0 : 0 ≤ ρ := by positivity
    have hρ1 : ρ ≤ 1 := by
      rw [hρ, div_le_one (by positivity)]; linarith
    have hρ2 : ρ ≤ 1 / 16 := by
      rw [hρ, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hex := exp_sub_one_le ρ hρ0 hρ1
    have hex2 : Real.exp ρ - 1 ≤ 2 * ρ := by nlinarith
    have hex0 : 0 ≤ Real.exp ρ - 1 := by linarith [Real.add_one_le_exp ρ]
    have hρD : 2 * ρ * (D + 2) = 1 / 4 := by rw [hρ]; field_simp; ring
    rw [div_div, div_lt_iff₀ (by nlinarith)]
    
    have hL : Real.exp 4 * (D + 1) * (Real.exp ρ - 1) * a ^ 2 ≤
        1600 * Real.exp 4 * ((D + 1) * (D + 2)) * β ^ 2 := by
      have h1 : Real.exp 4 * (D + 1) * (Real.exp ρ - 1) * a ^ 2 ≤ Real.exp 4 * (D + 1) * (2 * ρ) * a ^ 2 := by
        have : 0 ≤ Real.exp 4 * (D + 1) := by positivity
        have : 0 ≤ a ^ 2 := by positivity
        gcongr
      have h2 : Real.exp 4 * (D + 1) * (2 * ρ) * a ^ 2 =
          1600 * Real.exp 4 * ((D + 1) * (D + 2)) * β ^ 2 * (4 * (2 * ρ * (D + 2))) := by
        rw [ha]; ring
      rw [h2, hρD] at h1; norm_num at h1; linarith
    have hDD : (D + 1) * (D + 2) ≤ u ^ 2 := by nlinarith
    have hu6 : 729 ≤ u ^ 6 := by
      calc (729 : ℝ) = 3 ^ 6 := by norm_num
        _ ≤ u ^ 6 := pow_le_pow_left₀ (by norm_num) hu3 6
    
    have hk : 16000 * Real.exp 4 * u ^ 2 * β ≤ 16 / 729 := by
      have h1 : β * (1000 * Real.exp 4 * u ^ 8) ≤ 1 := by
        have : β * (1000 * Real.exp 4 * u ^ 8) ≤ β * (1000 * Real.exp 6 * u ^ 8) := by
          apply mul_le_mul_of_nonneg_left _ hβ0.le
          rw [he6]; nlinarith [mul_pos he4 hu8]
        linarith
      have h2 : u ^ 8 = u ^ 2 * u ^ 6 := by ring
      rw [h2] at h1
      have h3 : 0 ≤ 1000 * Real.exp 4 * u ^ 2 * β := by positivity
      nlinarith
    have hpos : 0 ≤ (D + 1) * (D + 2) := by positivity
    have hk2 : 16000 * Real.exp 4 * ((D + 1) * (D + 2)) * β ≤ 16 / 729 := by
      have : 16000 * Real.exp 4 * ((D + 1) * (D + 2)) * β ≤ 16000 * Real.exp 4 * u ^ 2 * β := by
        have : 0 ≤ 16000 * Real.exp 4 := by positivity
        gcongr
      linarith
    have hfin : 1600 * Real.exp 4 * ((D + 1) * (D + 2)) * β ^ 2 < 1 / 20 * ((1 - a) * (4 * β)) := by
      have e : 1600 * Real.exp 4 * ((D + 1) * (D + 2)) * β ^ 2 =
          (16000 * Real.exp 4 * ((D + 1) * (D + 2)) * β) * (β / 10) := by ring
      rw [e]
      have h1 : 1 / 20 * ((1 - a) * (4 * β)) ≥ β / 10 := by nlinarith
      have hb10 : 0 < β / 10 := by positivity
      calc (16000 * Real.exp 4 * ((D + 1) * (D + 2)) * β) * (β / 10) ≤ 16 / 729 * (β / 10) :=
            mul_le_mul_of_nonneg_right hk2 hb10.le
        _ < β / 10 := by linarith
        _ ≤ _ := h1
    linarith
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513 LindbladStructLearn.Supplement
variable {n k : ℕ}
lemma Aop_restrict {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : ι → Pauli n) (u : ι → ℂ) (S : Finset ι)
    (h : ∀ i ∉ S, u i = 0) : Aop Q u Finset.univ = Aop Q u S := by
  unfold Aop
  symm
  exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [h i hi, zero_smul])
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513 LindbladStructLearn.Supplement
variable {n k : ℕ}
lemma Egb_restrict {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Pauli n) (Q : ι → Pauli n) (u : ι → ℂ)
    (S : Finset ι) (h : ∀ i ∉ S, u i = 0) : Egb P Q u Finset.univ = Egb P Q u S := by
  unfold Egb Zf; rw [Aop_restrict Q u S h]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513 LindbladStructLearn.Supplement
variable {n k : ℕ}
lemma linP_eq (P : HIdx n k) (u : HIdx n k → ℂ) (S : Finset (HIdx n k)) (h : ∀ i ∉ S, u i = 0) :
    linP P.1 Qh u S = u P := by
  have e : linP P.1 Qh u S = ntrL (pauliMatrix P.1) (Aop Qh u S) := rfl
  rw [e]
  unfold Aop
  rw [map_sum]
  have e2 : ∀ i ∈ S, ntrL (pauliMatrix P.1) (u i • pauliMatrix (Qh i)) = if i = P then u P else 0 := by
    intro i _
    rw [map_smul]
    show u i * ntr (pauliMatrix P.1 * pauliMatrix i.1) = _
    rw [ntr_pauli_eq']
    by_cases hi : i = P
    · subst hi; simp
    · rw [if_neg hi, if_neg (fun h' => hi (Subtype.ext h'.symm)), mul_zero]
  rw [Finset.sum_congr rfl e2, Finset.sum_ite_eq']
  split_ifs with hP
  · rfl
  · exact (h P hP).symm
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513 LindbladStructLearn.Supplement
variable {n k : ℕ}
lemma vanish_of_dom (lam x : HIdx n k → ℂ) (hx : ∀ Q, ‖x Q‖ ≤ 2 * ‖lam Q‖) (Q : HIdx n k)
    (hQ : lam Q = 0) : x Q = 0 := by
  have := hx Q; rw [hQ, norm_zero, mul_zero] at this; exact norm_le_zero_iff.1 this
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513 LindbladStructLearn.Supplement
variable {n k : ℕ}
lemma hlin18 (hk : 1 ≤ k) (d : ℕ) (hd : 1 ≤ d) (β : ℝ) (hβ0 : 0 < β)
    (hβ : β ≤ 1 / (1000 * Real.exp 6 * (2 * ((k * d : ℕ) : ℝ) + 1) ^ 8))
    (lam : HIdx n k → ℂ) (hinf : ∀ P, ‖lam P‖ ≤ 1) (hdeg : deg (hamVec lam) ≤ d)
    (x : HIdx n k → ℂ) (hx : ∀ Q, ‖x Q‖ ≤ 2 * ‖lam Q‖) (P : HIdx n k) :
    ‖F18 β lam x P - (x P - lam P)‖ ≤
      Real.exp 4 * (((k * d : ℕ) : ℝ) + 1) * (Real.exp (1 / (8 * (((k * d : ℕ) : ℝ) + 2))) - 1) *
        (1 / (1 / (8 * (((k * d : ℕ) : ℝ) + 2)) / (5 * (2 * β)))) ^ 2 /
        (1 - 1 / (1 / (8 * (((k * d : ℕ) : ℝ) + 2)) / (5 * (2 * β)))) / (4 * β) * ‖x - lam‖ := by
  classical
  set D : ℝ := ((k * d : ℕ) : ℝ) with hD
  have hD1 : 1 ≤ D := by rw [hD]; exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  set ρ := 1 / (8 * (D + 2)) with hρ
  set S := Finset.univ.filter (fun Q : HIdx n k => lam Q ≠ 0) with hS
  have hSl : ∀ Q ∈ S, lam Q ≠ 0 := fun Q hQ => (Finset.mem_filter.1 hQ).2
  have hoff : ∀ Q ∉ S, lam Q = 0 := fun Q hQ => by
    by_contra h; exact hQ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  have hzoff : ∀ Q ∉ S, zc β lam Q = 0 := fun Q hQ => by simp [zc, hoff Q hQ]
  have hz'off : ∀ Q ∉ S, zc β x Q = 0 := fun Q hQ => by simp [zc, vanish_of_dom lam x hx Q (hoff Q hQ)]
  have hdg := hdeg18 hk lam d hdeg P S hSl
  have hP : P.1 ≠ 0 := P.2.1
  have hρ0 : 0 ≤ ρ := by positivity
  have hρok := rho18_ok D (by linarith)
  obtain ⟨hR, -⟩ := C18_lt D β hD1 hβ0 hβ
  have hZ0 : 0 < 2 * β := by positivity
  have hz : ∀ i ∈ S, ‖zc β lam i‖ ≤ 2 * β := fun i _ => by
    rw [norm_zc β hβ0.le]; nlinarith [hinf i, norm_nonneg (lam i)]
  have hz' : ∀ i ∈ S, ‖zc β x i‖ ≤ 2 * β := fun i _ => by
    rw [norm_zc β hβ0.le]; nlinarith [hinf i, hx i, norm_nonneg (x i)]
  have hL : ∀ i ∈ S, ‖zc β x i - zc β lam i‖ ≤ β * ‖x - lam‖ := fun i _ => by
    have e : zc β x i - zc β lam i = -(Complex.I * β) * (x - lam) i := by simp [zc]; ring
    rw [e, norm_mul]
    have : ‖-(Complex.I * (β : ℂ))‖ = β := by simp [Complex.norm_real, abs_of_pos hβ0]
    rw [this]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (x - lam) i) hβ0.le
  have hlip := lip_bound P.1 hP Qh S (k * d) hdg ρ hρ0 hρok (2 * β) hZ0
    hR (zc β lam) (zc β x) hz hz' (β * ‖x - lam‖) (by positivity) hL
  rw [linP_eq P _ S hzoff, linP_eq P _ S hz'off] at hlip
  have hc : (-(Complex.I * (β : ℂ))) ≠ 0 := by simp [hβ0.ne']
  have key : F18 β lam x P - (x P - lam P) =
      ((Egb P.1 Qh (zc β x) S - zc β x P) - (Egb P.1 Qh (zc β lam) S - zc β lam P)) / (-(Complex.I * β)) := by
    unfold F18 Ex
    rw [Egb_restrict P.1 Qh (zc β x) S hz'off, Egb_restrict P.1 Qh (zc β lam) S hzoff]
    simp only [zc]
    field_simp
    ring
  rw [key, norm_div]
  have hnc : ‖-(Complex.I * (β : ℂ))‖ = β := by simp [Complex.norm_real, abs_of_pos hβ0]
  rw [hnc, div_le_iff₀ hβ0]
  push_cast at hlip ⊢
  refine hlip.trans (le_of_eq ?_)
  field_simp
  rw [hD]; push_cast; ring
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513 LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
lemma hFhat18 (hk : 1 ≤ k) (d : ℕ) (β : ℝ) (hβ0 : 0 < β)
    (hβ : β ≤ 1 / (1000 * Real.exp 6 * (2 * ((k * d : ℕ) : ℝ) + 1) ^ 8)) (ε : ℝ)
    (lam : HIdx n k → ℂ) (hinf : ∀ P, ‖lam P‖ ≤ 1) (hdeg : deg (hamVec lam) ≤ d)
    (yhat : HIdx n k → ℂ) (hy : ∀ P, ‖yhat P - Ex β lam P‖ ≤ β * ε / 40) (m : ℕ) (hm : truncOK k d β ε m)
    (j : ℕ) (x : HIdx n k → ℂ) (hx : ∀ Q, ‖x Q‖ ≤ 2 * ‖lam Q‖) (P : HIdx n k) :
    ‖F18 β lam x P - Fh18 β m yhat j x P‖ ≤ ε / 20 := by
  classical
  set D : ℝ := ((k * d : ℕ) : ℝ) with hD
  have hD0 : 0 ≤ D := by positivity
  set ρ := rho18 k d with hρ
  set S := Finset.univ.filter (fun Q : HIdx n k => x Q ≠ 0) with hS
  have hSl : ∀ Q ∈ S, lam Q ≠ 0 := fun Q hQ h =>
    (Finset.mem_filter.1 hQ).2 (vanish_of_dom lam x hx Q h)
  have hz'off : ∀ Q ∉ S, zc β x Q = 0 := fun Q hQ => by
    have : x Q = 0 := by by_contra h; exact hQ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    simp [zc, this]
  have hdg := hdeg18 hk lam d hdeg P S hSl
  have hP : P.1 ≠ 0 := P.2.1
  have hρ0 : 0 ≤ ρ := by rw [hρ, rho18]; positivity
  have hρok : (Real.exp ρ - 1) * Real.exp 2 * (((k * d : ℕ) : ℝ) + 2) ≤ 1 := rho18_ok D hD0
  have hRt : 1 < ρ / (2 * β) := Rt18_gt D β hD0 hβ0 hβ
  have hz : ∀ i ∈ S, ρ / (2 * β) * ‖zc β x i‖ ≤ ρ := fun i _ => by
    rw [norm_zc β hβ0.le]
    have h1 : ‖x i‖ ≤ 2 := by nlinarith [hinf i, hx i]
    have h2 : β * ‖x i‖ ≤ 2 * β := by nlinarith
    calc ρ / (2 * β) * (β * ‖x i‖) ≤ ρ / (2 * β) * (2 * β) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ρ := by field_simp
  have htr := trunc_bound P.1 hP Qh (zc β x) S (k * d) hdg ρ hρ0 hρok (ρ / (2 * β)) hRt hz m
  rw [Eline_one, ← Egb_restrict P.1 Qh (zc β x) S hz'off] at htr
  have htm : Tm P.1 Qh (zc β x) m S = ∑ j ∈ Finset.range m, acoef P.1 Qh (zc β x) S j := rfl
  have key : F18 β lam x P - Fh18 β m yhat j x P =
      ((Ex β x P - Tm P.1 Qh (zc β x) m S) + (yhat P - Ex β lam P)) / (-(Complex.I * β)) := by
    unfold F18 Fh18; ring
  rw [key, norm_div]
  have hnc : ‖-(Complex.I * (β : ℂ))‖ = β := by simp [Complex.norm_real, abs_of_pos hβ0]
  rw [hnc, div_le_iff₀ hβ0]
  have h1 : ‖Ex β x P - Tm P.1 Qh (zc β x) m S‖ ≤ β * ε / 40 := by
    rw [htm]; unfold Ex; exact htr.trans hm
  calc ‖Ex β x P - Tm P.1 Qh (zc β x) m S + (yhat P - Ex β lam P)‖
      ≤ ‖Ex β x P - Tm P.1 Qh (zc β x) m S‖ + ‖yhat P - Ex β lam P‖ := norm_add_le _ _
    _ ≤ β * ε / 40 + β * ε / 40 := add_le_add h1 (hy P)
    _ = ε / 20 * β := by ring
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513 LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
lemma lam_zero_of_deg (lam : HIdx n k → ℂ) (hdeg : deg (hamVec lam) ≤ 0) (Q : HIdx n k) : lam Q = 0 := by
  classical
  by_contra hQ
  have hne : (support Q.1).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h0; apply Q.2.1; funext i
    by_contra hi
    have : i ∈ support Q.1 := by simp only [support, Finset.mem_filter, Finset.mem_univ, true_and]; exact hi
    rw [h0] at this; simp at this
  obtain ⟨i, hi⟩ := hne
  have h := card_through_le lam 0 hdeg i
  have : Q ∈ (Finset.univ.filter (fun Q : HIdx n k => lam Q ≠ 0)).filter (fun Q => i ∈ support Q.1) := by
    simp [hQ, hi]
  have := Finset.card_pos.2 ⟨Q, this⟩
  omega
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513 LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
lemma degOK18_of_dom (lam : HIdx n k → ℂ) (d : ℕ) (hdeg : deg (hamVec lam) ≤ d) (x : HIdx n k → ℂ)
    (hx : ∀ Q, ‖x Q‖ ≤ 2 * ‖lam Q‖) : degOK18 d x := by
  classical
  intro i
  refine le_trans (Finset.card_le_card ?_) (card_through_le lam d hdeg i)
  intro Q hQ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ ⊢
  exact ⟨fun h => hQ.1 (vanish_of_dom lam x hx Q h), hQ.2⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513 LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
theorem alg18g_correct (hk : 1 ≤ k) (d : ℕ) (β : ℝ) (hβ0 : 0 < β)
    (hβ : β ≤ 1 / (1000 * Real.exp 6 * (2 * (k : ℝ) * d + 1) ^ 8)) (ε : ℝ) (hε : 0 < ε)
    (lam : HIdx n k → ℂ) (hinf : ∀ P, ‖lam P‖ ≤ 1) (hdeg : deg (hamVec lam) ≤ d)
    (yhat : HIdx n k → ℂ) (hy : ∀ P, ‖yhat P - Ex β lam P‖ ≤ β * ε / 40) (m : ℕ) (hm : truncOK k d β ε m) :
    ‖alg5Iter (Fhg d β m yhat) ⌈Real.logb 2 (1 / ε)⌉₊ - lam‖ ≤ ε := by
  have hβ' : β ≤ 1 / (1000 * Real.exp 6 * (2 * ((k * d : ℕ) : ℝ) + 1) ^ 8) := by
    push_cast; convert hβ using 5; ring
  have hF0 : F18 β lam lam = 0 := by funext P; simp [F18]
  have hFhat : ∀ j < ⌈Real.logb 2 (1 / ε)⌉₊, (∀ Q, ‖alg5Iter (Fhg d β m yhat) j Q‖ ≤ 2 * ‖lam Q‖) →
      ‖F18 β lam (alg5Iter (Fhg d β m yhat) j) - Fhg d β m yhat j (alg5Iter (Fhg d β m yhat) j)‖ ≤ ε / 20 := by
    intro j _ hx
    have e : Fhg d β m yhat j (alg5Iter (Fhg d β m yhat) j) = Fh18 β m yhat j (alg5Iter (Fhg d β m yhat) j) := by
      funext P; exact if_pos (degOK18_of_dom lam d hdeg _ hx)
    rw [e]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun P =>
      hFhat18 hk d β hβ0 hβ' ε lam hinf hdeg yhat hy m hm j _ hx P
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have hl0 := lam_zero_of_deg lam hdeg
    refine alg5_conv_loc (F18 β lam) lam 0 ε hε le_rfl (by norm_num) hinf hF0 ?_ (Fhg 0 β m yhat) hFhat
    intro x hx P
    have hxl : x = lam := funext fun Q => by rw [vanish_of_dom lam x hx Q (hl0 Q), hl0 Q]
    subst hxl
    rw [hF0]; simp
  · obtain ⟨-, hC⟩ := C18_lt (((k * d : ℕ) : ℝ)) β (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity))
      hβ0 hβ'
    refine alg5_conv_loc (F18 β lam) lam _ ε hε ?_ hC hinf hF0
      (fun x hx P => hlin18 hk d hd β hβ0 hβ' lam hinf hdeg x hx P) (Fhg d β m yhat) hFhat
    obtain ⟨hR, -⟩ := C18_lt (((k * d : ℕ) : ℝ)) β (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity))
      hβ0 hβ'
    have hR' : 0 < 1 - 1 / (1 / (8 * (((k * d : ℕ) : ℝ) + 2)) / (5 * (2 * β))) := by
      rw [sub_pos, div_lt_one (by positivity)]; exact hR
    have he : 0 ≤ Real.exp (1 / (8 * (((k * d : ℕ) : ℝ) + 2))) - 1 := by
      have : (0 : ℝ) ≤ 1 / (8 * (((k * d : ℕ) : ℝ) + 2)) := by positivity
      linarith [Real.add_one_le_exp (1 / (8 * (((k * d : ℕ) : ℝ) + 2)))]
    positivity
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
@[simp] lemma setpc_mem18 (s : MState) (a : ℕ) : (setpc s a).core.mem = s.core.mem := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
@[simp] lemma setpc_intMem18 (s : MState) (a : ℕ) : (setpc s a).intMem = s.intMem := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
@[simp] lemma setpc_durations18 (s : MState) (a : ℕ) : (setpc s a).durations = s.durations := rfl
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513 LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
theorem _root_.solution :
    ∀ {n : ℕ} {k : ℕ} (hk : 1 ≤ k) (d : ℕ) (β : ℝ) (hβ0 : 0 < β)
    (hβ : β ≤ 1 / (1000 * Real.exp 6 * (2 * (k : ℝ) * d + 1) ^ 8)) (ε : ℝ) (hε : 0 < ε)
    (lam : HIdx n k → ℂ) (hinf : ∀ P, ‖lam P‖ ≤ 1) (hdeg : deg (hamVec lam) ≤ d)
    (yhat : HIdx n k → ℂ) (hy : ∀ P, ‖yhat P - Ex β lam P‖ ≤ β * ε / 40) (m : ℕ) (hm : truncOK k d β ε m),
    ‖alg5Iter (Fhg d β m yhat) ⌈Real.logb 2 (1 / ε)⌉₊ - lam‖ ≤ ε :=
  @LindbladStructLearn.Gibbs.alg18g_correct
end LindbladStructLearn.Gibbs
