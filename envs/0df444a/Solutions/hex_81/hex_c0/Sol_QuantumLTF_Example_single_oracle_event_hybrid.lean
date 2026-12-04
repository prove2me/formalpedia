-- Prove2me | solution 1 for QuantumLTF.Example.single_oracle_event_hybrid
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-03T10:34:40.23754+00:00
-- url     : https://prove2.me/submissions/bc98e20b-467d-48a6-96dc-0a1fee3972ad

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12

open QAlgorithms QuantumLTF.Membership Classical

namespace QuantumLTF.Example

private noncomputable def fiber {ι α β : Type*} (e : ι ≃ β × α)
    (v : EuclideanSpace ℂ ι) (b : β) : EuclideanSpace ℂ α :=
  WithLp.toLp 2 (fun a => v (e.symm (b,a)))

private theorem fiber_norm_sq {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
    (e : ι ≃ β × α) (v : EuclideanSpace ℂ ι) :
    ‖v‖^2 = ∑ b, ‖fiber e v b‖^2 := by
  rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp e.symm (fun i => ‖v i‖^2),
    Fintype.sum_prod_type]
  simp_rw [EuclideanSpace.norm_sq_eq]
  rfl

private theorem fiber_act {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
    (e : ι ≃ β × α) (M : Matrix ι ι ℂ) (B : β → Matrix α α ℂ)
    (hM : ∀ i j, M i j = if (e i).1 = (e j).1 then B (e i).1 (e i).2 (e j).2 else 0)
    (v : EuclideanSpace ℂ ι) (b : β) :
    fiber e (act M v) b = act (B b) (fiber e v b) := by
  ext a
  change (∑ j : ι, M (e.symm (b,a)) j * v j) =
    ∑ a' : α, B b a a' * v (e.symm (b,a'))
  rw [← Equiv.sum_comp e.symm (fun j => M (e.symm (b,a)) j * v j),
    Fintype.sum_prod_type]
  simp only [hM, Equiv.apply_symm_apply]
  have hterm (b' : β) :
      (∑ a' : α, (if b = b' then B b a a' else 0) * v (e.symm (b',a'))) =
        if b = b' then (∑ a' : α, B b a a' * v (e.symm (b,a'))) else 0 := by
    by_cases h : b = b'
    · subst b'
      simp
    · simp [h]
  simp_rw [hterm]
  simp

private theorem block_act_norm_eq {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
    (e : ι ≃ β × α) (M : Matrix ι ι ℂ) (B : β → Matrix α α ℂ)
    (hM : ∀ i j, M i j = if (e i).1 = (e j).1 then B (e i).1 (e i).2 (e j).2 else 0)
    (hB : ∀ b v, ‖act (B b) v‖ = ‖v‖) (v : EuclideanSpace ℂ ι) :
    ‖act M v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), fiber_norm_sq e, fiber_norm_sq e]
  simp_rw [fiber_act e M B hM, hB]

private theorem block_act_norm_le {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
    (e : ι ≃ β × α) (M : Matrix ι ι ℂ) (B : β → Matrix α α ℂ)
    (hM : ∀ i j, M i j = if (e i).1 = (e j).1 then B (e i).1 (e i).2 (e j).2 else 0)
    (C : ℝ) (hC : 0 ≤ C) (hB : ∀ b v, ‖act (B b) v‖ ≤ C * ‖v‖)
    (v : EuclideanSpace ℂ ι) : ‖act M v‖ ≤ C * ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [mul_pow, fiber_norm_sq e, fiber_norm_sq e, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  rw [fiber_act e M B hM, ← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mpr (hB b _)

end QuantumLTF.Example

namespace QuantumLTF.Example

private noncomputable def splitWires {k n : ℕ} (w : Fin k ↪ Fin n) :
    Qubits n ≃ (({i : Fin n // i ∉ Set.range w} → Bool) × Qubits k) where
  toFun x := (fun i => x i.1, x ∘ w)
  invFun p j := if h : j ∈ Set.range w then p.2 ((Equiv.ofInjective w w.injective).symm ⟨j,h⟩)
    else p.1 ⟨j,h⟩
  left_inv x := by
    funext j
    by_cases h : j ∈ Set.range w
    · simp only [dif_pos h, Function.comp_apply]
      exact congrArg x (congrArg Subtype.val ((Equiv.ofInjective w w.injective).apply_symm_apply ⟨j,h⟩))
    · simp [h]
  right_inv p := by
    apply Prod.ext
    · funext j
      exact dif_neg j.property
    · funext i
      change (if h : w i ∈ Set.range w then p.2 ((Equiv.ofInjective w w.injective).symm ⟨w i,h⟩)
        else p.1 ⟨w i,h⟩) = p.2 i
      rw [dif_pos ⟨i,rfl⟩]
      exact congrArg p.2 ((Equiv.ofInjective w w.injective).symm_apply_apply i)

private theorem eq_embed_block {k n : ℕ} (w : Fin k ↪ Fin n)
    (M : Matrix (Qubits k) (Qubits k) ℂ) (i j : Qubits n) :
    embedOp M w i j =
      if (splitWires w i).1 = (splitWires w j).1 then M (i ∘ w) (j ∘ w) else 0 := by
  have he : (splitWires w i).1 = (splitWires w j).1 ↔
      ∀ a : Fin n, a ∉ Set.range w → i a = j a := by
    constructor
    · intro h a ha
      exact congrFun h ⟨a,ha⟩
    · intro h
      funext a
      exact h a.1 a.2
  simp [embedOp, he]

private theorem embed_norm_eq {k n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ)
    (w : Fin k ↪ Fin n) (hM : ∀ v, ‖act M v‖ = ‖v‖) (v : EuclideanSpace ℂ (Qubits n)) :
    ‖act (embedOp M w) v‖ = ‖v‖ := by
  refine block_act_norm_eq (splitWires w) _ (fun _ => M) ?_ (fun _ => hM) v
  intro i j
  rw [eq_embed_block]
  by_cases h : (splitWires w i).1 = (splitWires w j).1 <;> simp only [h, if_true, if_false] <;> rfl

private theorem embed_norm_le {k n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ)
    (w : Fin k ↪ Fin n) (C : ℝ) (hC : 0 ≤ C)
    (hM : ∀ v, ‖act M v‖ ≤ C * ‖v‖) (v : EuclideanSpace ℂ (Qubits n)) :
    ‖act (embedOp M w) v‖ ≤ C * ‖v‖ := by
  refine block_act_norm_le (splitWires w) _ (fun _ => M) ?_ C hC (fun _ => hM) v
  intro i j
  rw [eq_embed_block]
  by_cases h : (splitWires w i).1 = (splitWires w j).1 <;> simp only [h, if_true, if_false] <;> rfl

private theorem embed_sub {k n : ℕ} (M N : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp M w - embedOp N w = embedOp (M-N) w := by
  ext i j
  simp only [Matrix.sub_apply, eq_embed_block]
  split_ifs <;> simp

private def splitControl (k : ℕ) : Qubits (k+1) ≃ Bool × Qubits k where
  toFun x := (x 0, Fin.tail x)
  invFun p := Fin.cons p.1 p.2
  left_inv x := Fin.cons_self_tail x
  right_inv p := by rcases p with ⟨b,x⟩; simp

private theorem eq_control_block {k : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ)
    (i j : Qubits (k+1)) :
    controlledQubits M i j =
      if (splitControl k i).1 = (splitControl k j).1
      then (if (splitControl k i).1 then M else 1) (splitControl k i).2 (splitControl k j).2
      else 0 := by
  rw [show (splitControl k i).1 = i 0 by rfl, show (splitControl k j).1 = j 0 by rfl,
    show (splitControl k i).2 = Fin.tail i by rfl, show (splitControl k j).2 = Fin.tail j by rfl]
  simp only [controlledQubits, controlled, Matrix.submatrix_apply, Matrix.of_apply]
  by_cases h : i 0 = j 0 <;> cases hi : i 0 <;> simp_all

private theorem act_one {ι : Type*} [Fintype ι] [DecidableEq ι] (v : EuclideanSpace ℂ ι) :
    act (1 : Matrix ι ι ℂ) v = v := by simp [act]

private theorem control_norm_eq {k : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ)
    (hM : ∀ v, ‖act M v‖ = ‖v‖) (v : EuclideanSpace ℂ (Qubits (k+1))) :
    ‖act (controlledQubits M) v‖ = ‖v‖ := by
  refine block_act_norm_eq (splitControl k) _ (fun b => if b then M else 1) ?_ ?_ v
  · intro i j
    rw [eq_control_block]
    by_cases h : (splitControl k i).1 = (splitControl k j).1 <;> simp [h]
  · intro b x
    cases b
    · simp [act_one]
    · simpa using hM x

private theorem control_sub_norm_le {k : ℕ} (M N : Matrix (Qubits k) (Qubits k) ℂ)
    (C : ℝ) (hC : 0 ≤ C) (hM : ∀ v, ‖act (M-N) v‖ ≤ C * ‖v‖)
    (v : EuclideanSpace ℂ (Qubits (k+1))) :
    ‖act (controlledQubits M - controlledQubits N) v‖ ≤ C * ‖v‖ := by
  apply block_act_norm_le (splitControl k) _ (fun b => if b then M-N else 0) _ C hC _ v
  · intro i j
    simp only [Matrix.sub_apply, eq_control_block]
    split_ifs <;> simp_all
  · intro b x
    cases b
    · simp [act, mul_nonneg hC (norm_nonneg x)]
    · simpa using hM x

end QuantumLTF.Example

open scoped Matrix.Norms.L2Operator

namespace QuantumLTF.Example

private theorem act_sub_mat {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ)
    (v : EuclideanSpace ℂ ι) : act (A-B) v = act A v - act B v := by
  exact congrArg (WithLp.toLp 2) (Matrix.sub_mulVec A B (WithLp.ofLp v))

private theorem act_sub_vec {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ)
    (v w : EuclideanSpace ℂ ι) : act A (v-w) = act A v - act A w := by
  exact congrArg (WithLp.toLp 2) (Matrix.mulVec_sub A (WithLp.ofLp v) (WithLp.ofLp w))

private theorem act_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ)
    (v : EuclideanSpace ℂ ι) : act (A*B) v = act A (act B v) := by
  exact congrArg (WithLp.toLp 2) (Matrix.mulVec_mulVec (WithLp.ofLp v) A B).symm

private theorem specNorm_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    0 ≤ specNorm A := norm_nonneg A

private theorem act_le_specNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (v : EuclideanSpace ℂ ι) : ‖act A v‖ ≤ specNorm A * ‖v‖ :=
  (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A).le_opNorm v

private theorem specNorm_star_sub {ι : Type*} [Fintype ι] [DecidableEq ι] (U V : Matrix ι ι ℂ) :
    specNorm (star U - star V) = specNorm (U - V) := by
  change ‖star U - star V‖ = ‖U - V‖
  rw [← star_sub, norm_star]

private theorem step_preserves_norm {a m : ℕ} (U : Matrix (Qubits a) (Qubits a) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Qubits a) ℂ)
    (s : OracleStep gates12 (fun _ : Fin 1 => a) m) (x : EuclideanSpace ℂ (Qubits m)) :
    ‖act (OracleStep.mat (fun _ => U) s) x‖ = ‖x‖ := by
  cases s with
  | gate g =>
    exact embed_norm_eq _ _ (act_norm_of_mem_unitaryGroup g.mem.1) x
  | query k adj ctrl w hc =>
    have hu : (if adj then star U else U) ∈ Matrix.unitaryGroup (Qubits a) ℂ := by
      cases adj
      · simpa using hU
      · simpa using Unitary.star_mem hU
    cases ctrl with
    | none => exact embed_norm_eq _ w (act_norm_of_mem_unitaryGroup hu) x
    | some j =>
      apply embed_norm_eq
      exact control_norm_eq _ (act_norm_of_mem_unitaryGroup hu)

private theorem step_oracle_difference {a m : ℕ} (U V : Matrix (Qubits a) (Qubits a) ℂ)
    (s : OracleStep gates12 (fun _ : Fin 1 => a) m) (x : EuclideanSpace ℂ (Qubits m)) :
    ‖act (OracleStep.mat (fun _ => U) s) x - act (OracleStep.mat (fun _ => V) s) x‖ ≤
      (if s.IsQueryTo 0 then specNorm (U-V) else 0) * ‖x‖ := by
  rw [← act_sub_mat]
  cases s with
  | gate g =>
    simp [OracleStep.mat, OracleStep.IsQueryTo, act]
  | query k adj ctrl w hc =>
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    simp only [OracleStep.IsQueryTo, decide_true, if_true]
    let A : Matrix (Qubits a) (Qubits a) ℂ := if adj then star U else U
    let B : Matrix (Qubits a) (Qubits a) ℂ := if adj then star V else V
    have hab : specNorm (A-B) = specNorm (U-V) := by
      cases adj <;> simp [A,B,specNorm_star_sub]
    have hn (y : EuclideanSpace ℂ (Qubits a)) :
        ‖act (A-B) y‖ ≤ specNorm (U-V) * ‖y‖ := by
      rw [← hab]
      exact act_le_specNorm _ _
    have hs := specNorm_nonneg (U-V)
    cases ctrl with
    | none =>
      change ‖act (embedOp A w - embedOp B w) x‖ ≤ _
      rw [embed_sub]
      exact embed_norm_le _ _ _ hs hn x
    | some j =>
      let wires : Fin (a+1) ↪ Fin m :=
        ⟨Fin.cons j w, Fin.cons_injective_iff.2 ⟨hc j rfl, w.injective⟩⟩
      change ‖act (embedOp (controlledQubits A) wires - embedOp (controlledQubits B) wires) x‖ ≤ _
      rw [embed_sub]
      exact embed_norm_le _ wires _ hs (control_sub_norm_le A B _ hs hn) x

private theorem step_state_difference {a m : ℕ} (U V : Matrix (Qubits a) (Qubits a) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Qubits a) ℂ)
    (s : OracleStep gates12 (fun _ : Fin 1 => a) m) (x y : EuclideanSpace ℂ (Qubits m)) :
    ‖act (OracleStep.mat (fun _ => U) s) x - act (OracleStep.mat (fun _ => V) s) y‖ ≤
      ‖x-y‖ + (if s.IsQueryTo 0 then specNorm (U-V) else 0) * ‖y‖ := by
  let A := OracleStep.mat (fun _ => U) s
  let B := OracleStep.mat (fun _ => V) s
  have he : act A x - act B y = act A (x-y) + (act A y - act B y) := by
    rw [act_sub_vec]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (le_of_eq (step_preserves_norm U hU s (x-y)))
    (step_oracle_difference U V s y))

private theorem oracle_cons {a m : ℕ}
    (c : OracleCircuit gates12 (fun _ : Fin 1 => a) m)
    (s : OracleStep gates12 (fun _ : Fin 1 => a) m)
    (U : Matrix (Qubits a) (Qubits a) ℂ) :
    OracleCircuit.unitary (s :: c) (fun _ => U) =
      c.unitary (fun _ => U) * OracleStep.mat (fun _ => U) s := by
  simp [OracleCircuit.unitary]

private theorem circuit_preserves_norm {a m : ℕ}
    (c : OracleCircuit gates12 (fun _ : Fin 1 => a) m)
    (U : Matrix (Qubits a) (Qubits a) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Qubits a) ℂ) (x : EuclideanSpace ℂ (Qubits m)) :
    ‖act (c.unitary fun _ => U) x‖ = ‖x‖ := by
  induction c generalizing x with
  | nil => simp [OracleCircuit.unitary, act_one]
  | cons s c ih => rw [oracle_cons, act_mul, ih, step_preserves_norm U hU]

private theorem circuit_state_difference {a m : ℕ}
    (c : OracleCircuit gates12 (fun _ : Fin 1 => a) m)
    (U V : Matrix (Qubits a) (Qubits a) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Qubits a) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Qubits a) ℂ) (x y : EuclideanSpace ℂ (Qubits m)) :
    ‖act (c.unitary fun _ => U) x - act (c.unitary fun _ => V) y‖ ≤
      ‖x-y‖ + (c.queryCount 0 : ℝ) * specNorm (U-V) * ‖y‖ := by
  induction c generalizing x y with
  | nil => simp [OracleCircuit.unitary, OracleCircuit.queryCount, act_one]
  | cons s c ih =>
    rw [oracle_cons, oracle_cons, act_mul, act_mul]
    refine (ih _ _).trans ?_
    rw [step_preserves_norm V hV]
    refine (add_le_add (step_state_difference U V hU s x y) (le_refl _)).trans ?_
    cases h : s.IsQueryTo 0 <;>
      simp [OracleCircuit.queryCount, h, List.countP_cons] <;> ring_nf <;> rfl

end QuantumLTF.Example
namespace QuantumLTF.Example

private theorem probability_eq_coordinate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ ι) (x : ι) :
    prob ψ x = ‖ψ x‖^2 := by
  simp [prob, ket, EuclideanSpace.inner_single_left]

theorem basis_probability_mass {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) : ∑ x, prob ψ x = 1 := by
  simp_rw [probability_eq_coordinate]
  rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]

theorem basis_event_lipschitz {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ φ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) (A : ι → Prop) :
    |probEvent ψ A - probEvent φ A| ≤ ‖ψ - φ‖ := by
  let d (x : ι) := prob ψ x - prob φ x
  let s := (Finset.univ : Finset ι).filter A
  let t := (Finset.univ : Finset ι).filter fun x => ¬ A x
  have hd : (∑ x, d x) = 0 := by
    unfold d
    rw [Finset.sum_sub_distrib, basis_probability_mass ψ hψ,
      basis_probability_mass φ hφ, sub_self]
  have hpart : (∑ x ∈ s, d x) + (∑ x ∈ t, d x) = 0 :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).trans hd
  have hsame : |∑ x ∈ s, d x| = |∑ x ∈ t, d x| := by
    rw [show (∑ x ∈ s, d x) = -(∑ x ∈ t, d x) by linarith only [hpart], abs_neg]
  have hpair : 2 * |∑ x ∈ s, d x| ≤ ∑ x, |d x| := by
    calc
      _ = |∑ x ∈ s, d x| + |∑ x ∈ t, d x| := by rw [← hsame]; ring
      _ ≤ (∑ x ∈ s, |d x|) + (∑ x ∈ t, |d x|) :=
        add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
      _ = _ := Finset.sum_filter_add_sum_filter_not _ _ _
  have hx (x : ι) : |d x| ≤ ‖(ψ - φ) x‖ * ‖ψ x‖ + ‖(ψ - φ) x‖ * ‖φ x‖ := by
    unfold d
    rw [probability_eq_coordinate, probability_eq_coordinate]
    rw [show ‖ψ x‖^2 - ‖φ x‖^2 = (‖ψ x‖ - ‖φ x‖) * (‖ψ x‖ + ‖φ x‖) by ring,
      abs_mul, abs_of_nonneg (show 0 ≤ ‖ψ x‖ + ‖φ x‖ by positivity)]
    rw [← mul_add, PiLp.sub_apply]
    exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le (ψ x) (φ x)) (by positivity)
  have cs (u : EuclideanSpace ℂ ι) (hu : ‖u‖ = 1) :
      ∑ x, ‖(ψ - φ) x‖ * ‖u x‖ ≤ ‖ψ-φ‖ := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset ι)
      (fun x => ‖(ψ - φ) x‖) (fun x => ‖u x‖)
    rw [← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq,
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), hu, mul_one] at h
    exact h
  have hsum : (∑ x, |d x|) ≤ 2 * ‖ψ - φ‖ := calc
    _ ≤ ∑ x, (‖(ψ-φ) x‖ * ‖ψ x‖ + ‖(ψ-φ) x‖ * ‖φ x‖) :=
      Finset.sum_le_sum (fun x _ => hx x)
    _ = _ := Finset.sum_add_distrib
    _ ≤ _ := by linarith only [cs ψ hψ, cs φ hφ]
  have hresult : |∑ x ∈ s, d x| ≤ ‖ψ - φ‖ := by linarith only [hpair, hsum]
  unfold probEvent
  rw [← Finset.sum_sub_distrib]
  exact hresult

end QuantumLTF.Example

open QuantumLTF.Example

theorem solution {a m : ℕ}
    (c : OracleCircuit gates12 (fun _ : Fin 1 => a) m)
    (U V : Matrix (Qubits a) (Qubits a) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Qubits a) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Qubits a) ℂ) :
    (∑ x : Qubits m, prob (act (c.unitary fun _ => U) (zeroKet m)) x) = 1 ∧
    ∀ A : Qubits m → Prop,
      |probEvent (act (c.unitary fun _ => U) (zeroKet m)) A -
        probEvent (act (c.unitary fun _ => V) (zeroKet m)) A| ≤
          (c.queryCount 0 : ℝ) * specNorm (U - V) := by
  let z := zeroKet m
  have hz : ‖z‖ = 1 := by simp [z, zeroKet, ket]
  have hu := (circuit_preserves_norm c U hU z).trans hz
  have hv := (circuit_preserves_norm c V hV z).trans hz
  refine ⟨basis_probability_mass _ hu, fun A => (basis_event_lipschitz _ _ hu hv A).trans ?_⟩
  simpa [hz] using circuit_state_difference c U V hU hV z z
