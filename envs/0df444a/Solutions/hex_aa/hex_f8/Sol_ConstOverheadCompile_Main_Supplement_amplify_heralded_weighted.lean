-- Prove2me | solution 1 for ConstOverheadCompile.Main.Supplement.amplify_heralded_weighted
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-08T05:34:26.376547+00:00
-- url     : https://prove2.me/submissions/6e32d555-d913-466d-be14-e499c463e393

import Mathlib
import Definitions.hex_c1.hex_43.Def_ConstOverheadCompile_Main_Supplement_LCU
import Definitions.hex_47.hex_d7.Def_ConstOverheadCompile_Main_Supplement_PhaseGradient
import Definitions.hex_d0.hex_b4.Def_ConstOverheadCompile_Main_Supplement_AppendixModels
import Theorems.hex_f8.hex_8e.Thm_ConstOverheadCompile_Main_Supplement_clean_boolean_compile
import Theorems.hex_8a.hex_ae.Thm_CliffordTApprox_Ancilla_main_result
import Theorems.hex_c3.hex_50.Thm_QAlgorithms_DeWolf_amplitudeAmplification
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

section
open WitnessIsolation.AffineCollapse
namespace ParityCircuitProof
inductive Formula (k : Nat) where
  | var : Fin k → Formula k
  | lit : Bool → Formula k
  | neg : Formula k → Formula k
  | and : Formula k → Formula k → Formula k
  | or : Formula k → Formula k → Formula k

namespace Formula
def cost {k : Nat} : Formula k → Nat
  | var _ => 0
  | lit _ => 1
  | neg a => a.cost+1
  | and a b => a.cost+b.cost+1
  | or a b => a.cost+b.cost+1

def eval {k : Nat} (x : Bits k) : Formula k → Bool
  | var j => x j
  | lit b => b
  | neg a => !(eval x a)
  | and a b => eval x a && eval x b
  | or a b => eval x a || eval x b
end Formula
variable {n : Nat}

def values {m : Nat} (c : Circuit n m) (x : Bits n) : List Bool :=
  c.gates.foldl (fun a g => a ++ [g.value a]) (List.ofFn x)

theorem len_fold (gs : List Gate) (xs : List Bool) :
    (gs.foldl (fun a g => a ++ [g.value a]) xs).length = xs.length + gs.length := by
  induction gs generalizing xs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    simp
    omega

theorem values_length {m : Nat} (c : Circuit n m) (x : Bits n) :
    (values c x).length = n + c.gates.length := by
  simp [values, len_fold]

def blank {m : Nat} (c : Circuit n m) : Circuit n 0 where
  gates := c.gates
  valid := c.valid
  outputs := Fin.elim0
  outputs_valid := by intro i; exact Fin.elim0 i

def push (c : Circuit n 0) (g : Gate)
    (hg : ∀ j ∈ g.refs, j < n + c.gates.length) : Circuit n 0 where
  gates := c.gates ++ [g]
  valid := by
    intro i z hz j hj
    by_cases hi : i < c.gates.length
    · rw [List.getElem?_append_left hi] at hz
      exact c.valid i z hz j hj
    · have hi' : i = c.gates.length := by
        obtain ⟨he, _⟩ := List.getElem?_eq_some_iff.mp hz
        simp at he
        omega
      subst i
      simp at hz
      subst z
      exact hg j hj
  outputs := Fin.elim0
  outputs_valid := by intro i; exact Fin.elim0 i

theorem values_push (c : Circuit n 0) (g : Gate)
    (hg : ∀ j ∈ g.refs, j < n + c.gates.length) (x : Bits n) :
    values (push c g hg) x = values c x ++ [g.value (values c x)] := by
  simp [values, push, List.foldl_append]

theorem push_old (c : Circuit n 0) (g : Gate)
    (hg : ∀ j ∈ g.refs, j < n + c.gates.length) (x : Bits n)
    (i : Nat) (hi : i < n + c.gates.length) :
    (values (push c g hg) x).getD i false = (values c x).getD i false := by
  rw [values_push]
  have h : i < (values c x).length := by rw [values_length]; exact hi
  simp [List.getD, List.getElem?_append_left h]

theorem push_new (c : Circuit n 0) (g : Gate)
    (hg : ∀ j ∈ g.refs, j < n + c.gates.length) (x : Bits n) :
    (values (push c g hg) x).getD (n + c.gates.length) false = g.value (values c x) := by
  rw [values_push, ← values_length c x]
  simp [List.getD]

theorem push_len (c : Circuit n 0) (g : Gate)
    (hg : ∀ j ∈ g.refs, j < n + c.gates.length) :
    (push c g hg).gates.length = c.gates.length + 1 := by
  simp [push]



theorem extend_formula {k : Nat} (c : Circuit n 0) (w : Fin k → Nat)
    (hw : ∀ j, w j < n+c.gates.length) (f : Formula k) :
    ∃ (d : Circuit n 0) (out : Nat), out < n+d.gates.length ∧
      d.gates.length = c.gates.length+f.cost ∧
      (∀ x : Bits n, ∀ j < n+c.gates.length,
        (values d x).getD j false = (values c x).getD j false) ∧
      ∀ x : Bits n, (values d x).getD out false =
        f.eval (fun j => (values c x).getD (w j) false) := by
  induction f generalizing c with
  | var j =>
    exact ⟨c,w j,hw j,by simp [Formula.cost],fun _ _ _ => rfl,fun _ => rfl⟩
  | lit b =>
    let d := push c (.const b) (by simp [Gate.refs])
    have hd : d.gates.length = c.gates.length+1 := push_len _ _ _
    exact ⟨d,n+c.gates.length,by omega,hd,
      fun x j hj => push_old _ _ _ x j hj,fun x => push_new _ _ _ x⟩
  | neg a ih =>
    obtain ⟨d,b,hb,hd,hold,heval⟩ := ih c hw
    let e := push d (.neg b) (by simp [Gate.refs]; exact hb)
    have hlen : e.gates.length = d.gates.length+1 := push_len _ _ _
    refine ⟨e,n+d.gates.length,by omega,by simp [Formula.cost]; omega,?_,?_⟩
    · intro x j hj
      rw [push_old d (.neg b) _ x j (by omega),hold x j hj]
    · intro x
      rw [push_new d (.neg b) _ x]
      change (!(values d x).getD b false) = (!(a.eval _))
      rw [heval]
  | and a b iha ihb =>
    obtain ⟨c1,wa,ha,h1,old1,ev1⟩ := iha c hw
    obtain ⟨c2,wb,hb,h2,old2,ev2⟩ := ihb c1 (fun j => by have := hw j; omega)
    let d := push c2 (.conj wa wb) (by simp [Gate.refs]; omega)
    have hd : d.gates.length = c2.gates.length+1 := push_len _ _ _
    refine ⟨d,n+c2.gates.length,by omega,by simp [Formula.cost]; omega,?_,?_⟩
    · intro x j hj
      rw [push_old c2 (.conj wa wb) _ x j (by omega), old2 x j (by omega),old1 x j hj]
    · intro x
      rw [push_new c2 (.conj wa wb) _ x]
      change ((values c2 x).getD wa false && (values c2 x).getD wb false) =
        (a.eval _ && b.eval _)
      rw [old2 x wa ha,ev1,ev2]
      congr 1
      congr 1
      funext j
      exact old1 x (w j) (hw j)
  | or a b iha ihb =>
    obtain ⟨c1,wa,ha,h1,old1,ev1⟩ := iha c hw
    obtain ⟨c2,wb,hb,h2,old2,ev2⟩ := ihb c1 (fun j => by have := hw j; omega)
    let d := push c2 (.disj wa wb) (by simp [Gate.refs]; omega)
    have hd : d.gates.length = c2.gates.length+1 := push_len _ _ _
    refine ⟨d,n+c2.gates.length,by omega,by simp [Formula.cost]; omega,?_,?_⟩
    · intro x j hj
      rw [push_old c2 (.disj wa wb) _ x j (by omega),old2 x j (by omega), old1 x j hj]
    · intro x
      rw [push_new c2 (.disj wa wb) _ x]
      change ((values c2 x).getD wa false || (values c2 x).getD wb false) =
        (a.eval _ || b.eval _)
      rw [old2 x wa ha,ev1,ev2]
      congr 1
      congr 1
      funext j
      exact old1 x (w j) (hw j)

theorem extend_formulas {k : Nat} (c : Circuit n 0) (w : Fin k → Nat)
    (hw : ∀ j, w j < n+c.gates.length) (fs : List (Formula k)) :
    ∃ (d : Circuit n 0) (outs : List Nat), outs.length = fs.length ∧
      (∀ j ∈ outs, j < n+d.gates.length) ∧
      d.gates.length = c.gates.length+(fs.map Formula.cost).sum ∧
      (∀ x : Bits n, ∀ j < n+c.gates.length,
        (values d x).getD j false = (values c x).getD j false) ∧
      ∀ x : Bits n, outs.map (fun j => (values d x).getD j false) =
        fs.map (Formula.eval (fun j => (values c x).getD (w j) false)) := by
  induction fs generalizing c with
  | nil => exact ⟨c,[],rfl,by simp,by simp,fun _ _ _ => rfl,fun _ => rfl⟩
  | cons f fs ih =>
    obtain ⟨c1,wa,ha,h1,old1,ev1⟩ := extend_formula c w hw f
    obtain ⟨d,outs,hlen,hout,h2,old2,ev2⟩ := ih c1 (fun j => by have := hw j; omega)
    refine ⟨d,wa::outs,by simp [hlen],?_,by simp only [List.map_cons,List.sum_cons]; omega,?_,?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · omega
      · exact hout j hj
    · intro x j hj
      rw [old2 x j (by omega),old1 x j hj]
    · intro x
      simp only [List.map_cons]
      rw [old2 x wa ha,ev1,ev2]
      have he : (fun j => (values c1 x).getD (w j) false) = (fun j => (values c x).getD (w j) false) := by
        funext j; exact old1 x (w j) (hw j)
      rw [he]

theorem compile_formulas {k m : Nat} (c : Circuit n k) (fs : Fin m → Formula k) :
    ∃ d : Circuit n m, d.size  ≤  c.size+((List.ofFn fs).map Formula.cost).sum ∧
      ∀ x : Bits n, ∀ j : Fin m, d.eval x j = (fs j).eval (c.eval x) := by
  obtain ⟨d,outs,hlen,hout,hs,_,heval⟩ :=
    extend_formulas (blank c) c.outputs c.outputs_valid (List.ofFn fs)
  have hlen' : outs.length = m := by simpa using hlen
  let out (j : Fin m) : Nat := outs[j.val]'(by omega)
  let d' : Circuit n m := ⟨d.gates,d.valid,out,fun j => hout _ (List.getElem_mem ..)⟩
  refine ⟨d',?_,?_⟩
  · change d.gates.length  ≤  c.gates.length+_
    simpa [blank] using Nat.le_of_eq hs
  · intro x j
    have h := congrArg (fun l : List Bool => l.getD j.val false) (heval x)
    have hj : j.val < outs.length := by omega
    simp [List.getD,hj,j.isLt] at h
    exact h

end ParityCircuitProof
end

section

open WitnessIsolation.AffineCollapse Finset ParityCircuitProof
open scoped BigOperators

namespace ParityCircuitProof
noncomputable section

def inputCircuit (n : ℕ) : Circuit n n where
  gates := []
  valid := by simp
  outputs := fun j => j.val
  outputs_valid := by simp

theorem input_eval (n : ℕ) (x : Bits n) : (inputCircuit n).eval x = x := by
  funext i
  simp [inputCircuit,Circuit.eval,List.getD,i.isLt]


end
end ParityCircuitProof
end

section
open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement
namespace Lemma13Helper

/-! ### Part 1: General circuit combinators, `embedCircuit`, `adjointCircuit`, and basis actions -/

lemma circuit_unitary_append {S : Set Gate} {n : ℕ} (c₁ c₂ : Circuit S n) :
    (c₁ ++ c₂).unitary = c₂.unitary * c₁.unitary := by
  simp [Circuit.unitary]

lemma circuit_size_append {S : Set Gate} {n : ℕ} (c₁ c₂ : Circuit S n) :
    (c₁ ++ c₂).size = c₁.size + c₂.size := List.length_append

lemma act_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    act (A * B) v = act A (act B v) := by
  ext i; simp [act, Matrix.mulVec_mulVec]

lemma act_one {ι : Type*} [Fintype ι] [DecidableEq ι] (v : EuclideanSpace ℂ ι) :
    act (1 : Matrix ι ι ℂ) v = v := by
  ext i; simp [act]

lemma act_vsmul {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (c : ℂ) (v : EuclideanSpace ℂ ι) :
    act A (c • v) = c • act A v := by
  ext i; simp [act, Matrix.mulVec_smul]

lemma act_vadd {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (u v : EuclideanSpace ℂ ι) :
    act A (u + v) = act A u + act A v := by
  ext i; simp [act, Matrix.mulVec_add]

lemma act_sum {ι κ : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (t : Finset κ)
    (f : κ → EuclideanSpace ℂ ι) :
    act A (∑ i ∈ t, f i) = ∑ i ∈ t, act A (f i) := by
  ext y
  simp [act, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma embedOp_star {k n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    star (embedOp M w) = embedOp (star M) w := by
  ext y z
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, embedOp, Matrix.of_apply]
  by_cases h : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · have h' : ∀ a : Fin n, a ∉ Set.range w → z a = y a := fun a ha => (h a ha).symm
    rw [if_pos h', if_pos h]
  · have h' : ¬ ∀ a : Fin n, a ∉ Set.range w → z a = y a := fun h' => h (fun a ha => (h' a ha).symm)
    rw [if_neg h', if_neg h, star_zero]

lemma embedOp_mul {k n : ℕ} (A B : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp (A * B) w = embedOp A w * embedOp B w := by
  ext y z
  simp only [embedOp, Matrix.of_apply, Matrix.mul_apply]
  by_cases h : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos h]
    let lift : Qubits k → Qubits n := fun u a =>
      if ha : a ∈ Set.range w then u (Classical.choose ha) else y a
    have hlift_comp : ∀ u : Qubits k, lift u ∘ w = u := by
      intro u; funext i
      have hi : w i ∈ Set.range w := ⟨i, rfl⟩
      simp only [Function.comp_apply, lift, hi, ↓reduceDIte]
      exact congrArg u (w.injective (Classical.choose_spec hi))
    have hlift_off : ∀ u : Qubits k, ∀ a : Fin n, a ∉ Set.range w → y a = lift u a := by
      intro u a ha; dsimp [lift]; rw [dif_neg ha]
    have hlift_off2 : ∀ u : Qubits k, ∀ a : Fin n, a ∉ Set.range w → lift u a = z a := by
      intro u a ha; dsimp [lift]; rw [dif_neg ha]; exact h a ha
    have hlift_inj : Function.Injective lift := by
      intro u₁ u₂ hu
      have := congrArg (fun f => f ∘ w) hu
      simpa [hlift_comp] using this
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image lift))]
    · rw [Finset.sum_image (fun _ _ _ _ h => hlift_inj h)]
      apply Finset.sum_congr rfl
      intro u _
      rw [if_pos (hlift_off u), if_pos (hlift_off2 u), hlift_comp u]
    · intro x _ hx
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hx
      by_cases hx1 : ∀ a : Fin n, a ∉ Set.range w → y a = x a
      · exfalso; apply hx (x ∘ w); funext a
        by_cases ha : a ∈ Set.range w
        · simp only [lift, ha, ↓reduceDIte, Function.comp_apply]
          rw [Classical.choose_spec ha]
        · simp only [lift, ha, ↓reduceDIte]; exact hx1 a ha
      · rw [if_neg hx1, zero_mul]
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx1 : ∀ a : Fin n, a ∉ Set.range w → y a = x a
    · have hx2 : ¬ ∀ a : Fin n, a ∉ Set.range w → x a = z a := by
        intro hx2; apply h; intro a ha; exact (hx1 a ha).trans (hx2 a ha)
      rw [if_neg hx2, mul_zero]
    · rw [if_neg hx1, zero_mul]

lemma embedOp_trans {k m n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ)
    (w : Fin k ↪ Fin m) (e : Fin m ↪ Fin n) :
    embedOp (embedOp M w) e = embedOp M (w.trans e) := by
  ext y z
  simp only [embedOp, Matrix.of_apply]
  by_cases h : ∀ a : Fin n, a ∉ Set.range (w.trans e) → y a = z a
  · rw [if_pos h]
    have h1 : ∀ a : Fin n, a ∉ Set.range e → y a = z a := by
      intro a ha; apply h; rintro ⟨i, hi⟩; exact ha ⟨w i, hi⟩
    have h2 : ∀ b : Fin m, b ∉ Set.range w → (y ∘ e) b = (z ∘ e) b := by
      intro b hb; apply h; rintro ⟨i, hi⟩; exact hb ⟨i, e.injective hi⟩
    rw [if_pos h1, if_pos h2]; rfl
  · rw [if_neg h]
    by_cases h1 : ∀ a : Fin n, a ∉ Set.range e → y a = z a
    · rw [if_pos h1]
      have h2 : ¬ ∀ b : Fin m, b ∉ Set.range w → (y ∘ e) b = (z ∘ e) b := by
        intro h2; apply h; intro a ha
        by_cases hae : a ∈ Set.range e
        · rcases hae with ⟨b, rfl⟩
          exact h2 b (fun ⟨i, hi⟩ => ha ⟨i, by simp [hi]⟩)
        · exact h1 a hae
      rw [if_neg h2]
    · rw [if_neg h1]

def embedCircuit {S : Set Gate} {m n : ℕ} (e : Fin m ↪ Fin n) (c : Circuit S m) : Circuit S n :=
  c.map fun g => ⟨g.gate, g.mem, g.wires.trans e⟩

lemma embedCircuit_size {S : Set Gate} {m n : ℕ} (e : Fin m ↪ Fin n) (c : Circuit S m) :
    (embedCircuit e c).size = c.size := List.length_map _

lemma embedCircuit_unitary {S : Set Gate} {m n : ℕ} (e : Fin m ↪ Fin n) (c : Circuit S m) :
    (embedCircuit e c).unitary = embedOp c.unitary e := by
  induction c with
  | nil => simp [embedCircuit, Circuit.unitary, embedOp_one]
  | cons g gs ih =>
    simp only [embedCircuit, List.map_cons, Circuit.unitary, List.reverse_cons, List.prod_append,
      List.prod_singleton] at ih ⊢
    rw [ih, ← embedOp_trans, ← embedOp_mul]

lemma star_hadamard : star hadamard = hadamard := by
  ext a b
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, hadamard, Matrix.of_apply]
  cases a <;> cases b <;> simp

lemma star_cnot : star cnot = cnot := by
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, cnot, Matrix.of_apply]
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp

lemma gateT_pow_seven : gateT ^ 7 = star gateT := by
  have hpow : ∀ k : ℕ, gateT ^ k = Matrix.diagonal (fun a : Bool =>
      if a then (Complex.exp (Complex.I * Real.pi / 4)) ^ k else 1) := by
    intro k
    induction k with
    | zero =>
      ext a b; cases a <;> cases b <;> simp [Matrix.diagonal]
    | succ m ih =>
      rw [pow_succ, ih]
      ext a b
      simp only [gateT, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      split_ifs with hab ha
      · subst hab; rw [pow_succ]
      · simp
      · rfl
  rw [hpow 7]
  ext a b
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, gateT, Matrix.diagonal_apply]
  cases a <;> cases b <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, star_zero, star_one]
  rw [Complex.star_def, ← Complex.exp_nat_mul, ← Complex.exp_conj]
  rw [show (starRingEnd ℂ) (Complex.I * ↑Real.pi / 4) = -(Complex.I * ↑Real.pi / 4) by
    simp [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]; ring]
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨1, ?_⟩
  push_cast
  ring

lemma gateT_mul_star : gateT * star gateT = 1 := by
  ext a b
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, gateT,
    Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply]
  cases a <;> cases b <;> simp
  rw [← Complex.exp_conj, ← Complex.exp_add]
  rw [show Complex.I * ↑Real.pi / 4 + (starRingEnd ℂ) (Complex.I * ↑Real.pi / 4) = 0 by
    simp [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]; ring]
  exact Complex.exp_zero

lemma cnot_mul_self : cnot * cnot = 1 := by
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  simp only [cnot, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Fintype.sum_bool]
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp

lemma CliffordT_gate_unitary {g : Gate} (hg : g ∈ CliffordT) :
    g.mat ∈ Matrix.unitaryGroup (Qubits g.arity) ℂ := by
  rcases hg with rfl | rfl | rfl
  · rw [Matrix.mem_unitaryGroup_iff]
    change (hadamard.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) *
      star (hadamard.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) = 1
    ext y z
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.one_apply]
    have hmul : (hadamard * star hadamard) (y 0) (z 0) = (1 : Matrix Bool Bool ℂ) (y 0) (z 0) := by
      rw [star_hadamard, hadamard_mul_self]
    rw [Matrix.mul_apply] at hmul
    have hsum : ∑ x : Qubits 1, hadamard (y 0) (x 0) * star (hadamard (z 0) (x 0)) =
        ∑ b : Bool, hadamard (y 0) b * star (hadamard (z 0) b) := by
      let e : Qubits 1 ≃ Bool :=
        { toFun := fun x => x 0, invFun := fun b _ => b,
          left_inv := fun x => by funext i; fin_cases i; rfl, right_inv := fun _ => rfl }
      exact Equiv.sum_comp e (fun b => hadamard (y 0) b * star (hadamard (z 0) b))
    rw [hsum]
    simpa [Matrix.one_apply, funext_iff, Fin.forall_fin_one] using hmul
  · rw [Matrix.mem_unitaryGroup_iff]
    change (gateT.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) *
      star (gateT.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) = 1
    ext y z
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.one_apply]
    have hmul : (gateT * star gateT) (y 0) (z 0) = (1 : Matrix Bool Bool ℂ) (y 0) (z 0) := by
      rw [gateT_mul_star]
    rw [Matrix.mul_apply] at hmul
    have hsum : ∑ x : Qubits 1, gateT (y 0) (x 0) * star (gateT (z 0) (x 0)) =
        ∑ b : Bool, gateT (y 0) b * star (gateT (z 0) b) := by
      let e : Qubits 1 ≃ Bool :=
        { toFun := fun x => x 0, invFun := fun b _ => b,
          left_inv := fun x => by funext i; fin_cases i; rfl, right_inv := fun _ => rfl }
      exact Equiv.sum_comp e (fun b => gateT (y 0) b * star (gateT (z 0) b))
    rw [hsum]
    simpa [Matrix.one_apply, funext_iff, Fin.forall_fin_one] using hmul
  · rw [Matrix.mem_unitaryGroup_iff]
    change (cnot.submatrix (fun b : Qubits 2 => (b 0, b 1)) (fun b : Qubits 2 => (b 0, b 1))) *
      star (cnot.submatrix (fun b : Qubits 2 => (b 0, b 1)) (fun b : Qubits 2 => (b 0, b 1))) = 1
    ext y z
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.one_apply]
    have hmul : (cnot * star cnot) (y 0, y 1) (z 0, z 1) =
        (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) (y 0, y 1) (z 0, z 1) := by
      rw [star_cnot, cnot_mul_self]
    rw [Matrix.mul_apply] at hmul
    have hsum : ∑ x : Qubits 2, cnot (y 0, y 1) (x 0, x 1) * star (cnot (z 0, z 1) (x 0, x 1)) =
        ∑ b : Bool × Bool, cnot (y 0, y 1) b * star (cnot (z 0, z 1) b) := by
      let e : Qubits 2 ≃ Bool × Bool :=
        { toFun := fun x => (x 0, x 1),
          invFun := fun p i => if i = 0 then p.1 else p.2,
          left_inv := fun x => by funext i; fin_cases i <;> rfl,
          right_inv := fun ⟨_, _⟩ => rfl }
      exact Equiv.sum_comp e (fun b => cnot (y 0, y 1) b * star (cnot (z 0, z 1) b))
    rw [hsum]
    simpa [Matrix.one_apply, funext_iff, Fin.forall_fin_two] using hmul

lemma embedOp_mem_unitaryGroup {k n : ℕ} {M : Matrix (Qubits k) (Qubits k) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp M w ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, embedOp_star, ← embedOp_mul,
    Matrix.mem_unitaryGroup_iff.mp hM, embedOp_one]

lemma cliffordT_circuit_unitary {n : ℕ} (c : Circuit CliffordT n) :
    c.unitary ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  induction c with
  | nil => simp [Circuit.unitary]
  | cons g gs ih =>
    simp only [Circuit.unitary, List.map_cons, List.reverse_cons, List.prod_append,
      List.prod_singleton] at ih ⊢
    exact Submonoid.mul_mem _ ih (embedOp_mem_unitaryGroup (CliffordT_gate_unitary g.mem) g.wires)

open scoped Classical in
noncomputable def adjointGate {n : ℕ} (g : GateApp CliffordT n) : Circuit CliffordT n :=
  if g.gate = Gate.ofMatrix1 gateT then List.replicate 7 g else [g]

lemma adjointGate_size {n : ℕ} (g : GateApp CliffordT n) :
    (adjointGate g).size  ≤  7 := by
  unfold adjointGate
  split_ifs <;> simp [Circuit.size]

lemma adjointGate_unitary {n : ℕ} (g : GateApp CliffordT n) :
    (adjointGate g).unitary = star (embedOp g.gate.mat g.wires) := by
  unfold adjointGate
  rw [embedOp_star]
  split_ifs with hT
  · simp only [Circuit.unitary, List.map_replicate, List.reverse_replicate, List.prod_replicate]
    have hpow : ∀ m : ℕ, (embedOp g.gate.mat g.wires) ^ m = embedOp (g.gate.mat ^ m) g.wires := by
      intro m
      induction m with
      | zero => simp [embedOp_one]
      | succ k ih => rw [pow_succ, pow_succ, ih, ← embedOp_mul]
    rw [hpow 7]
    congr 1
    rcases g with ⟨gate, mem, wires⟩
    dsimp at hT ⊢
    subst hT
    have hsub : ∀ m : ℕ, (gateT.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) ^ m =
        (gateT ^ m).submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0) := by
      intro m
      induction m with
      | zero =>
        ext y z
        simp only [pow_zero, Matrix.one_apply, Matrix.submatrix_apply, funext_iff, Fin.forall_fin_one]
      | succ k ih =>
        rw [pow_succ, pow_succ, ih]
        ext y z
        simp only [Matrix.mul_apply, Matrix.submatrix_apply]
        let e : Qubits 1 ≃ Bool :=
          { toFun := fun x => x 0, invFun := fun b _ => b,
            left_inv := fun x => by funext i; fin_cases i; rfl, right_inv := fun _ => rfl }
        exact Equiv.sum_comp e (fun b => (gateT ^ k) (y 0) b * gateT b (z 0))
    exact (hsub 7).trans (by rw [gateT_pow_seven]; rfl)
  · simp only [Circuit.unitary, List.map_singleton, List.reverse_singleton, List.prod_singleton]
    congr 1
    rcases g with ⟨gate, mem, wires⟩
    dsimp at hT ⊢
    rcases mem with rfl | rfl | rfl
    · change hadamard.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0) =
        star (hadamard.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0))
      ext y z
      simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
      exact (congrFun (congrFun star_hadamard (y 0)) (z 0)).symm
    · exact absurd rfl hT
    · change cnot.submatrix (fun b : Qubits 2 => (b 0, b 1)) (fun b : Qubits 2 => (b 0, b 1)) =
        star (cnot.submatrix (fun b : Qubits 2 => (b 0, b 1)) (fun b : Qubits 2 => (b 0, b 1)))
      ext y z
      simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
      exact (congrFun (congrFun star_cnot (y 0, y 1)) (z 0, z 1)).symm

noncomputable def adjointCircuit {n : ℕ} (c : Circuit CliffordT n) : Circuit CliffordT n :=
  (c.map adjointGate).reverse.flatten

lemma adjointCircuit_size {n : ℕ} (c : Circuit CliffordT n) :
    (adjointCircuit c).size  ≤  7 * c.size := by
  induction c with
  | nil => simp [adjointCircuit, Circuit.size]
  | cons g gs ih =>
    simp only [adjointCircuit, List.map_cons, List.reverse_cons, List.flatten_append,
      List.flatten_singleton, Circuit.size, List.length_append, List.length_cons] at ih ⊢
    have h1 := adjointGate_size g
    simp only [Circuit.size] at h1
    omega

lemma adjointCircuit_unitary {n : ℕ} (c : Circuit CliffordT n) :
    (adjointCircuit c).unitary = star c.unitary := by
  induction c with
  | nil => simp [adjointCircuit, Circuit.unitary]
  | cons g gs ih =>
    simp only [adjointCircuit, List.map_cons, List.reverse_cons, List.flatten_append,
      List.flatten_singleton] at ih ⊢
    rw [circuit_unitary_append, ih, adjointGate_unitary]
    simp only [Circuit.unitary, List.map_cons, List.reverse_cons, List.prod_append,
      List.prod_singleton, star_mul]

lemma act_adjoint_of_act_ket {n : ℕ} (c : Circuit CliffordT n) (z_in z_out : Qubits n)
    (h : act c.unitary (ket z_in) = ket z_out) :
    act (adjointCircuit c).unitary (ket z_out) = ket z_in := by
  rw [adjointCircuit_unitary, ← h, ← act_mul,
    Matrix.mem_unitaryGroup_iff'.mp (cliffordT_circuit_unitary c), act_one]

lemma act_ket_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (z : ι) :
    act M (ket z) = WithLp.toLp 2 (fun y => M y z) := by
  ext y
  simp [act, ket]

lemma act_embedOp_ket_phase {k N : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ)
    (w : Fin k ↪ Fin N) (z : Qubits N) (α : ℂ)
    (hM : act M (ket (z ∘ w)) = α • ket (z ∘ w)) :
    act (embedOp M w) (ket z) = α • ket z := by
  rw [act_ket_eq]
  ext y
  have hentry : M (y ∘ w) (z ∘ w) = (α • ket (z ∘ w)) (y ∘ w) := by
    have := congrArg (fun v => v (y ∘ w)) hM
    simpa [act, ket, Matrix.mulVec, dotProduct] using this
  simp only [embedOp, Matrix.of_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, ket, PiLp.single_apply] at hentry ⊢
  by_cases hyz : y = z
  · subst hyz; simp [hentry]
  · rw [if_neg hyz, mul_zero]
    split_ifs with h1
    · rw [hentry]
      have hne : y ∘ w ≠ z ∘ w := by
        intro h; apply hyz; funext a
        by_cases ha : a ∈ Set.range w
        · rcases ha with ⟨i, rfl⟩; exact congrFun h i
        · exact h1 a ha
      simp [hne]
    · rfl

lemma act_embedOp_ket_basis {k N : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ)
    (w : Fin k ↪ Fin N) (z z' : Qubits N)
    (hoff : ∀ a : Fin N, a ∉ Set.range w → z' a = z a)
    (hM : act M (ket (z ∘ w)) = ket (z' ∘ w)) :
    act (embedOp M w) (ket z) = ket z' := by
  rw [act_ket_eq]
  ext y
  have hentry : M (y ∘ w) (z ∘ w) = ket (z' ∘ w) (y ∘ w) := by
    have := congrArg (fun v => v (y ∘ w)) hM
    simpa [act, ket, Matrix.mulVec, dotProduct] using this
  simp only [embedOp, Matrix.of_apply, ket, PiLp.single_apply] at hentry ⊢
  by_cases hyz : y = z'
  · subst hyz
    rw [if_pos (fun a ha => hoff a ha), if_pos rfl, hentry, if_pos rfl]
  · rw [if_neg hyz]
    split_ifs with h1
    · rw [hentry]
      have hne : y ∘ w ≠ z' ∘ w := by
        intro h; apply hyz; funext a
        by_cases ha : a ∈ Set.range w
        · rcases ha with ⟨i, rfl⟩; exact congrFun h i
        · exact (h1 a ha).trans (hoff a ha).symm
      rw [if_neg hne]
    · rfl

/-! ### Part 2: Elementary `CliffordT` gadgets (`X`, `Z`, `CNOT`, `CCZ`, `Toffoli`) -/

def emb1 {n : ℕ} (w : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => w, fun i j _ => by fin_cases i; fin_cases j; rfl⟩

def emb2 {n : ℕ} (c t : Fin n) (hct : c ≠ t) : Fin 2 ↪ Fin n :=
  ⟨fun i => if i = 0 then c else t, fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all⟩

noncomputable def gateH {n : ℕ} (w : Fin n) : GateApp CliffordT n :=
  ⟨Gate.ofMatrix1 hadamard, by simp [CliffordT], emb1 w⟩

noncomputable def gateTApp {n : ℕ} (w : Fin n) : GateApp CliffordT n :=
  ⟨Gate.ofMatrix1 gateT, by simp [CliffordT], emb1 w⟩

def gateCNOT {n : ℕ} (c t : Fin n) (hct : c ≠ t) : GateApp CliffordT n :=
  ⟨Gate.ofMatrix2 cnot, by simp [CliffordT], emb2 c t hct⟩

lemma act_gateT_ket {n : ℕ} (w : Fin n) (z : Qubits n) :
    act (Circuit.unitary [gateTApp w]) (ket z) =
      (if z w then Complex.exp (Complex.I * Real.pi / 4) else 1) • ket z := by
  rw [act_ket_eq]
  ext y
  simp only [Circuit.unitary, List.map_singleton, List.reverse_singleton, List.prod_singleton,
    gateTApp, embedOp, Matrix.of_apply, Gate.ofMatrix1, Matrix.submatrix_apply, Function.comp_apply,
    gateT, Matrix.diagonal_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, ket, PiLp.single_apply]
  have hemb : emb1 w 0 = w := rfl
  by_cases hyz : y = z
  · subst hyz; simp [hemb]
  · rw [if_neg hyz, mul_zero]
    split_ifs with h1 h2
    · exfalso; apply hyz; funext a
      rw [hemb] at h2
      by_cases haw : a = w
      · subst haw; exact h2
      · exact h1 a (by rintro ⟨i, hi⟩; exact haw hi.symm)
    · exfalso; apply hyz; funext a
      rw [hemb] at h2
      by_cases haw : a = w
      · subst haw; exact h2
      · exact h1 a (by rintro ⟨i, hi⟩; exact haw hi.symm)
    · rfl
    · rfl

lemma act_gateT_pow_ket {n : ℕ} (w : Fin n) (m : ℕ) (z : Qubits n) :
    act (Circuit.unitary (List.replicate m (gateTApp w))) (ket z) =
      (if z w then (Complex.exp (Complex.I * Real.pi / 4)) ^ m else 1) • ket z := by
  induction m with
  | zero => simp [Circuit.unitary, act_one]
  | succ k ih =>
    rw [List.replicate_succ, show gateTApp w :: List.replicate k (gateTApp w) =
      [gateTApp w] ++ List.replicate k (gateTApp w) from rfl,
      circuit_unitary_append, act_mul, act_gateT_ket, act_vsmul, ih, smul_smul]
    cases z w <;> simp [pow_succ']

lemma act_gateZ_ket {n : ℕ} (w : Fin n) (z : Qubits n) :
    act (Circuit.unitary (List.replicate 4 (gateTApp w))) (ket z) =
      (if z w then (-1 : ℂ) else 1) • ket z := by
  rw [act_gateT_pow_ket]
  cases z w
  · simp
  · simp only [↓reduceIte, ← Complex.exp_nat_mul]
    push_cast
    rw [show (4 : ℂ) * (Complex.I * ↑Real.pi / 4) = ↑Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I]

lemma act_cnot_ket {n : ℕ} (c t : Fin n) (hct : c ≠ t) (z : Qubits n) :
    act (Circuit.unitary [gateCNOT c t hct]) (ket z) =
      ket (Function.update z t (xor (z t) (z c))) := by
  rw [act_ket_eq]
  ext y
  simp only [Circuit.unitary, List.map_singleton, List.reverse_singleton, List.prod_singleton,
    gateCNOT, embedOp, Matrix.of_apply, Gate.ofMatrix2, Matrix.submatrix_apply, Function.comp_apply,
    cnot, ket, PiLp.single_apply]
  have hemb0 : emb2 c t hct 0 = c := rfl
  have hemb1 : emb2 c t hct 1 = t := rfl
  by_cases hy : y = Function.update z t (xor (z t) (z c))
  · subst hy
    rw [if_pos rfl]
    have h1 : ∀ a : Fin n, a ∉ Set.range (emb2 c t hct) →
        Function.update z t (xor (z t) (z c)) a = z a := by
      intro a ha
      have hat : a ≠ t := fun h => ha ⟨1, h.symm⟩
      simp [Function.update_of_ne hat]
    rw [if_pos h1, hemb0, hemb1]
    simp [Function.update_self, Function.update_of_ne hct]
  · rw [if_neg hy]
    split_ifs with h1 h2
    · exfalso; apply hy; funext a
      rw [hemb0, hemb1] at h2
      by_cases hat : a = t
      · subst hat; simp [Function.update_self, h2.2]
      · simp only [Function.update_of_ne hat]
        by_cases hac : a = c
        · subst hac; exact h2.1
        · apply h1 a
          rintro ⟨i, hi⟩
          fin_cases i
          · exact hac hi.symm
          · exact hat hi.symm
    · rfl
    · rfl

lemma act_gateH_ket {n : ℕ} (w : Fin n) (z : Qubits n) :
    act (Circuit.unitary [gateH w]) (ket z) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket (Function.update z w false) +
          (if z w then (-1 : ℂ) else 1) • ket (Function.update z w true)) := by
  rw [act_ket_eq]
  ext y
  simp only [Circuit.unitary, List.map_singleton, List.reverse_singleton, List.prod_singleton,
    gateH, embedOp, Matrix.of_apply, Gate.ofMatrix1, Matrix.submatrix_apply, Function.comp_apply,
    hadamard, WithLp.ofLp_smul, WithLp.ofLp_add,
    Pi.smul_apply, Pi.add_apply, smul_eq_mul, ket, PiLp.single_apply]
  have hemb : emb1 w 0 = w := rfl
  by_cases hoff : ∀ a : Fin n, a ∉ Set.range (emb1 w) → y a = z a
  · rw [if_pos hoff, hemb]
    have hy_eq : y = Function.update z w (y w) := by
      funext a
      by_cases haw : a = w
      · subst haw; simp
      · rw [Function.update_of_ne haw]; exact hoff a (by rintro ⟨i, hi⟩; exact haw hi.symm)
    cases hyw : y w
    · have hne : y ≠ Function.update z w true := by
        intro h; have := congrFun h w; simp [hyw] at this
      have heq : y = Function.update z w false := by rw [hy_eq, hyw]
      rw [if_pos heq, if_neg hne]
      cases z w <;> simp
    · have hne : y ≠ Function.update z w false := by
        intro h; have := congrFun h w; simp [hyw] at this
      have heq : y = Function.update z w true := by rw [hy_eq, hyw]
      rw [if_neg hne, if_pos heq]
      cases z w <;> simp
  · rw [if_neg hoff]
    have hne1 : y ≠ Function.update z w false := by
      intro h; apply hoff; intro a ha
      have haw : a ≠ w := fun h' => ha ⟨0, h'.symm⟩
      rw [h, Function.update_of_ne haw]
    have hne2 : y ≠ Function.update z w true := by
      intro h; apply hoff; intro a ha
      have haw : a ≠ w := fun h' => ha ⟨0, h'.symm⟩
      rw [h, Function.update_of_ne haw]
    rw [if_neg hne1, if_neg hne2]; simp

noncomputable def gateXCircuit {n : ℕ} (w : Fin n) : Circuit CliffordT n :=
  [gateH w] ++ List.replicate 4 (gateTApp w) ++ [gateH w]

lemma gateXCircuit_size {n : ℕ} (w : Fin n) : (gateXCircuit w).size = 6 := by
  simp [gateXCircuit, Circuit.size]

lemma act_gateX_ket {n : ℕ} (w : Fin n) (z : Qubits n) :
    act (gateXCircuit w).unitary (ket z) = ket (Function.update z w (!z w)) := by
  unfold gateXCircuit
  simp only [circuit_unitary_append, act_mul, act_gateH_ket, act_vsmul, act_vadd, act_gateZ_ket,
    Function.update_self, Bool.false_eq_true, ↓reduceIte, one_smul, Function.update_idem]
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    norm_cast
    rw [← sq, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  cases hzw : z w
  · ext y
    simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    linear_combination (ket (Function.update z w true) y * 2) * hsq
  · ext y
    simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      Bool.not_true, ↓reduceIte]
    linear_combination (ket (Function.update z w false) y * 2) * hsq

noncomputable def cczCircuit {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Circuit CliffordT n :=
  [gateTApp a] ++ [gateTApp b] ++ [gateTApp c] ++
  [gateCNOT a b hab] ++ List.replicate 7 (gateTApp b) ++ [gateCNOT a b hab] ++
  [gateCNOT a c hac] ++ List.replicate 7 (gateTApp c) ++ [gateCNOT a c hac] ++
  [gateCNOT b c hbc] ++ List.replicate 7 (gateTApp c) ++ [gateCNOT b c hbc] ++
  [gateCNOT a c hac] ++ [gateCNOT b c hbc] ++ [gateTApp c] ++ [gateCNOT b c hbc] ++ [gateCNOT a c hac]

lemma cczCircuit_size {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (cczCircuit a b c hab hac hbc).size = 35 := by
  simp [cczCircuit, Circuit.size]

lemma act_ccz_ket {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (z : Qubits n) :
    act (cczCircuit a b c hab hac hbc).unitary (ket z) =
      (if z a && z b && z c then (-1 : ℂ) else 1) • ket z := by
  unfold cczCircuit
  simp only [circuit_unitary_append, act_mul, act_vsmul, act_gateT_ket, act_gateT_pow_ket, act_cnot_ket,
    smul_smul, Function.update_self, Function.update_of_ne hab, Function.update_of_ne hac,
    Function.update_of_ne hbc, Function.update_of_ne hbc.symm, Function.update_idem]
  have hxa : ∀ x y : Bool, xor (xor x y) y = x := by intro x y; cases x <;> cases y <;> rfl
  simp only [hxa]
  have hupd_b : Function.update z b (z b) = z := Function.update_eq_self b z
  have hupd_c : Function.update z c (z c) = z := Function.update_eq_self c z
  rw [hupd_b, hupd_c]
  congr 1
  cases z a <;> cases z b <;> cases z c <;> simp only [Bool.false_and, Bool.true_and,
    Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
    ↓reduceIte, Bool.false_eq_true, mul_one, one_mul]
  all_goals
    ring_nf
    rw [← Complex.exp_nat_mul]
    push_cast
    try (rw [show (16 : ℂ) * (Complex.I * ↑Real.pi * (1 / 4)) = (2 : ℕ) * (2 * ↑Real.pi * Complex.I) by
      push_cast; ring,
      Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow])
    try (rw [show (4 : ℂ) * (Complex.I * ↑Real.pi * (1 / 4)) = ↑Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I])

noncomputable def toffoliCircuit {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Circuit CliffordT n :=
  [gateH c] ++ cczCircuit a b c hab hac hbc ++ [gateH c]

lemma toffoliCircuit_size {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (toffoliCircuit a b c hab hac hbc).size = 37 := by
  have h := cczCircuit_size a b c hab hac hbc
  simp only [toffoliCircuit, Circuit.size, List.length_append, List.length_cons, List.length_nil] at h ⊢
  omega

lemma act_toffoli_ket {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (z : Qubits n) :
    act (toffoliCircuit a b c hab hac hbc).unitary (ket z) =
      ket (Function.update z c (xor (z c) (z a && z b))) := by
  unfold toffoliCircuit
  simp only [circuit_unitary_append, act_mul, act_gateH_ket, act_vsmul, act_vadd, act_ccz_ket,
    Function.update_self, Function.update_of_ne hac, Function.update_of_ne hbc,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, one_smul, Function.update_idem]
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    norm_cast; rw [← sq, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  cases hza : z a <;> cases hzb : z b <;> cases hzc : z c <;>
  · ext y
    simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      Bool.false_and, Bool.true_and, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      ↓reduceIte, Bool.false_eq_true]
    try (linear_combination (ket (Function.update z c false) y * 2) * hsq)
    try (linear_combination (ket (Function.update z c true) y * 2) * hsq)


end Lemma13Helper
end

section
open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement
open scoped ComplexConjugate
namespace PrepareVector
noncomputable section
def splitBits (r b : ℕ) : Qubits (r+b) ≃ Qubits r × Qubits b where
  toFun z := (fun i => z (Fin.castAdd b i),fun i => z (Fin.natAdd r i))
  invFun x := Fin.append x.1 x.2
  left_inv := by
    intro z
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp
  right_inv := by
    intro x
    rcases x with ⟨x,y⟩
    simp

@[simp] theorem splitBits_symm (r b : ℕ) (x : Qubits r) (y : Qubits b) :
    (splitBits r b).symm (x,y)=Fin.append x y := rfl

theorem sum_split {A : Type*} [AddCommMonoid A] {r b : ℕ} (f : Qubits (r+b) → A) :
    ∑ z, f z = ∑ x : Qubits r, ∑ y : Qubits b, f (Fin.append x y) := by
  rw [← Equiv.sum_comp (splitBits r b).symm f]
  simp [Fintype.sum_prod_type]

@[simp] theorem kTensor_apply {r b k : ℕ} (g : EuclideanSpace ℂ (Qubits b)) (x : Qubits r) (y : Qubits b) :
    kTensor r k g (Fin.append x y) = (if x=natToBits r k then 1 else 0)*g y := by
  simp [kTensor]

@[simp] theorem padZero_apply {r b : ℕ} (g : EuclideanSpace ℂ (Qubits r)) (x : Qubits r) (y : Qubits b) :
    padZero b g (Fin.append x y) = g x*(if y=(fun _ : Fin b => false) then 1 else 0) := by
  have h : (∀ i : Fin b, y i=false) ↔ y=(fun _ : Fin b => false) := by
    constructor
    · intro h; funext i; exact h i
    · intro h; rw [h]; simp
  simp [padZero,h]

theorem padZero_norm {r : ℕ} (b : ℕ) (g : EuclideanSpace ℂ (Qubits r)) :
    ‖padZero b g‖=‖g‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,sum_split]
  simp only [padZero_apply]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (fun _ : Fin b => false)]
  · simp
  · intro y _ hy; simp [hy]
  · simp

theorem projZero_norm {r a : ℕ} (g : EuclideanSpace ℂ (Qubits (r+a))) : ‖projZero g‖ ≤ ‖g‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,sum_split]
  apply Finset.sum_le_sum
  intro x _
  change ‖g (Fin.append x (fun _ : Fin a => false))‖^2 ≤ _
  exact Finset.single_le_sum (f:=fun y : Qubits a => ‖g (Fin.append x y)‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

theorem inner_kTensor {r b k l : ℕ} (g h : EuclideanSpace ℂ (Qubits b)) :
    inner ℂ (kTensor r k g) (kTensor r l h) =
      if natToBits r k=natToBits r l then inner ℂ g h else 0 := by
  rw [PiLp.inner_apply, sum_split]
  simp only [kTensor_apply]
  by_cases he : natToBits r k=natToBits r l
  · rw [if_pos he]
    simp only [he]
    rw [Finset.sum_eq_single (natToBits r l)]
    · simp [PiLp.inner_apply]
    · intro x _ hx; simp [hx]
    · simp
  · rw [if_neg he]
    apply Finset.sum_eq_zero
    intro x _
    by_cases h₁ : x=natToBits r k
    · have h₂ : x≠natToBits r l := fun h₂ => he (h₁.symm.trans h₂)
      simp [h₁,h₂,he]
    · simp [h₁]

theorem kTensor_orthonormal {r b K : ℕ} (hk : K<2^r) (g : Fin (K+1) → EuclideanSpace ℂ (Qubits b))
    (hg : ∀ k, ‖g k‖=1) : Orthonormal ℂ (fun k : Fin (K+1) => kTensor r k.val (g k)) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  rw [inner_kTensor]
  by_cases he : i=j
  · subst j
    simp [hg,inner_self_eq_norm_sq_to_K]
  · have hneq : natToBits r i.val≠natToBits r j.val := by
      intro hh
      have h := congrArg (bitsEquivFin r) hh
      simp only [natToBits,Equiv.apply_symm_apply,Fin.mk.injEq] at h
      have hi : i.val<2^r := (Nat.le_of_lt_succ i.isLt).trans_lt hk
      have hj : j.val<2^r := (Nat.le_of_lt_succ j.isLt).trans_lt hk
      rw [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at h
      exact he (Fin.ext h)
    simp [hneq,he]

theorem weighted_norm_sq {r b K : ℕ} (hk : K<2^r) (g : Fin (K+1) → EuclideanSpace ℂ (Qubits b))
    (hg : ∀ k, ‖g k‖=1) (w : Fin (K+1) → ℂ) :
    ‖∑ k : Fin (K+1), w k • kTensor r k.val (g k)‖^2=∑ k, ‖w k‖^2 := by
  rw [@norm_sq_eq_re_inner ℂ]
  rw [(kTensor_orthonormal hk g hg).inner_sum w w Finset.univ]
  simp [Complex.mul_conj, Complex.sq_norm, Complex.normSq_apply]

theorem lambda_pos (K : ℕ) : 0<lambdaK K := by
  unfold lambdaK
  have hsum : (1:ℝ) ≤ ∑ k ∈ Finset.range (K+1), Real.pi^k/(k.factorial:ℝ) := by
    have h := Finset.single_le_sum (f:=fun k : ℕ => Real.pi^k/(k.factorial:ℝ))
      (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega : 0<K+1))
    simpa using h
  linarith
theorem alpha_nonneg (K k : ℕ) : 0 ≤ alphaK K k := by
  unfold alphaK
  have := lambda_pos K
  positivity
theorem alpha_sum (K : ℕ) : (∑ k : Fin (K+1), alphaK K k)=1 := by
  unfold alphaK
  have hlambda := lambda_pos K
  simp_rw [show ∀ k : Fin (K+1), Real.pi^k.val/(lambdaK K*(k.val.factorial:ℝ)) =
        (Real.pi^k.val/(k.val.factorial:ℝ))/lambdaK K by intro k; ring]
  rw [←Finset.sum_div]
  change (∑ k : Fin (K+1), (fun i : ℕ => Real.pi^i/(i.factorial:ℝ)) k.val)/lambdaK K=1
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => Real.pi^i/(i.factorial:ℝ))]
  change lambdaK K/lambdaK K=1
  exact div_self hlambda.ne'
theorem taylor_norm {K b : ℕ} (g : Fin (K+1) → EuclideanSpace ℂ (Qubits b)) (hg : ∀ k, ‖g k‖=1) :
    ‖∑ k : Fin (K+1), (Real.sqrt (alphaK K k):ℂ) • kTensor (kWidth K) k (g k)‖=1 := by
  have hk : K<2^kWidth K := by
    have := Nat.le_pow_clog (by decide : 1<2) (K+1)
    unfold kWidth
    omega
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp
  rw [weighted_norm_sq hk g hg]
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (alpha_nonneg _ _)]
  rw [alpha_sum]
  norm_num
end
end PrepareVector
end

section
open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement
open PrepareVector Lemma13Helper
namespace PrepareTensor
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def tensorBits {r b : ℕ} (u : EuclideanSpace ℂ (Qubits r)) (v : EuclideanSpace ℂ (Qubits b)) :
    EuclideanSpace ℂ (Qubits (r+b)) :=
  WithLp.toLp 2 fun z => u (fun i => z (Fin.castAdd b i))*v (fun i => z (Fin.natAdd r i))

@[simp] theorem tensor_apply {r b : ℕ} (u : EuclideanSpace ℂ (Qubits r)) (v : EuclideanSpace ℂ (Qubits b))
    (x : Qubits r) (y : Qubits b) : tensorBits u v (Fin.append x y)=u x*v y := by
  simp [tensorBits]

theorem tensor_norm {r b : ℕ} (u : EuclideanSpace ℂ (Qubits r)) (v : EuclideanSpace ℂ (Qubits b)) :
    ‖tensorBits u v‖=‖u‖*‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.norm_sq_eq,mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,sum_split]
  simp only [tensor_apply,norm_mul,mul_pow]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]

theorem tensor_ket {r b : ℕ} (x : Qubits r) (y : Qubits b) :
    tensorBits (ket x) (ket y)=ket (Fin.append x y) := by
  ext z
  let p := splitBits r b z
  have h : Fin.append p.1 p.2=z := (splitBits r b).symm_apply_apply z
  rw [←h,tensor_apply]
  simp only [ket,PiLp.single_apply]
  have he : Fin.append p.1 p.2=Fin.append x y ↔ p.1=x ∧ p.2=y := by
    constructor
    · intro hh
      have hh' : (p.1,p.2)=(x,y) := (splitBits r b).symm.injective (show (splitBits r b).symm (p.1,p.2)=(splitBits r b).symm (x,y) from hh)
      simpa only [Prod.mk.injEq] using hh'
    · rintro ⟨rfl,rfl⟩; rfl
  rw [if_congr he rfl rfl]
  by_cases h₁ : p.1=x <;> by_cases h₂ : p.2=y <;> simp [h₁,h₂]

def leftEmb (r b : ℕ) : Fin r ↪ Fin (r+b) :=
  ⟨Fin.castAdd b,fun _ _ h => Fin.ext (congrArg (fun i : Fin (r+b) => i.val) h)⟩
def rightEmb (r b : ℕ) : Fin b ↪ Fin (r+b) :=
  ⟨Fin.natAdd r,fun _ _ h => Fin.ext (by have hh := congrArg (fun i : Fin (r+b) => i.val) h; simp at hh; exact hh)⟩

theorem left_range (r b : ℕ) (i : Fin (r+b)) :
    i∈Set.range (leftEmb r b) ↔ i.val < r := by
  constructor
  · rintro ⟨j,rfl⟩; exact j.isLt
  · intro h; exact ⟨⟨i.val,h⟩,Fin.ext rfl⟩
theorem right_range (r b : ℕ) (i : Fin (r+b)) :
    i∈Set.range (rightEmb r b) ↔ r  ≤  i.val := by
  constructor
  · rintro ⟨j,rfl⟩; change r  ≤  r+j.val; omega
  · intro h
    exact ⟨⟨i.val-r,by have := i.isLt; omega⟩,Fin.ext (by change r+(i.val-r)=i.val; omega)⟩

theorem embed_left_entry {r b : ℕ} (A : Matrix (Qubits r) (Qubits r) ℂ)
    (x x' : Qubits r) (y y' : Qubits b) :
    embedOp A (leftEmb r b) (Fin.append x y) (Fin.append x' y') =
      if y=y' then A x x' else 0 := by
  have he : (∀ a : Fin (r+b), a∉Set.range (leftEmb r b) → Fin.append x y a=Fin.append x' y' a) ↔ y=y' := by
    constructor
    · intro h; funext i
      have hh : Fin.natAdd r i∉Set.range (leftEmb r b) := by rw [left_range]; simp
      simpa using h (Fin.natAdd r i) hh
    · intro h; subst y'
      intro a ha
      refine Fin.addCases (fun i => ?_) (fun i => ?_) a ha
      · intro hi
        exfalso; apply hi; rw [left_range]; exact i.isLt
      · intro; simp
  unfold embedOp
  simp only [Matrix.of_apply]
  rw [if_congr he rfl rfl]
  have hl (v : Qubits r) (z : Qubits b) :
    Fin.append v z ∘ leftEmb r b=v := by
    funext i; change Fin.append v z (Fin.castAdd b i)=v i; simp
  rw [hl,hl]

theorem embed_right_entry {r b : ℕ} (A : Matrix (Qubits b) (Qubits b) ℂ)
    (x x' : Qubits r) (y y' : Qubits b) :
    embedOp A (rightEmb r b) (Fin.append x y) (Fin.append x' y') =
      if x=x' then A y y' else 0 := by
  have he : (∀ a : Fin (r+b), a∉Set.range (rightEmb r b) → Fin.append x y a=Fin.append x' y' a) ↔ x=x' := by
    constructor
    · intro h; funext i
      have hh : Fin.castAdd b i∉Set.range (rightEmb r b) := by rw [right_range]; change ¬r  ≤  i.val; omega
      simpa using h (Fin.castAdd b i) hh
    · intro h; subst x'
      intro a ha
      refine Fin.addCases (fun i => ?_) (fun i => ?_) a ha
      · intro; simp
      · intro hi; exfalso; apply hi; rw [right_range]; change r  ≤  r+i.val; omega
  unfold embedOp
  simp only [Matrix.of_apply]
  rw [if_congr he rfl rfl]
  have hl (v : Qubits r) (z : Qubits b) :
    Fin.append v z ∘ rightEmb r b=z := by
    funext i; change Fin.append v z (Fin.natAdd r i)=z i; simp
  rw [hl,hl]

theorem act_left {r b : ℕ} (A : Matrix (Qubits r) (Qubits r) ℂ)
    (u : EuclideanSpace ℂ (Qubits r)) (v : EuclideanSpace ℂ (Qubits b)) :
    act (embedOp A (leftEmb r b)) (tensorBits u v)=tensorBits (act A u) v := by
  ext z
  let p := splitBits r b z
  have h : Fin.append p.1 p.2=z := (splitBits r b).symm_apply_apply z
  rw [←h,tensor_apply]
  simp only [act,WithLp.ofLp_toLp,Matrix.mulVec,dotProduct]
  rw [sum_split]
  simp_rw [embed_left_entry,tensor_apply]
  have he (x : Qubits r) : (∑ y : Qubits b, (if p.2=y then A p.1 x else 0)*(u x*v y)) = A p.1 x*(u x*v p.2) := by
    rw [Finset.sum_eq_single p.2]
    · simp
    · intro y _ hy; simp [Ne.symm hy]
    · simp
  simp_rw [he,←mul_assoc]
  rw [Finset.sum_mul]

theorem act_right {r b : ℕ} (A : Matrix (Qubits b) (Qubits b) ℂ)
    (u : EuclideanSpace ℂ (Qubits r)) (v : EuclideanSpace ℂ (Qubits b)) :
    act (embedOp A (rightEmb r b)) (tensorBits u v)=tensorBits u (act A v) := by
  ext z
  let p := splitBits r b z
  have h : Fin.append p.1 p.2=z := (splitBits r b).symm_apply_apply z
  rw [←h,tensor_apply]
  simp only [act,WithLp.ofLp_toLp,Matrix.mulVec,dotProduct]
  rw [sum_split]
  simp_rw [embed_right_entry,tensor_apply]
  rw [Finset.sum_eq_single p.1]
  · simp only [if_true]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    ring
  · intro x _ hx; simp [Ne.symm hx]
  · simp

theorem tensor_padZero {r b : ℕ} (u : EuclideanSpace ℂ (Qubits r)) :
    tensorBits u (zeroKet b)=padZero b u := by
  ext z
  let p := splitBits r b z
  have h : Fin.append p.1 p.2=z := (splitBits r b).symm_apply_apply z
  rw [←h,tensor_apply,padZero_apply]
  simp [zeroKet,ket,PiLp.single_apply]

theorem tensor_smul_left {r b : ℕ} (u : EuclideanSpace ℂ (Qubits r)) (v : EuclideanSpace ℂ (Qubits b)) (c : ℂ) :
    tensorBits (c•u) v=c•tensorBits u v := by ext z; simp [tensorBits,mul_assoc]
theorem tensor_smul_right {r b : ℕ} (u : EuclideanSpace ℂ (Qubits r)) (v : EuclideanSpace ℂ (Qubits b)) (c : ℂ) :
    tensorBits u (c•v)=c•tensorBits u v := by ext z; simp [tensorBits]; ring
theorem tensor_sum_left {r b : ℕ} {I : Type*} [Fintype I] (u : I→EuclideanSpace ℂ (Qubits r)) (v : EuclideanSpace ℂ (Qubits b)) :
    tensorBits (∑ i,u i) v=∑ i,tensorBits (u i) v := by
  ext z; simp [tensorBits,Finset.sum_mul]
theorem tensor_sum_right {r b : ℕ} {I : Type*} [Fintype I] (u : EuclideanSpace ℂ (Qubits r)) (v : I→EuclideanSpace ℂ (Qubits b)) :
    tensorBits u (∑ i,v i)=∑ i,tensorBits u (v i) := by
  ext z; simp [tensorBits,Finset.mul_sum]
end
end PrepareTensor
end

section
open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement
open Lemma13Helper PrepareVector PrepareTensor
namespace PrepareUniform
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
def scale : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

def uniformOn {N : ℕ} (L : List (Fin N)) : EuclideanSpace ℂ (Qubits N) :=
  WithLp.toLp 2 fun x => if ∀ i : Fin N, i∉L → x i=false then scale^L.length else 0

theorem gateH_entry {N : ℕ} (w : Fin N) (y z : Qubits N) :
    Circuit.unitary [gateH w] y z =
      if ∀ i : Fin N, i≠w → y i=z i then hadamard (y w) (z w) else 0 := by
  simp only [Circuit.unitary,List.map_cons,List.map_nil,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.prod_cons,List.prod_nil,mul_one,gateH,embedOp,Matrix.of_apply]
  have hr : Set.range (emb1 w)={w} := by
    ext i
    constructor
    · rintro ⟨j,rfl⟩; rfl
    · intro h; have : i = w := h; subst i; exact ⟨0,rfl⟩
  have he : (∀ a ∉ Set.range (emb1 w), y a = z a) ↔ (∀ i : Fin N, i ≠ w → y i = z i) := by rw [hr]; simp
  change (if ∀ a ∉ Set.range (emb1 w), y a = z a then hadamard (y w) (z w) else 0) = _
  simp only [he]

theorem gateH_apply {N : ℕ} (w : Fin N) (v : EuclideanSpace ℂ (Qubits N)) (y : Qubits N) :
    act (Circuit.unitary [gateH w]) v y =
      scale * (v (Function.update y w false) + (if y w then -1 else 1)*v (Function.update y w true)) := by
  classical
  let f (b : Bool) := Function.update y w b
  have hinj : Function.Injective f := by intro a b h; have := congrFun h w; simpa [f] using this
  change (∑ z : Qubits N, Circuit.unitary [gateH w] y z * v z)=_
  simp_rw [gateH_entry]
  rw [←Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
  · rw [Finset.sum_image (fun _ _ _ _ h => hinj h),Fintype.sum_bool]
    have hgood (b : Bool) : ∀ i : Fin N, i≠w → y i=f b i := by intro i hi; simp [f,Function.update_of_ne hi]
    rw [if_pos (hgood false),if_pos (hgood true)]
    simp [f,hadamard,scale]
    cases h : y w <;> simp [h] <;> ring
  · intro z _ hz
    have hnot : ¬∀ i : Fin N, i≠w → y i=z i := by
      intro h
      apply hz
      apply Finset.mem_image.mpr
      refine ⟨z w,Finset.mem_univ _,?_⟩
      funext i
      by_cases hi : i=w
      · subst i; simp [f]
      · simp [f,Function.update_of_ne hi,h i hi]
    rw [if_neg hnot,zero_mul]

theorem uniform_nil (N : ℕ) : uniformOn ([] : List (Fin N))=zeroKet N := by
  ext x
  have he : (∀ i : Fin N, i ∉ ([] : List (Fin N)) → x i=false) ↔ x=(fun _ : Fin N=>false) := by
    simp only [List.not_mem_nil,not_false_eq_true,true_implies]
    constructor
    · intro h; funext i; exact h i
    · intro h; rw [h]; simp
  change (if (∀ i : Fin N, i ∉ ([] : List (Fin N)) → x i=false) then scale^0 else 0) = _
  simp [zeroKet,ket,PiLp.single_apply,funext_iff]

theorem uniform_step {N : ℕ} (L : List (Fin N)) (w : Fin N) (hw : w∉L) :
    act (Circuit.unitary [gateH w]) (uniformOn L)=uniformOn (w::L) := by
  ext y
  rw [gateH_apply]
  have htrue : ¬∀ i : Fin N, i∉L → Function.update y w true i=false := by
    intro h
    have := h w hw
    simp at this
  have hfalse : (∀ i : Fin N, i∉L → Function.update y w false i=false) ↔
      (∀ i : Fin N, i∉w::L → y i=false) := by
    constructor
    · intro h i hi
      have hwi : i≠w := fun he => hi (by simp [he])
      have hLi : i∉L := fun hm => hi (by simp [hm])
      simpa [Function.update_of_ne hwi] using h i hLi
    · intro h i hi
      by_cases he : i=w
      · subst i; simp
      · rw [Function.update_of_ne he]
        exact h i (by simp [he,hi])
  simp only [uniformOn,WithLp.ofLp_toLp,htrue,if_false,mul_zero,add_zero,List.length_cons]
  split_ifs with h₁ h₂ h₂
  · rw [pow_succ']
  · exact False.elim (h₂ (hfalse.mp h₁))
  · exact False.elim (h₁ (hfalse.mpr h₂))
  · simp

def uniformCircuit {N : ℕ} (L : List (Fin N)) : Circuit CliffordT N := L.reverse.map gateH

theorem uniformCircuit_size {N : ℕ} (L : List (Fin N)) : (uniformCircuit L).size=L.length := by simp [uniformCircuit,Circuit.size]
theorem uniformCircuit_action {N : ℕ} (L : List (Fin N)) (hL : L.Nodup) :
    act (uniformCircuit L).unitary (zeroKet N)=uniformOn L := by
  induction L with
  | nil => rw [uniform_nil]; simp [uniformCircuit,Circuit.unitary,act_one]
  | cons w L ih =>
    obtain ⟨hw,hL'⟩ := List.nodup_cons.mp hL
    have he : uniformCircuit (w::L)=uniformCircuit L++[gateH w] := by simp [uniformCircuit]
    rw [he,circuit_unitary_append,act_mul,ih hL',uniform_step L w hw]

theorem uniform_all (N : ℕ) : uniformOn (List.finRange N)=plusM N := by
  ext x
  simp [uniformOn,plusM,scale,List.mem_finRange]
theorem uniform_full (N : ℕ) :
    ∃ H : Circuit CliffordT N, H.size=N ∧ act H.unitary (zeroKet N)=plusM N := by
  refine ⟨uniformCircuit (List.finRange N),by simp [uniformCircuit_size],?_⟩
  rw [uniformCircuit_action _ (List.nodup_finRange _),uniform_all]

theorem plusM_norm (N : ℕ) : ‖plusM N‖=1 := by
  obtain ⟨H,_,hH⟩ := uniform_full N
  rw [←hH,act_norm_of_mem_unitaryGroup (cliffordT_circuit_unitary H) _]
  simp [zeroKet,ket]
end
end PrepareUniform
end

section
theorem normalize_close {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v ψ : E) (p e : ℝ) (hψ : ‖ψ‖=1) (hp : 0<p) (he : 0 ≤ e) (hsmall : e<p)
    (h : ‖v-p•ψ‖ ≤ e) :
    0<‖v‖ ∧ ‖(‖v‖⁻¹)•v-ψ‖ ≤ 2*e/p := by
  have hnorm : ‖p•ψ‖=p := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp,hψ,mul_one]
  have hdist : |‖v‖-p| ≤ e := by
    have hh := abs_norm_sub_norm_le v (p•ψ)
    rw [hnorm] at hh
    exact hh.trans h
  have hv : 0<‖v‖ := by
    have hh := (abs_le.mp hdist).1
    linarith
  refine ⟨hv,?_⟩
  have ha : ‖(‖v‖⁻¹)•v-p⁻¹•v‖ = |‖v‖-p|/p := by
    rw [←sub_smul,norm_smul,Real.norm_eq_abs]
    have h' : ‖v‖⁻¹-p⁻¹=(p-‖v‖)/(‖v‖*p) := by field_simp <;> ring
    rw [h',abs_div,abs_of_pos (mul_pos hv hp),abs_sub_comm]
    field_simp
  have hb : ‖p⁻¹•v-ψ‖  ≤  e/p := by
    have hh : p⁻¹•(v-p•ψ)=p⁻¹•v-ψ := by
      rw [smul_sub,smul_smul,inv_mul_cancel₀ hp.ne',one_smul]
    rw [←hh,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
    exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hp.le)).trans_eq (by ring)
  calc
    _  ≤  ‖(‖v‖⁻¹)•v-p⁻¹•v‖+‖p⁻¹•v-ψ‖ := by
      rw [show (‖v‖⁻¹) • v - ψ = ((‖v‖⁻¹) • v - p⁻¹ • v) + (p⁻¹ • v - ψ) by abel]
      exact norm_add_le _ _
    _  ≤  e/p+e/p := add_le_add (by rw [ha]; exact div_le_div_of_nonneg_right hdist hp.le) hb
    _ = _ := by ring
end

section
open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement
open PrepareVector PrepareTensor PrepareUniform Lemma13Helper
namespace PrepareFiber
noncomputable section
open scoped BigOperators
set_option maxHeartbeats 4000000

def fiberState {r : ℕ} (P : Qubits r → Prop) [DecidablePred P] :
    EuclideanSpace ℂ (Qubits r) :=
  WithLp.toLp 2 fun x => if P x then scale^r else 0

theorem scale_norm_sq : ‖scale‖^2 = (1:ℝ)/2 := by
  simp [scale, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem fiber_norm_sq {r : ℕ} (P : Qubits r → Prop) [DecidablePred P] :
    ‖fiberState P‖^2 = ((Finset.univ.filter P).card : ℝ)/2^r := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [fiberState, WithLp.ofLp_toLp]
  have h (x : Qubits r) : ‖(if P x then scale^r else 0)‖^2 =
      if P x then ((1:ℝ)/2)^r else 0 := by
    split_ifs
    · rw [norm_pow, ←pow_mul, Nat.mul_comm, pow_mul, scale_norm_sq]
    · simp
  simp_rw [h]
  rw [←Finset.sum_filter]
  simp [div_pow, div_eq_mul_inv]

theorem fiber_decompose {r b K : ℕ} (f : Qubits r → Option (Fin (K+1)))
    (hK : K < 2^b) (pos : ∀ k : Fin (K+1), 0 < (Finset.univ.filter (fun x => f x=some k)).card) :
    ∃ g : Fin (K+1) → EuclideanSpace ℂ (Qubits r), (∀ k, ‖g k‖=1) ∧
      (∑ k : Fin (K+1), kTensor b k (fiberState (fun x => f x=some k))) =
      ∑ k : Fin (K+1),
        (Real.sqrt (((Finset.univ.filter (fun x => f x=some k)).card:ℝ)/2^r):ℂ) • kTensor b k (g k) := by
  classical
  let v (k : Fin (K+1)) := fiberState (fun x => f x=some k)
  have hn (k : Fin (K+1)) : ‖v k‖ = Real.sqrt (((Finset.univ.filter (fun x => f x=some k)).card:ℝ)/2^r) := by
    rw [←fiber_norm_sq]
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  have hp (k : Fin (K+1)) : 0<‖v k‖ := by rw [hn]; exact Real.sqrt_pos.2 (div_pos (by exact_mod_cast pos k) (by positivity))
  let g (k : Fin (K+1)) := ((‖v k‖:ℂ)⁻¹) • v k
  refine ⟨g,?_,?_⟩
  · intro k
    simp [g,norm_smul,abs_of_nonneg (norm_nonneg (v k)), (hp k).ne']
  · apply Finset.sum_congr rfl
    intro k _
    rw [←hn]
    ext z
    let p := splitBits b r z
    have hz : Fin.append p.1 p.2=z := (splitBits b r).symm_apply_apply z
    rw [←hz]
    simp only [kTensor_apply, g, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    have hm : (‖v k‖ : ℂ) ≠ 0 := by exact_mod_cast (hp k).ne'
    field_simp
    rfl
end
end PrepareFiber
end

section
open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement
open PrepareVector PrepareTensor PrepareUniform Lemma13Helper
namespace PrepareRelabel
noncomputable section
set_option maxHeartbeats 4000000

def relabelVec {n m : ℕ} (e : Fin n ≃ Fin m) (v : EuclideanSpace ℂ (Qubits n)) :
    EuclideanSpace ℂ (Qubits m) := WithLp.toLp 2 fun z => v (z ∘ e)

def relabelBits {n m : ℕ} (e : Fin n ≃ Fin m) (x : Qubits n) : Qubits m :=
  x ∘ e.symm

theorem relabel_ket {n m : ℕ} (e : Fin n ≃ Fin m) (z : Qubits n) :
    relabelVec e (ket z) = ket (relabelBits e z) := by
  ext x
  simp only [relabelVec,relabelBits,WithLp.ofLp_toLp,ket,PiLp.single_apply]
  have h : x ∘ e = z ↔ x = z ∘ e.symm := by
    constructor
    · intro h; funext i
      have hh := congrFun h (e.symm i)
      simpa using hh
    · intro h; rw [h]; funext i; simp
  simp only [h]

theorem relabel_act {n m : ℕ} (e : Fin n ≃ Fin m) (A : Matrix (Qubits n) (Qubits n) ℂ)
    (v : EuclideanSpace ℂ (Qubits n)) :
    act (embedOp A e.toEmbedding) (relabelVec e v) = relabelVec e (act A v) := by
  ext y
  change (∑ z : Qubits m, embedOp A e.toEmbedding y z * v (z ∘ e)) = ∑ z : Qubits n, A (y ∘ e) z * v z
  have h (z : Qubits m) : embedOp A e.toEmbedding y z = A (y ∘ e) (z ∘ e) := by
    unfold embedOp
    simp
  simp_rw [h]
  let E : Qubits m ≃ Qubits n :=
    { toFun := fun z => z ∘ e
      invFun := fun z => z ∘ e.symm
      left_inv := by intro z; funext i; simp
      right_inv := by intro z; funext i; simp }
  exact Equiv.sum_comp E (fun z => A (y ∘ e) z * v z)

theorem relabel_zero {n m : ℕ} (e : Fin n ≃ Fin m) :
    relabelVec e (zeroKet n) = zeroKet m := by
  rw [zeroKet,relabel_ket]
  rfl

theorem relabel_circuit {n m : ℕ} (e : Fin n ≃ Fin m) (U : Circuit CliffordT n) :
    act (embedCircuit e.toEmbedding U).unitary (zeroKet m) =
      relabelVec e (act U.unitary (zeroKet n)) := by
  rw [←relabel_zero e,embedCircuit_unitary,relabel_act]

theorem ket_sum {r : ℕ} :
    plusM r = scale^r • ∑ x : Qubits r, ket x := by
  ext y
  simp [plusM,scale,ket,PiLp.single_apply]

theorem initial_uniform (r b : ℕ) :
    ∃ H : Circuit CliffordT (r+b), H.size=r ∧
      act H.unitary (zeroKet (r+b)) =
        scale^r • ∑ x : Qubits r, ket (Fin.append x (fun _ : Fin b => false)) := by
  obtain ⟨U,hs,hu⟩ := uniform_full r
  refine ⟨embedCircuit (leftEmb r b) U,by rw [embedCircuit_size,hs],?_⟩
  have hz : zeroKet (r+b)=tensorBits (zeroKet r) (zeroKet b) := by
    rw [zeroKet,zeroKet,zeroKet,tensor_ket]
    congr 1
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  rw [hz,embedCircuit_unitary,act_left,hu]
  ext z
  let p := splitBits r b z
  have hp : Fin.append p.1 p.2=z := (splitBits r b).symm_apply_apply z
  rw [←hp,tensor_apply]
  simp only [plusM,zeroKet,ket,PiLp.single_apply,WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul,WithLp.ofLp_toLp,WithLp.ofLp_sum]
  have he (x : Qubits r) : Fin.append p.1 p.2 = Fin.append x (fun _ : Fin b => false) ↔ p.1=x ∧ p.2=(fun _ : Fin b => false) := by
    constructor
    · intro h
      have := (splitBits r b).symm.injective (show (splitBits r b).symm (p.1,p.2) = (splitBits r b).symm (x,fun _ => false) from h)
      simpa only [Prod.mk.injEq] using this
    · rintro ⟨h₁,h₂⟩; rw [h₁,h₂]
  simp only [WithLp.ofLp_sum,Finset.sum_apply,PiLp.single_apply,he]
  by_cases h : p.2=(fun _ : Fin b => false) <;> simp [h,scale]
end
end PrepareRelabel
end

section
open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement
open PrepareVector PrepareTensor PrepareUniform Lemma13Helper PrepareRelabel PrepareFiber
namespace PrepareSamplerQuantum
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

def samplerWire (r b s : ℕ) : Fin ((r+(1+b))+s) ↪ Fin ((b+r)+(s+1)) :=
  ⟨fun i => ⟨if i.val<r then b+i.val else if i.val=r then b+r+s else
      if i.val<r+1+b then i.val-r-1 else i.val-1,by
        split_ifs <;> have := i.isLt <;> omega⟩,
    by intro i j h
       have hh := congrArg Fin.val h
       dsimp at hh
       apply Fin.ext
       split_ifs at hh <;> have := i.isLt <;> have := j.isLt <;> omega⟩

theorem samplerWire_val (r b s : ℕ) (i : Fin ((r+(1+b))+s)) :
    (samplerWire r b s i).val = if i.val<r then b+i.val else if i.val=r then b+r+s else
      if i.val<r+1+b then i.val-r-1 else i.val-1 := rfl

def samplerPerm (r b s : ℕ) : Fin ((r+(1+b))+s) ≃ Fin ((b+r)+(s+1)) :=
  Equiv.ofBijective (samplerWire r b s) ⟨(samplerWire r b s).injective,
    (Finite.injective_iff_surjective_of_equiv (finCongr (by omega : (r+(1+b))+s=(b+r)+(s+1)))).mp (samplerWire r b s).injective⟩

def outBits {r b s : ℕ} (x : Qubits r) (y : Qubits (1+b)) :
    Qubits ((b+r)+(s+1)) :=
  Fin.append (Fin.append (fun i : Fin b => y (Fin.natAdd 1 i)) x)
    (Fin.append (fun _ : Fin s => false) (fun _ : Fin 1 => y 0))

theorem samplerPerm_bits {r b s : ℕ} (x : Qubits r) (y : Qubits (1+b)) :
    relabelBits (samplerPerm r b s) (Fin.append (Fin.append x y) (fun _ : Fin s => false)) =
      outBits (s:=s) x y := by
  funext j
  obtain ⟨i,rfl⟩ := (samplerPerm r b s).surjective j
  change relabelBits (samplerPerm r b s) _ ((samplerPerm r b s) i)=_
  simp only [relabelBits,Function.comp_apply,Equiv.symm_apply_apply]
  change _ = outBits (s:=s) x y (samplerWire r b s i)
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) j
    · have he : samplerWire r b s (Fin.castAdd s (Fin.castAdd (1+b) a)) =
          Fin.castAdd (s+1) (Fin.natAdd b a) := by
        apply Fin.ext
        simp [samplerWire_val, show a.val<r from a.isLt]
      rw [he]; simp [outBits]
    · refine Fin.addCases (fun a => ?_) (fun a => ?_) a
      · have ha : a=0 := Subsingleton.elim _ _
        subst a
        have he : samplerWire r b s (Fin.castAdd s (Fin.natAdd r (Fin.castAdd b (0:Fin 1)))) =
            Fin.natAdd (b+r) (Fin.natAdd s (0:Fin 1)) := by
          apply Fin.ext
          simp [samplerWire_val]
        rw [he]; simp [outBits]; congr 1
      · have he : samplerWire r b s (Fin.castAdd s (Fin.natAdd r (Fin.natAdd 1 a))) =
            Fin.castAdd (s+1) (Fin.castAdd r a) := by
          apply Fin.ext
          simp [samplerWire_val, show r+1+a.val<r+1+b by omega]
          omega
        rw [he]; simp [outBits]
  · have he : samplerWire r b s (Fin.natAdd (r+(1+b)) j) =
        Fin.natAdd (b+r) (Fin.castAdd 1 j) := by
      apply Fin.ext
      simp [samplerWire_val]; split_ifs <;> omega
    rw [he]; simp [outBits]

theorem relabel_sum {n m : ℕ} (e : Fin n ≃ Fin m) {I : Type*} [Fintype I]
    (v : I → EuclideanSpace ℂ (Qubits n)) (a : ℂ) :
    relabelVec e (a • ∑ i, v i) = a • ∑ i, relabelVec e (v i) := by
  ext z; simp [relabelVec]

theorem coherent_output {r b s : ℕ} (f : Qubits r → Qubits (1+b))
    (U : Circuit CliffordT ((r+(1+b))+s))
    (hs : ∀ x : Qubits r,
       act U.unitary (inputState (Fin.append x (fun _ : Fin (1+b) => false)) s)
       = inputState (Fin.append x (f x)) s) :
    ∃ V : Circuit CliffordT ((b+r)+(s+1)), V.size  ≤  r+U.size ∧
      act V.unitary (zeroKet ((b+r)+(s+1))) =
      scale^r • ∑ x : Qubits r, ket (outBits (s:=s) x (f x)) := by
  let e := samplerPerm r b s
  obtain ⟨H,hsize,hH⟩ := initial_uniform r ((1+b)+s)
  let eqn : r+((1+b)+s)=(r+(1+b))+s := by omega
  let H' := embedCircuit (finCongr eqn).toEmbedding H
  have hH' : act H'.unitary (zeroKet ((r+(1+b))+s)) =
       scale^r • ∑ x : Qubits r, inputState (Fin.append x (fun _ : Fin (1+b) => false)) s := by
    rw [relabel_circuit,hH,relabel_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    rw [relabel_ket]
    congr 1
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun a => ?_) (fun a => ?_) j
      · have he : (finCongr eqn).symm (Fin.castAdd s (Fin.castAdd (1+b) a)) =
            Fin.castAdd ((1+b)+s) a := Fin.ext rfl
        unfold relabelBits
        rw [Function.comp_apply,he]
        simp
      · have he : (finCongr eqn).symm (Fin.castAdd s (Fin.natAdd r a)) =
            Fin.natAdd r (Fin.castAdd s a) := Fin.ext rfl
        unfold relabelBits
        rw [Function.comp_apply,he]
        simp
    · have he : (finCongr eqn).symm (Fin.natAdd (r+(1+b)) j) =
          Fin.natAdd r (Fin.natAdd (1+b) j) := Fin.ext (by simp; omega)
      unfold relabelBits
      rw [Function.comp_apply,he]
      simp
  refine ⟨embedCircuit e.toEmbedding (H'++U),?_,?_⟩
  · simp [H',embedCircuit_size,circuit_size_append,hsize]
  · rw [relabel_circuit,circuit_unitary_append,act_mul,hH',act_vsmul,act_sum,relabel_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    rw [hs x,inputState,relabel_ket,samplerPerm_bits]
def labelBits {b : ℕ} (y : Qubits (1+b)) : Qubits b :=
  fun i => y (Fin.natAdd 1 i)

def flagWire (r b s : ℕ) : Fin ((b+r)+(s+1)) :=
  Fin.natAdd (b+r) (Fin.natAdd s (0:Fin 1))

theorem flip_outBits {r b s : ℕ} (x : Qubits r) (y : Qubits (1+b)) :
    Function.update (outBits (s:=s) x y) (flagWire r b s) (!(outBits (s:=s) x y (flagWire r b s))) =
      Fin.append (Fin.append (labelBits y) x)
        (Fin.append (fun _ : Fin s => false) (fun _ : Fin 1 => !y 0)) := by
  funext i
  have hflag : outBits (s:=s) x y (flagWire r b s)=y 0 := by simp [outBits,flagWire]
  rw [hflag]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have hn : Fin.castAdd (s+1) j ≠ flagWire r b s := by
      intro h
      have hh := congrArg Fin.val h
      simp [flagWire] at hh
      omega
    simp [Function.update_of_ne hn,outBits,labelBits]
    rfl
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · have hn : Fin.natAdd (b+r) (Fin.castAdd 1 j) ≠ flagWire r b s := by
        intro h
        have hh := congrArg Fin.val h
        simp [flagWire] at hh
        omega
      simp [Function.update_of_ne hn,outBits,labelBits]
    · have he : j=0 := Subsingleton.elim _ _
      subst j
      simp [flagWire,outBits]

theorem projection_of_output {r b s K : ℕ} (f : Qubits r → Qubits (1+b))
    (F : Qubits r → Option (Fin (K+1)))
    (hF : ∀ x k, F x=some k ↔ f x 0=true ∧ labelBits (f x)=natToBits b k)
    (hs : ∀ x, f x 0=true → ∃ k, F x=some k)
    (V : Circuit CliffordT ((b+r)+(s+1)))
    (hV : act V.unitary (zeroKet ((b+r)+(s+1))) =
      scale^r • ∑ x : Qubits r, ket (outBits (s:=s) x (f x))) :
    let W := V++gateXCircuit (flagWire r b s)
    projZero (act W.unitary (zeroKet ((b+r)+(s+1)))) =
      ∑ k : Fin (K+1), kTensor b k (fiberState (fun x => F x=some k)) := by
  classical
  dsimp only
  rw [circuit_unitary_append,act_mul,hV,act_vsmul,act_sum]
  simp_rw [act_gateX_ket,flip_outBits]
  ext z
  let p := splitBits b r z
  have hp : Fin.append p.1 p.2=z := (splitBits b r).symm_apply_apply z
  rw [←hp]
  simp only [projZero,WithLp.ofLp_toLp,WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul,WithLp.ofLp_sum,Finset.sum_apply,ket,PiLp.single_apply,kTensor_apply,fiberState]
  have happ (x : Qubits r) :
      Fin.append (Fin.append p.1 p.2) (fun _ : Fin (s+1) => false) =
      Fin.append (Fin.append (labelBits (f x)) x) (Fin.append (fun _ : Fin s => false) (fun _ : Fin 1 => !f x 0)) ↔
      p.1=labelBits (f x) ∧ p.2=x ∧ f x 0=true := by
    constructor
    · intro h
      have hh := (splitBits (b+r) (s+1)).symm.injective (show
        (splitBits (b+r) (s+1)).symm (Fin.append p.1 p.2,fun _ => false)=
        (splitBits (b+r) (s+1)).symm (Fin.append (labelBits (f x)) x,Fin.append (fun _ : Fin s => false) (fun _ : Fin 1 => !f x 0)) from h)
      have hh₁ := congrArg Prod.fst hh
      have hh₂ := congrArg Prod.snd hh
      have he := (splitBits b r).symm.injective (show (splitBits b r).symm (p.1,p.2)=(splitBits b r).symm (labelBits (f x),x) from hh₁)
      have hf := congrFun hh₂ (Fin.natAdd s (0:Fin 1))
      simp only [Fin.append_right] at hf
      have hf' : f x 0=true := by
        change false = !f x 0 at hf
        cases hfx : f x 0 <;> simp [hfx] at hf ⊢
      exact ⟨congrArg Prod.fst he,congrArg Prod.snd he,hf'⟩
    · rintro ⟨h₁,h₂,h₃⟩
      rw [h₁,h₂,h₃]
      congr 1
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  simp_rw [happ]
  have hsum : (∑ x : Qubits r, if p.1=labelBits (f x) ∧ p.2=x ∧ f x 0=true then (1:ℂ) else 0) =
      if p.1=labelBits (f p.2) ∧ f p.2 0=true then 1 else 0 := by
    rw [Finset.sum_eq_single p.2]
    · simp
    · intro x _ hx
      simp [hx,Ne.symm hx]
    · simp
  rw [hsum]
  by_cases hex : ∃ k, F p.2=some k
  · obtain ⟨k,he⟩ := hex
    have hk := (hF p.2 k).mp he
    rw [Finset.sum_eq_single k]
    · simp [he,hk.1,hk.2]
    · intro j _ hj
      simp [he,hj,Ne.symm hj]
    · simp
  · have hf : f p.2 0=false := by
      cases h : f p.2 0
      · rfl
      · exact False.elim (hex (hs p.2 h))
    simp only [hf,Bool.false_eq_true,and_false,if_false,mul_zero]
    apply Eq.symm
    apply Finset.sum_eq_zero
    intro k _
    have hk : F p.2≠some k := fun h => hex ⟨k,h⟩
    simp [hk]

theorem coherent_sampler_generic {r b s K : ℕ} (f : Qubits r → Qubits (1+b))
    (F : Qubits r → Option (Fin (K+1)))
    (hK : K<2^b)
    (hF : ∀ x k, F x=some k ↔ f x 0=true ∧ labelBits (f x)=natToBits b k)
    (hs : ∀ x, f x 0=true → ∃ k, F x=some k)
    (pos : ∀ k : Fin (K+1), 0 < (Finset.univ.filter (fun x => F x=some k)).card)
    (U : Circuit CliffordT ((r+(1+b))+s))
    (hU : ∀ x : Qubits r,
       act U.unitary (inputState (Fin.append x (fun _ : Fin (1+b) => false)) s)
       = inputState (Fin.append x (f x)) s) :
    ∃ W : Circuit CliffordT ((b+r)+(s+1)), W.size ≤ r+U.size+6 ∧
      ∃ g : Fin (K+1) → EuclideanSpace ℂ (Qubits r), (∀ k, ‖g k‖=1) ∧
        projZero (act W.unitary (zeroKet ((b+r)+(s+1)))) =
        ∑ k : Fin (K+1), (Real.sqrt (((Finset.univ.filter (fun x => F x=some k)).card:ℝ)/2^r):ℂ) • kTensor b k (g k) := by
  obtain ⟨V,hVsize,hV⟩ := coherent_output f U hU
  obtain ⟨g,hg,hdecomp⟩ := fiber_decompose F hK pos
  refine ⟨V++gateXCircuit (flagWire r b s),?_,g,hg,?_⟩
  · rw [circuit_size_append,gateXCircuit_size]; omega
  · exact (projection_of_output f F hF hs V hV).trans hdecomp

end
end PrepareSamplerQuantum
end

section
open Finset
open scoped BigOperators
namespace PrepareGeometric
noncomputable section
def signedWeight {L : ℕ} (d : Fin L → Bool) (i : Fin L) : ℝ :=
  ((1:ℝ)/2)^(i.val+1)*(if d i then -1 else 1)

def truncatedWeight {L : ℕ} (k : ℕ) (d : Fin L → Bool) : ℝ :=
  ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin L => ∑ i, ((f i).val+1) ≤ L),
    ∏ i : Fin k, signedWeight d (f i)

theorem geom_three_quarters (L : ℕ) :
    (∑ i : Fin L, ((3:ℝ)/4)^(i.val+1)) ≤ 3 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,zero_add,pow_one,Fin.val_succ]
    have h : (∑ i : Fin L, ((3:ℝ)/4)^(i.val+1+1)) =
        (3:ℝ)/4 * ∑ i : Fin L, ((3:ℝ)/4)^(i.val+1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ]
      ring
    rw [h]
    linarith

theorem signed_abs {L : ℕ} (d : Fin L → Bool) (i : Fin L) :
    |signedWeight d i|=((1:ℝ)/2)^(i.val+1) := by
  unfold signedWeight
  rw [abs_mul,abs_of_nonneg (by positivity)]
  cases d i <;> norm_num

theorem signed_tail_bound (L k : ℕ) (d : Fin L → Bool) :
    |(∑ i : Fin L, signedWeight d i)^k-truncatedWeight k d|  ≤ 
      ((2:ℝ)/3)^L*3^k := by
  classical
  let P (f : Fin k → Fin L) : Prop := ∑ i, ((f i).val+1) ≤ L
  let T (f : Fin k → Fin L) := ∏ i : Fin k, signedWeight d (f i)
  let Bad := Finset.univ.filter (fun f : Fin k → Fin L => ¬P f)
  have hfull : (∑ i : Fin L, signedWeight d i)^k=∑ f : Fin k → Fin L, T f := Fintype.sum_pow _ _
  have hsplit : (∑ f : Fin k → Fin L, T f)=truncatedWeight k d+∑ f ∈ Bad,T f := by
    exact (Finset.sum_filter_add_sum_filter_not (s:=Finset.univ) (p:=P) (f:=T)).symm
  rw [hfull,hsplit]
  simp only [add_sub_cancel_left]
  calc
    _  ≤  ∑ f ∈ Bad, |T f| := Finset.abs_sum_le_sum_abs _ _
    _  ≤  ∑ f ∈ Bad, ((2:ℝ)/3)^L * ∏ i : Fin k, ((3:ℝ)/4)^((f i).val+1) := by
      apply Finset.sum_le_sum
      intro f hf
      have hbad : L<∑ i : Fin k, ((f i).val+1) := by
        have := (Finset.mem_filter.mp hf).2
        change ¬(∑ i : Fin k, ((f i).val+1) ≤ L) at this
        omega
      let s := ∑ i : Fin k, ((f i).val+1)
      unfold T
      rw [Finset.abs_prod]
      simp only [signed_abs,Finset.prod_pow_eq_pow_sum]
      change ((1:ℝ)/2)^s ≤ ((2:ℝ)/3)^L*((3:ℝ)/4)^s
      have hm : ((2:ℝ)/3)^s ≤ ((2:ℝ)/3)^L :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hbad.le
      calc
        _ = ((2:ℝ)/3)^s*((3:ℝ)/4)^s := by rw [←mul_pow]; norm_num
        _  ≤  _ := mul_le_mul_of_nonneg_right hm (by positivity)
    _  ≤  ∑ f : Fin k → Fin L, ((2:ℝ)/3)^L * ∏ i : Fin k, ((3:ℝ)/4)^((f i).val+1) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intro f _ _; positivity)
    _ = ((2:ℝ)/3)^L*(∑ i : Fin L, ((3:ℝ)/4)^(i.val+1))^k := by
      rw [Fintype.sum_pow,Finset.mul_sum]
    _  ≤  _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (geom_three_quarters L) _) (by positivity)

theorem geom_half (L : ℕ) :
    (∑ i : Fin L, ((1:ℝ)/2)^(i.val+1)) = 1-((1:ℝ)/2)^L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,zero_add,pow_one,Fin.val_succ]
    have h : (∑ i : Fin L, ((1:ℝ)/2)^(i.val+1+1)) =
        (1:ℝ)/2 * ∑ i : Fin L, ((1:ℝ)/2)^(i.val+1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ]
      ring
    rw [h,ih,pow_succ]
    ring

theorem signed_sum_bound {L : ℕ} (d : Fin L → Bool) : |∑ i, signedWeight d i| ≤ 1 := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simp only [signed_abs,geom_half]
  have : 0 ≤ ((1:ℝ)/2)^L := by positivity
  linarith

theorem dyadic_digits (L : ℕ) (hL : 1 ≤ L) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∃ d : Fin L → Bool, |(∑ i, signedWeight d i)-q| ≤ 3*((1:ℝ)/2)^L := by
  let t := ⌊(1-q)*2^L/2⌋₊
  have hpos : 0 ≤ (1-q)*(2:ℝ)^L/2 := by positivity
  have ht : (t:ℝ) ≤ (1-q)*(2:ℝ)^L/2 := Nat.floor_le hpos
  have htf : (1-q)*(2:ℝ)^L/2 < (t:ℝ)+1 := Nat.lt_floor_add_one _
  have htbound : t<2^L := by
    have hpow : (0:ℝ)<(2:ℝ)^L := by positivity
    have hmul := mul_le_mul_of_nonneg_right (show 1-q ≤ 1 by linarith) hpow.le
    exact_mod_cast (show (t:ℝ)<(2:ℝ)^L by linarith)
  let d := QAlgorithms.natToBits L t
  refine ⟨d,?_⟩
  have hbits : QAlgorithms.bitsToNat d=t := by
    unfold d
    rw [←QAlgorithms.bitsEquivFin_apply]
    simp [QAlgorithms.natToBits,Nat.mod_eq_of_lt htbound]
  have hweighted : ∑ i : Fin L, (if d i then ((1:ℝ)/2)^(i.val+1) else 0) =
      (t:ℝ)/(2:ℝ)^L := by
    rw [←hbits]
    unfold QAlgorithms.bitsToNat
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : d i=true
    · simp only [hi,if_true]
      have he : L=(L-1-i.val)+(i.val+1) := by have := i.isLt; omega
      have hpow : (2:ℝ)^L=(2:ℝ)^(L-1-i.val)*(2:ℝ)^(i.val+1) := by
        rw [←pow_add,←he]
      rw [hpow]
      rw [div_pow,one_pow]
      field_simp
    · simp [hi]
  have hsum : ∑ i, signedWeight d i =
      1-((1:ℝ)/2)^L-2*(t:ℝ)/(2:ℝ)^L := by
    have hpoint (i : Fin L) : signedWeight d i =
        ((1:ℝ)/2)^(i.val+1)-2*(if d i then ((1:ℝ)/2)^(i.val+1) else 0) := by
      unfold signedWeight
      cases d i <;> simp <;> ring
    simp_rw [hpoint]
    rw [Finset.sum_sub_distrib,←Finset.mul_sum,geom_half,hweighted]
    ring
  rw [hsum,div_pow,one_pow]
  have hpow : 0<(2:ℝ)^L := by positivity
  apply abs_le.mpr
  constructor
  · field_simp [hpow.ne']
    nlinarith
  · field_simp [hpow.ne']
    nlinarith

theorem reweight_approx (L k : ℕ) (hL : 1 ≤ L) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∃ d : Fin L → Bool, |truncatedWeight k d-q^k| ≤ 
       3*(k:ℝ)*((1:ℝ)/2)^L+((2:ℝ)/3)^L*3^k := by
  obtain ⟨d,hd⟩ := dyadic_digits L hL q hq0 hq1
  refine ⟨d,?_⟩
  let a := ∑ i, signedWeight d i
  have ha : |a| ≤ 1 := signed_sum_bound d
  have hb : |q| ≤ 1 := by simpa [abs_of_nonneg hq0] using hq1
  have hpow : |a^k-q^k| ≤ 3*(k:ℝ)*((1:ℝ)/2)^L := by
    have h := abs_pow_sub_pow_le (a:=a) (b:=q) (n:=k)
    have hmax : max |a| |q| ≤ 1 := max_le ha hb
    have hpow : (max |a| |q|)^(k-1) ≤ 1 := by
      exact pow_le_one₀ (le_trans (abs_nonneg _) (le_max_left _ _)) hmax
    calc
      _  ≤  |a-q| * (k:ℝ) * (max |a| |q|)^(k-1) := h
      _  ≤  (3*((1:ℝ)/2)^L)*(k:ℝ)*1 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right hd (by positivity)) hpow (by positivity) (by positivity)
      _ = _ := by ring
  have ht : |truncatedWeight k d-a^k| ≤ ((2:ℝ)/3)^L*3^k := by
    rw [abs_sub_comm]
    exact signed_tail_bound L k d
  have htri : |truncatedWeight k d-q^k| ≤ |truncatedWeight k d-a^k|+|a^k-q^k| := by
    rw [show truncatedWeight k d-q^k=(truncatedWeight k d-a^k)+(a^k-q^k) by ring]
    exact abs_add_le _ _
  linarith
end
end PrepareGeometric
end

section
open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement
open PrepareVector PrepareTensor PrepareUniform Lemma13Helper PrepareRelabel
open scoped ComplexConjugate
namespace PrepareOverlap
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

theorem prefix_count (L t : ℕ) (ht : t ≤ L) (u : Qubits L) :
    (Finset.univ.filter (fun x : Qubits L => ∀ i : Fin L, i.val<t → x i=u i)).card = 2^(L-t) := by
  classical
  let h : t+(L-t)=L := by omega
  let e := finCongr h
  let E : Qubits (L-t) → Qubits L := fun x => Fin.append (fun i : Fin t => u (e (Fin.castAdd (L-t) i))) x ∘ e.symm
  have hinj : Function.Injective E := by
    intro x y he
    funext i
    have hh := congrFun he (e (Fin.natAdd t i))
    simpa [E] using hh
  have himg : (Finset.univ.filter (fun x : Qubits L => ∀ i : Fin L, i.val<t → x i=u i)) =
      Finset.univ.image E := by
    ext z
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    constructor
    · intro hz
      refine ⟨fun i => z (e (Fin.natAdd t i)),?_⟩
      funext i
      obtain ⟨i,rfl⟩ := e.surjective i
      simp only [E,Function.comp_apply,Equiv.symm_apply_apply]
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [Fin.append_left]
        exact (hz _ (by change j.val<t; exact j.isLt)).symm
      · simp
    · rintro ⟨x,rfl⟩ i hi
      obtain ⟨j,rfl⟩ := e.surjective i
      simp only [E,Function.comp_apply,Equiv.symm_apply_apply]
      refine Fin.addCases (fun a => ?_) (fun a => ?_) j hi
      · intro; simp
      · intro hh
        exfalso; change t+a.val<t at hh; omega
  rw [himg,Finset.card_image_of_injective _ hinj]
  simp [Qubits,Fintype.card_fun]

theorem scale_pow_real (L : ℕ) : scale^L = ((((Real.sqrt 2)⁻¹)^L:ℝ):ℂ) := by
  simp [scale]

theorem tuple_overlap (M k : ℕ) (ℓ : Fin k → ℕ+) (hℓ : tupleLen ℓ ≤ M) :
    inner ℂ (plusM M) (tuplePlusVec M ℓ) = scale^tupleLen ℓ := by
  classical
  let t := tupleLen ℓ
  rw [PiLp.inner_apply]
  simp only [plusM,tuplePlusVec,WithLp.ofLp_toLp,RCLike.inner_apply,Complex.conj_ofReal]
  have he (z : Qubits M) :
      (if ∀ p : Fin M, p.val<t → z p=tupleBit ℓ p then
        ((((Real.sqrt 2)⁻¹)^(M-t):ℝ):ℂ) else 0) *
      ((((Real.sqrt 2)⁻¹)^M:ℝ):ℂ) =
      if ∀ p : Fin M, p.val<t → z p=tupleBit ℓ p then scale^(M-t)*scale^M else 0 := by
    split_ifs <;> simp [scale]
  dsimp [t] at he
  simp_rw [he]
  rw [←Finset.sum_filter,Finset.sum_const, nsmul_eq_mul, prefix_count M (tupleLen ℓ) hℓ (fun p => tupleBit ℓ p)]
  have hsq : scale^2=(1:ℂ)/2 := by
    rw [scale_pow_real]
    norm_cast
    rw [inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have hpow : M-tupleLen ℓ+M=2*(M-tupleLen ℓ)+tupleLen ℓ := by omega
  rw [←pow_add,hpow,pow_add,pow_mul,hsq]
  push_cast
  rw [←mul_assoc,←mul_pow]
  norm_num

end
end PrepareOverlap
end

section
open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement
open PrepareVector PrepareTensor PrepareUniform Lemma13Helper PrepareRelabel PrepareOverlap
open PrepareGeometric
open scoped ComplexConjugate
namespace PrepareSelectFilter
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

def tagged {r M n b : ℕ} (k : ℕ) (u : EuclideanSpace ℂ (Qubits M))
    (v : EuclideanSpace ℂ (Qubits n)) : EuclideanSpace ℂ (Qubits (r+M+n+b)) :=
  padZero b (tensorBits (kTensor r k u) v)

theorem tagged_select (r M n b k : ℕ) (ℓ : Fin k → ℕ+) (v : EuclideanSpace ℂ (Qubits n)) :
    tagged (r:=r) (b:=b) k (tuplePlusVec M ℓ) v = selectState r M n b k ℓ v := by
  rfl

theorem tagged_smul {r M n b : ℕ} (k : ℕ) (u : EuclideanSpace ℂ (Qubits M))
    (v : EuclideanSpace ℂ (Qubits n)) (a : ℂ) :
    tagged (r:=r) (b:=b) k (a•u) v = a • tagged (r:=r) (b:=b) k u v := by
  ext z
  simp [tagged,tensorBits,padZero,kTensor]; split_ifs <;> ring

theorem tagged_smul_right {r M n b : ℕ} (k : ℕ) (u : EuclideanSpace ℂ (Qubits M))
    (v : EuclideanSpace ℂ (Qubits n)) (a : ℂ) :
    tagged (r:=r) (b:=b) k u (a•v) = a • tagged (r:=r) (b:=b) k u v := by
  ext z
  simp [tagged,tensorBits,padZero,kTensor]; split_ifs <;> ring

theorem tagged_sum {r M n b : ℕ} {I : Type*} [Fintype I] (k : ℕ) (u : I→EuclideanSpace ℂ (Qubits M))
    (v : EuclideanSpace ℂ (Qubits n)) (S : Finset I) :
    tagged (r:=r) (b:=b) k (∑ i∈S,u i) v = ∑ i∈S, tagged (r:=r) (b:=b) k (u i) v := by
  ext z
  simp [tagged,tensorBits,padZero,kTensor,WithLp.ofLp_sum,Finset.mul_sum,Finset.sum_mul]

theorem tagged_norm {r M n b : ℕ} (k : ℕ) (u : EuclideanSpace ℂ (Qubits M))
    (v : EuclideanSpace ℂ (Qubits n)) :
    ‖tagged (r:=r) (b:=b) k u v‖ = ‖u‖*‖v‖ := by
  rw [tagged,padZero_norm,tensor_norm]
  have h : kTensor r k u = tensorBits (ket (natToBits r k)) u := by
    ext z; simp [kTensor,tensorBits,ket,PiLp.single_apply]
  rw [h,tensor_norm]
  simp [ket]

theorem tagged_sub {r M n b : ℕ} (k : ℕ) (u u' : EuclideanSpace ℂ (Qubits M))
    (v : EuclideanSpace ℂ (Qubits n)) :
    tagged (r:=r) (b:=b) k u v-tagged (r:=r) (b:=b) k u' v =
      tagged (r:=r) (b:=b) k (u-u') v := by
  ext z
  simp [tagged,padZero,tensorBits,kTensor]; split_ifs <;> ring

def selEig (n : ℕ) (ℓ : ℕ+) (x : Qubits n) : ℝ :=
  if h : (ℓ : ℕ)  ≤  n then (if x ⟨(ℓ : ℕ) - 1, by have := ℓ.pos; omega⟩ then -1 else 1) else 1

lemma act_selP_ket (n : ℕ) (ℓ : ℕ+) (x : Qubits n) :
    act (selP n ℓ) (ket x) = ((selEig n ℓ x : ℝ) : ℂ) • ket x := by
  ext y
  simp only [act, ket, Matrix.mulVec, dotProduct, selP, Matrix.diagonal_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_toLp]
  rw [Finset.sum_eq_single x]
  · by_cases hyx : y = x
    · subst hyx; unfold selEig; simp only [↓reduceIte]; split_ifs <;> simp
    · simp [hyx]
  · intro b _ hbx; simp [hbx]
  · intro hx; exact absurd (Finset.mem_univ x) hx

lemma act_selProd_ket (n : ℕ) {k : ℕ} (ℓ : Fin k → ℕ+) (x : Qubits n) :
    act (selProd n ℓ) (ket x) = (((∏ j : Fin k, selEig n (ℓ j) x : ℝ) : ℂ)) • ket x := by
  unfold selProd
  induction k with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil, Finset.univ_eq_empty, Finset.prod_empty,
      Complex.ofReal_one, one_smul]
    ext y; simp [act]
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, act_mul, ih (fun i => ℓ i.succ), act_vsmul,
      act_selP_ket, smul_smul, Fin.prod_univ_succ]
    push_cast; ring_nf

def reweightedPhi (M k : ℕ) (d : Qubits M) : EuclideanSpace ℂ (Qubits M) :=
  ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin M => tupleLen (succTuple f) ≤ M),
    (scale^tupleLen (succTuple f) * ((∏ j : Fin k, selEig M (succTuple f j) d : ℝ):ℂ)) • tuplePlusVec M (succTuple f)

theorem phi_sum (M k : ℕ) :
    phiState k M =
      ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin M => tupleLen (succTuple f) ≤ M),
        scale^tupleLen (succTuple f) • tuplePlusVec M (succTuple f) := by
  by_cases hk : k=0
  · subst k
    let f : Fin 0 → Fin M := Fin.elim0
    have h : (Finset.univ.filter (fun f : Fin 0 → Fin M => tupleLen (succTuple f) ≤ M))={f} := by
      ext x; have he : x=f := Subsingleton.elim _ _
      subst x
      simp [tupleLen]
      exact Subsingleton.elim _ _
    rw [h,Finset.sum_singleton]
    simp [phiState,tupleLen,tuplePlusVec,plusM]
  · simp [phiState,hk,scale_pow_real]

theorem select_on_phi {r M b K : ℕ} (U : Circuit CliffordT (r+M+M+b))
    (hU : ∀ k : ℕ, k ≤ K → ∀ ℓ : Fin k → ℕ+, tupleLen ℓ ≤ M → ∀ v : EuclideanSpace ℂ (Qubits M),
        act U.unitary (selectState r M M b k ℓ v)=selectState r M M b k ℓ (act (selProd M ℓ) v))
    (k : ℕ) (hk : k ≤ K) (d : Qubits M) :
    act U.unitary (tagged (r:=r) (b:=b) k (phiState k M) (ket d)) =
      tagged (r:=r) (b:=b) k (reweightedPhi M k d) (ket d) := by
  rw [phi_sum,tagged_sum,act_sum,reweightedPhi,tagged_sum]
  apply Finset.sum_congr rfl
  intro f hf
  have hf' := (Finset.mem_filter.mp hf).2
  rw [tagged_smul,act_vsmul,tagged_select,hU k hk _ hf',←tagged_select,act_selProd_ket,tagged_smul_right,tagged_smul,smul_smul]
theorem tupleLen_succ {M k : ℕ} (f : Fin k → Fin M) :
    tupleLen (succTuple f)=∑ i, ((f i).val+1) := rfl

theorem selEig_succ {M : ℕ} (d : Qubits M) (i : Fin M) :
    selEig M ⟨i.val+1,Nat.succ_pos _⟩ d = if d i then -1 else 1 := by
  unfold selEig
  rw [dif_pos (by change i.val+1 ≤ M; omega)]
  congr 1
  -- the index equality is definitional

theorem reweighted_overlap (M k : ℕ) (d : Qubits M) :
    inner ℂ (plusM M) (reweightedPhi M k d) = (truncatedWeight k d:ℂ) := by
  classical
  unfold reweightedPhi truncatedWeight
  rw [inner_sum]
  push_cast
  simp only [tupleLen_succ]
  apply Finset.sum_congr rfl
  intro f hf
  have hh : tupleLen (succTuple f) ≤ M := (Finset.mem_filter.mp hf).2
  rw [inner_smul_right,tuple_overlap M k (succTuple f) hh]
  have hsq : scale^2=(1:ℂ)/2 := by
    rw [scale_pow_real]
    norm_cast
    rw [inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  -- combine the two identical scale powers, and distribute over tuple coordinates
  have hpow : scale^(∑ i : Fin k, ((f i).val+1)) * scale^tupleLen (succTuple f) =
      ((1:ℂ)/2)^(∑ i : Fin k, ((f i).val+1)) := by
    rw [tupleLen_succ,←pow_add,←two_mul,pow_mul,hsq]
  rw [show scale^(∑ i : Fin k, ((f i).val+1)) * (∏ j : Fin k, (selEig M (succTuple f j) d:ℂ)) * scale^tupleLen (succTuple f) =
      (scale^(∑ i : Fin k, ((f i).val+1)) * scale^tupleLen (succTuple f)) * (∏ j : Fin k, (selEig M (succTuple f j) d:ℂ)) by ring]
  rw [hpow,←Finset.prod_pow_eq_pow_sum]
  push_cast
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  unfold signedWeight
  simp only [succTuple,selEig_succ,Rat.cast_ofNat]
  push_cast
  split_ifs <;> norm_num

end
end PrepareSelectFilter
end

section
open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement
open PrepareVector PrepareTensor PrepareUniform Lemma13Helper
namespace PrepareBasis
noncomputable section
set_option maxHeartbeats 5000000

def flipCircuit {N : ℕ} (L : List (Fin N)) : Circuit CliffordT N :=
  L.reverse.flatMap gateXCircuit

def flipBits {N : ℕ} (L : List (Fin N)) (z : Qubits N) : Qubits N :=
  fun i => if i∈L then !z i else z i

theorem flipCircuit_size {N : ℕ} (L : List (Fin N)) : (flipCircuit L).size=6*L.length := by
  induction L with
  | nil => simp [flipCircuit,Circuit.size]
  | cons w L ih =>
    have h : flipCircuit (w::L)=flipCircuit L++gateXCircuit w := by simp [flipCircuit]
    rw [h,circuit_size_append,gateXCircuit_size,ih,List.length_cons]; omega

theorem flipCircuit_action {N : ℕ} (L : List (Fin N)) (hL : L.Nodup) (z : Qubits N) :
    act (flipCircuit L).unitary (ket z)=ket (flipBits L z) := by
  induction L with
  | nil => simp [flipCircuit,Circuit.unitary,act_one]; congr 1
  | cons w L ih =>
    obtain ⟨hw,hL'⟩ := List.nodup_cons.mp hL
    have h : flipCircuit (w::L)=flipCircuit L++gateXCircuit w := by simp [flipCircuit]
    rw [h,circuit_unitary_append,act_mul,ih hL',act_gateX_ket]
    congr 1
    funext i
    by_cases he : i=w
    · subst i; simp [flipBits,hw]
    · simp [Function.update_of_ne he,flipBits,he]
theorem prepare_basis {N : ℕ} (d : Qubits N) :
    ∃ D : Circuit CliffordT N, D.size ≤ 6*N ∧ act D.unitary (zeroKet N)=ket d := by
  let L := (List.finRange N).filter d
  refine ⟨flipCircuit L,?_,?_⟩
  · rw [flipCircuit_size]
    apply Nat.mul_le_mul_left
    exact (List.length_filter_le ..).trans_eq List.length_finRange
  · rw [zeroKet,flipCircuit_action L ((List.nodup_finRange _).filter _)]
    congr 1
    funext i
    simp [flipBits,L]
end
end PrepareBasis
end

section
open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement
open PrepareVector PrepareTensor PrepareUniform Lemma13Helper PrepareSelectFilter PrepareBasis PrepareRelabel
open scoped ComplexConjugate
namespace PrepareFilterCircuit
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

def tensorCircuit {r b : ℕ} (A : Circuit CliffordT r) (B : Circuit CliffordT b) :
    Circuit CliffordT (r+b) :=
  embedCircuit (leftEmb r b) A ++ embedCircuit (rightEmb r b) B

theorem tensorCircuit_size {r b : ℕ} (A : Circuit CliffordT r) (B : Circuit CliffordT b) :
    (tensorCircuit A B).size=A.size+B.size := by simp [tensorCircuit,circuit_size_append,embedCircuit_size]

theorem tensorCircuit_act {r b : ℕ} (A : Circuit CliffordT r) (B : Circuit CliffordT b)
    (u : EuclideanSpace ℂ (Qubits r)) (v : EuclideanSpace ℂ (Qubits b)) :
    act (tensorCircuit A B).unitary (tensorBits u v) =
       tensorBits (act A.unitary u) (act B.unitary v) := by
  rw [tensorCircuit,circuit_unitary_append,act_mul,embedCircuit_unitary,embedCircuit_unitary,act_left,act_right]

theorem zero_tensor (r b : ℕ) : zeroKet (r+b)=tensorBits (zeroKet r) (zeroKet b) := by
  rw [zeroKet,zeroKet,zeroKet,tensor_ket]
  congr 1; funext i
  refine Fin.addCases (fun i=>?_) (fun i=>?_) i <;> simp

theorem adjoint_zero_inner {n : ℕ} (P : Circuit CliffordT n) (v : EuclideanSpace ℂ (Qubits n)) :
    act (adjointCircuit P).unitary v (fun _ => false) =
      inner ℂ (act P.unitary (zeroKet n)) v := by
  rw [adjointCircuit_unitary]
  rw [zeroKet,act_ket_eq,PiLp.inner_apply]
  simp only [zeroKet,act,Matrix.mulVec,dotProduct,WithLp.ofLp_toLp,Matrix.star_apply,RCLike.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem inner_tensor {r b : ℕ} (u u' : EuclideanSpace ℂ (Qubits r))
    (v v' : EuclideanSpace ℂ (Qubits b)) :
    inner ℂ (tensorBits u v) (tensorBits u' v') = inner ℂ u u' * inner ℂ v v' := by
  simp only [PiLp.inner_apply,RCLike.inner_apply]
  rw [sum_split]
  simp only [tensor_apply,map_mul]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem tensor_project {r b : ℕ} (v : EuclideanSpace ℂ (Qubits r))
    (u : EuclideanSpace ℂ (Qubits b)) :
    projZero (tensorBits v u)=(u (fun _=>false)) • v := by
  ext x
  simp [projZero,tensor_apply,mul_comm]

theorem ket_tensor_label {r b : ℕ} (k : ℕ) (u : EuclideanSpace ℂ (Qubits b)) :
    kTensor r k u=tensorBits (ket (natToBits r k)) u := by
  ext z; simp [kTensor,tensorBits,ket,PiLp.single_apply]

theorem tag_reassoc {r M n b : ℕ} (k : ℕ) (u : EuclideanSpace ℂ (Qubits M))
    (v : EuclideanSpace ℂ (Qubits n)) :
    relabelVec (finCongr (by omega : r+M+n+b=r+((M+n)+b))) (tagged k u v (r:=r) (b:=b)) =
      kTensor r k (padZero b (tensorBits u v)) := by
  ext z
  simp only [relabelVec,tagged,padZero,tensorBits,kTensor,WithLp.ofLp_toLp,Function.comp_apply,finCongr_apply]
  have h₁ (i : Fin r) : Fin.cast (by omega : r+M+n+b=r+(M+n+b)) (Fin.castAdd b (Fin.castAdd n (Fin.castAdd M i))) =
      Fin.castAdd (M+n+b) i := Fin.ext rfl
  have h₂ (i : Fin M) : Fin.cast (by omega : r+M+n+b=r+(M+n+b)) (Fin.castAdd b (Fin.castAdd n (Fin.natAdd r i))) =
      Fin.natAdd r (Fin.castAdd b (Fin.castAdd n i)) := Fin.ext rfl
  have h₃ (i : Fin n) : Fin.cast (by omega : r+M+n+b=r+(M+n+b)) (Fin.castAdd b (Fin.natAdd (r+M) i)) =
      Fin.natAdd r (Fin.castAdd b (Fin.natAdd M i)) := Fin.ext (by simp; omega)
  have h₄ (i : Fin b) : Fin.cast (by omega : r+M+n+b=r+(M+n+b)) (Fin.natAdd (r+M+n) i) =
      Fin.natAdd r (Fin.natAdd (M+n) i) := Fin.ext (by simp; omega)
  simp_rw [h₁,h₂,h₃,h₄]
  ring
theorem kTensor_norm {r b : ℕ} (k : ℕ) (u : EuclideanSpace ℂ (Qubits b)) :
    ‖kTensor r k u‖=‖u‖ := by
  rw [ket_tensor_label,tensor_norm]
  simp [ket]

theorem kTensor_sub {r b : ℕ} (k : ℕ) (u v : EuclideanSpace ℂ (Qubits b)) :
    kTensor r k u-kTensor r k v=kTensor r k (u-v) := by
  ext z; simp [kTensor]; split_ifs <;> ring

theorem tensor_sub_left {r b : ℕ} (u u' : EuclideanSpace ℂ (Qubits r)) (v : EuclideanSpace ℂ (Qubits b)) :
    tensorBits u v-tensorBits u' v=tensorBits (u-u') v := by
  ext z; simp [tensorBits]; ring

theorem padZero_sub {r b : ℕ} (u v : EuclideanSpace ℂ (Qubits r)) :
    padZero b u-padZero b v=padZero b (u-v) := by
  ext z; simp [padZero]; split_ifs <;> ring

theorem tag_assoc_dist {r M n b : ℕ} (k : ℕ) (u u' : EuclideanSpace ℂ (Qubits M)) (v : EuclideanSpace ℂ (Qubits n)) :
    ‖kTensor r k (padZero b (tensorBits u v))-kTensor r k (padZero b (tensorBits u' v))‖ = ‖u-u'‖*‖v‖ := by
  rw [kTensor_sub,padZero_sub,tensor_sub_left,kTensor_norm,padZero_norm,tensor_norm]

theorem kTensor_smul {r b : ℕ} (k : ℕ) (u : EuclideanSpace ℂ (Qubits b)) (a : ℂ) :
    kTensor r k (a•u)=a•kTensor r k u := by
  ext z; simp [kTensor]

theorem project_label {r b : ℕ} (k : ℕ) (P : Circuit CliffordT b) (u : EuclideanSpace ℂ (Qubits b)) :
    projZero (act (embedCircuit (rightEmb r b) (adjointCircuit P)).unitary (kTensor r k u)) =
      (inner ℂ (act P.unitary (zeroKet b)) u) • ket (natToBits r k) := by
  rw [ket_tensor_label,embedCircuit_unitary,act_right,tensor_project,adjoint_zero_inner]

theorem reweighted_inner {M b k : ℕ} (d : Qubits M) :
    inner ℂ (padZero b (tensorBits (plusM M) (ket d))) (padZero b (tensorBits (reweightedPhi M k d) (ket d))) =
      (PrepareGeometric.truncatedWeight k d:ℂ) := by
  rw [←tensor_padZero,←tensor_padZero,inner_tensor,inner_tensor,reweighted_overlap]
  simp [ket,zeroKet]

theorem act_sub {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (u v : EuclideanSpace ℂ ι) :
    act A u-act A v=act A (u-v) := by
  ext z; simp [act,Matrix.mulVec_sub]

theorem proj_sub {r b : ℕ} (u v : EuclideanSpace ℂ (Qubits (r+b))) :
    projZero u-projZero v=projZero (u-v) := by rfl

theorem proj_norm_diff {r b : ℕ} (U : Circuit CliffordT (r+b)) (u v : EuclideanSpace ℂ (Qubits (r+b))) :
    ‖projZero (act U.unitary u)-projZero (act U.unitary v)‖ ≤ ‖u-v‖ := by
  rw [proj_sub,act_sub]
  exact (projZero_norm _).trans_eq (act_norm_of_mem_unitaryGroup (cliffordT_circuit_unitary U) _)

end
end PrepareFilterCircuit
end

section
open PrepareGeometric
namespace PreparePrecision
noncomputable section
set_option maxHeartbeats 5000000
theorem reweight_uniform (L : ℕ) (hL : 1 ≤ L) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∃ d : Fin L → Bool, ∀ k : ℕ, |truncatedWeight k d-q^k| ≤ 
       3*(k:ℝ)*((1:ℝ)/2)^L+((2:ℝ)/3)^L*3^k := by
  obtain ⟨d,hd⟩ := dyadic_digits L hL q hq0 hq1
  refine ⟨d,?_⟩
  intro k
  let a := ∑ i, signedWeight d i
  have ha : |a| ≤ 1 := signed_sum_bound d
  have hb : |q| ≤ 1 := by simpa [abs_of_nonneg hq0] using hq1
  have hpow : |a^k-q^k| ≤ 3*(k:ℝ)*((1:ℝ)/2)^L := by
    have h := abs_pow_sub_pow_le (a:=a) (b:=q) (n:=k)
    have hmax : max |a| |q| ≤ 1 := max_le ha hb
    have hpow : (max |a| |q|)^(k-1) ≤ 1 := by
      exact pow_le_one₀ (le_trans (abs_nonneg _) (le_max_left _ _)) hmax
    calc
      _  ≤  |a-q| * (k:ℝ) * (max |a| |q|)^(k-1) := h
      _  ≤  (3*((1:ℝ)/2)^L)*(k:ℝ)*1 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right hd (by positivity)) hpow (by positivity) (by positivity)
      _ = _ := by ring
  have ht : |truncatedWeight k d-a^k| ≤ ((2:ℝ)/3)^L*3^k := by
    rw [abs_sub_comm]
    exact signed_tail_bound L k d
  have htri : |truncatedWeight k d-q^k| ≤ |truncatedWeight k d-a^k|+|a^k-q^k| := by
    rw [show truncatedWeight k d-q^k=(truncatedWeight k d-a^k)+(a^k-q^k) by ring]
    exact abs_add_le _ _
  linarith

theorem half_cancel (a b : ℕ) (h : b ≤ a) :
    (2:ℝ)^b*((1:ℝ)/2)^a=((1:ℝ)/2)^(a-b) := by
  have ha : a=b+(a-b) := (Nat.add_sub_of_le h).symm
  nth_rw 1 [ha]
  rw [pow_add,←mul_assoc,←mul_pow]
  norm_num

theorem precision (K m : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    let L := 24*(K+m+1)
    ∃ d : Fin L → Bool, ∀ k ≤ K, |truncatedWeight k d-q^k| ≤ ((1:ℝ)/2)^(m+2) := by
  dsimp only
  let L := 24*(K+m+1)
  obtain ⟨d,hd⟩ := reweight_uniform L (by dsimp [L]; omega) q hq0 hq1
  refine ⟨d,?_⟩
  intro k hk
  have hkpow : (k:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast k.lt_two_pow_self.le
  have h1 : 3*(k:ℝ)*((1:ℝ)/2)^L ≤ ((1:ℝ)/2)^(m+3) := by
    calc
      _  ≤  (2:ℝ)^(k+2)*((1:ℝ)/2)^L := by
        rw [pow_add]; norm_num
        nlinarith only [hkpow, show (0:ℝ) ≤ (k:ℝ) by positivity]
      _ = ((1:ℝ)/2)^(L-(k+2)) := by
        have hh : k+2 ≤ L := by dsimp [L]; omega
        exact half_cancel L (k+2) hh
      _  ≤  _ := by
        apply (pow_le_pow_iff_right_of_lt_one₀ (by norm_num : (0:ℝ)<1/2) (by norm_num : (1:ℝ)/2<1)).2
        dsimp [L]; omega
  have h2 : ((2:ℝ)/3)^L*3^k ≤ ((1:ℝ)/2)^(m+3) := by
    have hL : L=2*(12*(K+m+1)) := by dsimp [L]; omega
    calc
      _ = (((2:ℝ)/3)^2)^(12*(K+m+1))*3^k := by rw [hL,pow_mul]
      _  ≤  ((1:ℝ)/2)^(12*(K+m+1)) * (2:ℝ)^(2*k) := by
        rw [pow_mul (2:ℝ)]
        gcongr <;> norm_num
      _ = ((1:ℝ)/2)^(12*(K+m+1)-2*k) := by
        rw [mul_comm]
        apply half_cancel
        omega
      _  ≤  _ := by
        apply (pow_le_pow_iff_right_of_lt_one₀ (by norm_num : (0:ℝ)<1/2) (by norm_num : (1:ℝ)/2<1)).2
        omega
  have h := hd k
  calc
    _  ≤  ((1:ℝ)/2)^(m+3)+((1:ℝ)/2)^(m+3) := h.trans (add_le_add h1 h2)
    _ = _ := by rw [show m+3=m+2+1 by omega,pow_succ]; ring
end
end PreparePrecision
end

section
open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement
open PrepareVector PrepareTensor PrepareUniform Lemma13Helper PrepareSelectFilter PrepareBasis PrepareRelabel PrepareFilterCircuit
namespace PrepareFilterMain
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

theorem label_select {r M b K : ℕ} (U : Circuit CliffordT (r+M+M+b))
    (hU : ∀ k : ℕ, k ≤ K → ∀ ℓ : Fin k → ℕ+, tupleLen ℓ ≤ M → ∀ v : EuclideanSpace ℂ (Qubits M),
       act U.unitary (selectState r M M b k ℓ v)=selectState r M M b k ℓ (act (selProd M ℓ) v))
    (k : ℕ) (hk : k ≤ K) (d : Qubits M) :
    let e := finCongr (by omega : r+M+M+b=r+(M+M+b))
    act (embedCircuit e.toEmbedding U).unitary
       (kTensor r k (padZero b (tensorBits (phiState k M) (ket d)))) =
       kTensor r k (padZero b (tensorBits (reweightedPhi M k d) (ket d))) := by
  dsimp only
  rw [←tag_reassoc k (phiState k M) (ket d),embedCircuit_unitary,relabel_act,select_on_phi U hU k hk,tag_reassoc]

theorem aux_preparation (M b : ℕ) (d : Qubits M) :
    ∃ P : Circuit CliffordT (M+M+b), P.size ≤ 7*M ∧
      act P.unitary (zeroKet (M+M+b))=padZero b (tensorBits (plusM M) (ket d)) := by
  obtain ⟨H,hHsize,hH⟩ := uniform_full M
  obtain ⟨D,hDsize,hD⟩ := prepare_basis d
  let P : Circuit CliffordT (M+M+b) := tensorCircuit (tensorCircuit H D) []
  refine ⟨P,?_,?_⟩
  · dsimp only [P]
    rw [tensorCircuit_size,tensorCircuit_size,hHsize]
    simp only [Circuit.size,List.length_nil] at *
    omega
  · rw [show P=tensorCircuit (tensorCircuit H D) [] by rfl,zero_tensor (M+M) b,tensorCircuit_act,
        zero_tensor M M,tensorCircuit_act,hH,hD]
    simp [Circuit.unitary,act_one,tensor_padZero]

theorem filter_from_select {r M b K : ℕ} (U : Circuit CliffordT (r+M+M+b))
    (hU : ∀ k : ℕ, k ≤ K → ∀ ℓ : Fin k → ℕ+, tupleLen ℓ ≤ M → ∀ v : EuclideanSpace ℂ (Qubits M),
       act U.unitary (selectState r M M b k ℓ v)=selectState r M M b k ℓ (act (selProd M ℓ) v))
    (d : Qubits M) (e : ℝ) (hphi : ∀ k ≤ K, ‖plusM M-phiState k M‖ ≤ e) :
    ∃ V : Circuit CliffordT (r+(M+M+b)), V.size ≤ U.size+56*M ∧
      ∀ k ≤ K,
       ‖projZero (act V.unitary (padZero (M+M+b) (ket (natToBits r k)))) -
          (PrepareGeometric.truncatedWeight k d:ℂ) • ket (natToBits r k)‖ ≤ e := by
  let a := M+M+b
  let E := finCongr (by omega : r+M+M+b=r+(M+M+b))
  let S := embedCircuit E.toEmbedding U
  obtain ⟨P,hPsize,hP⟩ := aux_preparation M b d
  let A := embedCircuit (rightEmb r a) P
  let B := embedCircuit (rightEmb r a) (adjointCircuit P)
  refine ⟨A++S++B,?_,?_⟩
  · simp only [circuit_size_append,A,S,B,embedCircuit_size]
    have h := adjointCircuit_size P
    omega
  · intro k hk
    have hA : act A.unitary (padZero a (ket (natToBits r k))) =
        kTensor r k (padZero b (tensorBits (plusM M) (ket d))) := by
      dsimp only [A]
      rw [embedCircuit_unitary,←tensor_padZero,act_right,hP,←ket_tensor_label]
    have hS := label_select U hU k hk d
    dsimp only at hS
    change act S.unitary _ = _ at hS
    have hB : projZero (act B.unitary (kTensor r k (padZero b (tensorBits (reweightedPhi M k d) (ket d))))) =
        (PrepareGeometric.truncatedWeight k d:ℂ) • ket (natToBits r k) := by
      dsimp only [B]
      rw [project_label,hP,reweighted_inner]
    rw [circuit_unitary_append,act_mul,circuit_unitary_append,act_mul,hA,←hB,←hS]
    calc
      _  ≤  ‖act S.unitary (kTensor r k (padZero b (tensorBits (plusM M) (ket d)))) -
             act S.unitary (kTensor r k (padZero b (tensorBits (phiState k M) (ket d))))‖ :=
        proj_norm_diff B _ _
      _ = ‖kTensor r k (padZero b (tensorBits (plusM M) (ket d))) -
             kTensor r k (padZero b (tensorBits (phiState k M) (ket d)))‖ := by
        rw [act_sub,act_norm_of_mem_unitaryGroup (cliffordT_circuit_unitary S)]
      _ = ‖plusM M-phiState k M‖ := by rw [tag_assoc_dist]; simp [ket]
      _  ≤  e := hphi k hk
end
end PrepareFilterMain
end

section
open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement
open PrepareVector PrepareTensor PrepareUniform Lemma13Helper PrepareSelectFilter PrepareBasis PrepareRelabel PrepareFilterCircuit PrepareFilterMain
namespace PrepareLiftFilter
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

def filterEmb (r b a : ℕ) : Fin (r+a) ↪ Fin ((r+b)+a) :=
  ⟨fun i => ⟨if i.val < r then i.val else i.val+b,by split_ifs <;> have := i.isLt <;> omega⟩,
    by intro i j h; have hh := congrArg Fin.val h; dsimp at hh
       apply Fin.ext; split_ifs at hh <;> omega⟩

theorem filterEmb_val {r b a : ℕ} (i : Fin (r+a)) :
    (filterEmb r b a i).val=if i.val < r then i.val else i.val+b := rfl

theorem filterEmb_left (r b a : ℕ) (i : Fin r) :
    filterEmb r b a (Fin.castAdd a i)=Fin.castAdd a (Fin.castAdd b i) := by
  apply Fin.ext; simp [filterEmb_val,i.isLt]

theorem filterEmb_right (r b a : ℕ) (i : Fin a) :
    filterEmb r b a (Fin.natAdd r i)=Fin.natAdd (r+b) i := by
  apply Fin.ext; simp [filterEmb_val]; omega

theorem filterEmb_range (r b a : ℕ) (i : Fin ((r+b)+a)) :
    i∈Set.range (filterEmb r b a) ↔ i.val < r ∨ r + b  ≤  i.val := by
  constructor
  · rintro ⟨j,rfl⟩
    rw [filterEmb_val]
    split_ifs <;> omega
  · intro h
    by_cases hi : i.val < r
    · refine ⟨⟨i.val,by omega⟩,Fin.ext ?_⟩
      simp [filterEmb_val,hi]
    · have h' : r + b  ≤  i.val := h.resolve_left hi
      refine ⟨⟨i.val-b,by have := i.isLt; omega⟩,Fin.ext ?_⟩
      simp only [filterEmb_val]
      split_ifs <;> omega

theorem filterEmb_comp {r b a : ℕ} (x : Qubits r) (y : Qubits b) (z : Qubits a) :
    Fin.append (Fin.append x y) z ∘ filterEmb r b a=Fin.append x z := by
  funext i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i <;> simp [filterEmb_left,filterEmb_right]

theorem embed_filter_entry {r b a : ℕ} (A : Matrix (Qubits (r+a)) (Qubits (r+a)) ℂ)
    (x x' : Qubits r) (y y' : Qubits b) (z z' : Qubits a) :
    embedOp A (filterEmb r b a) (Fin.append (Fin.append x y) z) (Fin.append (Fin.append x' y') z') =
      if y=y' then A (Fin.append x z) (Fin.append x' z') else 0 := by
  have he : (∀ i : Fin ((r+b)+a), i∉Set.range (filterEmb r b a) →
       Fin.append (Fin.append x y) z i=Fin.append (Fin.append x' y') z' i) ↔ y=y' := by
    constructor
    · intro h; funext j
      have hn : Fin.castAdd a (Fin.natAdd r j) ∉ Set.range (filterEmb r b a) := by
        rw [filterEmb_range]; simp
      simpa using h _ hn
    · intro h; subst y'
      intro i hi
      rw [filterEmb_range] at hi
      refine Fin.addCases (fun j=>?_) (fun j=>?_) i hi
      · refine Fin.addCases (fun l=>?_) (fun l=>?_) j
        · intro hh; exfalso; apply hh; left; exact l.isLt
        · intro; simp
      · intro hh; exfalso; apply hh; right; simp
  simp only [embedOp,Matrix.of_apply,filterEmb_comp]
  rw [if_congr he rfl rfl]

theorem lift_filter_tensor {r b a : ℕ} (V : Circuit CliffordT (r+a))
    (u : EuclideanSpace ℂ (Qubits r)) (v : EuclideanSpace ℂ (Qubits b)) :
    projZero (act (embedCircuit (filterEmb r b a) V).unitary (padZero a (tensorBits u v))) =
      tensorBits (projZero (act V.unitary (padZero a u))) v := by
  rw [embedCircuit_unitary]
  ext p
  let q := splitBits r b p
  have hq : Fin.append q.1 q.2=p := (splitBits r b).symm_apply_apply p
  rw [←hq,tensor_apply]
  simp only [projZero,WithLp.ofLp_toLp,act,Matrix.mulVec,dotProduct]
  rw [sum_split]
  simp_rw [sum_split (r:=r) (b:=b),embed_filter_entry,padZero_apply,tensor_apply]
  rw [show (∑ x : Qubits r, ∑ y : Qubits b, ∑ z : Qubits a,
      (if q.2=y then V.unitary (Fin.append q.1 (fun _=>false)) (Fin.append x z) else 0) *
        (u x*v y*(if z=(fun _ : Fin a=>false) then 1 else 0))) =
      ∑ x : Qubits r, ∑ z : Qubits a,
        V.unitary (Fin.append q.1 (fun _=>false)) (Fin.append x z) *
        (u x*v q.2*(if z=(fun _ : Fin a=>false) then 1 else 0)) by
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_eq_single q.2]
    · simp
    · intro y _ hy; simp [Ne.symm hy]
    · simp]
  rw [sum_split,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  rw [padZero_apply]; ring

theorem lift_filter_entry {r b a : ℕ} (V : Circuit CliffordT (r+a))
    (u : EuclideanSpace ℂ (Qubits (r+b))) (x : Qubits r) (y : Qubits b) :
    projZero (act (embedCircuit (filterEmb r b a) V).unitary (padZero a u)) (Fin.append x y) =
      ∑ t : Qubits r, V.unitary (Fin.append x (fun _ : Fin a=>false)) (Fin.append t (fun _ : Fin a=>false)) *
        u (Fin.append t y) := by
  rw [embedCircuit_unitary]
  simp only [projZero,WithLp.ofLp_toLp,act,Matrix.mulVec,dotProduct]
  rw [sum_split]
  simp_rw [sum_split (r:=r) (b:=b),embed_filter_entry,padZero_apply]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_eq_single y]
  · simp only [if_true]
    rw [Finset.sum_eq_single (fun _ : Fin a=>false)]
    · simp
    · intro z _ hz; simp [hz]
    · simp
  · intro y' _ hy; simp [Ne.symm hy]
  · simp

theorem proj_smul {r a : ℕ} (u : EuclideanSpace ℂ (Qubits (r+a))) (c : ℂ) :
    projZero (c•u)=c•projZero u := by rfl

theorem proj_sum {r a : ℕ} {I : Type*} [Fintype I] (u : I→EuclideanSpace ℂ (Qubits (r+a))) :
    projZero (∑ i,u i)=∑ i,projZero (u i) := by ext z; simp [projZero,WithLp.ofLp_sum]

theorem padZero_smul {r a : ℕ} (u : EuclideanSpace ℂ (Qubits r)) (c : ℂ) :
    padZero a (c•u)=c•padZero a u := by ext z; simp [padZero]

theorem padZero_sum {r a : ℕ} {I : Type*} [Fintype I] (u : I→EuclideanSpace ℂ (Qubits r)) :
    padZero a (∑ i,u i)=∑ i,padZero a (u i) := by ext z; simp [padZero,WithLp.ofLp_sum,Finset.sum_mul]

theorem lift_filter_weighted {r b a K : ℕ} (V : Circuit CliffordT (r+a))
    (w t : Fin (K+1) → ℂ) (g : Fin (K+1) → EuclideanSpace ℂ (Qubits b))
    (hg : ∀ k, ‖g k‖=1) (e : ℝ)
    (hV : ∀ k : Fin (K+1), ‖projZero (act V.unitary (padZero a (ket (natToBits r k)))) -
       t k•ket (natToBits r k)‖ ≤ e) :
    ‖projZero (act (embedCircuit (filterEmb r b a) V).unitary
        (padZero a (∑ k, w k•kTensor r k (g k)))) -
      ∑ k, (w k*t k)•kTensor r k (g k)‖  ≤  (∑ k, ‖w k‖)*e := by
  rw [padZero_sum,act_sum,proj_sum]
  simp_rw [padZero_smul,act_vsmul,proj_smul,ket_tensor_label,lift_filter_tensor,←smul_smul,←Finset.sum_sub_distrib]
  -- each summand is a tensor product with unchanged garbage
  simp_rw [←smul_sub,←tensor_smul_left,tensor_sub_left]
  calc
    _  ≤  ∑ k, ‖w k • tensorBits (projZero (act V.unitary (padZero a (ket (natToBits r k)))) -
          t k•ket (natToBits r k)) (g k)‖ := norm_sum_le _ _
    _  ≤  ∑ k, ‖w k‖*e := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_smul,tensor_norm,hg,mul_one]
      exact mul_le_mul_of_nonneg_left (hV k) (norm_nonneg _)
    _ = _ := by rw [Finset.sum_mul]

theorem append_assoc {r b a : ℕ} (x : Qubits r) (y : Qubits b) (z : Qubits a) :
    Fin.append x (Fin.append y z) ∘ (finCongr (by omega : (r+b)+a=r+(b+a))) =
      Fin.append (Fin.append x y) z := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun l=>?_) (fun l=>?_) j
    · have he : (finCongr (by omega : (r+b)+a=r+(b+a))) (Fin.castAdd a (Fin.castAdd b l)) =
          Fin.castAdd (b+a) l := Fin.ext rfl
      simp only [Function.comp_apply,he,Fin.append_left]
    · have he : (finCongr (by omega : (r+b)+a=r+(b+a))) (Fin.castAdd a (Fin.natAdd r l)) =
          Fin.natAdd r (Fin.castAdd a l) := Fin.ext rfl
      simp only [Function.comp_apply,he,Fin.append_left,Fin.append_right]
  · have he : (finCongr (by omega : (r+b)+a=r+(b+a))) (Fin.natAdd (r+b) j) =
        Fin.natAdd r (Fin.natAdd b j) := Fin.ext (by simp; omega)
    simp only [Function.comp_apply,he,Fin.append_right]

theorem append_assoc_inv {r b a : ℕ} (x : Qubits r) (y : Qubits b) (z : Qubits a) :
    Fin.append (Fin.append x y) z ∘ (finCongr (by omega : r+(b+a)=(r+b)+a)) =
      Fin.append x (Fin.append y z) := by
  rw [←append_assoc x y z,Function.comp_assoc]
  rfl

theorem lift_filter_heralded {r b f a : ℕ}
    (W : Circuit CliffordT ((r+b)+f)) (V : Circuit CliffordT (r+a)) :
    ∃ T : Circuit CliffordT ((r+b)+(f+a)), T.size=W.size+V.size ∧
      projZero (act T.unitary (zeroKet ((r+b)+(f+a)))) =
        projZero (act (embedCircuit (filterEmb r b a) V).unitary
          (padZero a (projZero (act W.unitary (zeroKet ((r+b)+f)))))) := by
  let e := finCongr (by omega : (r+b)+f=r+(b+f))
  let W' := embedCircuit e.toEmbedding W
  let S := embedCircuit (leftEmb (r+(b+f)) a) W' ++ embedCircuit (filterEmb r (b+f) a) V
  let E := finCongr (by omega : (r+(b+f))+a=(r+b)+(f+a))
  refine ⟨embedCircuit E.toEmbedding S,?_,?_⟩
  · simp [S,W',embedCircuit_size,circuit_size_append]
  · rw [relabel_circuit]
    have hW' : act W'.unitary (zeroKet (r+(b+f)))=relabelVec e (act W.unitary (zeroKet ((r+b)+f))) :=
      relabel_circuit e W
    have hS : act S.unitary (zeroKet ((r+(b+f))+a)) =
        act (embedCircuit (filterEmb r (b+f) a) V).unitary
          (padZero a (relabelVec e (act W.unitary (zeroKet ((r+b)+f))))) := by
      dsimp only [S]
      rw [circuit_unitary_append,act_mul,zero_tensor (r+(b+f)) a,
          embedCircuit_unitary,embedCircuit_unitary,act_left,hW',tensor_padZero]
    rw [hS]
    ext z
    let p := splitBits r b z
    have hp : Fin.append p.1 p.2=z := (splitBits r b).symm_apply_apply z
    rw [←hp]
    have hE : Fin.append (Fin.append p.1 p.2) (fun _ : Fin (f+a)=>false) ∘ E =
          Fin.append (Fin.append p.1 (Fin.append p.2 (fun _ : Fin f=>false))) (fun _ : Fin a=>false) := by
      funext i
      refine Fin.addCases (fun j=>?_) (fun j=>?_) i
      · refine Fin.addCases (fun l=>?_) (fun l=>?_) j
        · have he : E (Fin.castAdd a (Fin.castAdd (b+f) l)) =
              Fin.castAdd (f+a) (Fin.castAdd b l) := Fin.ext rfl
          simp [he]
        · refine Fin.addCases (fun v=>?_) (fun v=>?_) l
          · have he : E (Fin.castAdd a (Fin.natAdd r (Fin.castAdd f v))) =
                Fin.castAdd (f+a) (Fin.natAdd r v) := Fin.ext rfl
            simp [he]
          · have he : E (Fin.castAdd a (Fin.natAdd r (Fin.natAdd b v))) =
                Fin.natAdd (r+b) (Fin.castAdd a v) := Fin.ext (by dsimp [E]; omega)
            simp [he]
      · have he : E (Fin.natAdd (r+(b+f)) j) =
            Fin.natAdd (r+b) (Fin.natAdd f j) := Fin.ext (by dsimp [E]; omega)
        simp [he]
    change _ = _
    simp only [projZero,relabelVec,WithLp.ofLp_toLp]
    rw [hE]
    change projZero (act (embedCircuit (filterEmb r (b+f) a) V).unitary
       (padZero a (relabelVec e (act W.unitary (zeroKet ((r+b)+f)))))) (Fin.append p.1 (Fin.append p.2 (fun _ : Fin f=>false))) = _
    -- rewrite the RHS as the corresponding projected filter entry
    change _ = projZero (act (embedCircuit (filterEmb r b a) V).unitary
          (padZero a (projZero (act W.unitary (zeroKet ((r+b)+f)))))) (Fin.append p.1 p.2)
    rw [lift_filter_entry,lift_filter_entry]
    apply Finset.sum_congr rfl
    intro x _
    simp only [relabelVec,projZero,WithLp.ofLp_toLp]
    rw [show Fin.append x (Fin.append p.2 (fun _ : Fin f=>false)) ∘ e = Fin.append (Fin.append x p.2) (fun _ : Fin f=>false) from append_assoc x p.2 (fun _ : Fin f=>false)]

end
end PrepareLiftFilter
end

section
open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement AppendixModels
open PrepareVector PrepareTensor PrepareUniform Lemma13Helper PrepareRelabel PrepareFilterCircuit
namespace PrepareReflection
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
open ParityCircuitProof

def zeroFormula {n : ℕ} (L : List (Fin n)) : Formula n :=
  L.foldr (fun i f => .and (.neg (.var i)) f) (.lit true)

theorem zeroFormula_cost {n : ℕ} (L : List (Fin n)) : (zeroFormula L).cost=2*L.length+1 := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp [zeroFormula,Formula.cost] at ih ⊢
    omega

theorem zeroFormula_eval {n : ℕ} (L : List (Fin n)) (x : Qubits n) :
    (zeroFormula L).eval x=true ↔ ∀ i∈L, x i=false := by
  induction L with
  | nil => simp [zeroFormula,Formula.eval]
  | cons i L ih =>
    change (!x i && (zeroFormula L).eval x)=true ↔ _
    rw [Bool.and_eq_true,ih]
    simp

theorem predicate_circuit {n : ℕ} (L : List (Fin n)) (compl : Bool) :
    ∃ c : AppendixModels.BoolCircuit n 1, c.size ≤ 2*L.length+2 ∧ ∀ x : Qubits n,
      c.eval x 0=true ↔ (if compl then ¬(∀ i∈L,x i=false) else ∀ i∈L,x i=false) := by
  let f := if compl then Formula.neg (zeroFormula L) else zeroFormula L
  obtain ⟨c,hsize,hc⟩ := compile_formulas (inputCircuit n) (fun _ : Fin 1 => f)
  refine ⟨c,?_,?_⟩
  · have h : f.cost ≤ 2*L.length+2 := by
      dsimp [f]; split_ifs <;> simp [Formula.cost,zeroFormula_cost]
    have hzero : (inputCircuit n).size=0 := rfl
    simpa [hzero] using hsize.trans (by simpa [hzero] using h)
  · intro x
    rw [hc x 0,input_eval]
    dsimp [f]
    cases compl <;> simp [Formula.eval,zeroFormula_eval]
    simpa using (zeroFormula_eval L x).not

def diagonalSign {n : ℕ} (P : Qubits n→Prop) [DecidablePred P] :
    Matrix (Qubits n) (Qubits n) ℂ :=
  Matrix.diagonal (fun x => if P x then -1 else 1)

theorem diagonalSign_act {n : ℕ} (P : Qubits n→Prop) [DecidablePred P] (v : EuclideanSpace ℂ (Qubits n)) (x : Qubits n) :
    act (diagonalSign P) v x=(if P x then -1 else 1)*v x := by
  simp [diagonalSign,act,Matrix.mulVec_diagonal]

theorem diagonalSign_unitary {n : ℕ} (P : Qubits n→Prop) [DecidablePred P] :
    diagonalSign P ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  unfold diagonalSign
  rw [Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
  ext x y
  by_cases h : x=y
  · subst y; simp; split_ifs <;> norm_num
  · simp [Matrix.diagonal_apply,Matrix.one_apply,h]

theorem phase_from_compile {n : ℕ} (c : AppendixModels.BoolCircuit n 1)
    (U : Circuit CliffordT ((n+1)+c.size))
    (hU : ∀ x : Qubits n, act U.unitary (inputState (Fin.append x (fun _ : Fin 1=>false)) c.size) =
       inputState (Fin.append x (c.eval x)) c.size) :
    ∃ R : Circuit CliffordT (n+(1+c.size)), R.size ≤ 8*U.size+4 ∧
      ∀ x : Qubits n, act R.unitary (padZero (1+c.size) (ket x)) =
        padZero (1+c.size) ((if c.eval x 0 then (-1:ℂ) else 1) • ket x) := by
  let w : Fin ((n+1)+c.size) := Fin.castAdd c.size (Fin.natAdd n (0:Fin 1))
  let e := finCongr (by omega : (n+1)+c.size=n+(1+c.size))
  let V := U ++ List.replicate 4 (gateTApp w) ++ adjointCircuit U
  refine ⟨embedCircuit e.toEmbedding V,?_,?_⟩
  · simp only [V,embedCircuit_size,circuit_size_append]
    have h : QAlgorithms.Circuit.size (List.replicate 4 (gateTApp w))=4 := by simp [Circuit.size]
    have hu := adjointCircuit_size U
    omega
  · intro x
    let zin := Fin.append (Fin.append x (fun _ : Fin 1=>false)) (fun _ : Fin c.size=>false)
    let zout := Fin.append (Fin.append x (c.eval x)) (fun _ : Fin c.size=>false)
    have hin : padZero (1+c.size) (ket x)=relabelVec e (ket zin) := by
      rw [relabel_ket,←tensor_padZero,zeroKet,tensor_ket]
      congr 1
      funext i
      refine Fin.addCases (fun j=>?_) (fun j=>?_) i
      · have he : e.symm (Fin.castAdd (1+c.size) j)=Fin.castAdd c.size (Fin.castAdd 1 j) := Fin.ext rfl
        unfold relabelBits; rw [Function.comp_apply,he]; simp [zin]
      · refine Fin.addCases (fun j=>?_) (fun j=>?_) j
        · have he : e.symm (Fin.natAdd n (Fin.castAdd c.size j))=Fin.castAdd c.size (Fin.natAdd n j) := Fin.ext rfl
          unfold relabelBits; rw [Function.comp_apply,he]; simp [zin]
        · have he : e.symm (Fin.natAdd n (Fin.natAdd 1 j))=Fin.natAdd (n+1) j := Fin.ext (by dsimp [e]; omega)
          unfold relabelBits; rw [Function.comp_apply,he]; simp [zin]
    have hout : act U.unitary (ket zin)=ket zout := hU x
    have hflag : zout w=c.eval x 0 := by simp [zout,w]
    rw [hin,embedCircuit_unitary,relabel_act]
    dsimp only [V]
    rw [circuit_unitary_append,circuit_unitary_append,act_mul,act_mul,hout,act_gateZ_ket,hflag,act_vsmul,
      act_adjoint_of_act_ket U zin zout hout]
    have hrel (a : ℂ) : relabelVec e (a • ket zin)=a • relabelVec e (ket zin) := by ext z; rfl
    rw [hrel,←hin,PrepareLiftFilter.padZero_smul]
theorem vector_expansion {ι : Type*} [Fintype ι] [DecidableEq ι] (v : EuclideanSpace ℂ ι) :
    v=∑ x, v x • ket x := by
  ext z
  simp [ket,Pi.single_apply]

theorem diagonalSign_ket {n : ℕ} (P : Qubits n→Prop) [DecidablePred P] (x : Qubits n) :
    act (diagonalSign P) (ket x)=(if P x then (-1:ℂ) else 1)•ket x := by
  ext y
  rw [diagonalSign_act]
  simp only [ket,PiLp.single_apply,WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul]
  by_cases h : y=x <;> simp [h]

theorem padZero_ket {n a : ℕ} (x : Qubits n) :
    padZero a (ket x)=ket (Fin.append x (fun _ : Fin a=>false)) := by
  rw [←tensor_padZero,zeroKet,tensor_ket]

theorem pad_ket_embed {n a s : ℕ} (ha : a ≤ s) (R : Circuit CliffordT (n+a))
    (x : Qubits n) (q : ℂ)
    (hR : act R.unitary (padZero a (ket x))=q•padZero a (ket x)) :
    act (embedCircuit (⟨Fin.castLE (by omega),Fin.castLE_injective _⟩ : Fin (n+a)↪Fin (n+s)) R).unitary
        (padZero s (ket x))=q•padZero s (ket x) := by
  rw [padZero_ket] at hR
  rw [padZero_ket,embedCircuit_unitary]
  apply act_embedOp_ket_phase
  have he : Fin.append x (fun _ : Fin s=>false) ∘
       (⟨Fin.castLE (by omega),Fin.castLE_injective _⟩ : Fin (n+a)↪Fin (n+s)) =
       Fin.append x (fun _ : Fin a=>false) := by
    funext i
    refine Fin.addCases (fun j=>?_) (fun j=>?_) i
    · have he : Fin.castLE (by omega : n+a ≤ n+s) (Fin.castAdd a j)=Fin.castAdd s j := Fin.ext rfl
      simp only [Function.comp_apply,Function.Embedding.coeFn_mk,he,Fin.append_left]
    · have he : Fin.castLE (by omega : n+a ≤ n+s) (Fin.natAdd n j)=
          Fin.natAdd n (Fin.castLE ha j) := Fin.ext rfl
      simp only [Function.comp_apply,Function.Embedding.coeFn_mk,he,Fin.append_right]
  rw [he]
  exact hR

theorem reflection_compiler
    (clean_boolean_compile : ∀ {n m : ℕ} (c : AppendixModels.BoolCircuit n m),
       ∃ U : Circuit CliffordT ((n+m)+c.size), U.size ≤ 33*(6*c.size+m) ∧
       ∀ x : Qubits n, act U.unitary (inputState (Fin.append x (fun _ : Fin m=>false)) c.size)=
        inputState (Fin.append x (c.eval x)) c.size)
    (n : ℕ) (L : List (Fin n)) (hL : L.length ≤ n) (compl : Bool) :
    let P := fun x : Qubits n => if compl then ¬(∀ i∈L,x i=false) else ∀ i∈L,x i=false
    ∃ R : Circuit CliffordT (n+(2*n+3)), R.size ≤ 4000*(n+1) ∧
      ∀ v : EuclideanSpace ℂ (Qubits n), act R.unitary (padZero (2*n+3) v)=
        padZero (2*n+3) (act (diagonalSign P) v) := by
  dsimp only
  obtain ⟨c,hcsize,hc⟩ := predicate_circuit L compl
  obtain ⟨U,hUsize,hU⟩ := clean_boolean_compile c
  obtain ⟨R,hRsize,hR⟩ := phase_from_compile c U hU
  have hs : 1+c.size ≤ 2*n+3 := by omega
  let R' := embedCircuit (⟨Fin.castLE (by omega),Fin.castLE_injective _⟩ : Fin (n+(1+c.size))↪Fin (n+(2*n+3))) R
  refine ⟨R',?_,?_⟩
  · dsimp only [R']; rw [embedCircuit_size]; omega
  · intro v
    nth_rw 1 [vector_expansion v]
    rw [PrepareLiftFilter.padZero_sum,act_sum]
    simp_rw [PrepareLiftFilter.padZero_smul,act_vsmul]
    rw [show act (diagonalSign (fun x : Qubits n => if compl then ¬∀ i∈L,x i=false else ∀ i∈L,x i=false)) v =
       ∑ x, v x • act (diagonalSign (fun x : Qubits n => if compl then ¬∀ i∈L,x i=false else ∀ i∈L,x i=false)) (ket x) by
        conv_lhs => rw [vector_expansion v,act_sum]
        simp_rw [act_vsmul]]
    rw [PrepareLiftFilter.padZero_sum]
    simp_rw [PrepareLiftFilter.padZero_smul,diagonalSign_ket]
    apply Finset.sum_congr rfl
    intro x _
    have h := hR x
    rw [PrepareLiftFilter.padZero_smul] at h
    have he := pad_ket_embed hs R x _ h
    change act R'.unitary _ = _ at he
    rw [he]
    rw [PrepareLiftFilter.padZero_smul]
    simp only [hc x]

end
end PrepareReflection
end

section
open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement
open PrepareVector PrepareTensor PrepareUniform Lemma13Helper PrepareRelabel PrepareFilterCircuit PrepareLiftFilter PrepareReflection
open scoped ComplexConjugate Matrix.Norms.Frobenius
namespace PrepareDilution
noncomputable section
set_option maxHeartbeats 5000000

def bit1Equiv : Qubits 1 ≃ Bool where
  toFun x := x 0
  invFun b := fun _=>b
  left_inv := by intro x; funext i; have h : i=0 := Subsingleton.elim _ _; rw [h]
  right_inv := by intro b; rfl

def dilutionUnitary (s : ℝ) : Matrix (Qubits 1) (Qubits 1) ℂ :=
  Matrix.of fun x y =>
    if x 0 then (if y 0 then (s:ℂ) else (Real.sqrt (1-s^2):ℂ))
    else (if y 0 then -(Real.sqrt (1-s^2):ℂ) else (s:ℂ))

theorem dilution_unitary (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    dilutionUnitary s ∈ Matrix.unitaryGroup (Qubits 1) ℂ := by
  have hsq : (Real.sqrt (1-s^2))^2=1-s^2 := Real.sq_sqrt (by nlinarith)
  have hsq' : ((Real.sqrt (1-s^2):ℝ):ℂ)^2=1-(s:ℂ)^2 := by exact_mod_cast hsq
  rw [Matrix.mem_unitaryGroup_iff]
  ext x y
  simp only [Matrix.mul_apply,Matrix.star_apply,dilutionUnitary,Matrix.of_apply]
  rw [←Equiv.sum_comp bit1Equiv.symm]
  rw [Fintype.sum_bool]
  have he : x=y ↔ x 0=y 0 := bit1Equiv.injective.eq_iff.symm
  rw [Matrix.one_apply,if_congr he rfl rfl]
  cases hx : x 0 <;> cases hy : y 0 <;> simp [bit1Equiv,hx,hy]
  · linear_combination hsq'
  · ring
  · ring
  · linear_combination hsq'

def idealDilution (s : ℝ) : EuclideanSpace ℂ (Qubits (1+2)) :=
  padZero 2 (act (dilutionUnitary s) (zeroKet 1))

theorem idealDilution_zero (s : ℝ) : idealDilution s (fun _=>false)=(s:ℂ) := by
  unfold idealDilution
  rw [show (fun _ : Fin (1+2)=>false)=Fin.append (fun _ : Fin 1=>false) (fun _ : Fin 2=>false) by funext i; refine Fin.addCases (fun j=>?_) (fun j=>?_) i <;> simp]
  rw [padZero_apply,zeroKet,act_ket_eq]
  simp [dilutionUnitary]

theorem frob_column_le {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (x : n) :
    ‖(WithLp.toLp 2 fun y => A y x : EuclideanSpace ℂ m)‖ ≤ frobNorm A := by
  unfold frobNorm
  change ‖(WithLp.toLp 2 fun y=>A y x : EuclideanSpace ℂ m)‖ ≤ ‖A‖
  rw [Matrix.frobenius_norm_def]
  rw [←Real.sqrt_eq_rpow]
  rw [←Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 fun y=>A y x : EuclideanSpace ℂ m)),EuclideanSpace.norm_sq_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro y _
  simp only [Real.rpow_two,WithLp.ofLp_toLp]
  exact Finset.single_le_sum (f:=fun z=>‖A y z‖^2) (fun z _=>by positivity) (Finset.mem_univ x)

theorem dilution_entry_bound (s e : ℝ) (D : Circuit CliffordT 3)
    (hD : ‖act D.unitary (zeroKet 3)-idealDilution s‖ ≤ e) :
    ‖act D.unitary (zeroKet 3) (fun _=>false)-(s:ℂ)‖ ≤ e := by
  rw [←idealDilution_zero s]
  exact (PiLp.norm_apply_le (act D.unitary (zeroKet 3)-idealDilution s) (fun _=>false)).trans hD

end
end PrepareDilution
end

section
open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement
open PrepareVector PrepareTensor PrepareUniform Lemma13Helper PrepareRelabel PrepareFilterCircuit PrepareLiftFilter PrepareReflection
open scoped ComplexConjugate
namespace PrepareAmpPlane
noncomputable section
set_option maxHeartbeats 5000000

def goodPart {n a : ℕ} (v : EuclideanSpace ℂ (Qubits (n+a))) : EuclideanSpace ℂ (Qubits (n+a)) :=
  padZero a (projZero v)
def badPart {n a : ℕ} (v : EuclideanSpace ℂ (Qubits (n+a))) : EuclideanSpace ℂ (Qubits (n+a)) :=
  v-goodPart v

def goodPred {n a : ℕ} (z : Qubits (n+a)) : Prop := ∀ i : Fin a, z (Fin.natAdd n i)=false
instance {n a : ℕ} : DecidablePred (@goodPred n a) := fun z => inferInstanceAs (Decidable (∀ i : Fin a, z (Fin.natAdd n i)=false))

theorem good_apply {n a : ℕ} (v : EuclideanSpace ℂ (Qubits (n+a))) (z : Qubits (n+a)) :
    goodPart v z=if goodPred (n:=n) (a:=a) z then v z else 0 := by
  let p := splitBits n a z
  have hp : Fin.append p.1 p.2=z := (splitBits n a).symm_apply_apply z
  rw [←hp]
  have he : goodPred (n:=n) (a:=a) (Fin.append p.1 p.2) ↔ p.2=(fun _ : Fin a=>false) := by
    unfold goodPred
    simp only [Fin.append_right]
    exact funext_iff.symm
  rw [if_congr he rfl rfl]
  rw [goodPart,padZero_apply]
  by_cases h : p.2=(fun _ : Fin a=>false)
  · rw [if_pos h,if_pos h,mul_one,h]; rfl
  · rw [if_neg h,if_neg h,mul_zero]

theorem good_bad_orth {n a : ℕ} (v : EuclideanSpace ℂ (Qubits (n+a))) :
    inner ℂ (goodPart v) (badPart v)=0 := by
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro z _
  simp only [RCLike.inner_apply,badPart,WithLp.ofLp_sub,Pi.sub_apply,good_apply]
  split_ifs <;> simp

theorem good_bad_norm {n a : ℕ} (v : EuclideanSpace ℂ (Qubits (n+a))) (hv : ‖v‖=1) :
    ‖badPart v‖^2=1-‖goodPart v‖^2 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (goodPart v) (badPart v) (good_bad_orth v)
  have hsum : goodPart v+badPart v=v := by unfold badPart; abel
  rw [hsum,hv] at h
  linarith

theorem good_reflect {n a : ℕ} (v : EuclideanSpace ℂ (Qubits (n+a))) :
    act (diagonalSign (@goodPred n a)) (goodPart v)= -goodPart v := by
  ext z
  rw [diagonalSign_act]
  simp only [WithLp.ofLp_neg,Pi.neg_apply,good_apply]
  split_ifs <;> simp

theorem bad_reflect {n a : ℕ} (v : EuclideanSpace ℂ (Qubits (n+a))) :
    act (diagonalSign (@goodPred n a)) (badPart v)=badPart v := by
  ext z
  rw [diagonalSign_act]
  simp only [badPart,WithLp.ofLp_sub,Pi.sub_apply,good_apply]
  split_ifs <;> simp

theorem plane_split {n a : ℕ} (v : EuclideanSpace ℂ (Qubits (n+a))) (hv : ‖v‖=1)
    (hs0 : 0<‖goodPart v‖) (hs1 : ‖goodPart v‖<1) :
    ∃ G B : EuclideanSpace ℂ (Qubits (n+a)),
      IsState G ∧ IsState B ∧ inner ℂ G B=0 ∧
      G=((‖goodPart v‖:ℂ)⁻¹)•goodPart v ∧
      v=(Real.sqrt (‖goodPart v‖^2):ℂ)•G+
        (Real.sqrt (1-‖goodPart v‖^2):ℂ)•B ∧
      act (diagonalSign (@goodPred n a)) G= -G ∧
      act (diagonalSign (@goodPred n a)) B=B := by
  let G := ((‖goodPart v‖:ℂ)⁻¹)•goodPart v
  let B := ((‖badPart v‖:ℂ)⁻¹)•badPart v
  have hb0 : 0<‖badPart v‖ := by
    have hh := good_bad_norm v hv
    nlinarith [norm_nonneg (badPart v)]
  have hG : IsState G := by simp [G,IsState,norm_smul,hs0.ne']
  have hB : IsState B := by simp [B,IsState,norm_smul,hb0.ne']
  refine ⟨G,B,hG,hB,?_,rfl,?_,?_,?_⟩
  · simp [G,B,inner_smul_left,inner_smul_right,good_bad_orth]
  · rw [Real.sqrt_sq (norm_nonneg _),←good_bad_norm v hv,Real.sqrt_sq (norm_nonneg _)]
    dsimp [G,B]
    change v = (‖goodPart v‖:ℂ) • ((‖goodPart v‖:ℂ)⁻¹ • goodPart v) + (‖badPart v‖:ℂ) • ((‖badPart v‖:ℂ)⁻¹ • badPart v)
    rw [smul_smul,smul_smul,mul_inv_cancel₀ (by exact_mod_cast hs0.ne'),mul_inv_cancel₀ (by exact_mod_cast hb0.ne'),one_smul,one_smul]
    unfold badPart; abel
  · simp [G,act_vsmul,good_reflect]
  · simp [B,act_vsmul,bad_reflect]
end
end PrepareAmpPlane
end

section
open Real
namespace PrepareAmpAngle
noncomputable section
set_option maxHeartbeats 5000000

theorem arcsin_lip (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1/2) (hy0 : 0 ≤ y) (hy1 : y ≤ 1/2) :
    |arcsin x-arcsin y| ≤ 2*|x-y| := by
  have hd (z : ℝ) (hz : z∈Set.Icc (0:ℝ) (1/2)) : HasDerivWithinAt arcsin (1/√(1-z^2)) (Set.Icc (0:ℝ) (1/2)) z :=
    (hasDerivAt_arcsin (by linarith [hz.1]) (by linarith [hz.2])).hasDerivWithinAt
  have hb (z : ℝ) (hz : z∈Set.Icc (0:ℝ) (1/2)) : ‖1/√(1-z^2)‖ ≤ (2:ℝ) := by
    have hs : (1/2:ℝ) ≤ √(1-z^2) := by
      apply (Real.le_sqrt (by norm_num : (0:ℝ) ≤ 1/2) (by nlinarith [hz.1,hz.2])).2
      nlinarith [hz.1,hz.2]
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ (by linarith : 0<√(1-z^2))).2
    linarith
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Icc (0:ℝ) (1/2))
      (show y∈Set.Icc (0:ℝ) (1/2) from ⟨hy0,hy1⟩) (show x∈Set.Icc (0:ℝ) (1/2) from ⟨hx0,hx1⟩)
  simpa only [Real.norm_eq_abs] using h

def targetAngle (j : ℕ) : ℝ := Real.pi/(4*(j:ℝ)+2)
def targetAmp (j : ℕ) : ℝ := Real.sin (targetAngle j)

theorem targetAngle_pos (j : ℕ) : 0<targetAngle j := by unfold targetAngle; positivity
theorem targetAngle_le (j : ℕ) : targetAngle j ≤ Real.pi/2 := by
  unfold targetAngle
  apply div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
  linarith [show (0:ℝ) ≤ j by positivity]

theorem targetAmp_pos (j : ℕ) : 0<targetAmp j := by
  unfold targetAmp
  exact Real.sin_pos_of_pos_of_lt_pi (targetAngle_pos j) (lt_of_le_of_lt (targetAngle_le j) (by linarith [Real.pi_pos]))

theorem small_target (δ : ℝ) (hδ : 0<δ) :
    ∃ j : ℕ, 0<targetAmp j ∧ targetAmp j ≤ δ/2 ∧ targetAmp j ≤ 1/4 := by
  let t := min (δ/2) (1/4)
  have ht : 0<t := lt_min (by linarith) (by norm_num)
  obtain ⟨j,hj⟩ := exists_nat_gt (Real.pi/t)
  have hθ : targetAngle j ≤ t := by
    unfold targetAngle
    apply (div_le_iff₀ (by positivity : 0<4*(j:ℝ)+2)).2
    have h := (div_lt_iff₀ ht).mp hj
    nlinarith [show (0:ℝ) ≤ j by positivity]
  have hs : targetAmp j ≤ t := (Real.sin_le (targetAngle_pos j).le).trans hθ
  exact ⟨j,targetAmp_pos j,hs.trans (min_le_left _ _),hs.trans (min_le_right _ _)⟩

theorem target_exact (j : ℕ) : (2*(j:ℝ)+1)*Real.arcsin (targetAmp j)=Real.pi/2 := by
  rw [targetAmp,Real.arcsin_sin (by linarith [targetAngle_pos j, Real.pi_pos]) (targetAngle_le j)]
  unfold targetAngle
  field_simp
  ring

theorem amp_angle_bounds (j : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1/2) (hb1 : targetAmp j ≤ 1/2) :
    |Real.sin ((2*(j:ℝ)+1)*Real.arcsin s)-1| ≤ 2*(2*(j:ℝ)+1)*|s-targetAmp j| ∧
    |Real.cos ((2*(j:ℝ)+1)*Real.arcsin s)| ≤ 2*(2*(j:ℝ)+1)*|s-targetAmp j| := by
  have h := arcsin_lip s (targetAmp j) hs0 hs1 (targetAmp_pos j).le hb1
  have hangle : |(2*(j:ℝ)+1)*Real.arcsin s-Real.pi/2| ≤ 2*(2*(j:ℝ)+1)*|s-targetAmp j| := by
    rw [←target_exact j,←mul_sub,abs_mul,abs_of_nonneg (by positivity)]
    calc
      _ ≤ (2*(j:ℝ)+1)*(2*|s-targetAmp j|) := mul_le_mul_of_nonneg_left h (by positivity)
      _=_ := by ring
  constructor
  · simpa using (Real.abs_sin_sub_sin_le ((2*(j:ℝ)+1)*Real.arcsin s) (Real.pi/2)).trans hangle
  · simpa using (Real.abs_cos_sub_cos_le ((2*(j:ℝ)+1)*Real.arcsin s) (Real.pi/2)).trans hangle
end
end PrepareAmpAngle
end

section
open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement AppendixModels
open PrepareVector PrepareTensor PrepareUniform Lemma13Helper PrepareRelabel PrepareFilterCircuit PrepareLiftFilter PrepareReflection PrepareAmpPlane
namespace PrepareGrover
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

def groverMatrix {n a : ℕ} (A : Matrix (Qubits (n+a)) (Qubits (n+a)) ℂ) :=
  A * reflAt (0 : Qubits (n+a)) * star A * diagonalSign (@goodPred n a)

theorem full_reflection_eq (m : ℕ) :
    diagonalSign (fun x : Qubits m => ¬∀ i∈List.finRange m,x i=false)=reflAt (0:Qubits m) := by
  unfold diagonalSign reflAt
  congr 1
  funext x
  have h : (∀ i∈List.finRange m,x i=false) ↔ x=(0:Qubits m) := by
    simp only [List.mem_finRange,true_implies]
    constructor
    · intro h; funext i; exact h i
    · intro h; rw [h]; intro i; rfl
  rw [if_congr (not_congr h) rfl rfl]
  by_cases hx : x=(0:Qubits m) <;> simp [hx]

theorem good_reflection_eq (n a : ℕ) :
    diagonalSign (fun x : Qubits (n+a) => ∀ i∈(List.finRange a).map (Fin.natAdd n),x i=false)=
      diagonalSign (@goodPred n a) := by
  unfold diagonalSign
  congr 1
  funext x
  have h : (∀ i∈(List.finRange a).map (Fin.natAdd n),x i=false) ↔ goodPred (n:=n) (a:=a) x := by
    unfold goodPred
    simp
  simp only [h]

def repeatCircuit {m : ℕ} (V : Circuit CliffordT m) : ℕ→Circuit CliffordT m
  | 0 => []
  | j+1 => repeatCircuit V j ++ V

theorem repeatCircuit_size {m : ℕ} (V : Circuit CliffordT m) (j : ℕ) :
    (repeatCircuit V j).size=j*V.size := by
  induction j with
  | zero => simp [repeatCircuit,Circuit.size]
  | succ j ih => simp [repeatCircuit,circuit_size_append,ih,Nat.succ_mul]

theorem act_repeat {m s : ℕ} (V : Circuit CliffordT (m+s))
    (B : Matrix (Qubits m) (Qubits m) ℂ)
    (hV : ∀ v, act V.unitary (padZero s v)=padZero s (act B v)) (j : ℕ)
    (v : EuclideanSpace ℂ (Qubits m)) :
    act (repeatCircuit V j).unitary (padZero s v)=padZero s (act (B^j) v) := by
  induction j with
  | zero => simp [repeatCircuit,Circuit.unitary,act_one]
  | succ j ih => rw [repeatCircuit,circuit_unitary_append,act_mul,ih,hV,pow_succ',act_mul]

theorem grover_circuit
    (clean_boolean_compile : ∀ {n m : ℕ} (c : AppendixModels.BoolCircuit n m),
       ∃ U : Circuit CliffordT ((n+m)+c.size), U.size ≤ 33*(6*c.size+m) ∧
       ∀ x : Qubits n, act U.unitary (inputState (Fin.append x (fun _ : Fin m=>false)) c.size)=
        inputState (Fin.append x (c.eval x)) c.size)
    {n a : ℕ} (A : Circuit CliffordT (n+a)) (j : ℕ) :
    let m := n+a
    let s := 2*m+3
    ∃ V : Circuit CliffordT (m+s),
      V.size ≤ A.size+j*(8*A.size+8000*(m+1)) ∧
      act V.unitary (zeroKet (m+s))=padZero s (act (groverMatrix (n:=n) (a:=a) A.unitary^j) (act A.unitary (zeroKet m))) := by
  dsimp only
  let m := n+a
  let s := 2*m+3
  obtain ⟨R0,hR0size,hR0⟩ := reflection_compiler clean_boolean_compile m (List.finRange m) (by simp) true
  obtain ⟨RG,hRGsize,hRG⟩ := reflection_compiler clean_boolean_compile m ((List.finRange a).map (Fin.natAdd n)) (by simp [m]) false
  have hR0' (v : EuclideanSpace ℂ (Qubits m)) : act R0.unitary (padZero s v)=padZero s (act (reflAt (0:Qubits m)) v) := by
    rw [←full_reflection_eq]; exact hR0 v
  have hRG' (v : EuclideanSpace ℂ (Qubits m)) : act RG.unitary (padZero s v)=padZero s (act (diagonalSign (@goodPred n a)) v) := by
    rw [←good_reflection_eq]; exact hRG v
  let A' := embedCircuit (leftEmb m s) A
  let Ainv := embedCircuit (leftEmb m s) (adjointCircuit A)
  let step := RG++Ainv++R0++A'
  have hA' (v : EuclideanSpace ℂ (Qubits m)) :
      act A'.unitary (padZero s v)=padZero s (act A.unitary v) := by
    dsimp only [A']
    rw [embedCircuit_unitary,←tensor_padZero,act_left,tensor_padZero]
  have hAinv (v : EuclideanSpace ℂ (Qubits m)) :
      act Ainv.unitary (padZero s v)=padZero s (act (star A.unitary) v) := by
    dsimp only [Ainv]
    rw [embedCircuit_unitary,adjointCircuit_unitary,←tensor_padZero,act_left,tensor_padZero]
  have hstep (v : EuclideanSpace ℂ (Qubits m)) : act step.unitary (padZero s v)=
      padZero s (act (groverMatrix (n:=n) (a:=a) A.unitary) v) := by
    dsimp only [step]
    rw [circuit_unitary_append,act_mul,circuit_unitary_append,act_mul,circuit_unitary_append,act_mul,
      hRG',hAinv,hR0',hA']
    simp only [groverMatrix,act_mul]
  refine ⟨A'++repeatCircuit step j,?_,?_⟩
  · rw [circuit_size_append,repeatCircuit_size]
    have hh : step.size ≤ 8*A.size+8000*(m+1) := by
      simp only [step,circuit_size_append,Ainv,A',embedCircuit_size]
      have h := adjointCircuit_size A
      omega
    have hA : A'.size=A.size := embedCircuit_size _ _
    rw [hA]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left j hh) _
  · rw [circuit_unitary_append,act_mul,zero_tensor m s,tensor_padZero,hA',act_repeat step _ hstep]
end
end PrepareGrover
end

section
open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement
open PrepareVector PrepareTensor PrepareUniform Lemma13Helper PrepareRelabel PrepareFilterCircuit PrepareLiftFilter PrepareReflection PrepareAmpPlane PrepareDilution PrepareAmpAngle PrepareGrover
namespace PrepareAmpCompose
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

theorem dilute_circuit {n a : ℕ} (W : Circuit CliffordT (n+a)) (D : Circuit CliffordT 3) :
    ∃ A : Circuit CliffordT (n+(a+3)), A.size=W.size+D.size ∧
      projZero (act A.unitary (zeroKet (n+(a+3)))) =
        (act D.unitary (zeroKet 3) (fun _=>false)) • projZero (act W.unitary (zeroKet (n+a))) := by
  let e := finCongr (by omega : (n+a)+3=n+(a+3))
  refine ⟨embedCircuit e.toEmbedding (tensorCircuit W D),by rw [embedCircuit_size,tensorCircuit_size],?_⟩
  rw [relabel_circuit,zero_tensor (n+a) 3,tensorCircuit_act]
  ext x
  simp only [projZero,relabelVec,WithLp.ofLp_toLp,WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul]
  rw [show Fin.append x (fun _ : Fin (a+3)=>false)∘e =
      Fin.append (Fin.append x (fun _ : Fin a=>false)) (fun _ : Fin 3=>false) by
        rw [show (fun _ : Fin (a+3)=>false)=Fin.append (fun _ : Fin a=>false) (fun _ : Fin 3=>false) by
          funext i; refine Fin.addCases (fun j=>?_) (fun j=>?_) i <;> simp]
        exact append_assoc x (fun _ : Fin a=>false) (fun _ : Fin 3=>false)]
  rw [tensor_apply,mul_comm]

theorem diluted_close {n a : ℕ} (W : Circuit CliffordT (n+a)) (D : Circuit CliffordT 3)
    (ψ : EuclideanSpace ℂ (Qubits n)) (hψ : ‖ψ‖=1)
    (p b e : ℝ) (hp : 0<p) (hp1 : p ≤ 1)
    (hW : ‖projZero (act W.unitary (zeroKet (n+a)))-(p:ℂ)•ψ‖ ≤ e)
    (hD : ‖act D.unitary (zeroKet 3)-idealDilution (b/p)‖ ≤ e) :
    ∃ A : Circuit CliffordT (n+(a+3)), A.size=W.size+D.size ∧
      ‖goodPart (act A.unitary (zeroKet (n+(a+3)))) -
        (b:ℂ) • padZero (a+3) ψ‖ ≤ 2*e := by
  obtain ⟨A,hAsize,hA⟩ := dilute_circuit W D
  refine ⟨A,hAsize,?_⟩
  let z := act D.unitary (zeroKet 3) (fun _=>false)
  let v := projZero (act W.unitary (zeroKet (n+a)))
  have hz : ‖z‖ ≤ 1 := by
    refine (PiLp.norm_apply_le (act D.unitary (zeroKet 3)) _).trans ?_
    rw [act_norm_of_mem_unitaryGroup (cliffordT_circuit_unitary D)]
    simp [zeroKet,ket]
  have hz' : ‖z-(b/p:ℝ)‖ ≤ e := dilution_entry_bound (b/p) e D hD
  have he : 0 ≤ e := (norm_nonneg _).trans hW
  have hq : ‖z•v-(b:ℂ)•ψ‖ ≤ 2*e := by
    have h₁ : ‖z•(v-(p:ℂ)•ψ)‖ ≤ e := by
      rw [norm_smul]
      exact (mul_le_mul hz hW (norm_nonneg _) (by norm_num)).trans_eq (by ring)
    have h₂ : ‖(z-(b/p:ℝ))•((p:ℂ)•ψ)‖ ≤ e := by
      rw [norm_smul,norm_smul,hψ,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
      exact (mul_le_mul hz' hp1 hp.le he).trans_eq (by ring)
    have hsplit : z•v-(b:ℂ)•ψ=z•(v-(p:ℂ)•ψ)+(z-(b/p:ℝ))•((p:ℂ)•ψ) := by
      rw [smul_sub,sub_smul,smul_smul,smul_smul]
      have h : ((b/p:ℝ):ℂ)*(p:ℂ)=b := by push_cast; field_simp [show (p:ℂ)≠0 by exact_mod_cast hp.ne']
      rw [h]
      abel
    rw [hsplit]
    exact (norm_add_le _ _).trans (by linarith)
  rw [goodPart,hA,←padZero_smul, padZero_sub,padZero_norm]
  exact hq

theorem normalization_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v ψ : E) (b e : ℝ) (hψ : ‖ψ‖=1) (hb : 0<b) (he : 0 ≤ e) (hsmall : e<b)
    (h : ‖v-(b:ℂ)•ψ‖ ≤ e) :
    0<‖v‖ ∧ ‖((‖v‖:ℂ)⁻¹)•v-ψ‖ ≤ 2*e/b := by
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  have h' : ‖v-b•ψ‖ ≤ e := by
    change ‖v-(b:ℂ)•ψ‖ ≤ e
    exact h
  have hh := normalize_close v ψ b e hψ hb he hsmall h'
  refine ⟨hh.1,?_⟩
  have hh' : ‖((‖v‖:ℂ)⁻¹)•v-ψ‖ = ‖‖v‖⁻¹ • v-ψ‖ := by
    congr 1
    change ((‖v‖:ℂ)⁻¹)•v-ψ = (((‖v‖⁻¹:ℝ):ℂ))•v-ψ
    push_cast; rfl
  rw [hh']
  exact hh.2

theorem amp_output_error {n a : ℕ} (A : Circuit CliffordT (n+a))
    (j : ℕ) (e : ℝ) (ψ : EuclideanSpace ℂ (Qubits n)) (hψ : ‖ψ‖=1)
    (hb : targetAmp j ≤ 1/4) (he0 : 0 ≤ e) (he : e<targetAmp j)
    (he1 : e ≤ 1/4)
    (hgood : ‖goodPart (act A.unitary (zeroKet (n+a))) -
      (targetAmp j:ℂ)•padZero a ψ‖ ≤ e)
    (hAA : ∀ (G B : EuclideanSpace ℂ (Qubits (n+a))) (s : ℝ),
      IsState G → IsState B → inner ℂ G B=0 → 0<s → s<1 →
      act A.unitary (zeroKet (n+a))=(Real.sqrt (s^2):ℂ)•G+(Real.sqrt (1-s^2):ℂ)•B →
      act (diagonalSign (@goodPred n a)) G= -G → act (diagonalSign (@goodPred n a)) B=B →
      act (groverMatrix (n:=n) (a:=a) A.unitary^j) (act A.unitary (zeroKet (n+a))) =
       (Real.sin ((2*(j:ℝ)+1)*Real.arcsin s):ℂ)•G+(Real.cos ((2*(j:ℝ)+1)*Real.arcsin s):ℂ)•B) :
    ‖act (groverMatrix (n:=n) (a:=a) A.unitary^j) (act A.unitary (zeroKet (n+a))) -
      padZero a ψ‖ ≤ (4*(2*(j:ℝ)+1)+2/targetAmp j)*e := by
  let v := act A.unitary (zeroKet (n+a))
  let s := ‖goodPart v‖
  have hv : ‖v‖=1 := by dsimp [v]; rw [act_norm_of_mem_unitaryGroup (cliffordT_circuit_unitary A)]; simp [zeroKet,ket]
  have hp : ‖padZero a ψ‖=1 := by rw [padZero_norm,hψ]
  have hnorm : |s-targetAmp j| ≤ e := by
    have hh := abs_norm_sub_norm_le (goodPart v) ((targetAmp j:ℂ)•padZero a ψ)
    rw [norm_smul,hp,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (targetAmp_pos j)] at hh
    exact hh.trans hgood
  have hs0 : 0<s := by have hh := (abs_le.mp hnorm).1; linarith
  have hs1 : s ≤ 1/2 := by have hh := (abs_le.mp hnorm).2; linarith
  obtain ⟨G,B,hG,hB,horth,hGe,hvGB,hRG,hRB⟩ := plane_split v hv hs0 (by linarith)
  have hG' : ‖G-padZero a ψ‖ ≤ 2*e/targetAmp j := by
    rw [hGe]
    exact (normalization_error _ _ _ _ hp (targetAmp_pos j) he0 he hgood).2
  have ha := hAA G B s hG hB horth hs0 (by linarith) hvGB hRG hRB
  rw [ha]
  let t := (2*(j:ℝ)+1)*Real.arcsin s
  have hcoeff := amp_angle_bounds j s hs0.le hs1 (by linarith)
  have hGnorm : ‖G‖=1 := hG
  have hBnorm : ‖B‖=1 := hB
  have hsin : ‖((Real.sin t:ℂ)-1)•G‖ ≤ 2*(2*(j:ℝ)+1)*e := by
    rw [norm_smul,hGnorm,mul_one,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact hcoeff.1.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))
  have hcos : ‖(Real.cos t:ℂ)•B‖ ≤ 2*(2*(j:ℝ)+1)*e := by
    rw [norm_smul,hBnorm,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact hcoeff.2.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))
  change ‖(Real.sin t:ℂ)•G+(Real.cos t:ℂ)•B-padZero a ψ‖ ≤ _
  rw [show (Real.sin t:ℂ)•G+(Real.cos t:ℂ)•B-padZero a ψ =
      (((Real.sin t:ℂ)-1)•G+(Real.cos t:ℂ)•B)+(G-padZero a ψ) by rw [sub_smul,one_smul]; abel]
  calc
    _ ≤ ‖((Real.sin t:ℂ)-1)•G+(Real.cos t:ℂ)•B‖+‖G-padZero a ψ‖ := norm_add_le _ _
    _ ≤ (‖((Real.sin t:ℂ)-1)•G‖+‖(Real.cos t:ℂ)•B‖)+‖G-padZero a ψ‖ := add_le_add_left (norm_add_le _ _) _
    _ ≤ _ := by nlinarith only [hsin,hcos,hG',show 2*e/targetAmp j=(2/targetAmp j)*e by ring]
theorem relabel_norm {n m : ℕ} (e : Fin n≃Fin m) (u : EuclideanSpace ℂ (Qubits n)) :
    ‖relabelVec e u‖=‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  simp only [relabelVec,WithLp.ofLp_toLp]
  let E : Qubits m≃Qubits n := {
    toFun := fun z=>z∘e
    invFun := fun z=>z∘e.symm
    left_inv := by intro z; funext i; simp
    right_inv := by intro z; funext i; simp }
  exact Equiv.sum_comp E (fun z=>‖u z‖^2)

theorem relabel_sub {n m : ℕ} (e : Fin n≃Fin m) (u v : EuclideanSpace ℂ (Qubits n)) :
    relabelVec e (u-v)=relabelVec e u-relabelVec e v := rfl

theorem relabel_weighted_pad {r b a s K : ℕ} (w : Fin (K+1)→ℂ)
    (g : Fin (K+1)→EuclideanSpace ℂ (Qubits b)) :
    relabelVec (finCongr (by omega : ((r+b)+a)+s=r+(b+(a+s))))
      (padZero s (padZero a (∑ k,w k•kTensor r k (g k)))) =
      ∑ k,w k•kTensor r k (padZero (a+s) (g k)) := by
  rw [padZero_sum,padZero_sum]
  simp_rw [padZero_smul,relabelVec]
  ext z
  simp only [WithLp.ofLp_toLp,WithLp.ofLp_sum,Finset.sum_apply,WithLp.ofLp_smul,Pi.smul_apply]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  let p := splitBits r (b+(a+s)) z
  have hp : Fin.append p.1 p.2=z := (splitBits r (b+(a+s))).symm_apply_apply z
  let q := splitBits b (a+s) p.2
  have hq : Fin.append q.1 q.2=p.2 := (splitBits b (a+s)).symm_apply_apply p.2
  let t := splitBits a s q.2
  have ht : Fin.append t.1 t.2=q.2 := (splitBits a s).symm_apply_apply q.2
  rw [←hp,←hq,←ht]
  have h : Fin.append p.1 (Fin.append q.1 (Fin.append t.1 t.2)) ∘
      (finCongr (by omega : ((r+b)+a)+s=r+(b+(a+s)))) =
      Fin.append (Fin.append (Fin.append p.1 q.1) t.1) t.2 := by
    have h₁ := append_assoc p.1 q.1 (Fin.append t.1 t.2)
    have h₂ := append_assoc (Fin.append p.1 q.1) t.1 t.2
    rw [←h₂,←h₁,Function.comp_assoc]
    rfl
  rw [h,padZero_apply,padZero_apply,kTensor_apply,kTensor_apply,padZero_apply]
  have he : Fin.append t.1 t.2=(fun _ : Fin (a+s)=>false) ↔ t.1=(fun _ : Fin a=>false) ∧ t.2=(fun _ : Fin s=>false) := by
    constructor
    · intro h
      constructor
      · funext i; have hh:=congrFun h (Fin.castAdd s i); simpa using hh
      · funext i; have hh:=congrFun h (Fin.natAdd a i); simpa using hh
    · rintro ⟨h₁,h₂⟩
      rw [h₁,h₂]; funext i; refine Fin.addCases (fun j=>?_) (fun j=>?_) i <;> simp
  rw [if_congr he rfl rfl]
  split_ifs <;> simp_all

end
end PrepareAmpCompose
end

section
open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement AppendixModels
open PrepareVector PrepareTensor PrepareUniform Lemma13Helper PrepareRelabel PrepareFilterCircuit PrepareLiftFilter PrepareReflection PrepareAmpPlane PrepareDilution PrepareAmpAngle PrepareGrover PrepareAmpCompose
namespace PrepareAmplifyFinal
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem extra_precision (j : ℕ) :
    ∃ d : ℕ, ∀ m : ℕ, let e := 2*((1:ℝ)/2)^(m+d)
      0 ≤ e ∧ e<targetAmp j ∧ e ≤ 1/4 ∧
      (4*(2*(j:ℝ)+1)+2/targetAmp j)*e ≤ ((1:ℝ)/2)^m := by
  let B := targetAmp j
  let E : ℝ := 4*(2*(j:ℝ)+1)+2/B
  have hB : 0<B := targetAmp_pos j
  have hE : 0<E := by dsimp [E]; positivity
  obtain ⟨d,hd⟩ := exists_nat_gt (max (2*E) (max (4/B) 8))
  have hd' : max (2*E) (max (4/B) 8)<(2:ℝ)^d := by
    have hh : (d:ℝ) ≤ (2:ℝ)^d := by exact_mod_cast d.lt_two_pow_self.le
    exact hd.trans_le hh
  have h1 : 2*E<(2:ℝ)^d := (le_max_left _ _).trans_lt hd'
  have h2 : 4/B<(2:ℝ)^d := (le_max_left _ _).trans (le_max_right _ _) |>.trans_lt hd'
  have h3 : (8:ℝ)<(2:ℝ)^d := (le_max_right _ _).trans (le_max_right _ _) |>.trans_lt hd'
  refine ⟨d,?_⟩
  intro m
  dsimp only
  have hp : (0:ℝ)<(2:ℝ)^d := by positivity
  have hm : ((1:ℝ)/2)^m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [pow_add]
  have hcancel : ((1:ℝ)/2)^d=1/(2:ℝ)^d := by rw [div_pow,one_pow]
  rw [hcancel]
  refine ⟨by positivity,?_,?_,?_⟩
  · have hh := (div_lt_iff₀ hB).mp h2
    calc
      _  ≤  2/(2:ℝ)^d := by
        calc
          _ ≤ 2*(1*(1/(2:ℝ)^d)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (by positivity)) (by norm_num)
          _=_ := by ring
      _ < B := (div_lt_iff₀ hp).2 (by nlinarith)
  · calc
      _ ≤ 2*(1*(1/(2:ℝ)^d)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (by positivity)) (by norm_num)
      _ ≤ 1/4 := by rw [one_mul,mul_one_div]; exact (div_le_iff₀ hp).2 (by linarith)
  · change E*(2*(((1:ℝ)/2)^m*(1/(2:ℝ)^d))) ≤ _
    rw [show E*(2*(((1:ℝ)/2)^m*(1/(2:ℝ)^d)))=(2*E/(2:ℝ)^d)*((1:ℝ)/2)^m by ring]
    exact (mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).2 (by linarith)) (by positivity)).trans_eq (one_mul _)

theorem amplify_assemble
    (hprep : ∃ A : ℝ, 0<A ∧ ∀ (s : ℝ) (m : ℕ), 0 ≤ s → s ≤ 1 →
      ∃ D : Circuit CliffordT 3, (D.size:ℝ) ≤ A*(m+1) ∧
        ‖act D.unitary (zeroKet 3)-idealDilution s‖ ≤ ((1:ℝ)/2)^m)
    (hclean : ∀ {n m : ℕ} (c : AppendixModels.BoolCircuit n m),
       ∃ U : Circuit CliffordT ((n+m)+c.size), U.size ≤ 33*(6*c.size+m) ∧
       ∀ x : Qubits n, act U.unitary (inputState (Fin.append x (fun _ : Fin m=>false)) c.size)=
        inputState (Fin.append x (c.eval x)) c.size)
    (hAA : ∀ {n a : ℕ} (A : Circuit CliffordT (n+a)) (j : ℕ)
      (G B : EuclideanSpace ℂ (Qubits (n+a))) (s : ℝ),
      IsState G → IsState B → inner ℂ G B=0 → 0<s → s<1 →
      act A.unitary (zeroKet (n+a))=(Real.sqrt (s^2):ℂ)•G+(Real.sqrt (1-s^2):ℂ)•B →
      act (diagonalSign (@goodPred n a)) G= -G → act (diagonalSign (@goodPred n a)) B=B →
      act (groverMatrix (n:=n) (a:=a) A.unitary^j) (act A.unitary (zeroKet (n+a))) =
       (Real.sin ((2*(j:ℝ)+1)*Real.arcsin s):ℂ)•G+(Real.cos ((2*(j:ℝ)+1)*Real.arcsin s):ℂ)•B) :
    ∀ δ : ℝ, 0 < δ → ∃ (d : ℕ) (C : ℝ), 0 < C ∧
      ∀ (r K b a m : ℕ) (p : ℝ) (w : Fin (K+1) → ℂ)
        (g : Fin (K+1) → EuclideanSpace ℂ (Qubits b))
        (U : Circuit CliffordT ((r+b)+a)),
        1  ≤  m → δ  ≤  p → p  ≤  1 →
        (∀ k, ‖g k‖ = 1) →
        let ψ := ∑ k : Fin (K+1), w k • kTensor r k (g k)
        ‖ψ‖ = 1 →
        ‖projZero (act U.unitary (zeroKet ((r+b)+a))) - (p:ℂ) • ψ‖  ≤  ((1:ℝ)/2)^(m+d) →
        ∃ (B' : ℕ) (V : Circuit CliffordT (r+B'))
          (g' : Fin (K+1) → EuclideanSpace ℂ (Qubits B')),
          (((r+B' : ℕ) : ℝ)  ≤  C*((r+b+a:ℕ)+(U.size:ℝ)+m+d+1)) ∧
          (V.size : ℝ)  ≤  C*((r+b+a:ℕ)+(U.size:ℝ)+m+d+1) ∧
          (∀ k, ‖g' k‖ = 1) ∧
          ‖act V.unitary (zeroKet (r+B')) - ∑ k : Fin (K+1), w k • kTensor r k (g' k)‖  ≤  ((1:ℝ)/2)^m := by
  intro δ hδ
  obtain ⟨A₀,hA₀,hprep⟩ := hprep
  obtain ⟨j,hj,hjδ,hj1⟩ := small_target δ hδ
  obtain ⟨d,hd⟩ := extra_precision j
  let C : ℝ := (1+8*(j:ℝ))*(A₀+1)+32000*(j+1)+20
  refine ⟨d,C,by dsimp [C]; positivity,?_⟩
  intro r K b a m p w g U hm hp hp1 hg ψ hψ hU
  have hp0 : 0<p := hδ.trans_le hp
  have hs0 : 0 ≤ targetAmp j/p := by positivity
  have hs1 : targetAmp j/p ≤ 1 := (div_le_iff₀ hp0).2 (by linarith)
  obtain ⟨D,hDsize,hD⟩ := hprep (targetAmp j/p) (m+d) hs0 hs1
  obtain ⟨A,hAsize,hA⟩ := diluted_close U D ψ hψ p (targetAmp j) (((1:ℝ)/2)^(m+d)) hp0 hp1 hU hD
  have he := hd m
  have herror := amp_output_error A j (2*((1:ℝ)/2)^(m+d)) ψ hψ hj1 he.1 he.2.1 he.2.2.1 hA (hAA A j)
  have herror' := herror.trans he.2.2.2
  obtain ⟨V,hVsize,hV⟩ := grover_circuit hclean A j
  let N := (r+b)+(a+3)
  let s := 2*N+3
  let B' := b+((a+3)+s)
  let E := finCongr (by dsimp [N,s,B']; omega : N+s=r+B')
  let V' := embedCircuit E.toEmbedding V
  let g' (k : Fin (K+1)) := padZero ((a+3)+s) (g k)
  refine ⟨B',V',g',?_,?_,?_,?_⟩
  · have hX : (0:ℝ) ≤ (r:ℝ)+b+a+(U.size:ℝ)+m+d+1 := by positivity
    have hC : 12 ≤ C := by dsimp [C]; nlinarith [show (0:ℝ) ≤ j by positivity]
    calc
      _ ≤ 12*((r+b+a:ℕ)+(U.size:ℝ)+m+d+1) := by dsimp [B',s,N]; push_cast; nlinarith [show (1:ℝ) ≤ m by exact_mod_cast hm]
      _ ≤ _ := mul_le_mul_of_nonneg_right hC (by positivity)
  · dsimp only [V']
    rw [embedCircuit_size]
    have hV' : (V.size:ℝ) ≤ (A.size:ℝ)+j*(8*(A.size:ℝ)+8000*(N+1:ℕ)) := by exact_mod_cast hVsize
    have hAsize' : (A.size:ℝ)=(U.size:ℝ)+D.size := by exact_mod_cast hAsize
    have hDsize' : (D.size:ℝ) ≤ A₀*((m:ℝ)+d+1) := by simpa [Nat.cast_add] using hDsize
    let X : ℝ := (r+b+a:ℕ)+(U.size:ℝ)+m+d+1
    have hX : 0 ≤ X := by dsimp [X]; positivity
    have hA' : (A.size:ℝ) ≤ (A₀+1)*X := by
      dsimp [X]; push_cast; rw [hAsize']
      nlinarith only [hDsize',show 0 ≤ A₀*((r:ℝ)+b+a+(U.size:ℝ)) by positivity,
        show 0 ≤ (r:ℝ)+b+a+m+d+1 by positivity]
    have hN : (N+1:ℕ) ≤ 4*X := by
      dsimp [N,X]; push_cast
      nlinarith [show (1:ℝ) ≤ m by exact_mod_cast hm]
    calc
      _ ≤ (1+8*(j:ℝ))*(A.size:ℝ)+8000*(j:ℝ)*(N+1:ℕ) := by linarith [hV']
      _ ≤ (1+8*(j:ℝ))*((A₀+1)*X)+8000*(j:ℝ)*(4*X) :=
        add_le_add (mul_le_mul_of_nonneg_left hA' (by positivity)) (mul_le_mul_of_nonneg_left hN (by positivity))
      _ ≤ C*X := by dsimp [C]; nlinarith only [hX]
  · intro k; dsimp only [g']; rw [padZero_norm,hg]
  · dsimp only [V']
    rw [relabel_circuit,hV]
    have ht := relabel_weighted_pad (r:=r) (a:=a+3) (s:=s) w g
    change relabelVec E (padZero s (padZero (a+3) ψ)) = _ at ht
    rw [←ht,←relabel_sub,relabel_norm,padZero_sub,padZero_norm]
    exact herror'
end
end PrepareAmplifyFinal
end

section
open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement
open QAlgorithms.Papers.Independent.Renew46.P12
open PrepareVector PrepareTensor PrepareUniform Lemma13Helper PrepareDilution PrepareAmpCompose
namespace PrepareKMMAdapter
noncomputable section
set_option maxHeartbeats 5000000

theorem kmm_adapter
    (main_result : ∃ A : ℝ, 0<A ∧ ∀ U : Matrix (Qubits 1) (Qubits 1) ℂ,
      U ∈ Matrix.unitaryGroup (Qubits 1) ℂ →
      ∀ ε : ℝ, 0<ε → ε ≤ 1 →
      ∃ c : Circuit htcxGateSet (1+2), frobNorm (initializedMap c.unitary-idealMap U 2) ≤ ε ∧
        (c.size:ℝ) ≤ A*(Real.log (1/ε)/Real.log 2+1)) :
    ∃ A : ℝ, 0<A ∧ ∀ (s : ℝ) (m : ℕ), 0 ≤ s → s ≤ 1 →
      ∃ D : Circuit CliffordT 3, (D.size:ℝ) ≤ A*(m+1) ∧
        ‖act D.unitary (zeroKet 3)-idealDilution s‖ ≤ ((1:ℝ)/2)^m := by
  obtain ⟨A,hA,hmain⟩ := main_result
  refine ⟨A,hA,?_⟩
  intro s m hs0 hs1
  let ε := ((1:ℝ)/2)^m
  obtain ⟨c,hfrob,hsize⟩ := hmain (dilutionUnitary s) (dilution_unitary s hs0 hs1) ε
     (by dsimp [ε]; positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have hlog : Real.log (1/ε)/Real.log 2=m := by
    have he : ε=1/(2:ℝ)^m := by dsimp [ε]; rw [div_pow,one_pow]
    rw [he,one_div_div,div_one,Real.log_pow]
    field_simp [ne_of_gt (Real.log_pos (by norm_num : (1:ℝ)<2))]
  rw [hlog] at hsize
  let D : Circuit CliffordT 3 := c
  refine ⟨D,hsize,?_⟩
  let X := initializedMap c.unitary-idealMap (dilutionUnitary s) 2
  have hcol := frob_column_le X (fun _ : Fin 1=>false)
  have heq : (WithLp.toLp 2 fun y=>X y (fun _ : Fin 1=>false) : EuclideanSpace ℂ (Qubits 3)) =
      act D.unitary (zeroKet 3)-idealDilution s := by
    ext z
    let p := splitBits 1 2 z
    have hz : Fin.append p.1 p.2=z := (splitBits 1 2).symm_apply_apply z
    rw [←hz]
    simp only [X,Matrix.sub_apply,initializedMap,idealMap,Matrix.of_apply,WithLp.ofLp_toLp,WithLp.ofLp_sub,Pi.sub_apply]
    have hsplit : qubitsAppendEquiv 1 2 (Fin.append p.1 p.2)=(p.1,p.2) := by
      exact (qubitsAppendEquiv 1 2).apply_symm_apply (p.1,p.2)
    rw [hsplit]
    unfold idealDilution
    rw [padZero_apply,zeroKet,act_ket_eq,zeroKet,act_ket_eq]
    simp only [WithLp.ofLp_toLp]
    have hzero : Fin.append (fun _ : Fin 1=>false) (fun _ : Fin 2=>false)=(fun _ : Fin 3=>false) := by
      funext i; refine Fin.addCases (fun j=>?_) (fun j=>?_) i <;> simp
    rw [hzero]
    by_cases h : p.2=(fun _ : Fin 2=>false) <;> simp [D,h] <;> rfl
  rw [←heq]
  exact hcol.trans hfrob
end
end PrepareKMMAdapter
end

open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement AppendixModels
open PrepareReflection PrepareAmpPlane PrepareGrover Lemma13Helper
theorem solution :
    ∀ δ : ℝ, 0 < δ → ∃ (d : ℕ) (C : ℝ), 0 < C ∧
      ∀ (r K b a m : ℕ) (p : ℝ) (w : Fin (K+1) → ℂ)
        (g : Fin (K+1) → EuclideanSpace ℂ (Qubits b))
        (U : Circuit CliffordT ((r+b)+a)),
        1  ≤  m → δ  ≤  p → p  ≤  1 →
        (∀ k, ‖g k‖ = 1) →
        let ψ := ∑ k : Fin (K+1), w k • kTensor r k (g k)
        ‖ψ‖ = 1 →
        ‖projZero (act U.unitary (zeroKet ((r+b)+a))) - (p:ℂ) • ψ‖  ≤  ((1:ℝ)/2)^(m+d) →
        ∃ (B' : ℕ) (V : Circuit CliffordT (r+B'))
          (g' : Fin (K+1) → EuclideanSpace ℂ (Qubits B')),
          (((r+B' : ℕ) : ℝ)  ≤  C*((r+b+a:ℕ)+(U.size:ℝ)+m+d+1)) ∧
          (V.size : ℝ)  ≤  C*((r+b+a:ℕ)+(U.size:ℝ)+m+d+1) ∧
          (∀ k, ‖g' k‖ = 1) ∧
          ‖act V.unitary (zeroKet (r+B')) - ∑ k : Fin (K+1), w k • kTensor r k (g' k)‖  ≤  ((1:ℝ)/2)^m := by
  apply PrepareAmplifyFinal.amplify_assemble
    (PrepareKMMAdapter.kmm_adapter CliffordTApprox.Ancilla.main_result)
    clean_boolean_compile
  intro n a A j G B s hG hB horth hs0 hs1 hA hRG hRB
  have h := (QAlgorithms.DeWolf.amplitudeAmplification (n+a) A.unitary
    (diagonalSign (@goodPred n a)) (cliffordT_circuit_unitary A)
    (diagonalSign_unitary (@goodPred n a)) G B hG hB horth (s^2)
    (by positivity) (by nlinarith) hA hRG hRB).1 j
  rw [Real.sqrt_sq hs0.le] at h
  exact h
