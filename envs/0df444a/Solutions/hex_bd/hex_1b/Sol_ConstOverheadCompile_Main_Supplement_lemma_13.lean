-- Prove2me | solution 1 for ConstOverheadCompile.Main.Supplement.lemma_13
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-07T19:08:40.780676+00:00
-- url     : https://prove2.me/submissions/4d1ac2dc-98ed-474d-b554-01d5dde96286

import Mathlib
import Definitions.hex_a2.hex_9e.Def_ConstOverheadCompile_Main_GateSets
import Definitions.hex_c1.hex_43.Def_ConstOverheadCompile_Main_Supplement_LCU
import Definitions.hex_d0.hex_b4.Def_ConstOverheadCompile_Main_Supplement_AppendixModels
import Theorems.hex_03.hex_d3.Thm_ConstOverheadCompile_Main_Supplement_lemma_18
import Theorems.hex_30.hex_e2.Thm_ConstOverheadCompile_Main_Supplement_parity_multiselection_size

open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement
open AppendixModels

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
    (adjointGate g).size ≤ 7 := by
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
    (adjointCircuit c).size ≤ 7 * c.size := by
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

/-! ### Part 3: Compiling `BoolCircuit` to a phase oracle over `CliffordT` -/

noncomputable def compileGate (N : ℕ) (t : Fin N) (g : WitnessIsolation.AffineCollapse.Gate)
    (hg : ∀ j ∈ g.refs, j < t.val) : Circuit CliffordT N :=
  match g with
  | .const false => []
  | .const true => gateXCircuit t
  | .neg j =>
    have hj : j < t.val := hg j (by simp [WitnessIsolation.AffineCollapse.Gate.refs])
    let wj : Fin N := ⟨j, by omega⟩
    [gateCNOT wj t (by intro h; have := congrArg Fin.val h; dsimp [wj] at this; omega)] ++
      gateXCircuit t
  | .conj j k =>
    have hj : j < t.val := hg j (by simp [WitnessIsolation.AffineCollapse.Gate.refs])
    have hk : k < t.val := hg k (by simp [WitnessIsolation.AffineCollapse.Gate.refs])
    let wj : Fin N := ⟨j, by omega⟩
    let wk : Fin N := ⟨k, by omega⟩
    if hjk : j = k then
      [gateCNOT wj t (by intro h; have := congrArg Fin.val h; dsimp [wj] at this; omega)]
    else
      toffoliCircuit wj wk t
        (by intro h; apply hjk; exact congrArg Fin.val h)
        (by intro h; have := congrArg Fin.val h; dsimp [wj] at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp [wk] at this; omega)
  | .disj j k =>
    have hj : j < t.val := hg j (by simp [WitnessIsolation.AffineCollapse.Gate.refs])
    have hk : k < t.val := hg k (by simp [WitnessIsolation.AffineCollapse.Gate.refs])
    let wj : Fin N := ⟨j, by omega⟩
    let wk : Fin N := ⟨k, by omega⟩
    if hjk : j = k then
      [gateCNOT wj t (by intro h; have := congrArg Fin.val h; dsimp [wj] at this; omega)]
    else
      toffoliCircuit wj wk t
        (by intro h; apply hjk; exact congrArg Fin.val h)
        (by intro h; have := congrArg Fin.val h; dsimp [wj] at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp [wk] at this; omega) ++
      [gateCNOT wj t (by intro h; have := congrArg Fin.val h; dsimp [wj] at this; omega),
       gateCNOT wk t (by intro h; have := congrArg Fin.val h; dsimp [wk] at this; omega)]

lemma compileGate_size (N : ℕ) (t : Fin N) (g : WitnessIsolation.AffineCollapse.Gate)
    (hg : ∀ j ∈ g.refs, j < t.val) :
    (compileGate N t g hg).size ≤ 39 := by
  cases g with
  | const b =>
    cases b
    · simp [compileGate, Circuit.size]
    · dsimp [compileGate]
      have h := gateXCircuit_size t
      simp only [Circuit.size] at h ⊢
      omega
  | neg j =>
    dsimp [compileGate]
    have h := gateXCircuit_size t
    simp only [Circuit.size, List.length_cons] at h ⊢
    omega
  | conj j k =>
    dsimp [compileGate]
    split_ifs
    · simp [Circuit.size]
    · rw [toffoliCircuit_size]; omega
  | disj j k =>
    dsimp [compileGate]
    split_ifs
    · simp [Circuit.size]
    · have h := toffoliCircuit_size ⟨j, by
          have := hg j (by simp [WitnessIsolation.AffineCollapse.Gate.refs]); have := t.isLt; omega⟩
        ⟨k, by have := hg k (by simp [WitnessIsolation.AffineCollapse.Gate.refs]); have := t.isLt; omega⟩
        t
        (by intro e; apply ‹j ≠ k›; exact congrArg Fin.val e)
        (by intro e; have hj_eq : j = t.val := congrArg Fin.val e; have := hg j (by simp [WitnessIsolation.AffineCollapse.Gate.refs]); omega)
        (by intro e; have hk_eq : k = t.val := congrArg Fin.val e; have := hg k (by simp [WitnessIsolation.AffineCollapse.Gate.refs]); omega)
      simp only [Circuit.size, List.length_append, List.length_cons, List.length_nil] at h ⊢
      omega

lemma act_compileGate_ket (N : ℕ) (t : Fin N) (g : WitnessIsolation.AffineCollapse.Gate)
    (hg : ∀ j ∈ g.refs, j < t.val) (z : Qubits N) (ht : z t = false)
    (vals : List Bool) (hvals : ∀ j (hj : j < t.val), vals.getD j false = z ⟨j, lt_trans hj t.isLt⟩) :
    act (compileGate N t g hg).unitary (ket z) =
      ket (Function.update z t (g.value vals)) := by
  have ht_lt := t.isLt
  cases g with
  | const b =>
    cases b
    · simp [compileGate, Circuit.unitary, act_one, WitnessIsolation.AffineCollapse.Gate.value,
        ht.symm, Function.update_eq_self]
    · simp [compileGate, act_gateX_ket, ht, WitnessIsolation.AffineCollapse.Gate.value]
  | neg j =>
    have hj : j < t.val := hg j (by simp [WitnessIsolation.AffineCollapse.Gate.refs])
    dsimp only [compileGate]
    rw [circuit_unitary_append, act_mul, act_cnot_ket, act_gateX_ket, Function.update_idem,
      Function.update_self, ht, Bool.false_xor]
    simp only [WitnessIsolation.AffineCollapse.Gate.value]
    rw [hvals j hj]
  | conj j k =>
    have hj : j < t.val := hg j (by simp [WitnessIsolation.AffineCollapse.Gate.refs])
    have hk : k < t.val := hg k (by simp [WitnessIsolation.AffineCollapse.Gate.refs])
    dsimp only [compileGate]
    split_ifs with hjk
    · subst hjk
      rw [act_cnot_ket, ht, Bool.false_xor]
      simp only [WitnessIsolation.AffineCollapse.Gate.value]
      rw [hvals j hj]
      simp
    · rw [act_toffoli_ket, ht, Bool.false_xor]
      simp only [WitnessIsolation.AffineCollapse.Gate.value]
      rw [hvals j hj, hvals k hk]
  | disj j k =>
    have hj : j < t.val := hg j (by simp [WitnessIsolation.AffineCollapse.Gate.refs])
    have hk : k < t.val := hg k (by simp [WitnessIsolation.AffineCollapse.Gate.refs])
    dsimp only [compileGate]
    split_ifs with hjk
    · subst hjk
      rw [act_cnot_ket, ht, Bool.false_xor]
      simp only [WitnessIsolation.AffineCollapse.Gate.value]
      rw [hvals j hj]
      simp
    · have hne1 : (⟨j, by omega⟩ : Fin N) ≠ t := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hne2 : (⟨k, by omega⟩ : Fin N) ≠ t := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [show [gateCNOT ⟨j, by omega⟩ t _, gateCNOT ⟨k, by omega⟩ t _] =
        [gateCNOT ⟨j, by omega⟩ t _] ++ [gateCNOT ⟨k, by omega⟩ t _] from rfl]
      simp only [circuit_unitary_append, act_mul, act_toffoli_ket, act_cnot_ket,
        Function.update_self, Function.update_of_ne hne1, Function.update_of_ne hne2,
        Function.update_idem, ht, Bool.false_xor]
      congr 1; congr 1
      simp only [WitnessIsolation.AffineCollapse.Gate.value, hvals j hj, hvals k hk]
      cases z ⟨j, by omega⟩ <;> cases z ⟨k, by omega⟩ <;> rfl

noncomputable def compilePrefix {inp : ℕ} (c : BoolCircuit inp 1) :
    (k : ℕ) → (hk : k ≤ c.size) → Circuit CliffordT (inp + c.size)
  | 0, _ => []
  | k + 1, hk =>
    let g := c.gates[k]
    compilePrefix c k (Nat.le_of_succ_le hk) ++
      compileGate (inp + c.size) ⟨inp + k, by
          have hk' : k + 1 ≤ c.gates.length := hk
          change inp + k < inp + c.gates.length; omega⟩ g
        (fun j hj => c.valid k g (List.getElem?_eq_getElem (by
          have hk' : k + 1 ≤ c.gates.length := hk; omega)) j hj)

lemma compilePrefix_size {inp : ℕ} (c : BoolCircuit inp 1) :
    ∀ (k : ℕ) (hk : k ≤ c.size), (compilePrefix c k hk).size ≤ 39 * k
  | 0, _ => by simp [compilePrefix, Circuit.size]
  | k + 1, hk => by
    simp only [compilePrefix, circuit_size_append]
    have ih := compilePrefix_size c k (Nat.le_of_succ_le hk)
    have hg := compileGate_size (inp + c.size)
      ⟨inp + k, by have hk' : k + 1 ≤ c.gates.length := hk; change inp + k < inp + c.gates.length; omega⟩
      c.gates[k]
      (fun j hj => c.valid k c.gates[k] (List.getElem?_eq_getElem (by
        have hk' : k + 1 ≤ c.gates.length := hk; omega)) j hj)
    omega

lemma foldl_append_length {α : Type*} (f : List α → WitnessIsolation.AffineCollapse.Gate → α)
    (init : List α) (gs : List WitnessIsolation.AffineCollapse.Gate) :
    (gs.foldl (fun a g => a ++ [f a g]) init).length = init.length + gs.length := by
  induction gs generalizing init with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, List.length_cons, ih, List.length_append, List.length_nil]
    omega

lemma act_compilePrefix_ket {inp : ℕ} (c : BoolCircuit inp 1) (x : Qubits inp) :
    ∀ (k : ℕ) (hk : k ≤ c.size),
      let vals := (c.gates.take k).foldl
        (fun a g => a ++ [WitnessIsolation.AffineCollapse.Gate.value a g]) (List.ofFn x)
      act (compilePrefix c k hk).unitary (ket (Fin.append x (fun _ : Fin c.size => false))) =
        ket (fun w : Fin (inp + c.size) =>
          if w.val < inp + k then vals.getD w.val false else false)
  | 0, _ => by
    simp only [compilePrefix, Circuit.unitary, List.map_nil, List.reverse_nil, List.prod_nil,
      act_one, List.take_zero, List.foldl_nil, add_zero]
    congr 1
    funext w
    by_cases hw : w.val < inp
    · rw [if_pos hw, List.getD_eq_getElem?_getD]
      have hw' : w = Fin.castAdd c.size ⟨w.val, hw⟩ := Fin.ext rfl
      rw [hw', Fin.append_left, List.getElem?_eq_getElem (by simp; exact hw)]
      simp
    · rw [if_neg hw]
      have hw' : w = Fin.natAdd inp ⟨w.val - inp, by omega⟩ := Fin.ext (by simp; omega)
      rw [hw', Fin.append_right]
  | k + 1, hk => by
    dsimp only
    have hk' : k + 1 ≤ c.gates.length := hk
    have ih := act_compilePrefix_ket c x k (Nat.le_of_succ_le hk)
    dsimp only at ih
    simp only [compilePrefix, circuit_unitary_append, act_mul, ih]
    set vals_k := (c.gates.take k).foldl
      (fun a g => a ++ [WitnessIsolation.AffineCollapse.Gate.value a g]) (List.ofFn x)
    have hlen_k : vals_k.length = inp + k := by
      rw [foldl_append_length, List.length_ofFn, List.length_take, Nat.min_eq_left (by omega)]
    let z_k : Qubits (inp + c.size) := fun w =>
      if w.val < inp + k then vals_k.getD w.val false else false
    have hzk_t : z_k ⟨inp + k, by change inp + k < inp + c.gates.length; omega⟩ = false := by
      simp [z_k]
    have hvals_k : ∀ j (hj : j < (⟨inp + k, by change inp + k < inp + c.gates.length; omega⟩ : Fin (inp + c.size)).val),
        vals_k.getD j false = z_k ⟨j, lt_trans hj (by change inp + k < inp + c.gates.length; omega)⟩ := by
      intro j hj
      dsimp only at hj
      simp [z_k, hj]
    have hgate_lt : k < c.gates.length := by omega
    have hgate_refs : ∀ j ∈ (c.gates[k]'hgate_lt).refs,
        j < (⟨inp + k, by change inp + k < inp + c.gates.length; omega⟩ : Fin (inp + c.size)).val :=
      fun j hj => c.valid k _ (List.getElem?_eq_getElem hgate_lt) j hj
    change act (compileGate (inp + c.size)
      ⟨inp + k, by change inp + k < inp + c.gates.length; omega⟩
      (c.gates[k]'hgate_lt) hgate_refs).unitary (ket z_k) = _
    rw [act_compileGate_ket (inp + c.size)
      ⟨inp + k, by change inp + k < inp + c.gates.length; omega⟩
      (c.gates[k]'hgate_lt) hgate_refs z_k hzk_t vals_k hvals_k]
    have htake : c.gates.take (k + 1) = c.gates.take k ++ [c.gates[k]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    congr 1
    funext w
    by_cases hw_eq : w = ⟨inp + k, by change inp + k < inp + c.gates.length; omega⟩
    · subst hw_eq
      rw [Function.update_self, if_pos (by dsimp; omega), List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [hlen_k]), hlen_k, Nat.sub_self]
      rfl
    · rw [Function.update_of_ne hw_eq]
      have hw_ne : w.val ≠ inp + k := fun h => hw_eq (Fin.ext h)
      by_cases hw_lt : w.val < inp + k
      · have hw_lt1 : w.val < inp + (k + 1) := by omega
        rw [if_pos hw_lt1]
        dsimp only [z_k]
        rw [if_pos hw_lt, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by rw [hlen_k]; exact hw_lt)]
      · have hnot : ¬ w.val < inp + (k + 1) := by omega
        rw [if_neg hnot]
        dsimp only [z_k]
        rw [if_neg hw_lt]

noncomputable def compileBoolPhase {inp : ℕ} (c : BoolCircuit inp 1) :
    Circuit CliffordT (inp + c.size) :=
  let c_comp := compilePrefix c c.size le_rfl
  let w_out : Fin (inp + c.size) := ⟨c.outputs 0, c.outputs_valid 0⟩
  c_comp ++ List.replicate 4 (gateTApp w_out) ++ adjointCircuit c_comp

lemma compileBoolPhase_size {inp : ℕ} (c : BoolCircuit inp 1) :
    (compileBoolPhase c).size ≤ 312 * c.size + 4 := by
  unfold compileBoolPhase
  dsimp only
  have h1 := compilePrefix_size c c.size le_rfl
  have h2 := adjointCircuit_size (compilePrefix c c.size le_rfl)
  simp only [Circuit.size, List.length_append, List.length_replicate] at h1 h2 ⊢
  omega

lemma act_compileBoolPhase_ket {inp : ℕ} (c : BoolCircuit inp 1) (x : Qubits inp) :
    act (compileBoolPhase c).unitary (ket (Fin.append x (fun _ : Fin c.size => false))) =
      (if c.eval x 0 then (-1 : ℂ) else 1) • ket (Fin.append x (fun _ : Fin c.size => false)) := by
  unfold compileBoolPhase
  dsimp only
  set c_comp := compilePrefix c c.size le_rfl
  set w_out : Fin (inp + c.size) := ⟨c.outputs 0, c.outputs_valid 0⟩
  have hcomp := act_compilePrefix_ket c x c.size le_rfl
  dsimp only at hcomp
  change act (compilePrefix c c.size le_rfl).unitary (ket (Fin.append x (fun _ : Fin c.size => false))) =
    ket fun w =>
      if w.val < inp + c.size then
        (List.foldl (fun a g => a ++ [WitnessIsolation.AffineCollapse.Gate.value a g]) (List.ofFn x)
          (c.gates.take c.gates.length)).getD w.val false
      else false at hcomp
  rw [List.take_length] at hcomp
  let z_out : Qubits (inp + c.size) := fun w =>
    if w.val < inp + c.size then
      (c.gates.foldl (fun a g => a ++ [WitnessIsolation.AffineCollapse.Gate.value a g])
        (List.ofFn x)).getD w.val false
    else false
  have hcomp' : act c_comp.unitary (ket (Fin.append x (fun _ : Fin c.size => false))) = ket z_out :=
    hcomp
  have hz_eq : z_out w_out = c.eval x 0 := by
    simp only [z_out, w_out, WitnessIsolation.AffineCollapse.Circuit.eval]
    have hvalid : c.outputs 0 < inp + c.size := c.outputs_valid 0
    rw [if_pos hvalid]
  rw [circuit_unitary_append, circuit_unitary_append, act_mul, act_mul, hcomp', act_gateZ_ket,
    hz_eq, act_vsmul, act_adjoint_of_act_ket c_comp _ z_out hcomp']

/-! ### Part 4: `natToBits` padding, `treeFields` / `selectInput` correspondence -/

lemma natToBits_congr {a b : ℕ} (hab : a = b) (x : ℕ) (j : Fin a) :
    natToBits a x j = natToBits b x ⟨j.val, hab ▸ j.isLt⟩ := by
  subst hab; rfl

lemma list_map_finRange {α : Type*} (R : ℕ) (f : Fin R → α) :
    (List.finRange R).map f = List.ofFn f := by
  apply List.ext_getElem <;> simp

lemma bitsToNat_pad_left {r R : ℕ} (hr : r ≤ R) (b : Qubits r) :
    bitsToNat (fun i : Fin R => if h : i.val < R - r then false else b ⟨i.val - (R - r), by omega⟩) =
      bitsToNat b := by
  unfold bitsToNat
  let b_ext : Qubits R := fun i => if h : i.val < R - r then false else b ⟨i.val - (R - r), by omega⟩
  change ∑ i : Fin R, (if b_ext i then 2 ^ (R - 1 - i.val) else 0) = _
  have hsplit : (Finset.univ : Finset (Fin R)) =
      Finset.univ.filter (fun i : Fin R => i.val < R - r) ∪
      Finset.univ.filter (fun i : Fin R => R - r ≤ i.val) := by
    ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]; omega
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin R => i.val < R - r))
      (Finset.univ.filter (fun i : Fin R => R - r ≤ i.val)) := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin R => i.val < R - r),
      (if b_ext i then 2 ^ (R - 1 - i.val) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    simp [b_ext, hi']
  rw [hzero, zero_add]
  let f : Fin r ↪ Fin R :=
    ⟨fun j => ⟨(R - r) + j.val, by omega⟩,
     fun j₁ j₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hf_apply : ∀ j : Fin r, f j = ⟨(R - r) + j.val, by omega⟩ := fun _ => rfl
  have himg : (Finset.univ : Finset (Fin r)).map f =
      Finset.univ.filter (fun i : Fin R => R - r ≤ i.val) := by
    ext i
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨j, hj⟩; rw [hf_apply] at hj; have := congrArg Fin.val hj; dsimp at this; omega
    · intro hi; refine ⟨⟨i.val - (R - r), by omega⟩, ?_⟩; rw [hf_apply]; ext; dsimp; omega
  rw [← himg, Finset.sum_map]
  apply Finset.sum_congr rfl; intro j _
  have hnot : ¬ (R - r) + j.val < R - r := by omega
  have hexp : R - 1 - ((R - r) + j.val) = r - 1 - j.val := by omega
  dsimp only [b_ext]
  rw [hf_apply]
  dsimp only
  have hj_eq : (⟨(R - r) + j.val - (R - r), by omega⟩ : Fin r) = j := Fin.ext (by dsimp; omega)
  simp only [dif_neg hnot, hexp, hj_eq]

lemma natToBits_pad_left {r R k : ℕ} (hr : r ≤ R) (hk : k < 2 ^ r) :
    natToBits R k =
      fun i : Fin R => if h : i.val < R - r then false else natToBits r k ⟨i.val - (R - r), by omega⟩ := by
  apply (bitsEquivFin R).injective
  ext
  simp_rw [bitsEquivFin_apply, bitsToNat_pad_left hr]
  have hkR : k < 2 ^ R := lt_of_lt_of_le hk (Nat.pow_le_pow_right (by norm_num) hr)
  have h1 : bitsToNat (natToBits R k) = k % 2 ^ R := by
    rw [← bitsEquivFin_apply]; simp [natToBits]
  have h2 : bitsToNat (natToBits r k) = k % 2 ^ r := by
    rw [← bitsEquivFin_apply]; simp [natToBits]
  rw [h1, h2, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hkR]

lemma flatMap_range_length {α : Type*} (L : ℕ → ℕ) (f : ℕ → List α)
    (hL : ∀ i, (f i).length = L i) :
    ∀ N : ℕ, ((List.range N).flatMap f).length = ∑ i ∈ Finset.range N, L i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, flatMap_range_length L f hL n, hL n,
      Finset.sum_range_succ]

lemma getElem?_flatMap_range {α : Type*} (L : ℕ → ℕ) (f : ℕ → List α)
    (hL : ∀ i, (f i).length = L i) :
    ∀ N k m : ℕ, k < N → m < L k →
      ((List.range N).flatMap f)[(∑ i ∈ Finset.range k, L i) + m]? = (f k)[m]?
  | 0, k, _, hk, _ => by omega
  | n + 1, k, m, hk, hm => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    by_cases hkn : k < n
    · have hlt : (∑ i ∈ Finset.range k, L i) + m < ((List.range n).flatMap f).length := by
        rw [flatMap_range_length L f hL n]
        have hsub : Finset.range k ⊆ Finset.range n := Finset.range_mono hkn.le
        have hkmem : k ∈ Finset.range n \ Finset.range k := by
          simp only [Finset.mem_sdiff, Finset.mem_range]; omega
        have hsum_le : (∑ i ∈ Finset.range k, L i) + L k ≤ ∑ i ∈ Finset.range n, L i := by
          rw [← Finset.sum_sdiff hsub]
          have hk_le := Finset.single_le_sum (f := L) (fun _ _ => Nat.zero_le _) hkmem
          omega
        omega
      rw [List.getElem?_append_left hlt]
      exact getElem?_flatMap_range L f hL n k m hkn hm
    · have hkeq : k = n := by omega
      rw [hkeq]
      have hge : ((List.range n).flatMap f).length ≤ (∑ i ∈ Finset.range n, L i) + m := by
        rw [flatMap_range_length L f hL n]; omega
      rw [List.getElem?_append_right hge, flatMap_range_length L f hL n]
      simp

lemma list_ofFn_eq_map_range {α : Type*} : ∀ (m : ℕ) (f : ℕ → α),
    List.ofFn (fun i : Fin m => f i.val) = (List.range m).map f
  | 0, f => by simp
  | n + 1, f => by
    rw [List.ofFn_succ', List.concat_eq_append, List.range_succ, List.map_append, List.map_singleton]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [list_ofFn_eq_map_range n f]

def treeOffset (M h : ℕ) : ℕ :=
  ∑ h' ∈ Finset.range h, 2 ^ (Nat.clog 2 (M + 1) - h') * h'

lemma treeWidth_eq (M : ℕ) :
    treeWidth M = ∑ h ∈ Finset.range (Nat.clog 2 (M + 1) + 1),
      2 ^ (Nat.clog 2 (M + 1) - h) * h := by
  unfold treeWidth treeFields
  dsimp only
  apply flatMap_range_length (fun h => 2 ^ (Nat.clog 2 (M + 1) - h) * h)
  intro h
  rw [flatMap_range_length (fun _ => h) (fun t => List.ofFn (natToBits h 0)) (fun _ => List.length_ofFn)]
  simp [Finset.sum_const]

lemma treeOffset_add_le (M h : ℕ) (hh : h ≤ Nat.clog 2 (M + 1)) :
    treeOffset M h + 2 ^ (Nat.clog 2 (M + 1) - h) * h ≤ treeWidth M := by
  rw [treeWidth_eq M]
  unfold treeOffset
  set R := Nat.clog 2 (M + 1)
  have hsub : Finset.range (h + 1) ⊆ Finset.range (R + 1) :=
    Finset.range_mono (by omega)
  calc (∑ h' ∈ Finset.range h, 2 ^ (R - h') * h') + 2 ^ (R - h) * h
      = ∑ h' ∈ Finset.range (h + 1), 2 ^ (R - h') * h' := by rw [Finset.sum_range_succ]
    _ ≤ ∑ h' ∈ Finset.range (R + 1), 2 ^ (R - h') * h' :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

lemma gapTree_get_slice {M : ℕ} (s : Qubits M) (k n h t j : ℕ)
    (hh : h ≤ Nat.clog 2 (M + 1)) (ht : t < 2 ^ (Nat.clog 2 (M + 1) - h)) (hj : j < h) :
    gapTree s k n ⟨treeOffset M h + (t * h + j),
      lt_of_lt_of_le (by have := treeOffset_add_le M h hh; nlinarith) (by omega)⟩ =
      natToBits h (nodeGap s k n h t) ⟨j, hj⟩ := by
  unfold gapTree treeFields
  dsimp only
  set R := Nat.clog 2 (M + 1)
  have hm : t * h + j < 2 ^ (R - h) * h := by nlinarith
  have h1 := getElem?_flatMap_range
    (fun h' => 2 ^ (R - h') * h')
    (fun h' => (List.range (2 ^ (R - h'))).flatMap fun t' =>
      List.ofFn (natToBits h' (nodeGap s k n h' t')))
    (fun h' => by
      rw [flatMap_range_length (fun _ => h') _ (fun _ => List.length_ofFn)]
      simp [Finset.sum_const])
    (R + 1) h (t * h + j) (by omega) hm
  have h2 := getElem?_flatMap_range
    (fun _ => h)
    (fun t' => List.ofFn (natToBits h (nodeGap s k n h t')))
    (fun _ => List.length_ofFn)
    (2 ^ (R - h)) t j ht hj
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h2
  rw [List.getD_eq_getElem?_getD]
  change ((treeFields M (nodeGap s k n))[treeOffset M h + (t * h + j)]?).getD false = _
  unfold treeFields
  dsimp only
  change (((List.range (R + 1)).flatMap _)[treeOffset M h + (t * h + j)]?).getD false = _
  unfold treeOffset at *
  rw [h1, h2, List.getElem?_eq_getElem (by simp; exact hj)]
  simp

lemma selectInput_apply {n m : ℕ} (x : Qubits n) (i : Fin m → Fin n) (p : Fin (n + m * Nat.clog 2 n)) :
    selectInput x i p =
      if hp : p.val < n then x ⟨p.val, hp⟩
      else
        let u := p.val - n
        let d := Nat.clog 2 n
        have hd : 0 < d := by
          by_contra hd0
          have heq : d = 0 := by omega
          have hp_lt := p.isLt
          change p.val < n + m * d at hp_lt
          rw [heq, mul_zero] at hp_lt
          omega
        natToBits d (i ⟨u / d, Nat.div_lt_of_lt_mul (by
          have hp_lt : p.val < n + d * m := by
            calc p.val < n + m * d := p.isLt
              _ = n + d * m := by rw [mul_comm m d]
          change p.val - n < d * m
          omega)⟩).val ⟨u % d, Nat.mod_lt u hd⟩ := by
  unfold selectInput
  dsimp only
  rw [List.getD_eq_getElem?_getD]
  by_cases hp : p.val < n
  · rw [dif_pos hp, List.getElem?_append_left (by simp; exact hp),
      List.getElem?_eq_getElem (by simp; exact hp)]
    simp
  · rw [dif_neg hp, List.getElem?_append_right (by simp; omega)]
    rw [List.length_ofFn]
    let d := Nat.clog 2 n
    have hp_lt : p.val < n + m * d := p.isLt
    have hd : 0 < d := by
      by_contra hd0
      have heq : d = 0 := by omega
      have hm0 : m * d = 0 := by rw [heq, mul_zero]
      omega
    set u := p.val - n
    have hu : u < m * d := by change p.val - n < m * d; omega
    have hflat : (List.ofFn fun j : Fin m => List.ofFn (natToBits d (i j).val)).flatten =
        (List.range m).flatMap (fun j => if hj : j < m then List.ofFn (natToBits d (i ⟨j, hj⟩).val) else []) := by
      rw [List.flatten_eq_flatMap]
      rw [show (List.ofFn fun j : Fin m => List.ofFn (natToBits d (i j).val)) =
          (List.range m).map (fun j => if hj : j < m then List.ofFn (natToBits d (i ⟨j, hj⟩).val) else []) from by
        rw [← list_ofFn_eq_map_range]
        congr 1; funext j; simp [j.isLt]]
      simp [List.flatMap_map]
    rw [hflat]
    have ht : u / d < m := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hu)
    have hmod : u % d < d := Nat.mod_lt u hd
    have hsum : (∑ _ ∈ Finset.range (u / d), d) + u % d = u := by
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm, Nat.div_add_mod]
    have hget := getElem?_flatMap_range (fun _ => d)
      (fun j => if hj : j < m then List.ofFn (natToBits d (i ⟨j, hj⟩).val) else List.replicate d false)
      (fun j => by split_ifs <;> simp) m (u / d) (u % d) ht hmod
    have hflat2 : (List.range m).flatMap (fun j => if hj : j < m then List.ofFn (natToBits d (i ⟨j, hj⟩).val) else []) =
        (List.range m).flatMap (fun j => if hj : j < m then List.ofFn (natToBits d (i ⟨j, hj⟩).val) else List.replicate d false) := by
      apply List.flatMap_congr; intro j hj
      rw [List.mem_range] at hj; simp [hj]
    have hget_u : ((List.range m).flatMap
        (fun j => if hj : j < m then List.ofFn (natToBits d (i ⟨j, hj⟩).val) else List.replicate d false))[u]? =
        some (natToBits d (i ⟨u / d, ht⟩).val ⟨u % d, hmod⟩) := by
      conv_lhs => rw [← hsum, hget]
      rw [dif_pos ht, List.getElem?_eq_getElem (by simp; exact hmod)]
      simp
    rw [hflat2]
    change ((List.range m).flatMap
        (fun j => if hj : j < m then List.ofFn (natToBits d (i ⟨j, hj⟩).val) else List.replicate d false))[u]?.getD false = _
    rw [hget_u, Option.getD_some]

/-! ### Part 5: Combinatorial Gap-Tree Identity (`oneLeaves`, `nodeGap`, LCA) -/

lemma partialSum_strictMono {k : ℕ} (ℓ : Fin k → ℕ+) : StrictMono (partialSum ℓ) := by
  intro i j hij
  unfold partialSum
  apply Finset.sum_lt_sum
  · intro x _
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (le_trans h1 (le_of_lt hij)) h2
    · exact Nat.zero_le _
    · exact le_rfl
  · refine ⟨j, Finset.mem_univ j, ?_⟩
    have h1 : ¬ (j ≤ i) := not_le.mpr hij
    simp [h1, (ℓ j).pos]

lemma partialSum_pos {k : ℕ} (ℓ : Fin k → ℕ+) (i : Fin k) : 0 < partialSum ℓ i := by
  unfold partialSum
  calc 0 < (ℓ i : ℕ) := (ℓ i).pos
    _ = (if i ≤ i then (ℓ i : ℕ) else 0) := by simp
    _ ≤ ∑ j : Fin k, if j ≤ i then (ℓ j : ℕ) else 0 :=
      Finset.single_le_sum (f := fun j : Fin k => if j ≤ i then (ℓ j : ℕ) else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

lemma partialSum_le_tupleLen {k : ℕ} (ℓ : Fin k → ℕ+) (i : Fin k) :
    partialSum ℓ i ≤ tupleLen ℓ := by
  unfold partialSum tupleLen
  apply Finset.sum_le_sum; intro j _; split_ifs <;> simp

lemma partialSum_zero {k : ℕ} (hk : 0 < k) (ℓ : Fin k → ℕ+) :
    partialSum ℓ ⟨0, hk⟩ = (ℓ ⟨0, hk⟩ : ℕ) := by
  unfold partialSum
  have h : ∀ j : Fin k, (if j ≤ ⟨0, hk⟩ then (ℓ j : ℕ) else 0) =
      (if j = ⟨0, hk⟩ then (ℓ j : ℕ) else 0) := by
    intro j
    by_cases hj : j = ⟨0, hk⟩
    · subst hj; simp
    · have : ¬ j ≤ ⟨0, hk⟩ := fun h => hj (Fin.ext (Nat.eq_zero_of_le_zero h))
      simp [hj, this]
  simp [h]

lemma partialSum_succ {k : ℕ} (ℓ : Fin k → ℕ+) (i : ℕ) (hi : i + 1 < k) :
    partialSum ℓ ⟨i + 1, hi⟩ = partialSum ℓ ⟨i, Nat.lt_of_succ_lt hi⟩ + (ℓ ⟨i + 1, hi⟩ : ℕ) := by
  unfold partialSum
  have h1 : (∑ j : Fin k, if j ≤ ⟨i + 1, hi⟩ then (ℓ j : ℕ) else 0) =
      (∑ j : Fin k, if j ≤ ⟨i, Nat.lt_of_succ_lt hi⟩ then (ℓ j : ℕ) else 0) +
      (∑ j : Fin k, if j = ⟨i + 1, hi⟩ then (ℓ j : ℕ) else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    by_cases hji : j.1 ≤ i
    · have h1 : j ≤ ⟨i + 1, hi⟩ := by change j.1 ≤ i + 1; omega
      have h2 : j ≤ ⟨i, Nat.lt_of_succ_lt hi⟩ := hji
      have h3 : j ≠ ⟨i + 1, hi⟩ := by intro h; subst h; simp at hji
      simp [h1, h2, h3]
    · by_cases hjeq : j = ⟨i + 1, hi⟩
      · subst hjeq
        have h2 : ¬ (⟨i + 1, hi⟩ : Fin k) ≤ ⟨i, Nat.lt_of_succ_lt hi⟩ := by
          change ¬ (i + 1 ≤ i); omega
        simp [h2]
      · have h1 : ¬ j ≤ ⟨i + 1, hi⟩ := by
          intro h; apply hjeq; apply Fin.ext; change j.1 = i + 1; change j.1 ≤ i + 1 at h; omega
        have h2 : ¬ j ≤ ⟨i, Nat.lt_of_succ_lt hi⟩ := hji
        simp [h1, h2, hjeq]
  rw [h1]; simp

def gapEnd {k : ℕ} (ℓ : Fin k → ℕ+) (j : ℕ) : ℕ :=
  if h : j = 0 then 0 else if h2 : j ≤ k then partialSum ℓ ⟨j - 1, by omega⟩ else 0

lemma gapEnd_zero {k : ℕ} (ℓ : Fin k → ℕ+) : gapEnd ℓ 0 = 0 := by simp [gapEnd]

lemma gapEnd_succ {k : ℕ} (ℓ : Fin k → ℕ+) (j : Fin k) :
    gapEnd ℓ (j.val + 1) = partialSum ℓ j := by
  have hj : j.val + 1 ≤ k := j.isLt
  simp [gapEnd, hj]

lemma gapEnd_diff {k : ℕ} (ℓ : Fin k → ℕ+) (j : Fin k) :
    gapEnd ℓ (j.val + 1) - gapEnd ℓ j.val = (ℓ j : ℕ) := by
  rw [gapEnd_succ]
  cases hj : j.val with
  | zero =>
    have hk0 : 0 < k := by rw [← hj]; exact j.isLt
    have h0 : j = ⟨0, hk0⟩ := Fin.ext hj
    rw [h0, gapEnd_zero, partialSum_zero hk0, Nat.sub_zero]
  | succ m =>
    have hm : m + 1 < k := by rw [← hj]; exact j.isLt
    have hjeq : j = ⟨m + 1, hm⟩ := Fin.ext hj
    have hprev : gapEnd ℓ (m + 1) = partialSum ℓ ⟨m, Nat.lt_of_succ_lt hm⟩ := by
      simp [gapEnd, show m + 1 ≤ k by omega]
    rw [hprev, hjeq, partialSum_succ ℓ m hm]
    omega

lemma gapEnd_strictMono {k : ℕ} (ℓ : Fin k → ℕ+) {i j : ℕ} (hi : i < j) (hj : j ≤ k) :
    gapEnd ℓ i < gapEnd ℓ j := by
  by_cases hi0 : i = 0
  · subst hi0
    rw [gapEnd_zero]
    have hj0 : j ≠ 0 := by omega
    simp only [gapEnd, hj0, hj, ↓reduceDIte]
    exact partialSum_pos ℓ _
  · have hi_le : i ≤ k := le_trans (le_of_lt hi) hj
    simp only [gapEnd, hi0, hi_le, show j ≠ 0 by omega, hj, ↓reduceDIte]
    exact partialSum_strictMono ℓ (by change i - 1 < j - 1; omega)

lemma gapEnd_mono {k : ℕ} (ℓ : Fin k → ℕ+) {i j : ℕ} (hi : i ≤ j) (hj : j ≤ k) :
    gapEnd ℓ i ≤ gapEnd ℓ j := by
  rcases eq_or_lt_of_le hi with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (gapEnd_strictMono ℓ hlt hj)

lemma gapEnd_le_tupleLen {k : ℕ} (ℓ : Fin k → ℕ+) {j : ℕ} (hj : j ≤ k) :
    gapEnd ℓ j ≤ tupleLen ℓ := by
  by_cases hj0 : j = 0
  · subst hj0; simp [gapEnd]
  · simp only [gapEnd, hj0, hj, ↓reduceDIte]
    exact partialSum_le_tupleLen ℓ _

lemma list_ofFn_split {α : Type*} {L M : ℕ} (hLM : L ≤ M) (f : Fin M → α) :
    List.ofFn f =
      List.ofFn (fun i : Fin L => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hLM⟩) ++
      List.ofFn (fun i : Fin (M - L) => f ⟨L + i.val, by omega⟩) := by
  apply List.ext_getElem
  · simp [hLM]
  · intro p hp1 hp2
    rw [List.length_ofFn] at hp1
    by_cases hpL : p < L
    · rw [List.getElem_append_left (by simp [hpL])]
      simp
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.getElem_ofFn, List.length_ofFn]
      congr 1; ext; dsimp; omega

lemma filterMap_tupleBit_eq {k : ℕ} (ℓ : Fin k → ℕ+) :
    (List.ofFn fun i : Fin (tupleLen ℓ) =>
      if tupleBit ℓ i.val then some (i.val + 1) else none).filterMap id =
      List.ofFn (fun j : Fin k => partialSum ℓ j) := by
  set l₁ := (List.ofFn fun i : Fin (tupleLen ℓ) =>
    if tupleBit ℓ i.val then some (i.val + 1) else none).filterMap id
  set l₂ := List.ofFn (fun j : Fin k => partialSum ℓ j)
  have hp1 : l₁.Pairwise (· < ·) := by
    have h0 : (List.ofFn fun i : Fin (tupleLen ℓ) =>
        if tupleBit ℓ i.val then some (i.val + 1) else none).Pairwise
        (fun a b => ∀ x ∈ a, ∀ y ∈ b, x < y) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij x hx y hy
      simp only [List.getElem_ofFn] at hx hy
      split_ifs at hx <;> simp at hx
      split_ifs at hy <;> simp at hy
      omega
    exact h0.filterMap id (by
      intro a b hab x hx y hy
      simp at hx hy; subst hx; subst hy
      exact hab _ rfl _ rfl)
  have hp2 : l₂.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [l₂, List.getElem_ofFn]
    exact partialSum_strictMono ℓ hij
  have hmem : ∀ x : ℕ, x ∈ l₁ ↔ x ∈ l₂ := by
    intro x
    simp only [l₁, l₂, List.mem_filterMap, List.mem_ofFn, id_eq]
    constructor
    · rintro ⟨a, ⟨i, rfl⟩, ha⟩
      split_ifs at ha with htb
      · simp at ha; subst ha
        simp only [tupleBit, decide_eq_true_eq] at htb
        rcases htb with ⟨j, hj⟩
        exact ⟨j, hj.symm⟩
    · rintro ⟨j, rfl⟩
      have hpos := partialSum_pos ℓ j
      have hle := partialSum_le_tupleLen ℓ j
      refine ⟨some (partialSum ℓ j), ⟨⟨partialSum ℓ j - 1, by omega⟩, ?_⟩, rfl⟩
      have htb : tupleBit ℓ (partialSum ℓ j - 1) = true := by
        simp only [tupleBit, decide_eq_true_eq]
        exact ⟨j, by omega⟩
      simp only [htb, ↓reduceIte]
      congr 1; omega
  have hperm : l₁.Perm l₂ :=
    (List.perm_ext_iff_of_nodup hp1.nodup hp2.nodup).mpr hmem
  exact hperm.eq_of_pairwise (fun a b _ _ h1 h2 => absurd (lt_trans h1 h2) (lt_irrefl a)) hp1 hp2

lemma gaps_prefix_eq {M k : ℕ} (ℓ : Fin k → ℕ+) (hℓ : tupleLen ℓ ≤ M) (s : Qubits M)
    (hs : ∀ p : Fin M, (p : ℕ) < tupleLen ℓ → s p = tupleBit ℓ p) :
    ((oneLeaves s).zip ((oneLeaves s).drop 1)).take k =
      List.ofFn (fun j : Fin k => (gapEnd ℓ j.val, gapEnd ℓ (j.val + 1))) := by
  let tail := (List.ofFn fun i : Fin (M - tupleLen ℓ) =>
    if s ⟨tupleLen ℓ + i.val, by omega⟩ then some (tupleLen ℓ + i.val + 1) else none).filterMap id
  have hleaves : oneLeaves s =
      0 :: (List.ofFn (fun j : Fin k => partialSum ℓ j) ++ tail) := by
    unfold oneLeaves
    congr 1
    rw [list_ofFn_split hℓ (fun i : Fin M => if s i then some (i.val + 1) else none),
      List.filterMap_append]
    congr 1
    have hsub : (List.ofFn fun i : Fin (tupleLen ℓ) =>
        if s ⟨i.val, Nat.lt_of_lt_of_le i.isLt hℓ⟩ then some (i.val + 1) else none) =
        (List.ofFn fun i : Fin (tupleLen ℓ) =>
          if tupleBit ℓ i.val then some (i.val + 1) else none) := by
      congr 1; funext i
      rw [hs ⟨i.val, Nat.lt_of_lt_of_le i.isLt hℓ⟩ i.isLt]
    rw [hsub, filterMap_tupleBit_eq]
  have hdrop : (oneLeaves s).drop 1 = List.ofFn (fun j : Fin k => gapEnd ℓ (j.val + 1)) ++ tail := by
    rw [hleaves, List.drop_succ_cons, List.drop_zero]
    congr 1; congr 1; funext j; exact (gapEnd_succ ℓ j).symm
  have hpref : oneLeaves s = List.ofFn (fun j : Fin k => gapEnd ℓ j.val) ++ (gapEnd ℓ k :: tail) := by
    rw [hleaves]
    have hofFn : (0 :: List.ofFn (fun j : Fin k => partialSum ℓ j)) =
        List.ofFn (fun j : Fin (k + 1) => gapEnd ℓ j.val) := by
      rw [List.ofFn_succ, Fin.val_zero, gapEnd_zero]
      congr 1; congr 1; funext j; exact (gapEnd_succ ℓ j).symm
    rw [← List.cons_append, hofFn, List.ofFn_succ', List.concat_eq_append, List.append_assoc]
    rfl
  rw [hdrop, hpref]
  have hlen : (List.ofFn (fun j : Fin k => gapEnd ℓ j.val)).length =
      (List.ofFn (fun j : Fin k => gapEnd ℓ (j.val + 1))).length := by simp
  rw [List.zip_append hlen, List.take_append_of_le_length (by simp)]
  have hlen2 : (List.ofFn (fun j : Fin k => gapEnd ℓ j.val)).zip
      (List.ofFn (fun j : Fin k => gapEnd ℓ (j.val + 1))) =
      List.ofFn (fun j : Fin k => (gapEnd ℓ j.val, gapEnd ℓ (j.val + 1))) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_zip, List.getElem_ofFn]
  rw [hlen2, List.take_of_length_le (by simp)]

def lcaPred (h t : ℕ) (xy : ℕ × ℕ) : Bool :=
  decide (0 < h ∧ xy.1 / 2 ^ h = t ∧ xy.2 / 2 ^ h = t ∧ xy.1 / 2 ^ (h - 1) ≠ xy.2 / 2 ^ (h - 1))

lemma div_two_pow_eq_of_le {x y a b : ℕ} (hab : a ≤ b) (h : x / 2 ^ a = y / 2 ^ a) :
    x / 2 ^ b = y / 2 ^ b := by
  have hb : b = a + (b - a) := (Nat.add_sub_of_le hab).symm
  rw [hb, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h]

lemma lca_exists_unique {x y R : ℕ} (hxy : x < y) (hyR : y < 2 ^ R) :
    ∃! ht : ℕ × ℕ, 1 ≤ ht.1 ∧ ht.1 ≤ R ∧ ht.2 < 2 ^ (R - ht.1) ∧ lcaPred ht.1 ht.2 (x, y) = true := by
  have hR0 : 1 ≤ R := by
    by_contra hR
    have : R = 0 := by omega
    subst this; simp at hyR; omega
  let S := (Finset.Icc 1 R).filter (fun h => x / 2 ^ h = y / 2 ^ h)
  have hR_mem : R ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hR0, le_rfl⟩, ?_⟩
    rw [Nat.div_eq_of_lt (lt_trans hxy hyR), Nat.div_eq_of_lt hyR]
  have hne : S.Nonempty := ⟨R, hR_mem⟩
  let h := S.min' hne
  have hh_mem : h ∈ S := Finset.min'_mem S hne
  simp only [S, Finset.mem_filter, Finset.mem_Icc] at hh_mem
  rcases hh_mem with ⟨⟨hh1, hhR⟩, hdiv⟩
  let t := x / 2 ^ h
  have ht_lt : t < 2 ^ (R - h) := by
    dsimp [t]
    rw [hdiv, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos h), ← pow_add, Nat.sub_add_cancel hhR]
    exact hyR
  have hdiff : x / 2 ^ (h - 1) ≠ y / 2 ^ (h - 1) := by
    by_cases h1 : h = 1
    · rw [h1]; simp; omega
    · intro heq
      have hmem1 : h - 1 ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, heq⟩
      have hle := Finset.min'_le S (h - 1) hmem1
      change h ≤ h - 1 at hle
      omega
  have hh0 : 0 < h := hh1
  refine ⟨(h, t), ⟨hh1, hhR, ht_lt, ?_⟩, ?_⟩
  · simp [lcaPred, hh0, t, hdiv, hdiff]
  · rintro ⟨h', t'⟩ ⟨hh'1, hh'R, _, hlca⟩
    simp only [lcaPred, decide_eq_true_eq] at hlca
    rcases hlca with ⟨_, ht'x, ht'y, hdiff'⟩
    have hdiv' : x / 2 ^ h' = y / 2 ^ h' := ht'x.trans ht'y.symm
    have hh_le_h' : h ≤ h' := Finset.min'_le S h' (by
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hh'1, hh'R⟩, hdiv'⟩)
    have hh'_le_h : h' ≤ h := by
      by_contra hlt
      have hle : h ≤ h' - 1 := by omega
      exact hdiff' (div_two_pow_eq_of_le hle hdiv)
    have heqh : h' = h := le_antisymm hh'_le_h hh_le_h'
    subst heqh
    ext
    · rfl
    · exact ht'x.symm

lemma lca_disjoint {k : ℕ} (ℓ : Fin k → ℕ+) {j₁ j₂ : Fin k} (hj : j₁ < j₂) (h t : ℕ) :
    ¬ (lcaPred h t (gapEnd ℓ j₁.val, gapEnd ℓ (j₁.val + 1)) = true ∧
       lcaPred h t (gapEnd ℓ j₂.val, gapEnd ℓ (j₂.val + 1)) = true) := by
  rintro ⟨hl1, hl2⟩
  simp only [lcaPred, decide_eq_true_eq] at hl1 hl2
  rcases hl1 with ⟨hh0, hx1, hy1, hne1⟩
  rcases hl2 with ⟨_, hx2, hy2, hne2⟩
  have h1 : gapEnd ℓ j₁.val < gapEnd ℓ (j₁.val + 1) := gapEnd_strictMono ℓ (by omega) j₁.isLt
  have h2 : gapEnd ℓ (j₁.val + 1) ≤ gapEnd ℓ j₂.val :=
    gapEnd_mono ℓ hj (le_of_lt j₂.isLt)
  have h3 : gapEnd ℓ j₂.val < gapEnd ℓ (j₂.val + 1) := gapEnd_strictMono ℓ (by omega) j₂.isLt
  have hm : ∀ z : ℕ, z / 2 ^ h = t →
      z / 2 ^ (h - 1) = 2 * t ∨ z / 2 ^ (h - 1) = 2 * t + 1 := by
    intro z hz
    have h2h : 2 ^ h = 2 ^ (h - 1) * 2 := by
      conv_lhs => rw [show h = (h - 1) + 1 by omega, pow_succ]
    rw [h2h, ← Nat.div_div_eq_div_mul] at hz
    have := Nat.div_add_mod (z / 2 ^ (h - 1)) 2
    have hmod := Nat.mod_lt (z / 2 ^ (h - 1)) (by norm_num : 0 < 2)
    omega
  have hmono : ∀ a b : ℕ, a ≤ b → a / 2 ^ (h - 1) ≤ b / 2 ^ (h - 1) :=
    fun a b hab => Nat.div_le_div_right hab
  rcases hm _ hx1 with hx1_e | hx1_o <;> rcases hm _ hy1 with hy1_e | hy1_o
  · exact hne1 (hx1_e.trans hy1_e.symm)
  · have hge : 2 * t + 1 ≤ gapEnd ℓ j₂.val / 2 ^ (h - 1) := by
      rw [← hy1_o]; exact hmono _ _ h2
    rcases hm _ hx2 with hx2_e | hx2_o <;> rcases hm _ hy2 with hy2_e | hy2_o
    · omega
    · omega
    · have hle : gapEnd ℓ (j₂.val + 1) / 2 ^ (h - 1) ≤ 2 * t := hy2_e ▸ le_refl _
      have := hmono _ _ (le_of_lt h3)
      omega
    · exact hne2 (hx2_o.trans hy2_o.symm)
  · have := hmono _ _ (le_of_lt h1)
    omega
  · exact hne1 (hx1_o.trans hy1_o.symm)

lemma list_find?_mem {α : Type*} {p : α → Bool} {l : List α} {a : α}
    (h : l.find? p = some a) : a ∈ l := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.find?] at h
    cases hp : p x <;> simp [hp] at h
    · exact List.mem_cons_of_mem x (ih h)
    · subst h; exact List.mem_cons_self

lemma nodeGap_lt_pow {M : ℕ} (s : Qubits M) (k n h t : ℕ) (_hh : 1 ≤ h) :
    nodeGap s k n h t < 2 ^ h := by
  unfold nodeGap
  dsimp only
  cases hfind : ((oneLeaves s).zip ((oneLeaves s).drop 1)).take k |>.find?
      (fun xy => decide (0 < h ∧ xy.1 / 2 ^ h = t ∧ xy.2 / 2 ^ h = t ∧
        xy.1 / 2 ^ (h - 1) ≠ xy.2 / 2 ^ (h - 1) ∧ xy.2 - xy.1 ≤ n)) with
  | none => exact Nat.two_pow_pos h
  | some xy =>
    have hpred := List.find?_some hfind
    simp only [decide_eq_true_eq] at hpred
    rcases hpred with ⟨_, hx, hy, _, _⟩
    have h2pos : 0 < 2 ^ h := Nat.two_pow_pos h
    have hy_lt : xy.2 < (t + 1) * 2 ^ h := by
      rw [← hy, mul_comm (xy.2 / 2 ^ h + 1)]; exact Nat.lt_mul_div_succ xy.2 h2pos
    have hx_ge : t * 2 ^ h ≤ xy.1 := by
      rw [← hx]; exact Nat.div_mul_le_self xy.1 (2 ^ h)
    rw [add_mul, one_mul] at hy_lt
    dsimp only
    omega

lemma nodeGap_eq_of_agree {M k n h t : ℕ} (ℓ : Fin k → ℕ+) (hℓ : tupleLen ℓ ≤ M)
    (s : Qubits M) (hs : ∀ p : Fin M, (p : ℕ) < tupleLen ℓ → s p = tupleBit ℓ p) :
    nodeGap s k n h t =
      match (Finset.univ.filter (fun j : Fin k =>
        lcaPred h t (gapEnd ℓ j.val, gapEnd ℓ (j.val + 1)) = true ∧ (ℓ j : ℕ) ≤ n)).toList with
      | [] => 0
      | j :: _ => (ℓ j : ℕ) := by
  unfold nodeGap
  dsimp only
  rw [gaps_prefix_eq ℓ hℓ s hs]
  let P : ℕ × ℕ → Bool := fun xy => decide (0 < h ∧ xy.1 / 2 ^ h = t ∧ xy.2 / 2 ^ h = t ∧
    xy.1 / 2 ^ (h - 1) ≠ xy.2 / 2 ^ (h - 1) ∧ xy.2 - xy.1 ≤ n)
  let F := Finset.univ.filter (fun j : Fin k =>
    lcaPred h t (gapEnd ℓ j.val, gapEnd ℓ (j.val + 1)) = true ∧ (ℓ j : ℕ) ≤ n)
  have hP_iff : ∀ j : Fin k, P (gapEnd ℓ j.val, gapEnd ℓ (j.val + 1)) = true ↔ j ∈ F := by
    intro j
    simp only [P, F, Finset.mem_filter, Finset.mem_univ, true_and, lcaPred, decide_eq_true_eq,
      gapEnd_diff ℓ j]
    tauto
  by_cases hne : F.Nonempty
  · have hcard : F.card = 1 := by
      rw [Finset.card_eq_one]
      rcases hne with ⟨j₀, hj₀⟩
      refine ⟨j₀, Finset.eq_singleton_iff_unique_mem.mpr ⟨hj₀, fun j hj => ?_⟩⟩
      by_contra hne_j
      rcases lt_or_gt_of_ne hne_j with hlt | hgt
      · exact lca_disjoint ℓ hlt h t ⟨(Finset.mem_filter.mp hj).2.1, (Finset.mem_filter.mp hj₀).2.1⟩
      · exact lca_disjoint ℓ hgt h t ⟨(Finset.mem_filter.mp hj₀).2.1, (Finset.mem_filter.mp hj).2.1⟩
    rcases Finset.card_eq_one.mp hcard with ⟨j₀, hj₀⟩
    have hlist : F.toList = [j₀] := by rw [hj₀, Finset.toList_singleton]
    rw [hlist]
    have hfind : (List.ofFn (fun j : Fin k => (gapEnd ℓ j.val, gapEnd ℓ (j.val + 1)))).find? P =
        some (gapEnd ℓ j₀.val, gapEnd ℓ (j₀.val + 1)) := by
      have hex : ∃ p ∈ List.ofFn (fun j : Fin k => (gapEnd ℓ j.val, gapEnd ℓ (j.val + 1))), P p = true := by
        refine ⟨(gapEnd ℓ j₀.val, gapEnd ℓ (j₀.val + 1)), List.mem_ofFn.mpr ⟨j₀, rfl⟩, ?_⟩
        rw [hP_iff, hj₀]; exact Finset.mem_singleton_self j₀
      cases hf : (List.ofFn (fun j : Fin k => (gapEnd ℓ j.val, gapEnd ℓ (j.val + 1)))).find? P with
      | none =>
        rcases hex with ⟨p, hpmem, hpP⟩
        have hnone := List.find?_eq_none.mp hf p hpmem
        simp [hpP] at hnone
      | some xy =>
        have hmem := List.mem_ofFn.mp (list_find?_mem hf)
        rcases hmem with ⟨j₁, hj₁⟩
        have hPj₁ : P (gapEnd ℓ j₁.val, gapEnd ℓ (j₁.val + 1)) = true := by
          rw [hj₁]; exact List.find?_some hf
        have hj₁_mem : j₁ ∈ F := (hP_iff j₁).mp hPj₁
        rw [hj₀, Finset.mem_singleton] at hj₁_mem
        subst hj₁_mem
        exact congrArg some hj₁.symm
    change (match (List.ofFn (fun j : Fin k => (gapEnd ℓ j.val, gapEnd ℓ (j.val + 1)))).find? P with
      | none => 0 | some (x, y) => y - x) = (ℓ j₀ : ℕ)
    rw [hfind]
    exact gapEnd_diff ℓ j₀
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hlist : F.toList = [] := by rw [hne, Finset.toList_empty]
    rw [hlist]
    have hfind : (List.ofFn (fun j : Fin k => (gapEnd ℓ j.val, gapEnd ℓ (j.val + 1)))).find? P = none := by
      rw [List.find?_eq_none]
      intro xy hxy hPxy
      rcases List.mem_ofFn.mp hxy with ⟨j, rfl⟩
      have hj : j ∈ F := (hP_iff j).mp hPxy
      rw [hne] at hj
      exact Finset.notMem_empty j hj
    change (match (List.ofFn (fun j : Fin k => (gapEnd ℓ j.val, gapEnd ℓ (j.val + 1)))).find? P with
      | none => 0 | some (x, y) => y - x) = 0
    rw [hfind]

def bitOfGap (n : ℕ) (x : Qubits n) (m : ℕ) : Bool :=
  if h : 1 ≤ m ∧ m ≤ n then x ⟨m - 1, by omega⟩ else false

lemma foldl_xor_eq_sum (l : List Bool) (init : Bool) :
    l.foldl Bool.xor init = init + l.sum := by
  induction l generalizing init with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, List.sum_cons, ih]
    change (init + a) + as.sum = init + (a + as.sum)
    ring

lemma list_sum_ofFn_bool {m : ℕ} (f : Fin m → Bool) :
    (List.ofFn f).sum = ∑ j : Fin m, f j := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]

lemma gapTree_xor_eq {M n k : ℕ} (_hM : 1 ≤ M) (ℓ : Fin k → ℕ+) (hℓ : tupleLen ℓ ≤ M)
    (s : Qubits M) (hs : ∀ p : Fin M, (p : ℕ) < tupleLen ℓ → s p = tupleBit ℓ p)
    (x : Qubits n) :
    (∑ i : Fin (Nat.clog 2 (M + 1)),
      ∑ t : Fin (2 ^ (Nat.clog 2 (M + 1) - (i.val + 1))),
        bitOfGap n x (nodeGap s k n (i.val + 1) t.val)) =
      ∑ j : Fin k, if h : (ℓ j : ℕ) ≤ n then x ⟨(ℓ j : ℕ) - 1, by have := (ℓ j).pos; omega⟩ else false := by
  set R := Nat.clog 2 (M + 1)
  have hM_lt : M < 2 ^ R := by
    have hle := Nat.le_pow_clog (by norm_num : 1 < 2) (M + 1)
    change M + 1 ≤ 2 ^ R at hle
    omega
  have hterm : ∀ (i : Fin R) (t : Fin (2 ^ (R - (i.val + 1)))),
      bitOfGap n x (nodeGap s k n (i.val + 1) t.val) =
      ∑ j : Fin k,
        if h : lcaPred (i.val + 1) t.val (gapEnd ℓ j.val, gapEnd ℓ (j.val + 1)) = true ∧ (ℓ j : ℕ) ≤ n
        then x ⟨(ℓ j : ℕ) - 1, by have := (ℓ j).pos; have := h.2; omega⟩ else false := by
    intro i t
    rw [nodeGap_eq_of_agree ℓ hℓ s hs]
    set F := Finset.univ.filter (fun j : Fin k =>
      lcaPred (i.val + 1) t.val (gapEnd ℓ j.val, gapEnd ℓ (j.val + 1)) = true ∧ (ℓ j : ℕ) ≤ n)
    by_cases hne : F.Nonempty
    · have hcard : F.card = 1 := by
        rw [Finset.card_eq_one]
        rcases hne with ⟨j₀, hj₀⟩
        refine ⟨j₀, Finset.eq_singleton_iff_unique_mem.mpr ⟨hj₀, fun j hj => ?_⟩⟩
        by_contra hne_j
        rcases lt_or_gt_of_ne hne_j with hlt | hgt
        · exact lca_disjoint ℓ hlt (i.val + 1) t.val
            ⟨(Finset.mem_filter.mp hj).2.1, (Finset.mem_filter.mp hj₀).2.1⟩
        · exact lca_disjoint ℓ hgt (i.val + 1) t.val
            ⟨(Finset.mem_filter.mp hj₀).2.1, (Finset.mem_filter.mp hj).2.1⟩
      rcases Finset.card_eq_one.mp hcard with ⟨j₀, hj₀⟩
      have hlist : F.toList = [j₀] := by rw [hj₀, Finset.toList_singleton]
      have hj₀_mem : j₀ ∈ F := by rw [hj₀]; exact Finset.mem_singleton_self j₀
      have hj₀_p := (Finset.mem_filter.mp hj₀_mem).2
      rw [hlist]
      have hpos_j₀ : 1 ≤ (ℓ j₀ : ℕ) := (ℓ j₀).pos
      have hbit : bitOfGap n x (ℓ j₀ : ℕ) = x ⟨(ℓ j₀ : ℕ) - 1, by omega⟩ := by
        simp [bitOfGap, hpos_j₀, hj₀_p.2]
      rw [hbit]
      symm
      rw [Finset.sum_eq_single j₀]
      · simp [hj₀_p.1, hj₀_p.2]
      · intro j _ hjj0
        have hj_not : j ∉ F := by rw [hj₀, Finset.mem_singleton]; exact hjj0
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hj_not
        rw [dif_neg hj_not]; rfl
      · intro h; exact absurd (Finset.mem_univ j₀) h
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hlist : F.toList = [] := by rw [hne, Finset.toList_empty]
      rw [hlist]
      simp only [bitOfGap, show ¬ (1 ≤ 0 ∧ 0 ≤ n) by omega, ↓reduceDIte]
      symm
      apply Finset.sum_eq_zero; intro j _
      have hj_not : j ∉ F := by rw [hne]; exact Finset.notMem_empty j
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hj_not
      rw [dif_neg hj_not]; rfl
  simp_rw [hterm]
  conv_lhs =>
    arg 2; ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  have hj_pos : 1 ≤ (ℓ j : ℕ) := (ℓ j).pos
  by_cases hjn : (ℓ j : ℕ) ≤ n
  · have hx_lt : gapEnd ℓ j.val < gapEnd ℓ (j.val + 1) := gapEnd_strictMono ℓ (by omega) j.isLt
    have hy_lt : gapEnd ℓ (j.val + 1) < 2 ^ R := by
      have hlen := gapEnd_le_tupleLen ℓ j.isLt
      change gapEnd ℓ (j.val + 1) ≤ tupleLen ℓ at hlen
      omega
    obtain ⟨⟨h₀, t₀⟩, ⟨hh₀1, hh₀R, ht₀, hlca₀⟩, huniq⟩ := lca_exists_unique hx_lt hy_lt
    let i₀ : Fin R := ⟨h₀ - 1, by omega⟩
    let t₀' : Fin (2 ^ (R - (i₀.val + 1))) := ⟨t₀, by
      have : i₀.val + 1 = h₀ := by dsimp [i₀]; omega
      rw [this]; exact ht₀⟩
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single t₀']
      · have hi_eq : i₀.val + 1 = h₀ := by dsimp [i₀]; omega
        simp [hi_eq, t₀', hlca₀, hjn]
      · intro t _ htt₀
        have hne : (i₀.val + 1, t.val) ≠ (h₀, t₀) := by
          intro h; apply htt₀; apply Fin.ext; exact congrArg Prod.snd h
        have hnot : ¬ lcaPred (i₀.val + 1) t.val (gapEnd ℓ j.val, gapEnd ℓ (j.val + 1)) = true := by
          intro hl
          apply hne
          apply huniq (i₀.val + 1, t.val)
          refine ⟨by omega, by dsimp [i₀]; omega, t.isLt, hl⟩
        simp [hnot]; rfl
      · intro h; exact absurd (Finset.mem_univ t₀') h
    · intro i _ hii₀
      apply Finset.sum_eq_zero; intro t _
      have hne : (i.val + 1, t.val) ≠ (h₀, t₀) := by
        intro h; apply hii₀; apply Fin.ext
        have := congrArg Prod.fst h; dsimp [i₀] at *; omega
      have hnot : ¬ lcaPred (i.val + 1) t.val (gapEnd ℓ j.val, gapEnd ℓ (j.val + 1)) = true := by
        intro hl
        apply hne
        apply huniq (i.val + 1, t.val)
        refine ⟨by omega, i.isLt, t.isLt, hl⟩
      simp [hnot]; rfl
    · intro h; exact absurd (Finset.mem_univ i₀) h
  · simp only [hjn, and_false, ↓reduceDIte]
    change (∑ _ : Fin R, ∑ _ : Fin (2 ^ _), (0 : Bool)) = (0 : Bool)
    simp

def phaseOfBool (b : Bool) : ℂ := if b then -1 else 1

lemma phaseOfBool_add (a b : Bool) :
    phaseOfBool (a + b) = phaseOfBool a * phaseOfBool b := by
  change phaseOfBool (xor a b) = phaseOfBool a * phaseOfBool b
  cases a <;> cases b <;> norm_num [phaseOfBool]

lemma phaseOfBool_sum {ι : Type*} (s : Finset ι) (f : ι → Bool) :
    phaseOfBool (∑ i ∈ s, f i) = ∏ i ∈ s, phaseOfBool (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phaseOfBool]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, phaseOfBool_add, ih]

/-! ### Part 6: `selP`, `selProd`, and `selectState` decomposition -/

def selEig (n : ℕ) (ℓ : ℕ+) (x : Qubits n) : ℝ :=
  if h : (ℓ : ℕ) ≤ n then (if x ⟨(ℓ : ℕ) - 1, by have := ℓ.pos; omega⟩ then -1 else 1) else 1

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

lemma selEig_eq_phaseOfBool (n : ℕ) (ℓ : ℕ+) (x : Qubits n) :
    ((selEig n ℓ x : ℝ) : ℂ) =
      phaseOfBool (if h : (ℓ : ℕ) ≤ n then x ⟨(ℓ : ℕ) - 1, by have := ℓ.pos; omega⟩ else false) := by
  by_cases h : (ℓ : ℕ) ≤ n
  · simp only [selEig, phaseOfBool, h, ↓reduceDIte]
    cases x ⟨(ℓ : ℕ) - 1, by have := ℓ.pos; omega⟩ <;> simp
  · simp [selEig, phaseOfBool, h]

def goodS (M k : ℕ) (ℓ : Fin k → ℕ+) : Finset (Qubits M) :=
  Finset.univ.filter (fun s : Qubits M => ∀ p : Fin M, (p : ℕ) < tupleLen ℓ → s p = tupleBit ℓ p)

def stateBasis (r M n b k : ℕ) (s : Qubits M) (x : Qubits n) : Qubits (r + M + n + b) :=
  fun i =>
    if h1 : i.val < r then natToBits r k ⟨i.val, h1⟩
    else if h2 : i.val < r + M then s ⟨i.val - r, by omega⟩
    else if h3 : i.val < r + M + n then x ⟨i.val - (r + M), by omega⟩
    else false

lemma stateBasis_inj {r M n b k : ℕ} {s₁ s₂ : Qubits M} {x₁ x₂ : Qubits n}
    (h : stateBasis r M n b k s₁ x₁ = stateBasis r M n b k s₂ x₂) :
    s₁ = s₂ ∧ x₁ = x₂ := by
  constructor
  · funext i
    have hv := congrFun h ⟨r + i.val, by omega⟩
    simp only [stateBasis] at hv
    have h1 : ¬ r + i.val < r := by omega
    have h2 : r + i.val < r + M := by omega
    rw [dif_neg h1, dif_pos h2, dif_neg h1, dif_pos h2] at hv
    simpa using hv
  · funext i
    have hv := congrFun h ⟨r + M + i.val, by omega⟩
    simp only [stateBasis] at hv
    have h1 : ¬ r + M + i.val < r := by omega
    have h2 : ¬ r + M + i.val < r + M := by omega
    have h3 : r + M + i.val < r + M + n := by omega
    rw [dif_neg h1, dif_neg h2, dif_pos h3, dif_neg h1, dif_neg h2, dif_pos h3] at hv
    simpa using hv

lemma selectState_eq_sum (r M n b k : ℕ) (ℓ : Fin k → ℕ+) (ϕ : EuclideanSpace ℂ (Qubits n)) :
    selectState r M n b k ℓ ϕ =
      ∑ s ∈ goodS M k ℓ, ∑ x : Qubits n,
        (((((Real.sqrt 2)⁻¹) ^ (M - tupleLen ℓ) : ℝ) : ℂ) * ϕ x) •
          ket (stateBasis r M n b k s x) := by
  ext z
  simp only [selectState, tuplePlusVec, WithLp.ofLp_toLp, WithLp.ofLp_sum, Finset.sum_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket, PiLp.single_apply]
  let zr : Qubits r := fun i => z (Fin.castAdd b (Fin.castAdd n (Fin.castAdd M i)))
  let zM : Qubits M := fun i => z (Fin.castAdd b (Fin.castAdd n (Fin.natAdd r i)))
  let zn : Qubits n := fun i => z (Fin.castAdd b (Fin.natAdd (r + M) i))
  let zb : Qubits b := fun i => z (Fin.natAdd (r + M + n) i)
  have hzeq : (zr = natToBits r k ∧ ∀ i : Fin b, zb i = false) ↔ z = stateBasis r M n b k zM zn := by
    constructor
    · rintro ⟨hzr, hzb⟩
      funext i
      dsimp only [stateBasis]
      split_ifs with h1 h2 h3
      · rw [← hzr]
        rfl
      · congr 1; ext; simp; omega
      · congr 1; ext; simp; omega
      · have hi_idx : z i = zb ⟨i.val - (r + M + n), by omega⟩ := by
          dsimp only [zb]; congr 1; ext; simp; omega
        rw [hi_idx, hzb ⟨i.val - (r + M + n), by omega⟩]
    · intro hz
      constructor
      · funext i
        have := congrFun hz (Fin.castAdd b (Fin.castAdd n (Fin.castAdd M i)))
        simp only [stateBasis, Fin.val_castAdd, i.isLt, ↓reduceDIte] at this
        exact this
      · intro i
        have := congrFun hz (Fin.natAdd (r + M + n) i)
        simp only [stateBasis, Fin.val_natAdd] at this
        have h1 : ¬ r + M + n + i.val < r := by omega
        have h2 : ¬ r + M + n + i.val < r + M := by omega
        have h3 : ¬ r + M + n + i.val < r + M + n := by omega
        rw [dif_neg h1, dif_neg h2, dif_neg h3] at this
        exact this
  by_cases hgood : zr = natToBits r k ∧ (∀ i : Fin b, zb i = false) ∧ zM ∈ goodS M k ℓ
  · rcases hgood with ⟨hzr, hzb, hzM⟩
    have hzm_prop : ∀ p : Fin M, (p : ℕ) < tupleLen ℓ → zM p = tupleBit ℓ p :=
      (Finset.mem_filter.mp hzM).2
    have hzeq' : z = stateBasis r M n b k zM zn := hzeq.mp ⟨hzr, hzb⟩
    change (if zr = natToBits r k then (1 : ℂ) else 0) *
        (if ∀ p : Fin M, (p : ℕ) < tupleLen ℓ → zM p = tupleBit ℓ p then
          ((((Real.sqrt 2)⁻¹) ^ (M - tupleLen ℓ) : ℝ) : ℂ) else 0) *
        ϕ zn * (if ∀ i : Fin b, zb i = false then 1 else 0) = _
    rw [if_pos hzr, if_pos hzm_prop, if_pos hzb, one_mul, mul_one]
    symm
    rw [Finset.sum_eq_single zM]
    · rw [Finset.sum_eq_single zn]
      · rw [if_pos hzeq', mul_one]
      · intro x _ hx
        have hne : z ≠ stateBasis r M n b k zM x := by
          intro h; rw [hzeq'] at h; exact hx (stateBasis_inj h).2.symm
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ zn) h
    · intro s _ hs
      apply Finset.sum_eq_zero; intro x _
      have hne : z ≠ stateBasis r M n b k s x := by
        intro h; rw [hzeq'] at h; exact hs (stateBasis_inj h).1.symm
      simp [hne]
    · intro h; exact absurd hzM h
  · have hlhs : (if zr = natToBits r k then (1 : ℂ) else 0) *
        (if ∀ p : Fin M, (p : ℕ) < tupleLen ℓ → zM p = tupleBit ℓ p then
          ((((Real.sqrt 2)⁻¹) ^ (M - tupleLen ℓ) : ℝ) : ℂ) else 0) *
        ϕ zn * (if ∀ i : Fin b, zb i = false then 1 else 0) = 0 := by
      by_cases h1 : zr = natToBits r k
      · by_cases h2 : ∀ i : Fin b, zb i = false
        · have h3 : zM ∉ goodS M k ℓ := fun hm => hgood ⟨h1, h2, hm⟩
          simp only [goodS, Finset.mem_filter, Finset.mem_univ, true_and] at h3
          rw [if_neg h3]; ring
        · rw [if_neg h2]; ring
      · rw [if_neg h1]; ring
    have hrhs : (∑ s ∈ goodS M k ℓ, ∑ x : Qubits n,
        ((((Real.sqrt 2)⁻¹) ^ (M - tupleLen ℓ) : ℝ) : ℂ) * ϕ x *
          (if z = stateBasis r M n b k s x then 1 else 0)) = 0 := by
      apply Finset.sum_eq_zero; intro s hs
      apply Finset.sum_eq_zero; intro x _
      have hne : z ≠ stateBasis r M n b k s x := by
        intro h
        have hzr_eq : zr = natToBits r k := by
          funext i
          have hv := congrFun h (Fin.castAdd b (Fin.castAdd n (Fin.castAdd M i)))
          simp only [stateBasis, Fin.val_castAdd, i.isLt, ↓reduceDIte] at hv
          exact hv
        have hzM_eq : zM = s := by
          funext i
          have hv := congrFun h (Fin.castAdd b (Fin.castAdd n (Fin.natAdd r i)))
          simp only [stateBasis, Fin.val_castAdd, Fin.val_natAdd] at hv
          have ha : ¬ r + i.val < r := by omega
          have hb : r + i.val < r + M := by omega
          rw [dif_neg ha, dif_pos hb] at hv
          dsimp only [zM]
          rw [hv]
          congr 1; ext; dsimp; omega
        have hzb_eq : ∀ i : Fin b, zb i = false := by
          intro i
          have hv := congrFun h (Fin.natAdd (r + M + n) i)
          simp only [stateBasis, Fin.val_natAdd] at hv
          have ha : ¬ r + M + n + i.val < r := by omega
          have hb : ¬ r + M + n + i.val < r + M := by omega
          have hc : ¬ r + M + n + i.val < r + M + n := by omega
          rw [dif_neg ha, dif_neg hb, dif_neg hc] at hv
          exact hv
        rw [hzM_eq] at hgood
        exact hgood ⟨hzr_eq, hzb_eq, hs⟩
      simp [hne]
    change (if zr = natToBits r k then (1 : ℂ) else 0) *
        (if ∀ p : Fin M, (p : ℕ) < tupleLen ℓ → zM p = tupleBit ℓ p then
          ((((Real.sqrt 2)⁻¹) ^ (M - tupleLen ℓ) : ℝ) : ℂ) else 0) *
        ϕ zn * (if ∀ i : Fin b, zb i = false then 1 else 0) = _
    rw [hlhs, hrhs]

/-! ### Part 7: Asymptotic bounds for `2^R` and `∑_{h=1}^R 2^(R-h) * h^d` -/

lemma two_pow_clog_le_two_mul {M : ℕ} (hM : 1 ≤ M) :
    2 ^ Nat.clog 2 (M + 1) ≤ 2 * M := by
  set R := Nat.clog 2 (M + 1)
  have hR1 : 1 ≤ R := by
    by_contra h
    have hR0 : R = 0 := by omega
    have hle := Nat.le_pow_clog (by norm_num : 1 < 2) (M + 1)
    change M + 1 ≤ 2 ^ R at hle
    rw [hR0] at hle
    omega
  have hlt : 2 ^ (R - 1) < M + 1 := by
    by_contra hge
    have hle : M + 1 ≤ 2 ^ (R - 1) := by omega
    have hclog := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hle
    change R ≤ R - 1 at hclog
    omega
  have hle : 2 ^ (R - 1) ≤ M := by omega
  calc 2 ^ R = 2 * 2 ^ (R - 1) := by
        conv_lhs => rw [show R = (R - 1) + 1 by omega, pow_succ']
    _ ≤ 2 * M := Nat.mul_le_mul_left 2 hle

lemma pow_le_const_mul_four_thirds_pow (d : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ h : ℕ, (h : ℝ) ^ d ≤ A * ((4 / 3 : ℝ) ^ h) := by
  let c := Real.log (4 / 3 : ℝ)
  have hc_pos : 0 < c := Real.log_pos (by norm_num)
  refine ⟨(d.factorial : ℝ) / c ^ d, by positivity, fun h => ?_⟩
  have hy : 0 ≤ c * (h : ℝ) := by positivity
  have hexp := Real.sum_le_exp_of_nonneg hy (d + 1)
  have hterm : (c * (h : ℝ)) ^ d / (d.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (d + 1), (c * (h : ℝ)) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i => (c * (h : ℝ)) ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self d))
  have hexp_eq : Real.exp (c * (h : ℝ)) = (4 / 3 : ℝ) ^ h := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have h1 : (c * (h : ℝ)) ^ d / (d.factorial : ℝ) ≤ (4 / 3 : ℝ) ^ h :=
    hexp_eq ▸ le_trans hterm hexp
  rw [mul_pow, div_le_iff₀ (by positivity)] at h1
  calc (h : ℝ) ^ d
      = ((c ^ d * (h : ℝ) ^ d)) / c ^ d := by field_simp [ne_of_gt hc_pos]
    _ ≤ ((4 / 3 : ℝ) ^ h * (d.factorial : ℝ)) / c ^ d :=
        div_le_div_of_nonneg_right h1 (by positivity)
    _ = ((d.factorial : ℝ) / c ^ d) * (4 / 3 : ℝ) ^ h := by ring

lemma sum_pm_bound (R d : ℕ) :
    ∑ i : Fin R, ((2 ^ (i.val + 1) + 2 ^ (R - (i.val + 1)) * (i.val + 1) ^ d : ℕ) : ℝ) ≤
      (2 + 3 * ((d.factorial : ℝ) / (Real.log (4 / 3 : ℝ)) ^ d)) * ((2 ^ R : ℕ) : ℝ) := by
  let A : ℝ := (d.factorial : ℝ) / (Real.log (4 / 3 : ℝ)) ^ d
  have hA_nonneg : 0 ≤ A := by positivity
  have hA_bound : ∀ h : ℕ, (h : ℝ) ^ d ≤ A * ((4 / 3 : ℝ) ^ h) := by
    intro h
    have hc_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
    have hy : 0 ≤ Real.log (4 / 3 : ℝ) * (h : ℝ) := by positivity
    have hexp := Real.sum_le_exp_of_nonneg hy (d + 1)
    have hterm : (Real.log (4 / 3 : ℝ) * (h : ℝ)) ^ d / (d.factorial : ℝ) ≤
        ∑ k ∈ Finset.range (d + 1), (Real.log (4 / 3 : ℝ) * (h : ℝ)) ^ k / (k.factorial : ℝ) :=
      Finset.single_le_sum (f := fun k => (Real.log (4 / 3 : ℝ) * (h : ℝ)) ^ k / (k.factorial : ℝ))
        (fun k _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self d))
    have hexp_eq : Real.exp (Real.log (4 / 3 : ℝ) * (h : ℝ)) = (4 / 3 : ℝ) ^ h := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have h1 := hexp_eq ▸ le_trans hterm hexp
    rw [mul_pow, div_le_iff₀ (by positivity)] at h1
    dsimp [A]
    calc (h : ℝ) ^ d
        = (Real.log (4 / 3 : ℝ) ^ d * (h : ℝ) ^ d) / Real.log (4 / 3 : ℝ) ^ d := by
          field_simp [ne_of_gt hc_pos]
      _ ≤ ((4 / 3 : ℝ) ^ h * (d.factorial : ℝ)) / Real.log (4 / 3 : ℝ) ^ d :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ = ((d.factorial : ℝ) / Real.log (4 / 3 : ℝ) ^ d) * (4 / 3 : ℝ) ^ h := by ring
  have hsum1 : ∑ i : Fin R, ((2 ^ (i.val + 1) : ℕ) : ℝ) ≤ 2 * ((2 ^ R : ℕ) : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => ((2 ^ (k + 1) : ℕ) : ℝ)) R]
    have hgeom : ∑ k ∈ Finset.range R, ((2 ^ (k + 1) : ℕ) : ℝ) =
        2 * ∑ k ∈ Finset.range R, (2 : ℝ) ^ k := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; push_cast; rw [pow_succ']
    rw [hgeom, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
    push_cast
    linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := R)]
  have hsum2 : ∑ i : Fin R, ((2 ^ (R - (i.val + 1)) * (i.val + 1) ^ d : ℕ) : ℝ) ≤
      3 * A * ((2 ^ R : ℕ) : ℝ) := by
    have hterm2 : ∀ i : Fin R, ((2 ^ (R - (i.val + 1)) * (i.val + 1) ^ d : ℕ) : ℝ) ≤
        A * ((2 ^ R : ℕ) : ℝ) * (2 / 3 : ℝ) ^ (i.val + 1) := by
      intro i
      have hpow_split : (2 : ℝ) ^ (R - (i.val + 1)) = (2 : ℝ) ^ R * ((1 / 2 : ℝ) ^ (i.val + 1)) := by
        have hiR : i.val + 1 ≤ R := i.isLt
        rw [show (1 / 2 : ℝ) ^ (i.val + 1) = ((2 : ℝ) ^ (i.val + 1))⁻¹ by rw [one_div, inv_pow]]
        rw [← div_eq_mul_inv, eq_div_iff (by positivity), ← pow_add, Nat.sub_add_cancel hiR]
      push_cast
      rw [hpow_split]
      have ha := hA_bound (i.val + 1)
      push_cast at ha
      calc (2 : ℝ) ^ R * (1 / 2 : ℝ) ^ (i.val + 1) * (↑i.val + 1) ^ d
          ≤ (2 : ℝ) ^ R * (1 / 2 : ℝ) ^ (i.val + 1) * (A * (4 / 3 : ℝ) ^ (i.val + 1)) := by
            apply mul_le_mul_of_nonneg_left ha (by positivity)
        _ = A * (2 : ℝ) ^ R * ((1 / 2 : ℝ) * (4 / 3 : ℝ)) ^ (i.val + 1) := by
            rw [mul_pow]; ring
        _ = A * (2 : ℝ) ^ R * (2 / 3 : ℝ) ^ (i.val + 1) := by norm_num
    calc ∑ i : Fin R, ((2 ^ (R - (i.val + 1)) * (i.val + 1) ^ d : ℕ) : ℝ)
        ≤ ∑ i : Fin R, A * ((2 ^ R : ℕ) : ℝ) * (2 / 3 : ℝ) ^ (i.val + 1) :=
          Finset.sum_le_sum (fun i _ => hterm2 i)
      _ = A * ((2 ^ R : ℕ) : ℝ) * ∑ i : Fin R, (2 / 3 : ℝ) ^ (i.val + 1) := by
          rw [← Finset.mul_sum]
      _ ≤ A * ((2 ^ R : ℕ) : ℝ) * 3 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [Fin.sum_univ_eq_sum_range (fun k => (2 / 3 : ℝ) ^ (k + 1)) R]
          have hgeom : ∑ k ∈ Finset.range R, (2 / 3 : ℝ) ^ (k + 1) ≤
              ∑ k ∈ Finset.range R, (2 / 3 : ℝ) ^ k := by
            apply Finset.sum_le_sum; intro k _
            rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) k]
          refine le_trans hgeom ?_
          rw [geom_sum_eq (by norm_num : (2 / 3 : ℝ) ≠ 1)]
          rw [show ((2 / 3 : ℝ) ^ R - 1) / (2 / 3 - 1) = 3 * (1 - (2 / 3 : ℝ) ^ R) by ring]
          linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) R]
      _ = 3 * A * ((2 ^ R : ℕ) : ℝ) := by ring
  push_cast at hsum1 hsum2 ⊢
  rw [Finset.sum_add_distrib]
  linarith

def treeEmbFun (r R M n b0 b1 b2 b3 b4 : ℕ)
    (hn : 1 ≤ n) (hrR : r ≤ R) (hb0 : b0 = R - r) (hb1 : b1 = treeWidth M)
    (w : Fin (((R + M) + treeWidth M) + b2)) :
    Fin (r + M + n + (b0 + b1 + b2 + b3 + b4)) :=
  have hw_lt : w.val < R + M + b1 + b2 := by rw [hb1]; exact w.isLt
  if hw1 : w.val < b0 then ⟨r + M + n + w.val, by omega⟩
  else if hw2 : w.val < R then ⟨w.val - b0, by omega⟩
  else if hw3 : w.val < R + M then ⟨r + (w.val - R), by omega⟩
  else if hw4 : w.val < R + M + b1 then ⟨r + M + n + b0 + (w.val - (R + M)), by omega⟩
  else ⟨r + M + n + b0 + b1 + (w.val - (R + M + b1)), by omega⟩

lemma treeEmbFun_val (r R M n b0 b1 b2 b3 b4 : ℕ)
    (hn : 1 ≤ n) (hrR : r ≤ R) (hb0 : b0 = R - r) (hb1 : b1 = treeWidth M)
    (w : Fin (((R + M) + treeWidth M) + b2)) :
    (treeEmbFun r R M n b0 b1 b2 b3 b4 hn hrR hb0 hb1 w).val =
      if w.val < b0 then r + M + n + w.val
      else if w.val < R then w.val - b0
      else if w.val < R + M then r + (w.val - R)
      else if w.val < R + M + b1 then r + M + n + b0 + (w.val - (R + M))
      else r + M + n + b0 + b1 + (w.val - (R + M + b1)) := by
  dsimp only [treeEmbFun]; split_ifs <;> rfl

def treeEmb (r R M n b0 b1 b2 b3 b4 : ℕ)
    (hn : 1 ≤ n) (hrR : r ≤ R) (hb0 : b0 = R - r) (hb1 : b1 = treeWidth M) :
    Fin (((R + M) + treeWidth M) + b2) ↪ Fin (r + M + n + (b0 + b1 + b2 + b3 + b4)) :=
  ⟨treeEmbFun r R M n b0 b1 b2 b3 b4 hn hrR hb0 hb1, fun w₁ w₂ hw => by
    have hv := congrArg Fin.val hw
    rw [treeEmbFun_val, treeEmbFun_val] at hv
    have h1 : w₁.val < R + M + b1 + b2 := by rw [hb1]; exact w₁.isLt
    have h2 : w₂.val < R + M + b1 + b2 := by rw [hb1]; exact w₂.isLt
    split_ifs at hv <;> exact Fin.ext (by omega)⟩

def pmEmbFun (r R M n b0 b1 b2 b3 b4 sz : ℕ) (i : Fin R)
    (h2h_le : 2 ^ (i.val + 1) ≤ b3)
    (hoff_le : treeOffset M (i.val + 1) + 2 ^ (R - (i.val + 1)) * Nat.clog 2 (2 ^ (i.val + 1)) ≤ b1)
    (hsup_le : sz ≤ b4)
    (p : Fin (2 ^ (i.val + 1) + 2 ^ (R - (i.val + 1)) * Nat.clog 2 (2 ^ (i.val + 1)) + sz)) :
    Fin (r + M + n + (b0 + b1 + b2 + b3 + b4)) :=
  have hp_lt := p.isLt
  have hb3_pos : 0 < b3 := lt_of_lt_of_le (Nat.two_pow_pos _) h2h_le
  if hp0 : p.val = 0 then ⟨r + M + n + b0 + b1 + b2 + 0, by omega⟩
  else if hpn : p.val ≤ n ∧ p.val < 2 ^ (i.val + 1) then ⟨r + M + (p.val - 1), by omega⟩
  else if hp2h : p.val < 2 ^ (i.val + 1) then ⟨r + M + n + b0 + b1 + b2 + p.val, by omega⟩
  else if hpq : p.val < 2 ^ (i.val + 1) + 2 ^ (R - (i.val + 1)) * Nat.clog 2 (2 ^ (i.val + 1)) then
    ⟨r + M + n + b0 + (treeOffset M (i.val + 1) + (p.val - 2 ^ (i.val + 1))), by omega⟩
  else ⟨r + M + n + b0 + b1 + b2 + b3 +
    (p.val - (2 ^ (i.val + 1) + 2 ^ (R - (i.val + 1)) * Nat.clog 2 (2 ^ (i.val + 1)))), by omega⟩

lemma pmEmbFun_val (r R M n b0 b1 b2 b3 b4 sz : ℕ) (i : Fin R)
    (h2h_le : 2 ^ (i.val + 1) ≤ b3)
    (hoff_le : treeOffset M (i.val + 1) + 2 ^ (R - (i.val + 1)) * Nat.clog 2 (2 ^ (i.val + 1)) ≤ b1)
    (hsup_le : sz ≤ b4)
    (p : Fin (2 ^ (i.val + 1) + 2 ^ (R - (i.val + 1)) * Nat.clog 2 (2 ^ (i.val + 1)) + sz)) :
    (pmEmbFun r R M n b0 b1 b2 b3 b4 sz i h2h_le hoff_le hsup_le p).val =
      if p.val = 0 then r + M + n + b0 + b1 + b2 + 0
      else if p.val ≤ n ∧ p.val < 2 ^ (i.val + 1) then r + M + (p.val - 1)
      else if p.val < 2 ^ (i.val + 1) then r + M + n + b0 + b1 + b2 + p.val
      else if p.val < 2 ^ (i.val + 1) + 2 ^ (R - (i.val + 1)) * Nat.clog 2 (2 ^ (i.val + 1)) then
        r + M + n + b0 + (treeOffset M (i.val + 1) + (p.val - 2 ^ (i.val + 1)))
      else r + M + n + b0 + b1 + b2 + b3 +
        (p.val - (2 ^ (i.val + 1) + 2 ^ (R - (i.val + 1)) * Nat.clog 2 (2 ^ (i.val + 1)))) := by
  dsimp only [pmEmbFun]; split_ifs <;> rfl

def pmEmb (r R M n b0 b1 b2 b3 b4 sz : ℕ) (i : Fin R)
    (h2h_le : 2 ^ (i.val + 1) ≤ b3)
    (hoff_le : treeOffset M (i.val + 1) + 2 ^ (R - (i.val + 1)) * Nat.clog 2 (2 ^ (i.val + 1)) ≤ b1)
    (hsup_le : sz ≤ b4) :
    Fin (2 ^ (i.val + 1) + 2 ^ (R - (i.val + 1)) * Nat.clog 2 (2 ^ (i.val + 1)) + sz) ↪
      Fin (r + M + n + (b0 + b1 + b2 + b3 + b4)) :=
  ⟨pmEmbFun r R M n b0 b1 b2 b3 b4 sz i h2h_le hoff_le hsup_le, fun p₁ p₂ hp => by
    have hv := congrArg Fin.val hp
    rw [pmEmbFun_val, pmEmbFun_val] at hv
    have h1 := p₁.isLt; have h2 := p₂.isLt
    have h2h_pos : 0 < 2 ^ (i.val + 1) := Nat.two_pow_pos _
    split_ifs at hv <;> exact Fin.ext (by omega)⟩

def treeZOut (r M n b0 b1 b2 b3 b4 k : ℕ) (hb1 : b1 = treeWidth M) (s : Qubits M) (x : Qubits n) :
    Qubits (r + M + n + (b0 + b1 + b2 + b3 + b4)) := fun w =>
  if h1 : w.val < r + M + n + b0 then stateBasis r M n (b0 + b1 + b2 + b3 + b4) k s x w
  else if h2 : w.val < r + M + n + b0 + b1 then
    gapTree s k n ⟨w.val - (r + M + n + b0), by rw [← hb1]; omega⟩
  else false

lemma treeEmb_off (r R M n b0 b1 b2 b3 b4 k : ℕ)
    (hn : 1 ≤ n) (hrR : r ≤ R) (hb0 : b0 = R - r) (hb1 : b1 = treeWidth M)
    (s : Qubits M) (x : Qubits n)
    (a : Fin (r + M + n + (b0 + b1 + b2 + b3 + b4)))
    (ha : a ∉ Set.range (treeEmb r R M n b0 b1 b2 b3 b4 hn hrR hb0 hb1)) :
    treeZOut r M n b0 b1 b2 b3 b4 k hb1 s x a =
      stateBasis r M n (b0 + b1 + b2 + b3 + b4) k s x a := by
  have ha_lt := a.isLt
  dsimp only [treeZOut]
  by_cases h1 : a.val < r + M + n + b0
  · rw [dif_pos h1]
  · rw [dif_neg h1]
    by_cases h2 : a.val < r + M + n + b0 + b1
    · rw [dif_pos h2]
      exfalso; apply ha
      have ha_idx : R + M + (a.val - (r + M + n + b0)) < ((R + M) + treeWidth M) + b2 := by
        rw [← hb1]; omega
      refine ⟨⟨R + M + (a.val - (r + M + n + b0)), ha_idx⟩, Fin.ext ?_⟩
      change (treeEmbFun r R M n b0 b1 b2 b3 b4 hn hrR hb0 hb1 _).val = a.val
      rw [treeEmbFun_val]
      dsimp only
      have ha1 : ¬ R + M + (a.val - (r + M + n + b0)) < b0 := by omega
      have ha2 : ¬ R + M + (a.val - (r + M + n + b0)) < R := by omega
      have ha3 : ¬ R + M + (a.val - (r + M + n + b0)) < R + M := by omega
      have ha4 : R + M + (a.val - (r + M + n + b0)) < R + M + b1 := by omega
      rw [if_neg ha1, if_neg ha2, if_neg ha3, if_pos ha4]
      omega
    · rw [dif_neg h2]
      dsimp only [stateBasis]
      have ha1 : ¬ a.val < r := by omega
      have ha2 : ¬ a.val < r + M := by omega
      have ha3 : ¬ a.val < r + M + n := by omega
      rw [dif_neg ha1, dif_neg ha2, dif_neg ha3]

lemma treeEmb_comp_in (r R M n b0 b1 b2 b3 b4 k : ℕ)
    (hn : 1 ≤ n) (hrR : r ≤ R) (hb0 : b0 = R - r) (hb1 : b1 = treeWidth M)
    (hk_lt : k < 2 ^ r) (s : Qubits M) (x : Qubits n) :
    stateBasis r M n (b0 + b1 + b2 + b3 + b4) k s x ∘ treeEmb r R M n b0 b1 b2 b3 b4 hn hrR hb0 hb1 =
      Fin.append (Fin.append (Fin.append (natToBits R k) s) (fun _ : Fin (treeWidth M) => false))
        (fun _ : Fin b2 => false) := by
  funext w
  have hw_lt : w.val < R + M + b1 + b2 := by rw [hb1]; exact w.isLt
  have hpad := natToBits_pad_left hrR hk_lt
  change stateBasis r M n (b0 + b1 + b2 + b3 + b4) k s x (treeEmbFun r R M n b0 b1 b2 b3 b4 hn hrR hb0 hb1 w) =
    Fin.append (Fin.append (Fin.append (natToBits R k) s) (fun _ : Fin (treeWidth M) => false))
      (fun _ : Fin b2 => false) w
  dsimp only [stateBasis]
  by_cases hw1 : w.val < b0
  · have hidx : treeEmbFun r R M n b0 b1 b2 b3 b4 hn hrR hb0 hb1 w =
        ⟨r + M + n + w.val, by omega⟩ := by
      ext; rw [treeEmbFun_val, if_pos hw1]
    rw [hidx]
    dsimp only
    have ha1 : ¬ r + M + n + w.val < r := by omega
    have ha2 : ¬ r + M + n + w.val < r + M := by omega
    have ha3 : ¬ r + M + n + w.val < r + M + n := by omega
    rw [dif_neg ha1, dif_neg ha2, dif_neg ha3]
    have hwR : w.val < R := by omega
    have hwi : w = Fin.castAdd b2 (Fin.castAdd (treeWidth M) (Fin.castAdd M ⟨w.val, hwR⟩)) := Fin.ext rfl
    have hw1' : w.val < R - r := by omega
    conv_rhs => rw [hwi, Fin.append_left, Fin.append_left, Fin.append_left, hpad]
    dsimp; rw [dif_pos hw1']
  · by_cases hw2 : w.val < R
    · have hidx : treeEmbFun r R M n b0 b1 b2 b3 b4 hn hrR hb0 hb1 w =
          ⟨w.val - b0, by omega⟩ := by
        ext; rw [treeEmbFun_val, if_neg hw1, if_pos hw2]
      rw [hidx]
      dsimp only
      have ha1 : w.val - b0 < r := by omega
      rw [dif_pos ha1]
      have hwi : w = Fin.castAdd b2 (Fin.castAdd (treeWidth M) (Fin.castAdd M ⟨w.val, hw2⟩)) := Fin.ext rfl
      have hw1' : ¬ w.val < R - r := by omega
      conv_rhs => rw [hwi, Fin.append_left, Fin.append_left, Fin.append_left, hpad]
      dsimp; rw [dif_neg hw1']
      congr 1; ext; dsimp; omega
    · by_cases hw3 : w.val < R + M
      · have hidx : treeEmbFun r R M n b0 b1 b2 b3 b4 hn hrR hb0 hb1 w =
            ⟨r + (w.val - R), by omega⟩ := by
          ext; rw [treeEmbFun_val, if_neg hw1, if_neg hw2, if_pos hw3]
        rw [hidx]
        dsimp only
        have ha1 : ¬ r + (w.val - R) < r := by omega
        have ha2 : r + (w.val - R) < r + M := by omega
        rw [dif_neg ha1, dif_pos ha2]
        have hwi : w = Fin.castAdd b2 (Fin.castAdd (treeWidth M) (Fin.natAdd R ⟨w.val - R, by omega⟩)) :=
          Fin.ext (by simp; omega)
        conv_rhs => rw [hwi, Fin.append_left, Fin.append_left, Fin.append_right]
        congr 1; ext; dsimp; omega
      · by_cases hw4 : w.val < R + M + b1
        · have hidx : treeEmbFun r R M n b0 b1 b2 b3 b4 hn hrR hb0 hb1 w =
              ⟨r + M + n + b0 + (w.val - (R + M)), by omega⟩ := by
            ext; rw [treeEmbFun_val, if_neg hw1, if_neg hw2, if_neg hw3, if_pos hw4]
          rw [hidx]
          dsimp only
          have ha1 : ¬ r + M + n + b0 + (w.val - (R + M)) < r := by omega
          have ha2 : ¬ r + M + n + b0 + (w.val - (R + M)) < r + M := by omega
          have ha3 : ¬ r + M + n + b0 + (w.val - (R + M)) < r + M + n := by omega
          rw [dif_neg ha1, dif_neg ha2, dif_neg ha3]
          have hw4' : w.val < R + M + treeWidth M := hb1 ▸ hw4
          have hwi : w = Fin.castAdd b2 (Fin.natAdd (R + M) ⟨w.val - (R + M), by omega⟩) :=
            Fin.ext (by simp; omega)
          conv_rhs => rw [hwi, Fin.append_left, Fin.append_right]
        · have hidx : treeEmbFun r R M n b0 b1 b2 b3 b4 hn hrR hb0 hb1 w =
              ⟨r + M + n + b0 + b1 + (w.val - (R + M + b1)), by omega⟩ := by
            ext; rw [treeEmbFun_val, if_neg hw1, if_neg hw2, if_neg hw3, if_neg hw4]
          rw [hidx]
          dsimp only
          have ha1 : ¬ r + M + n + b0 + b1 + (w.val - (R + M + b1)) < r := by omega
          have ha2 : ¬ r + M + n + b0 + b1 + (w.val - (R + M + b1)) < r + M := by omega
          have ha3 : ¬ r + M + n + b0 + b1 + (w.val - (R + M + b1)) < r + M + n := by omega
          rw [dif_neg ha1, dif_neg ha2, dif_neg ha3]
          have hw4' : ¬ w.val < R + M + treeWidth M := hb1 ▸ hw4
          have hwi : w = Fin.natAdd ((R + M) + treeWidth M) ⟨w.val - (R + M + b1), by omega⟩ :=
            Fin.ext (by simp; rw [hb1]; omega)
          conv_rhs => rw [hwi, Fin.append_right]

lemma treeEmb_comp_out (r R M n b0 b1 b2 b3 b4 k : ℕ)
    (hn : 1 ≤ n) (hrR : r ≤ R) (hb0 : b0 = R - r) (hb1 : b1 = treeWidth M)
    (hk_lt : k < 2 ^ r) (s : Qubits M) (x : Qubits n) :
    treeZOut r M n b0 b1 b2 b3 b4 k hb1 s x ∘ treeEmb r R M n b0 b1 b2 b3 b4 hn hrR hb0 hb1 =
      Fin.append (Fin.append (Fin.append (natToBits R k) s) (gapTree s k n))
        (fun _ : Fin b2 => false) := by
  funext w
  have hw_lt : w.val < R + M + b1 + b2 := by rw [hb1]; exact w.isLt
  have hpad := natToBits_pad_left hrR hk_lt
  change treeZOut r M n b0 b1 b2 b3 b4 k hb1 s x (treeEmbFun r R M n b0 b1 b2 b3 b4 hn hrR hb0 hb1 w) =
    Fin.append (Fin.append (Fin.append (natToBits R k) s) (gapTree s k n))
      (fun _ : Fin b2 => false) w
  dsimp only [treeZOut, stateBasis]
  by_cases hw1 : w.val < b0
  · have hidx : treeEmbFun r R M n b0 b1 b2 b3 b4 hn hrR hb0 hb1 w =
        ⟨r + M + n + w.val, by omega⟩ := by
      ext; rw [treeEmbFun_val, if_pos hw1]
    rw [hidx]
    dsimp only
    have ha4 : r + M + n + w.val < r + M + n + b0 := by omega
    have ha1 : ¬ r + M + n + w.val < r := by omega
    have ha2 : ¬ r + M + n + w.val < r + M := by omega
    have ha3 : ¬ r + M + n + w.val < r + M + n := by omega
    rw [dif_pos ha4, dif_neg ha1, dif_neg ha2, dif_neg ha3]
    have hwR : w.val < R := by omega
    have hwi : w = Fin.castAdd b2 (Fin.castAdd (treeWidth M) (Fin.castAdd M ⟨w.val, hwR⟩)) := Fin.ext rfl
    have hw1' : w.val < R - r := by omega
    conv_rhs => rw [hwi, Fin.append_left, Fin.append_left, Fin.append_left, hpad]
    dsimp; rw [dif_pos hw1']
  · by_cases hw2 : w.val < R
    · have hidx : treeEmbFun r R M n b0 b1 b2 b3 b4 hn hrR hb0 hb1 w =
          ⟨w.val - b0, by omega⟩ := by
        ext; rw [treeEmbFun_val, if_neg hw1, if_pos hw2]
      rw [hidx]
      dsimp only
      have ha4 : w.val - b0 < r + M + n + b0 := by omega
      have ha1 : w.val - b0 < r := by omega
      rw [dif_pos ha4, dif_pos ha1]
      have hwi : w = Fin.castAdd b2 (Fin.castAdd (treeWidth M) (Fin.castAdd M ⟨w.val, hw2⟩)) := Fin.ext rfl
      have hw1' : ¬ w.val < R - r := by omega
      conv_rhs => rw [hwi, Fin.append_left, Fin.append_left, Fin.append_left, hpad]
      dsimp; rw [dif_neg hw1']
      congr 1; ext; dsimp; omega
    · by_cases hw3 : w.val < R + M
      · have hidx : treeEmbFun r R M n b0 b1 b2 b3 b4 hn hrR hb0 hb1 w =
            ⟨r + (w.val - R), by omega⟩ := by
          ext; rw [treeEmbFun_val, if_neg hw1, if_neg hw2, if_pos hw3]
        rw [hidx]
        dsimp only
        have ha4 : r + (w.val - R) < r + M + n + b0 := by omega
        have ha1 : ¬ r + (w.val - R) < r := by omega
        have ha2 : r + (w.val - R) < r + M := by omega
        rw [dif_pos ha4, dif_neg ha1, dif_pos ha2]
        have hwi : w = Fin.castAdd b2 (Fin.castAdd (treeWidth M) (Fin.natAdd R ⟨w.val - R, by omega⟩)) :=
          Fin.ext (by simp; omega)
        conv_rhs => rw [hwi, Fin.append_left, Fin.append_left, Fin.append_right]
        congr 1; ext; dsimp; omega
      · by_cases hw4 : w.val < R + M + b1
        · have hidx : treeEmbFun r R M n b0 b1 b2 b3 b4 hn hrR hb0 hb1 w =
              ⟨r + M + n + b0 + (w.val - (R + M)), by omega⟩ := by
            ext; rw [treeEmbFun_val, if_neg hw1, if_neg hw2, if_neg hw3, if_pos hw4]
          rw [hidx]
          dsimp only
          have ha4 : ¬ r + M + n + b0 + (w.val - (R + M)) < r + M + n + b0 := by omega
          have ha5 : r + M + n + b0 + (w.val - (R + M)) < r + M + n + b0 + b1 := by omega
          rw [dif_neg ha4, dif_pos ha5]
          have hw4' : w.val < R + M + treeWidth M := hb1 ▸ hw4
          have hwi : w = Fin.castAdd b2 (Fin.natAdd (R + M) ⟨w.val - (R + M), by omega⟩) :=
            Fin.ext (by simp; omega)
          conv_rhs => rw [hwi, Fin.append_left, Fin.append_right]
          congr 1; ext; dsimp; omega
        · have hidx : treeEmbFun r R M n b0 b1 b2 b3 b4 hn hrR hb0 hb1 w =
              ⟨r + M + n + b0 + b1 + (w.val - (R + M + b1)), by omega⟩ := by
            ext; rw [treeEmbFun_val, if_neg hw1, if_neg hw2, if_neg hw3, if_neg hw4]
          rw [hidx]
          dsimp only
          have ha4 : ¬ r + M + n + b0 + b1 + (w.val - (R + M + b1)) < r + M + n + b0 := by omega
          have ha5 : ¬ r + M + n + b0 + b1 + (w.val - (R + M + b1)) < r + M + n + b0 + b1 := by omega
          rw [dif_neg ha4, dif_neg ha5]
          have hw4' : ¬ w.val < R + M + treeWidth M := hb1 ▸ hw4
          have hwi : w = Fin.natAdd ((R + M) + treeWidth M) ⟨w.val - (R + M + b1), by omega⟩ :=
            Fin.ext (by simp; rw [hb1]; omega)
          conv_rhs => rw [hwi, Fin.append_right]

lemma pmEmb_comp (r M n b0 b1 b2 b3 b4 sz k : ℕ)
    (i : Fin (Nat.clog 2 (M + 1))) (hb1 : b1 = treeWidth M)
    (h2h_le : 2 ^ (i.val + 1) ≤ b3)
    (hoff_le : treeOffset M (i.val + 1) + 2 ^ (Nat.clog 2 (M + 1) - (i.val + 1)) * Nat.clog 2 (2 ^ (i.val + 1)) ≤ b1)
    (hsup_le : sz ≤ b4)
    (s : Qubits M) (x : Qubits n) :
    treeZOut r M n b0 b1 b2 b3 b4 k hb1 s x ∘
        pmEmb r (Nat.clog 2 (M + 1)) M n b0 b1 b2 b3 b4 sz i h2h_le hoff_le hsup_le =
      Fin.append
        (selectInput (fun m : Fin (2 ^ (i.val + 1)) => bitOfGap n x m.val)
          (fun t : Fin (2 ^ (Nat.clog 2 (M + 1) - (i.val + 1))) =>
            ⟨nodeGap s k n (i.val + 1) t.val, nodeGap_lt_pow s k n (i.val + 1) t.val (Nat.succ_pos _)⟩))
        (fun _ : Fin sz => false) := by
  let R := Nat.clog 2 (M + 1)
  let x_pad : Qubits (2 ^ (i.val + 1)) := fun m => bitOfGap n x m.val
  let q_arg : Fin (2 ^ (R - (i.val + 1))) → Fin (2 ^ (i.val + 1)) := fun t =>
    ⟨nodeGap s k n (i.val + 1) t.val, nodeGap_lt_pow s k n (i.val + 1) t.val (Nat.succ_pos _)⟩
  change treeZOut r M n b0 b1 b2 b3 b4 k hb1 s x ∘ pmEmb r R M n b0 b1 b2 b3 b4 sz i h2h_le hoff_le hsup_le =
    Fin.append (selectInput x_pad q_arg) (fun _ : Fin sz => false)
  funext p
  have hp_lt := p.isLt
  have hclog : Nat.clog 2 (2 ^ (i.val + 1)) = i.val + 1 := Nat.clog_pow 2 (i.val + 1) (by norm_num)
  have hb3_pos : 0 < b3 := lt_of_lt_of_le (Nat.two_pow_pos _) h2h_le
  have hoff_le' : treeOffset M (i.val + 1) + 2 ^ (R - (i.val + 1)) * Nat.clog 2 (2 ^ (i.val + 1)) ≤ b1 :=
    hoff_le
  change treeZOut r M n b0 b1 b2 b3 b4 k hb1 s x (pmEmbFun r R M n b0 b1 b2 b3 b4 sz i h2h_le hoff_le hsup_le p) =
    Fin.append (selectInput x_pad q_arg) (fun _ : Fin sz => false) p
  dsimp only [treeZOut, stateBasis]
  by_cases hp0 : p.val = 0
  · have hidx : pmEmbFun r R M n b0 b1 b2 b3 b4 sz i h2h_le hoff_le hsup_le p =
        ⟨r + M + n + b0 + b1 + b2 + 0, by omega⟩ := by
      ext; rw [pmEmbFun_val, if_pos hp0]
    rw [hidx]; dsimp only
    have hz1 : ¬ r + M + n + b0 + b1 + b2 + 0 < r + M + n + b0 := by omega
    have hz2 : ¬ r + M + n + b0 + b1 + b2 + 0 < r + M + n + b0 + b1 := by omega
    rw [dif_neg hz1, dif_neg hz2]
    have hp_inp : p.val < 2 ^ (i.val + 1) + 2 ^ (R - (i.val + 1)) * Nat.clog 2 (2 ^ (i.val + 1)) := by
      have := Nat.two_pow_pos (i.val + 1); omega
    have hp_eq : p = Fin.castAdd sz ⟨p.val, hp_inp⟩ := Fin.ext rfl
    conv_rhs => rw [hp_eq, Fin.append_left, selectInput_apply, dif_pos (by dsimp; rw [hp0]; exact Nat.two_pow_pos _)]
    simp [x_pad, bitOfGap, hp0]
  · by_cases hpn : p.val ≤ n ∧ p.val < 2 ^ (i.val + 1)
    · have hidx : pmEmbFun r R M n b0 b1 b2 b3 b4 sz i h2h_le hoff_le hsup_le p =
          ⟨r + M + (p.val - 1), by omega⟩ := by
        ext; rw [pmEmbFun_val, if_neg hp0, if_pos hpn]
      rw [hidx]; dsimp only
      have hz0 : r + M + (p.val - 1) < r + M + n + b0 := by omega
      have hz1 : ¬ r + M + (p.val - 1) < r := by omega
      have hz2 : ¬ r + M + (p.val - 1) < r + M := by omega
      have hz3 : r + M + (p.val - 1) < r + M + n := by omega
      rw [dif_pos hz0, dif_neg hz1, dif_neg hz2, dif_pos hz3]
      have hp_inp : p.val < 2 ^ (i.val + 1) + 2 ^ (R - (i.val + 1)) * Nat.clog 2 (2 ^ (i.val + 1)) := by omega
      have hp_eq : p = Fin.castAdd sz ⟨p.val, hp_inp⟩ := Fin.ext rfl
      conv_rhs => rw [hp_eq, Fin.append_left, selectInput_apply, dif_pos hpn.2]
      simp only [x_pad, bitOfGap, show 1 ≤ p.val ∧ p.val ≤ n by omega]
      congr 1; ext; dsimp; omega
    · by_cases hp2h : p.val < 2 ^ (i.val + 1)
      · have hidx : pmEmbFun r R M n b0 b1 b2 b3 b4 sz i h2h_le hoff_le hsup_le p =
            ⟨r + M + n + b0 + b1 + b2 + p.val, by omega⟩ := by
          ext; rw [pmEmbFun_val, if_neg hp0, if_neg hpn, if_pos hp2h]
        rw [hidx]; dsimp only
        have hz1 : ¬ r + M + n + b0 + b1 + b2 + p.val < r + M + n + b0 := by omega
        have hz2 : ¬ r + M + n + b0 + b1 + b2 + p.val < r + M + n + b0 + b1 := by omega
        rw [dif_neg hz1, dif_neg hz2]
        have hp_inp : p.val < 2 ^ (i.val + 1) + 2 ^ (R - (i.val + 1)) * Nat.clog 2 (2 ^ (i.val + 1)) := by omega
        have hp_eq : p = Fin.castAdd sz ⟨p.val, hp_inp⟩ := Fin.ext rfl
        conv_rhs => rw [hp_eq, Fin.append_left, selectInput_apply, dif_pos hp2h]
        simp [x_pad, bitOfGap, show ¬ (1 ≤ p.val ∧ p.val ≤ n) by omega]
      · by_cases hpq : p.val < 2 ^ (i.val + 1) + 2 ^ (R - (i.val + 1)) * Nat.clog 2 (2 ^ (i.val + 1))
        · have hidx : pmEmbFun r R M n b0 b1 b2 b3 b4 sz i h2h_le hoff_le hsup_le p =
              ⟨r + M + n + b0 + (treeOffset M (i.val + 1) + (p.val - 2 ^ (i.val + 1))), by omega⟩ := by
            ext; rw [pmEmbFun_val, if_neg hp0, if_neg hpn, if_neg hp2h, if_pos hpq]
          rw [hidx]; dsimp only
          have hz1 : ¬ r + M + n + b0 + (treeOffset M (i.val + 1) + (p.val - 2 ^ (i.val + 1))) <
              r + M + n + b0 := by omega
          have hz2 : r + M + n + b0 + (treeOffset M (i.val + 1) + (p.val - 2 ^ (i.val + 1))) <
              r + M + n + b0 + b1 := by omega
          rw [dif_neg hz1, dif_pos hz2]
          have hp_eq : p = Fin.castAdd sz ⟨p.val, hpq⟩ := Fin.ext rfl
          conv_rhs => rw [hp_eq, Fin.append_left, selectInput_apply, dif_neg hp2h]
          set u := p.val - 2 ^ (i.val + 1)
          have hpq' : p.val < 2 ^ (i.val + 1) + 2 ^ (R - (i.val + 1)) * (i.val + 1) := by
            calc p.val < 2 ^ (i.val + 1) + 2 ^ (R - (i.val + 1)) * Nat.clog 2 (2 ^ (i.val + 1)) := hpq
              _ = 2 ^ (i.val + 1) + 2 ^ (R - (i.val + 1)) * (i.val + 1) := by rw [hclog]
          have ht_lt : u / (i.val + 1) < 2 ^ (R - (i.val + 1)) :=
            Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
          have hj_lt : u % (i.val + 1) < i.val + 1 := Nat.mod_lt u (Nat.succ_pos _)
          have hdivmod : u / (i.val + 1) * (i.val + 1) + u % (i.val + 1) = u := by
            rw [mul_comm, Nat.div_add_mod]
          have hslice := gapTree_get_slice s k n (i.val + 1) (u / (i.val + 1)) (u % (i.val + 1))
            i.isLt ht_lt hj_lt
          have hidx' : (⟨r + M + n + b0 + (treeOffset M (i.val + 1) + u) - (r + M + n + b0),
              by rw [← hb1]; omega⟩ : Fin (treeWidth M)) =
              ⟨treeOffset M (i.val + 1) + (u / (i.val + 1) * (i.val + 1) + u % (i.val + 1)),
                by have := treeOffset_add_le M (i.val + 1) i.isLt; dsimp only [R] at *; nlinarith⟩ := by
            ext; dsimp; omega
          rw [hidx', hslice, natToBits_congr hclog]
          dsimp only [q_arg]
          congr 1
          · congr 1; simp [hclog, u]
          · ext; dsimp; simp [hclog, u]
        · have hidx : pmEmbFun r R M n b0 b1 b2 b3 b4 sz i h2h_le hoff_le hsup_le p =
              ⟨r + M + n + b0 + b1 + b2 + b3 +
                (p.val - (2 ^ (i.val + 1) + 2 ^ (R - (i.val + 1)) * Nat.clog 2 (2 ^ (i.val + 1)))), by omega⟩ := by
            ext; rw [pmEmbFun_val, if_neg hp0, if_neg hpn, if_neg hp2h, if_neg hpq]
          rw [hidx]; dsimp only
          have hz1 : ¬ r + M + n + b0 + b1 + b2 + b3 +
              (p.val - (2 ^ (i.val + 1) + 2 ^ (R - (i.val + 1)) * Nat.clog 2 (2 ^ (i.val + 1)))) <
              r + M + n + b0 := by omega
          have hz2 : ¬ r + M + n + b0 + b1 + b2 + b3 +
              (p.val - (2 ^ (i.val + 1) + 2 ^ (R - (i.val + 1)) * Nat.clog 2 (2 ^ (i.val + 1)))) <
              r + M + n + b0 + b1 := by omega
          rw [dif_neg hz1, dif_neg hz2]
          have hp_eq : p = Fin.natAdd
              (2 ^ (i.val + 1) + 2 ^ (R - (i.val + 1)) * Nat.clog 2 (2 ^ (i.val + 1)))
              ⟨p.val - (2 ^ (i.val + 1) + 2 ^ (R - (i.val + 1)) * Nat.clog 2 (2 ^ (i.val + 1))), by omega⟩ :=
            Fin.ext (by simp only [Fin.val_natAdd]; omega)
          conv_rhs => rw [hp_eq, Fin.append_right]

end Lemma13Helper

open Lemma13Helper

theorem solution :
    ∀ κ : ℝ, 1 ≤ κ → ∃ C : ℝ, ∀ n M K : ℕ, 1 ≤ n → (n : ℝ) ≤ κ * M → (M : ℝ) ≤ κ * n →
      4 * K ≤ M →
        ∃ (b : ℕ) (U : Circuit CliffordT (kWidth K + M + n + b)),
          (U.size : ℝ) ≤ C * M ∧ (b : ℝ) ≤ C * M ∧
          ∀ k : ℕ, k ≤ K → ∀ ℓ : Fin k → ℕ+, tupleLen ℓ ≤ M →
            ∀ ϕ : EuclideanSpace ℂ (Qubits n),
              act U.unitary (selectState (kWidth K) M n b k ℓ ϕ) =
                selectState (kWidth K) M n b k ℓ (act (selProd n ℓ) ϕ) := by
  intro κ hκ
  let κ_nat : ℕ := ⌈κ⌉₊
  have hκ_nat_ge : 1 ≤ κ_nat := by
    have : (1 : ℝ) ≤ (κ_nat : ℝ) := le_trans hκ (Nat.le_ceil κ)
    exact_mod_cast this
  obtain ⟨C_tree, hTree⟩ := ConstOverheadCompile.Main.Supplement.lemma_18 κ_nat hκ_nat_ge
  obtain ⟨C_pm, d_pm, hC_pm_pos, hd_pm_ge, hPM⟩ :=
    ConstOverheadCompile.Main.Supplement.parity_multiselection_size
  let A_pm : ℝ := (d_pm.factorial : ℝ) / (Real.log (4 / 3 : ℝ)) ^ d_pm
  let K_pm : ℝ := (C_pm : ℝ) * (2 + 3 * A_pm) * 2
  let C : ℝ := 8 * (C_tree : ℝ) * (κ_nat : ℝ) + 312 * K_pm + 16
  refine ⟨C, fun n M K hn hnM hMn h4K => ?_⟩
  have hM : 1 ≤ M := by
    by_contra hM0
    have hMeq : M = 0 := by omega
    rw [hMeq] at hnM
    simp at hnM
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn_κM : n ≤ κ_nat * M := by
    have h1 : (n : ℝ) ≤ (κ_nat : ℝ) * (M : ℝ) :=
      le_trans hnM (mul_le_mul_of_nonneg_right (Nat.le_ceil κ) (Nat.cast_nonneg M))
    exact_mod_cast h1
  have hM_κn : M ≤ κ_nat * n := by
    have h1 : (M : ℝ) ≤ (κ_nat : ℝ) * (n : ℝ) :=
      le_trans hMn (mul_le_mul_of_nonneg_right (Nat.le_ceil κ) (Nat.cast_nonneg n))
    exact_mod_cast h1
  let r : ℕ := kWidth K
  let R : ℕ := Nat.clog 2 (M + 1)
  have hrR : r ≤ R := Nat.clog_mono_right 2 (by omega)
  have hR1 : 1 ≤ R := by
    by_contra h
    have hR0 : R = 0 := by omega
    have hle := Nat.le_pow_clog (by norm_num : 1 < 2) (M + 1)
    change M + 1 ≤ 2 ^ R at hle
    rw [hR0] at hle
    omega
  have h2R_le : 2 ^ R ≤ 2 * M := two_pow_clog_le_two_mul hM
  obtain ⟨b_tree, U_tree, hU_tree_size, hb_tree_size, hTree_act⟩ :=
    hTree n M hn hM hn_κM hM_κn
  change U_tree.size ≤ C_tree * n at hU_tree_size
  change treeWidth M + b_tree ≤ C_tree * n at hb_tree_size
  let cPM : (i : Fin R) → BoolCircuit (2 ^ (i.val + 1) + 2 ^ (R - (i.val + 1)) * Nat.clog 2 (2 ^ (i.val + 1))) 1 :=
    fun i => Classical.choose (hPM (i.val + 1) (2 ^ (R - (i.val + 1))) (Nat.succ_pos i.val))
  have hcPM_size : ∀ i : Fin R, (cPM i).size ≤ C_pm * (2 ^ (i.val + 1) + 2 ^ (R - (i.val + 1)) * (i.val + 1) ^ d_pm) :=
    fun i => (Classical.choose_spec (hPM (i.val + 1) (2 ^ (R - (i.val + 1))) (Nat.succ_pos i.val))).1
  have hcPM_eval : ∀ (i : Fin R) (x : Qubits (2 ^ (i.val + 1)))
      (q : Fin (2 ^ (R - (i.val + 1))) → Fin (2 ^ (i.val + 1))),
      (cPM i).eval (selectInput x q) 0 =
        (List.ofFn (fun j : Fin (2 ^ (R - (i.val + 1))) => x (q j))).foldl Bool.xor false :=
    fun i => (Classical.choose_spec (hPM (i.val + 1) (2 ^ (R - (i.val + 1))) (Nat.succ_pos i.val))).2
  let b0 : ℕ := R - r
  let b1 : ℕ := treeWidth M
  let b2 : ℕ := b_tree
  let b3 : ℕ := 2 ^ R
  let b4 : ℕ := Finset.univ.sup (fun i : Fin R => (cPM i).size)
  let b : ℕ := b0 + b1 + b2 + b3 + b4
  -- Wire embedding for `U_tree`
  let embTree : Fin (((R + M) + treeWidth M) + b_tree) ↪ Fin (r + M + n + b) :=
    treeEmb r R M n b0 b1 b2 b3 b4 hn hrR rfl rfl
  -- Wire embedding for `compileBoolPhase (cPM i)`
  let embPM (i : Fin R) :
      Fin (2 ^ (i.val + 1) + 2 ^ (R - (i.val + 1)) * Nat.clog 2 (2 ^ (i.val + 1)) + (cPM i).size) ↪
        Fin (r + M + n + b) :=
    pmEmb r R M n b0 b1 b2 b3 b4 (cPM i).size i
      (Nat.pow_le_pow_right (by norm_num) i.isLt)
      (by rw [Nat.clog_pow 2 _ (by norm_num)]; exact treeOffset_add_le M (i.val + 1) i.isLt)
      (Finset.le_sup (f := fun j : Fin R => (cPM j).size) (Finset.mem_univ i))
  let U_mid : Circuit CliffordT (r + M + n + b) :=
    (List.finRange R).flatMap (fun i => embedCircuit (embPM i) (compileBoolPhase (cPM i)))
  let U : Circuit CliffordT (r + M + n + b) :=
    embedCircuit embTree U_tree ++ U_mid ++ embedCircuit embTree (adjointCircuit U_tree)
  -- Bounds on `∑ (cPM i).size`
  have hsum_pm : ((∑ i : Fin R, (cPM i).size : ℕ) : ℝ) ≤ K_pm * (M : ℝ) := by
    have h1 : ((∑ i : Fin R, (cPM i).size : ℕ) : ℝ) ≤
        (C_pm : ℝ) * ∑ i : Fin R, ((2 ^ (i.val + 1) + 2 ^ (R - (i.val + 1)) * (i.val + 1) ^ d_pm : ℕ) : ℝ) := by
      push_cast
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro i _
      exact_mod_cast hcPM_size i
    have h2 := sum_pm_bound R d_pm
    have h3 : ((2 ^ R : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast h2R_le
    have h4 : (C_pm : ℝ) * ((2 + 3 * A_pm) * ((2 ^ R : ℕ) : ℝ)) ≤ K_pm * (M : ℝ) := by
      dsimp only [K_pm, A_pm]
      have hc0 : 0 ≤ (C_pm : ℝ) := Nat.cast_nonneg _
      have ha0 : 0 ≤ 2 + 3 * ((d_pm.factorial : ℝ) / (Real.log (4 / 3 : ℝ)) ^ d_pm) := by
        have : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
        positivity
      have hprod : 0 ≤ (C_pm : ℝ) * (2 + 3 * ((d_pm.factorial : ℝ) / (Real.log (4 / 3 : ℝ)) ^ d_pm)) :=
        mul_nonneg hc0 ha0
      calc (C_pm : ℝ) * ((2 + 3 * ((d_pm.factorial : ℝ) / (Real.log (4 / 3 : ℝ)) ^ d_pm)) * ((2 ^ R : ℕ) : ℝ))
          = ((C_pm : ℝ) * (2 + 3 * ((d_pm.factorial : ℝ) / (Real.log (4 / 3 : ℝ)) ^ d_pm))) * ((2 ^ R : ℕ) : ℝ) := by
            ring
        _ ≤ ((C_pm : ℝ) * (2 + 3 * ((d_pm.factorial : ℝ) / (Real.log (4 / 3 : ℝ)) ^ d_pm))) * (2 * (M : ℝ)) :=
            mul_le_mul_of_nonneg_left h3 hprod
        _ = (C_pm : ℝ) * (2 + 3 * ((d_pm.factorial : ℝ) / (Real.log (4 / 3 : ℝ)) ^ d_pm)) * 2 * (M : ℝ) := by
            ring
    have h5 : (C_pm : ℝ) * ∑ i : Fin R, ((2 ^ (i.val + 1) + 2 ^ (R - (i.val + 1)) * (i.val + 1) ^ d_pm : ℕ) : ℝ) ≤
        (C_pm : ℝ) * ((2 + 3 * A_pm) * ((2 ^ R : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    exact le_trans h1 (le_trans h5 h4)
  have hb4_le : b4 ≤ ∑ i : Fin R, (cPM i).size := by
    apply Finset.sup_le; intro i _
    exact Finset.single_le_sum (f := fun j : Fin R => (cPM j).size) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hR_le_2M : R ≤ 2 * M := le_trans (le_of_lt Nat.lt_two_pow_self) h2R_le
  refine ⟨b, U, ?_, ?_, ?_⟩
  · -- Size bound `U.size ≤ C * M`
    have hU_mid_size : U_mid.size = ∑ i : Fin R, (compileBoolPhase (cPM i)).size := by
      dsimp only [U_mid]
      change ((List.finRange R).flatMap _).length = _
      rw [List.length_flatMap, list_map_finRange, List.sum_ofFn]
      apply Finset.sum_congr rfl; intro i _; exact embedCircuit_size _ _
    have hsum_compile : ∑ i : Fin R, (compileBoolPhase (cPM i)).size ≤
        312 * (∑ i : Fin R, (cPM i).size) + 4 * R := by
      calc ∑ i : Fin R, (compileBoolPhase (cPM i)).size
          ≤ ∑ i : Fin R, (312 * (cPM i).size + 4) := Finset.sum_le_sum (fun i _ => compileBoolPhase_size _)
        _ = 312 * (∑ i : Fin R, (cPM i).size) + 4 * R := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_comm R 4]
    have hU_size : (U.size : ℝ) ≤ 8 * (U_tree.size : ℝ) + 312 * ((∑ i : Fin R, (cPM i).size : ℕ) : ℝ) + 4 * (R : ℝ) := by
      dsimp only [U]
      simp only [circuit_size_append, embedCircuit_size, hU_mid_size]
      have hadj := adjointCircuit_size U_tree
      have h1 : U_tree.size + ∑ i : Fin R, (compileBoolPhase (cPM i)).size +
          (adjointCircuit U_tree).size ≤
          8 * U_tree.size + 312 * (∑ i : Fin R, (cPM i).size) + 4 * R := by
        omega
      exact_mod_cast h1
    have hUt : (U_tree.size : ℝ) ≤ (C_tree : ℝ) * (κ_nat : ℝ) * (M : ℝ) := by
      have : U_tree.size ≤ C_tree * (κ_nat * M) := le_trans hU_tree_size (Nat.mul_le_mul_left C_tree hn_κM)
      exact_mod_cast (by simpa [Nat.mul_assoc] using this)
    have hRR : (R : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hR_le_2M
    dsimp only [C]
    linarith
  · -- Ancilla bound `b ≤ C * M`
    have hb0 : (b0 : ℝ) ≤ 2 * (M : ℝ) := by
      have : b0 ≤ 2 * M := le_trans (Nat.sub_le R r) hR_le_2M
      exact_mod_cast this
    have hb12 : ((b1 + b2 : ℕ) : ℝ) ≤ (C_tree : ℝ) * (κ_nat : ℝ) * (M : ℝ) := by
      have : b1 + b2 ≤ C_tree * (κ_nat * M) := le_trans hb_tree_size (Nat.mul_le_mul_left C_tree hn_κM)
      exact_mod_cast (by simpa [Nat.mul_assoc] using this)
    have hb3 : (b3 : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast h2R_le
    have hb4 : (b4 : ℝ) ≤ K_pm * (M : ℝ) := le_trans (by exact_mod_cast hb4_le) hsum_pm
    have hCtree_nonneg : 0 ≤ (C_tree : ℝ) * (κ_nat : ℝ) * (M : ℝ) := by positivity
    have hKpm_nonneg : 0 ≤ K_pm * (M : ℝ) := by
      dsimp only [K_pm, A_pm]
      have : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
      positivity
    dsimp only [b, C]
    push_cast
    push_cast at hb12
    linarith
  · -- Exact action on `selectState`
    intro k hk ℓ hℓ ϕ
    -- First prove the basis-state action for every `s ∈ goodS M k ℓ` and `x : Qubits n`
    have hk_lt_2r : k < 2 ^ r := lt_of_lt_of_le (Nat.lt_succ_of_le hk)
      (Nat.le_pow_clog (by norm_num : 1 < 2) (K + 1))
    have hk_le_M : k ≤ M := by omega
    have hbasis : ∀ (s : Qubits M), s ∈ goodS M k ℓ → ∀ (x : Qubits n),
        act U.unitary (ket (stateBasis r M n b k s x)) =
          (((∏ j : Fin k, selEig n (ℓ j) x : ℝ) : ℂ)) • ket (stateBasis r M n b k s x) := by
      intro s hs_mem x
      have hs : ∀ p : Fin M, (p : ℕ) < tupleLen ℓ → s p = tupleBit ℓ p :=
        (Finset.mem_filter.mp hs_mem).2
      let z_in : Qubits (r + M + n + b) := stateBasis r M n b k s x
      let z_tree : Qubits (r + M + n + b) := treeZOut r M n b0 b1 b2 b3 b4 k rfl s x
      have hoff : ∀ a : Fin (r + M + n + b), a ∉ Set.range embTree → z_tree a = z_in a :=
        treeEmb_off r R M n b0 b1 b2 b3 b4 k hn hrR rfl rfl s x
      have hzin_tree : z_in ∘ embTree =
          Fin.append (Fin.append (Fin.append (natToBits R k) s) (fun _ : Fin (treeWidth M) => false))
            (fun _ : Fin b_tree => false) :=
        treeEmb_comp_in r R M n b0 b1 b2 b3 b4 k hn hrR rfl rfl hk_lt_2r s x
      have hzout_tree : z_tree ∘ embTree =
          Fin.append (Fin.append (Fin.append (natToBits R k) s) (gapTree s k n))
            (fun _ : Fin b_tree => false) :=
        treeEmb_comp_out r R M n b0 b1 b2 b3 b4 k hn hrR rfl rfl hk_lt_2r s x
      have htree_step : act (embedCircuit embTree U_tree).unitary (ket z_in) = ket z_tree := by
        rw [embedCircuit_unitary]
        refine act_embedOp_ket_basis U_tree.unitary embTree z_in z_tree hoff ?_
        rw [hzin_tree, hzout_tree]
        have hTree' := hTree_act k hk_le_M s
        dsimp only [inputState] at hTree'
        exact hTree'
      have hadj_step : act (embedCircuit embTree (adjointCircuit U_tree)).unitary (ket z_tree) = ket z_in := by
        rw [embedCircuit_unitary]
        refine act_embedOp_ket_basis (adjointCircuit U_tree).unitary embTree z_tree z_in
          (fun a ha => (hoff a ha).symm) ?_
        rw [hzin_tree, hzout_tree]
        have hTree' := hTree_act k hk_le_M s
        dsimp only [inputState] at hTree'
        exact act_adjoint_of_act_ket U_tree _ _ hTree'
      -- Now evaluate `U_mid` on `ket z_tree`
      let x_pad : (i : Fin R) → Qubits (2 ^ (i.val + 1)) := fun i m => bitOfGap n x m.val
      let q_arg : (i : Fin R) → Fin (2 ^ (R - (i.val + 1))) → Fin (2 ^ (i.val + 1)) := fun i t =>
        ⟨nodeGap s k n (i.val + 1) t.val, nodeGap_lt_pow s k n (i.val + 1) t.val (Nat.succ_pos _)⟩
      have hPM_step : ∀ i : Fin R,
          act (embedCircuit (embPM i) (compileBoolPhase (cPM i))).unitary (ket z_tree) =
            phaseOfBool ((cPM i).eval (selectInput (x_pad i) (q_arg i)) 0) • ket z_tree := by
        intro i
        rw [embedCircuit_unitary]
        refine act_embedOp_ket_phase (compileBoolPhase (cPM i)).unitary (embPM i) z_tree _ ?_
        have hcomp_eq := pmEmb_comp r M n b0 b1 b2 b3 b4 (cPM i).size k i rfl
          (Nat.pow_le_pow_right (by norm_num) i.isLt)
          (by rw [Nat.clog_pow 2 _ (by norm_num)]; exact treeOffset_add_le M (i.val + 1) i.isLt)
          (Finset.le_sup (f := fun j : Fin R => (cPM j).size) (Finset.mem_univ i)) s x
        change z_tree ∘ embPM i =
          Fin.append (selectInput (x_pad i) (q_arg i)) (fun _ : Fin (cPM i).size => false) at hcomp_eq
        rw [hcomp_eq, act_compileBoolPhase_ket]
        rfl
      have hU_mid_act : act U_mid.unitary (ket z_tree) =
          (∏ i : Fin R, phaseOfBool ((cPM i).eval (selectInput (x_pad i) (q_arg i)) 0)) • ket z_tree := by
        have hgen : ∀ l : List (Fin R),
            act (Circuit.unitary (l.flatMap (fun i => embedCircuit (embPM i) (compileBoolPhase (cPM i))))) (ket z_tree) =
              (l.map (fun i => phaseOfBool ((cPM i).eval (selectInput (x_pad i) (q_arg i)) 0))).prod •
                ket z_tree := by
          intro l
          induction l with
          | nil =>
            simp only [List.flatMap_nil, List.map_nil, List.prod_nil, one_smul,
              Circuit.unitary, List.reverse_nil, List.prod_nil]
            exact act_one _
          | cons i is ih =>
            simp only [List.flatMap_cons]
            rw [circuit_unitary_append, act_mul, hPM_step i, act_vsmul, ih, smul_smul,
              List.map_cons, List.prod_cons, mul_comm]
        change act (Circuit.unitary U_mid) (ket z_tree) = _
        rw [show U_mid = (List.finRange R).flatMap _ from rfl, hgen, list_map_finRange, List.prod_ofFn]
      have hphase_eq : (∏ i : Fin R, phaseOfBool ((cPM i).eval (selectInput (x_pad i) (q_arg i)) 0)) =
          ((∏ j : Fin k, selEig n (ℓ j) x : ℝ) : ℂ) := by
        have heval_i : ∀ i : Fin R,
            (cPM i).eval (selectInput (x_pad i) (q_arg i)) 0 =
              ∑ t : Fin (2 ^ (R - (i.val + 1))), bitOfGap n x (nodeGap s k n (i.val + 1) t.val) := by
          intro i
          rw [hcPM_eval i, foldl_xor_eq_sum]
          change (0 : Bool) + _ = _
          rw [zero_add]
          exact list_sum_ofFn_bool _
        simp_rw [heval_i, ← phaseOfBool_sum]
        rw [gapTree_xor_eq hM ℓ hℓ s hs x, phaseOfBool_sum]
        push_cast
        apply Finset.prod_congr rfl; intro j _
        exact (selEig_eq_phaseOfBool n (ℓ j) x).symm
      dsimp only [U]
      rw [circuit_unitary_append, circuit_unitary_append, act_mul, act_mul, htree_step,
        hU_mid_act, hphase_eq, act_vsmul, hadj_step]
    -- Conclude by linearity over `selectState`
    rw [selectState_eq_sum, selectState_eq_sum, act_sum]
    apply Finset.sum_congr rfl; intro s hs
    rw [act_sum]
    apply Finset.sum_congr rfl; intro x _
    rw [act_vsmul, hbasis s hs x, smul_smul]
    congr 1
    have hcoeff : (act (selProd n ℓ) ϕ) x =
        ϕ x * (((∏ j : Fin k, selEig n (ℓ j) x : ℝ) : ℂ)) := by
      have hphi : ϕ = ∑ y : Qubits n, ϕ y • ket y := by
        ext y; simp [ket, Pi.single_apply]
      conv_lhs => rw [hphi, act_sum]
      simp only [WithLp.ofLp_sum, Finset.sum_apply, act_vsmul, act_selProd_ket, smul_smul,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      simp only [ket, PiLp.single_apply]
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    rw [hcoeff]
    ring
