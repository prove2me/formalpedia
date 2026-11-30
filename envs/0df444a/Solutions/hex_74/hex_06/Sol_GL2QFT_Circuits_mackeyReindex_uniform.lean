-- Prove2me | solution 1 for GL2QFT.Circuits.mackeyReindex_uniform
-- status  : ACCEPTED   (prove)
-- author  : @dmitry
-- created : 2026-11-29T18:38:08.915073+00:00
-- url     : https://prove2.me/submissions/2c3f31ef-4189-45e2-8685-79f50689b241

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime

set_option autoImplicit false

noncomputable section

open Classical

namespace GL2QFT_MackeyReindex_Aux

open GL2QFT GL2QFT.Circuits GL2QFT.Supplement GL2QFT.Supplement.TotalA
  QAlgorithms QAlgorithms.Complexity QAlgorithms.LocalHamiltonian
open OAI.MetricKMedian.Binary
open Automatic

/-! ### Part 1: Elementary quantum gates, `ccx3`, `RevGate`, and `implements_of_act_ket_perm` -/

@[simp] lemma wire1_apply {n : ℕ} (i : Fin n) (x : Fin 1) : wire1 i x = i := rfl
@[simp] lemma wire2_zero {n : ℕ} (i j : Fin n) (hij : i ≠ j) : wire2 i j hij 0 = i := rfl
@[simp] lemma wire2_one {n : ℕ} (i j : Fin n) (hij : i ≠ j) : wire2 i j hij 1 = j := rfl

lemma ket_apply {ι : Type} [DecidableEq ι] (i j : ι) :
    (ket i : EuclideanSpace ℂ ι) j = if j = i then 1 else 0 := by
  simp [ket, PiLp.single_apply]

lemma act_add {ι : Type} [Fintype ι] (M : Matrix ι ι ℂ) (u v : EuclideanSpace ℂ ι) :
    act M (u + v) = act M u + act M v := by
  apply WithLp.ofLp_injective; funext y; simp [act, Matrix.mulVec_add]

lemma act_smul {ι : Type} [Fintype ι] (M : Matrix ι ι ℂ) (c : ℂ) (u : EuclideanSpace ℂ ι) :
    act M (c • u) = c • act M u := by
  apply WithLp.ofLp_injective; funext y; simp [act, Matrix.mulVec_smul]

lemma act_sum {ι α : Type} [Fintype ι] (M : Matrix ι ι ℂ) (s : Finset α)
    (v : α → EuclideanSpace ℂ ι) :
    act M (∑ a ∈ s, v a) = ∑ a ∈ s, act M (v a) := by
  induction s using Finset.induction_on with
  | empty => apply WithLp.ofLp_injective; funext y; simp [act, Matrix.mulVec_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, act_add, ih, Finset.sum_insert ha]

lemma ofLp_sum {ι α : Type} [Fintype ι] (s : Finset α) (f : α → EuclideanSpace ℂ ι) :
    (∑ a ∈ s, f a).ofLp = ∑ a ∈ s, (f a).ofLp := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih]

lemma act_ket {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (q : ι) :
    act M (ket q) = WithLp.toLp 2 (fun y => M y q) := by
  apply WithLp.ofLp_injective; funext y
  simp only [act, Matrix.mulVec, dotProduct, WithLp.ofLp_toLp, ket_apply]
  rw [Finset.sum_eq_single q]
  · simp
  · intro z _ hz; simp [hz]
  · intro hm; exact absurd (Finset.mem_univ q) hm

lemma matrix_eq_of_act_ket {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (h : ∀ q : ι, act A (ket q) = act B (ket q)) : A = B := by
  ext y q
  have hy := congrArg (fun v : EuclideanSpace ℂ ι => v y) (h q)
  simpa [act_ket] using hy

lemma act_mul {ι : Type} [Fintype ι] (A B : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    act (A * B) v = act A (act B v) := by
  apply WithLp.ofLp_injective; simp [act, Matrix.mulVec_mulVec]

lemma act_permMat {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ι) (q : ι) :
    act (permMat f) (ket q) = ket (f q) := by
  apply WithLp.ofLp_injective; funext y; simp [act_ket, permMat, ket_apply]

lemma permMat_mul {X Y Z : Type} [Fintype Y] [DecidableEq Y] [DecidableEq Z]
    (g : Y → Z) (f : X → Y) :
    permMat g * permMat f = permMat (g ∘ f) := by
  ext z x
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply, Function.comp_apply]
  rw [Finset.sum_eq_single (f x)]
  · simp
  · intro y _ hy; simp [hy]
  · intro hm; exact absurd (Finset.mem_univ _) hm

lemma permMat_id {X : Type} [DecidableEq X] : permMat (id : X → X) = 1 := by
  ext y x; simp [permMat, Matrix.one_apply]

lemma circUnitary_nil {n : ℕ} : circUnitary ([] : List (Instr n)) = 1 := by
  simp [circUnitary, Circuit.unitary]

lemma circUnitary_append {n : ℕ} (c₁ c₂ : List (Instr n)) :
    circUnitary (c₁ ++ c₂) = circUnitary c₂ * circUnitary c₁ := by
  simp [circUnitary, Circuit.unitary, List.map_append, List.reverse_append, List.prod_append]

lemma embedOp_one {k n : ℕ} (w : Fin k ↪ Fin n) :
    embedOp (1 : Matrix (Qubits k) (Qubits k) ℂ) w = 1 := by
  ext y z
  simp only [embedOp, Matrix.of_apply, Matrix.one_apply]
  by_cases hyz : y = z
  · subst hyz; simp
  · rw [if_neg hyz]
    split_ifs with h1 h2
    · exfalso; apply hyz; funext a
      by_cases ha : ∃ i, w i = a
      · rcases ha with ⟨i, rfl⟩; exact congrFun h2 i
      · exact h1 a (fun ⟨i, hi⟩ => ha ⟨i, hi⟩)
    · rfl
    · rfl

lemma embedOp_wire1 {n : ℕ} (M : Matrix Bool Bool ℂ) (i : Fin n) (y z : Qubits n) :
    embedOp (Gate.ofMatrix1 M).mat (wire1 i) y z =
      if ∀ a : Fin n, a ≠ i → y a = z a then M (y i) (z i) else 0 := by
  unfold embedOp Gate.ofMatrix1
  rw [Matrix.of_apply]
  have hiff : (∀ a : Fin n, a ∉ Set.range (wire1 i) → y a = z a) ↔ (∀ a : Fin n, a ≠ i → y a = z a) := by
    constructor
    · intro h a ha; exact h a (by rintro ⟨x, rfl⟩; exact ha rfl)
    · intro h a ha; exact h a (fun heq => ha ⟨0, heq.symm⟩)
  by_cases h : ∀ a : Fin n, a ≠ i → y a = z a
  · rw [if_pos (hiff.mpr h), if_pos h]; rfl
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

lemma embedOp_wire2 {n : ℕ} (M : Matrix (Bool × Bool) (Bool × Bool) ℂ) (i j : Fin n) (hij : i ≠ j)
    (y z : Qubits n) :
    embedOp (Gate.ofMatrix2 M).mat (wire2 i j hij) y z =
      if ∀ a : Fin n, a ≠ i → a ≠ j → y a = z a then M (y i, y j) (z i, z j) else 0 := by
  unfold embedOp Gate.ofMatrix2
  rw [Matrix.of_apply]
  have hiff : (∀ a : Fin n, a ∉ Set.range (wire2 i j hij) → y a = z a) ↔
      (∀ a : Fin n, a ≠ i → a ≠ j → y a = z a) := by
    constructor
    · intro h a hai haj
      apply h a; rintro ⟨b, hb⟩; fin_cases b <;> [exact hai hb.symm; exact haj hb.symm]
    · intro h a ha; exact h a (fun heq => ha ⟨0, heq.symm⟩) (fun heq => ha ⟨1, heq.symm⟩)
  by_cases h : ∀ a : Fin n, a ≠ i → a ≠ j → y a = z a
  · rw [if_pos (hiff.mpr h), if_pos h]; rfl
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

lemma instr_x_unitary {n : ℕ} (i : Fin n) :
    circUnitary [.x i] = permMat (fun q : Qubits n => Function.update q i (!q i)) := by
  ext y z
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  rw [embedOp_wire1]
  simp only [pauliX, permMat, Matrix.of_apply]
  by_cases hy : y = Function.update z i (!z i)
  · subst hy; rw [if_pos rfl, if_pos (fun a ha => by simp [ha])]; cases hzi : z i <;> simp
  · rw [if_neg hy]
    by_cases h1 : ∀ a : Fin n, a ≠ i → y a = z a
    · rw [if_pos h1]
      by_cases h2 : y i = z i
      · rw [if_pos h2]
      · exfalso; apply hy; funext a
        by_cases hai : a = i
        · subst hai; cases hza : z a <;> cases hya : y a <;> simp_all
        · simp [hai, h1 a hai]
    · rw [if_neg h1]

lemma instr_cnot_unitary {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    circUnitary [.cnot i j hij] =
      permMat (fun q : Qubits n => Function.update q j (xor (q j) (q i))) := by
  ext y z
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  rw [embedOp_wire2]
  simp only [cnot, permMat, Matrix.of_apply]
  by_cases hy : y = Function.update z j (xor (z j) (z i))
  · subst hy; rw [if_pos rfl, if_pos (fun a _ haj => by simp [haj])]; simp [hij]
  · rw [if_neg hy]
    by_cases h1 : ∀ a : Fin n, a ≠ i → a ≠ j → y a = z a
    · rw [if_pos h1]
      by_cases h2 : y i = z i ∧ y j = xor (z j) (z i)
      · exfalso; apply hy; funext a
        by_cases haj : a = j
        · subst haj; simpa using h2.2
        · by_cases hai : a = i
          · subst hai; simpa [haj] using h2.1
          · simpa [haj] using h1 a hai haj
      · rw [if_neg h2]
    · rw [if_neg h1]

lemma instr_s_unitary {n : ℕ} (i : Fin n) :
    circUnitary [.s i] = Matrix.diagonal (fun q : Qubits n => if q i then Complex.I else 1) := by
  ext y z
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  rw [embedOp_wire1]
  simp only [phaseS, Matrix.diagonal_apply]
  by_cases hyz : y = z
  · subst hyz; rw [if_pos rfl, if_pos (fun _ _ => rfl), if_pos rfl]
  · rw [if_neg hyz]
    by_cases h1 : ∀ a : Fin n, a ≠ i → y a = z a
    · rw [if_pos h1]
      have hne : y i ≠ z i := by
        intro heq; apply hyz; funext a
        by_cases hai : a = i
        · subst hai; exact heq
        · exact h1 a hai
      rw [if_neg hne]
    · rw [if_neg h1]

lemma instr_t_unitary {n : ℕ} (i : Fin n) :
    circUnitary [.t i] =
      Matrix.diagonal (fun q : Qubits n => if q i then Complex.exp (Complex.I * Real.pi / 4) else 1) := by
  ext y z
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  rw [embedOp_wire1]
  simp only [gateT, Matrix.diagonal_apply]
  by_cases hyz : y = z
  · subst hyz; rw [if_pos rfl, if_pos (fun _ _ => rfl), if_pos rfl]
  · rw [if_neg hyz]
    by_cases h1 : ∀ a : Fin n, a ≠ i → y a = z a
    · rw [if_pos h1]
      have hne : y i ≠ z i := by
        intro heq; apply hyz; funext a
        by_cases hai : a = i
        · subst hai; exact heq
        · exact h1 a hai
      rw [if_neg hne]
    · rw [if_neg h1]

lemma act_diagonal {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) (q : ι) :
    act (Matrix.diagonal d) (ket q) = d q • ket q := by
  apply WithLp.ofLp_injective; funext y
  by_cases hy : y = q <;> simp [act_ket, ket_apply, hy]

lemma act_h_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary [.h i]) (ket q) =
      ((Real.sqrt 2)⁻¹ : ℂ) •
        (ket (Function.update q i false) +
          (if q i then (-1 : ℂ) else 1) • ket (Function.update q i true)) := by
  apply WithLp.ofLp_injective; funext y
  simp only [act_ket, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, ket_apply]
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  rw [embedOp_wire1]
  simp only [hadamard, Matrix.of_apply]
  by_cases hother : ∀ a : Fin n, a ≠ i → y a = q a
  · rw [if_pos hother]
    have hy_false : y = Function.update q i false ↔ y i = false := by
      constructor
      · intro h; simp [h]
      · intro h; funext a; by_cases ha : a = i
        · subst ha; simp [h]
        · simp [ha, hother a ha]
    have hy_true : y = Function.update q i true ↔ y i = true := by
      constructor
      · intro h; simp [h]
      · intro h; funext a; by_cases ha : a = i
        · subst ha; simp [h]
        · simp [ha, hother a ha]
    cases hyi : y i
    · have hf : y = Function.update q i false := hy_false.mpr hyi
      have ht : y ≠ Function.update q i true := fun h => by have := hy_true.mp h; simp_all
      rw [if_pos hf, if_neg ht]; cases hqi : q i <;> simp
    · have hf : y ≠ Function.update q i false := fun h => by have := hy_false.mp h; simp_all
      have ht : y = Function.update q i true := hy_true.mpr hyi
      rw [if_neg hf, if_pos ht]; cases hqi : q i <;> simp
  · rw [if_neg hother]
    have hne_f : y ≠ Function.update q i false := fun h => hother fun a hai => by simp [h, hai]
    have hne_t : y ≠ Function.update q i true := fun h => hother fun a hai => by simp [h, hai]
    rw [if_neg hne_f, if_neg hne_t]; simp

lemma act_cnot_ket {n : ℕ} (i j : Fin n) (hij : i ≠ j) (q : Qubits n) :
    act (circUnitary [.cnot i j hij]) (ket q) =
      ket (Function.update q j (xor (q j) (q i))) := by
  rw [instr_cnot_unitary, act_permMat]

lemma act_s_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary [.s i]) (ket q) = (if q i then Complex.I else 1) • ket q := by
  rw [instr_s_unitary, act_diagonal]

lemma act_t_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary [.t i]) (ket q) =
      (if q i then Complex.exp (Complex.I * Real.pi / 4) else 1) • ket q := by
  rw [instr_t_unitary, act_diagonal]

def tdg {n : ℕ} (i : Fin n) : List (Instr n) := [.s i, .s i, .s i, .t i]

lemma act_tdg_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary (tdg i)) (ket q) =
      (if q i then (-Complex.I) * Complex.exp (Complex.I * Real.pi / 4) else 1) • ket q := by
  have h : tdg i = [.s i] ++ [.s i] ++ [.s i] ++ [.t i] := rfl
  rw [h]; simp only [circUnitary_append, act_mul, act_s_ket, act_t_ket, act_smul, smul_smul]
  cases q i
  · simp
  · simp only [↓reduceIte]
    have hsc : Complex.I * Complex.I * Complex.I * Complex.exp (Complex.I * Real.pi / 4) =
        (-Complex.I) * Complex.exp (Complex.I * Real.pi / 4) := by
      rw [Complex.I_mul_I, neg_one_mul, neg_mul]
    exact congrArg (· • ket q) hsc

lemma omega_sq :
    Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4) = Complex.I := by
  rw [← Complex.exp_add]
  have harg : Complex.I * Real.pi / 4 + Complex.I * Real.pi / 4 = (Real.pi / 2 : ℂ) * Complex.I := by ring
  rw [harg, Complex.exp_pi_div_two_mul_I]

lemma sqrt2_inv_sq : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
  have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  simpa using congrArg (fun r : ℝ => (r : ℂ)) hr

def q3 (a b c : Bool) : Qubits 3 | 0 => a | 1 => b | 2 => c

@[simp] lemma q3_0 (a b c : Bool) : q3 a b c 0 = a := rfl
@[simp] lemma q3_1 (a b c : Bool) : q3 a b c 1 = b := rfl
@[simp] lemma q3_2 (a b c : Bool) : q3 a b c 2 = c := rfl

lemma q3_eq_iff (q : Qubits 3) : q = q3 (q 0) (q 1) (q 2) := by
  ext i; fin_cases i <;> rfl

lemma update_q3_2 (a b c x : Bool) : Function.update (q3 a b c) 2 x = q3 a b x := by
  ext i; fin_cases i <;> rfl

lemma update_q3_1 (a b c x : Bool) : Function.update (q3 a b c) 1 x = q3 a x c := by
  ext i; fin_cases i <;> rfl

def ket3 (a b : Bool) (α β : ℂ) : EuclideanSpace ℂ (Qubits 3) :=
  α • ket (q3 a b false) + β • ket (q3 a b true)

lemma ket3_h2 (a b : Bool) (α β : ℂ) :
    act (circUnitary [.h 2]) (ket3 a b α β) =
      ket3 a b (((Real.sqrt 2)⁻¹ : ℂ) * (α + β)) (((Real.sqrt 2)⁻¹ : ℂ) * (α - β)) := by
  simp only [ket3, act_add, act_smul, act_h_ket, q3_2, update_q3_2, Bool.false_eq_true, ↓reduceIte,
    one_smul, smul_add, smul_smul]
  rw [add_add_add_comm]; congr 1
  · rw [← add_smul]; congr 1; ring
  · rw [← add_smul]; congr 1; ring

lemma ket3_cnot12 (a b : Bool) (α β : ℂ) :
    act (circUnitary [.cnot 1 2 (by decide)]) (ket3 a b α β) =
      if b then ket3 a b β α else ket3 a b α β := by
  simp only [ket3, act_add, act_smul, act_cnot_ket, q3_1, q3_2, update_q3_2]
  cases b <;> simp [add_comm]

lemma ket3_cnot02 (a b : Bool) (α β : ℂ) :
    act (circUnitary [.cnot 0 2 (by decide)]) (ket3 a b α β) =
      if a then ket3 a b β α else ket3 a b α β := by
  simp only [ket3, act_add, act_smul, act_cnot_ket, q3_0, q3_2, update_q3_2]
  cases a <;> simp [add_comm]

lemma ket3_t2 (a b : Bool) (α β : ℂ) :
    act (circUnitary [.t 2]) (ket3 a b α β) =
      ket3 a b α (Complex.exp (Complex.I * Real.pi / 4) * β) := by
  simp only [ket3, act_add, act_smul, act_t_ket, q3_2, Bool.false_eq_true, ↓reduceIte,
    one_smul, smul_smul]
  rw [mul_comm β _]

lemma ket3_tdg2 (a b : Bool) (α β : ℂ) :
    act (circUnitary (tdg 2)) (ket3 a b α β) =
      ket3 a b α ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * β) := by
  simp only [ket3, act_add, act_smul, act_tdg_ket, q3_2, Bool.false_eq_true, ↓reduceIte,
    one_smul, smul_smul]
  rw [mul_comm β _]

def ccx3Mid : List (Instr 3) :=
  ([.h 2, .cnot 1 2 (by decide)] : List (Instr 3)) ++ tdg 2 ++
  ([.cnot 0 2 (by decide), .t 2, .cnot 1 2 (by decide)] : List (Instr 3)) ++ tdg 2 ++
  ([.cnot 0 2 (by decide), .t 2, .h 2] : List (Instr 3))

def ccx3 : List (Instr 3) :=
  ccx3Mid ++ ([.t 1, .cnot 0 1 (by decide), .t 0] : List (Instr 3)) ++ tdg 1 ++
  ([.cnot 0 1 (by decide)] : List (Instr 3))

private lemma omega_mul_omega'_mul (z : ℂ) :
    Complex.exp (Complex.I * Real.pi / 4) * ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * z) = z := by
  calc Complex.exp (Complex.I * Real.pi / 4) * ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * z)
      = (-Complex.I * (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4))) * z := by ring
    _ = (-Complex.I * Complex.I) * z := by rw [omega_sq]
    _ = z := by rw [neg_mul, Complex.I_mul_I, neg_neg, one_mul]

private lemma omega'_mul_omega_mul (z : ℂ) :
    (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * (Complex.exp (Complex.I * Real.pi / 4) * z) = z := by
  calc (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * (Complex.exp (Complex.I * Real.pi / 4) * z)
      = (-Complex.I * (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4))) * z := by ring
    _ = (-Complex.I * Complex.I) * z := by rw [omega_sq]
    _ = z := by rw [neg_mul, Complex.I_mul_I, neg_neg, one_mul]

private lemma omega'_sq_mul (z : ℂ) :
    (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * z) = -Complex.I * z := by
  calc (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * z)
      = ((Complex.I * Complex.I) * (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4))) * z := by ring
    _ = ((-1) * Complex.I) * z := by rw [Complex.I_mul_I, omega_sq]
    _ = -Complex.I * z := by rw [neg_one_mul, neg_mul]

lemma act_ccx3Mid_ket (a b c : Bool) :
    act (circUnitary ccx3Mid) (ket (q3 a b c)) =
      (if a && b then -Complex.I else 1) • ket (q3 a b (xor c (a && b))) := by
  set s : ℂ := ((Real.sqrt 2)⁻¹ : ℂ)
  have hs2 : s * s = (2 : ℂ)⁻¹ := sqrt2_inv_sq
  have hω2 : ∀ z : ℂ, Complex.exp (Complex.I * Real.pi / 4) * (Complex.exp (Complex.I * Real.pi / 4) * z) = Complex.I * z :=
    fun z => by rw [← mul_assoc, omega_sq]
  have hωω' := omega_mul_omega'_mul
  have hω'ω := omega'_mul_omega_mul
  have hω'2 := omega'_sq_mul
  set α₀ : ℂ := if c then 0 else 1
  set β₀ : ℂ := if c then 1 else 0
  have h1_std : s * (s * (α₀ + β₀) + s * (α₀ - β₀)) = α₀ := by
    calc s * (s * (α₀ + β₀) + s * (α₀ - β₀)) = (s * s) * (2 * α₀) := by ring
      _ = (2 : ℂ)⁻¹ * (2 * α₀) := by rw [hs2]
      _ = α₀ := by ring
  have h2_std : s * (s * (α₀ + β₀) - s * (α₀ - β₀)) = β₀ := by
    calc s * (s * (α₀ + β₀) - s * (α₀ - β₀)) = (s * s) * (2 * β₀) := by ring
      _ = (2 : ℂ)⁻¹ * (2 * β₀) := by rw [hs2]
      _ = β₀ := by ring
  have hsplit : ccx3Mid =
      ([.h 2] : List (Instr 3)) ++ [.cnot 1 2 (by decide)] ++ tdg 2 ++ [.cnot 0 2 (by decide)] ++
      [.t 2] ++ [.cnot 1 2 (by decide)] ++ tdg 2 ++ [.cnot 0 2 (by decide)] ++
      [.t 2] ++ [.h 2] := by unfold ccx3Mid; simp only [List.cons_append, List.nil_append, List.append_assoc]
  have hket : ket (q3 a b c) = ket3 a b α₀ β₀ := by cases c <;> simp [ket3, α₀, β₀]
  rw [hsplit, hket]; simp only [circUnitary_append, act_mul]
  change act (circUnitary [.h 2]) (act (circUnitary [.t 2]) (act (circUnitary [.cnot 0 2 (by decide)])
    (act (circUnitary (tdg 2)) (act (circUnitary [.cnot 1 2 (by decide)]) (act (circUnitary [.t 2])
      (act (circUnitary [.cnot 0 2 (by decide)]) (act (circUnitary (tdg 2))
        (act (circUnitary [.cnot 1 2 (by decide)]) (act (circUnitary [.h 2])
          (ket3 a b α₀ β₀)))))))))) = _
  rw [ket3_h2, ket3_cnot12]
  cases b
  · rw [if_neg Bool.false_ne_true, ket3_tdg2, ket3_cnot02]
    cases a
    · rw [if_neg Bool.false_ne_true, ket3_t2, hωω', ket3_cnot12, if_neg Bool.false_ne_true,
        ket3_tdg2, ket3_cnot02, if_neg Bool.false_ne_true, ket3_t2, hωω', ket3_h2]
      change ket3 false false (s * (s * (α₀ + β₀) + s * (α₀ - β₀))) (s * (s * (α₀ + β₀) - s * (α₀ - β₀))) = _
      rw [h1_std, h2_std, ← hket]; simp
    · rw [if_pos rfl, ket3_t2, ket3_cnot12, if_neg Bool.false_ne_true, ket3_tdg2, hω'ω,
        ket3_cnot02, if_pos rfl, ket3_t2, hωω', ket3_h2]
      change ket3 true false (s * (s * (α₀ + β₀) + s * (α₀ - β₀))) (s * (s * (α₀ + β₀) - s * (α₀ - β₀))) = _
      rw [h1_std, h2_std, ← hket]; simp
  · rw [if_pos rfl, ket3_tdg2, ket3_cnot02]
    cases a
    · rw [if_neg Bool.false_ne_true, ket3_t2, hωω', ket3_cnot12, if_pos rfl, ket3_tdg2,
        ket3_cnot02, if_neg Bool.false_ne_true, ket3_t2, hωω', ket3_h2]
      change ket3 false true (s * (s * (α₀ + β₀) + s * (α₀ - β₀))) (s * (s * (α₀ + β₀) - s * (α₀ - β₀))) = _
      rw [h1_std, h2_std, ← hket]; simp
    · rw [if_pos rfl, ket3_t2, ket3_cnot12, if_pos rfl, ket3_tdg2, hω'2, ket3_cnot02,
        if_pos rfl, ket3_t2, hω2, ket3_h2]
      have h1 : s * (-Complex.I * (s * (α₀ + β₀)) + Complex.I * (s * (α₀ - β₀))) = -Complex.I * β₀ := by
        calc s * (-Complex.I * (s * (α₀ + β₀)) + Complex.I * (s * (α₀ - β₀)))
            = (s * s) * (-2 * Complex.I * β₀) := by ring
          _ = (2 : ℂ)⁻¹ * (-2 * Complex.I * β₀) := by rw [hs2]
          _ = -Complex.I * β₀ := by ring
      have h2 : s * (-Complex.I * (s * (α₀ + β₀)) - Complex.I * (s * (α₀ - β₀))) = -Complex.I * α₀ := by
        calc s * (-Complex.I * (s * (α₀ + β₀)) - Complex.I * (s * (α₀ - β₀)))
            = (s * s) * (-2 * Complex.I * α₀) := by ring
          _ = (2 : ℂ)⁻¹ * (-2 * Complex.I * α₀) := by rw [hs2]
          _ = -Complex.I * α₀ := by ring
      change ket3 true true (s * (-Complex.I * (s * (α₀ + β₀)) + Complex.I * (s * (α₀ - β₀))))
        (s * (-Complex.I * (s * (α₀ + β₀)) - Complex.I * (s * (α₀ - β₀)))) = _
      rw [h1, h2]; cases c <;> simp [ket3, α₀, β₀]

lemma act_ccx3_ket (q : Qubits 3) :
    act (circUnitary ccx3) (ket q) =
      ket (Function.update q 2 (xor (q 2) (q 0 && q 1))) := by
  rw [q3_eq_iff q]
  change act (circUnitary ccx3) (ket (q3 (q 0) (q 1) (q 2))) =
      ket (Function.update (q3 (q 0) (q 1) (q 2)) 2 (xor (q 2) (q 0 && q 1)))
  rw [update_q3_2]
  have hsplit : ccx3 =
      ccx3Mid ++ ([.t 1] : List (Instr 3)) ++ [.cnot 0 1 (by decide)] ++ [.t 0] ++ tdg 1 ++ [.cnot 0 1 (by decide)] := by
    unfold ccx3; simp only [List.cons_append, List.nil_append, List.append_assoc]
  rw [hsplit]; simp only [circUnitary_append, act_mul, act_ccx3Mid_ket]
  change act (circUnitary [.cnot 0 1 (by decide)]) (act (circUnitary (tdg 1))
    (act (circUnitary [.t 0]) (act (circUnitary [.cnot 0 1 (by decide)])
      (act (circUnitary [.t 1]) ((if q 0 && q 1 then -Complex.I else 1) •
        ket (q3 (q 0) (q 1) (xor (q 2) (q 0 && q 1)))))))) = _
  have hωω1 : Complex.exp (Complex.I * Real.pi / 4) * (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) = 1 := by
    simpa using omega_mul_omega'_mul 1
  have hω1ω : (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * Complex.exp (Complex.I * Real.pi / 4) = 1 := by
    simpa using omega'_mul_omega_mul 1
  cases h0 : q 0 <;> cases h1 : q 1
  · simp only [act_t_ket, act_cnot_ket, act_tdg_ket, q3_0, q3_1,
      update_q3_1, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.xor_false, one_smul]
  · simp only [act_smul, act_t_ket, act_cnot_ket, act_tdg_ket, q3_0, q3_1,
      update_q3_1, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.xor_false, one_smul, smul_smul]
    rw [hωω1, one_smul]
  · simp only [act_smul, act_t_ket, act_cnot_ket, act_tdg_ket, q3_0, q3_1,
      update_q3_1, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Bool.xor_false, Bool.xor_true,
      Bool.not_false, Bool.not_true, one_smul, smul_smul]
    rw [hωω1, one_smul]
  · simp only [act_smul, act_t_ket, act_cnot_ket, act_tdg_ket, q3_0, q3_1,
      update_q3_1, Bool.true_and, ↓reduceIte, Bool.xor_true, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, smul_smul, mul_one]
    rw [hω1ω, one_smul]

lemma circUnitary_ccx3 :
    circUnitary ccx3 =
      permMat (fun q : Qubits 3 => Function.update q 2 (xor (q 2) (q 0 && q 1))) := by
  apply matrix_eq_of_act_ket; intro q; rw [act_ccx3_ket, act_permMat]

lemma embedOp_mul {k n : ℕ} (A B : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp (A * B) w = embedOp A w * embedOp B w := by
  ext y z
  simp only [embedOp, Matrix.of_apply, Matrix.mul_apply]
  by_cases hyz : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos hyz]
    let agree (u : Qubits n) : Prop := ∀ a : Fin n, a ∉ Set.range w → y a = u a
    let mkU (v : Qubits k) : Qubits n := fun a => if h : ∃ i, w i = a then v h.choose else y a
    have hmkU_w : ∀ v i, mkU v (w i) = v i := by
      intro v i; have hex : ∃ j, w j = w i := ⟨i, rfl⟩
      simp only [mkU, dif_pos hex]; congr 1; exact w.injective hex.choose_spec
    have hmkU_off : ∀ v, agree (mkU v) := by
      intro v a ha; have hneg : ¬ ∃ i, w i = a := by simpa [Set.mem_range] using ha
      simp only [mkU, dif_neg hneg]
    have hmkU_id : ∀ u, agree u → mkU (fun i => u (w i)) = u := by
      intro u hu; funext a
      by_cases hex : ∃ i, w i = a
      · rcases hex with ⟨i, rfl⟩; exact hmkU_w (fun i => u (w i)) i
      · simp only [mkU, dif_neg hex]; exact hu a (fun ⟨i, hi⟩ => hex ⟨i, hi⟩)
    have hsum1 : (∑ u : Qubits n,
          (if agree u then A (y ∘ w) (u ∘ w) else 0) *
          (if ∀ a, a ∉ Set.range w → u a = z a then B (u ∘ w) (z ∘ w) else 0)) =
        ∑ u ∈ Finset.univ.filter agree, A (y ∘ w) (u ∘ w) * B (u ∘ w) (z ∘ w) := by
      have hrew : (∑ u : Qubits n,
            (if agree u then A (y ∘ w) (u ∘ w) else 0) *
            (if ∀ a, a ∉ Set.range w → u a = z a then B (u ∘ w) (z ∘ w) else 0)) =
          ∑ u : Qubits n, if agree u then A (y ∘ w) (u ∘ w) * B (u ∘ w) (z ∘ w) else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hua : agree u
        · have huz : ∀ a, a ∉ Set.range w → u a = z a := fun a ha => (hua a ha).symm.trans (hyz a ha)
          rw [if_pos hua, if_pos huz, if_pos hua]
        · rw [if_neg hua, zero_mul, if_neg hua]
      rw [hrew, ← Finset.sum_filter]
    rw [hsum1]
    refine Finset.sum_nbij' mkU (fun (u : Qubits n) (i : Fin k) => u (w i)) ?_ ?_ ?_ ?_ ?_
    · intro v _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmkU_off v⟩
    · intro u _; exact Finset.mem_univ _
    · intro v _; funext i; exact hmkU_w v i
    · intro u hu; exact hmkU_id u (Finset.mem_filter.mp hu).2
    · intro v _; have hcomp : mkU v ∘ w = v := by funext i; exact hmkU_w v i
      rw [hcomp]
  · rw [if_neg hyz]; symm
    refine Finset.sum_eq_zero fun u _ => ?_
    split_ifs with h1 h2
    · exfalso; exact hyz fun a ha => (h1 a ha).trans (h2 a ha)
    · simp
    · simp
    · simp

lemma embedOp_trans {k m n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ)
    (w : Fin k ↪ Fin m) (e : Fin m ↪ Fin n) :
    embedOp (embedOp M w) e = embedOp M (w.trans e) := by
  ext y z; simp only [embedOp, Matrix.of_apply]
  have hiff : ((∀ a : Fin n, a ∉ Set.range e → y a = z a) ∧
      (∀ b : Fin m, b ∉ Set.range w → y (e b) = z (e b))) ↔
      (∀ a : Fin n, a ∉ Set.range (w.trans e) → y a = z a) := by
    constructor
    · rintro ⟨h1, h2⟩ a ha
      by_cases hae : a ∈ Set.range e
      · rcases hae with ⟨b, rfl⟩; exact h2 b fun ⟨i, hi⟩ => ha ⟨i, by simp [hi]⟩
      · exact h1 a hae
    · intro h
      refine ⟨fun a ha => h a fun ⟨i, hi⟩ => ha ⟨w i, by simpa using hi⟩, ?_⟩
      intro b hb; apply h (e b); rintro ⟨i, hi⟩; exact hb ⟨i, e.injective hi⟩
  have hc1 : (y ∘ e) ∘ w = y ∘ ⇑(w.trans e) := rfl
  have hc2 : (z ∘ e) ∘ w = z ∘ ⇑(w.trans e) := rfl
  by_cases h1 : ∀ a : Fin n, a ∉ Set.range e → y a = z a
  · by_cases h2 : ∀ b : Fin m, b ∉ Set.range w → (y ∘ e) b = (z ∘ e) b
    · rw [if_pos h1, if_pos h2, if_pos (hiff.mp ⟨h1, h2⟩), hc1, hc2]
    · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 (hiff.mpr h).2)]
  · rw [if_neg h1, if_neg (fun h => h1 (hiff.mpr h).1)]

lemma instrApp_mapInstr {m n : ℕ} (e : Fin m ↪ Fin n) (ins : Instr m) :
    embedOp (instrApp (mapInstr e ins)).gate.mat (instrApp (mapInstr e ins)).wires =
      embedOp (instrApp ins).gate.mat ((instrApp ins).wires.trans e) := by
  cases ins with
  | h i | s i | t i | x i => simp only [mapInstr, instrApp]; congr 1
  | cnot i j hij => simp only [mapInstr, instrApp]; congr 1; ext a; fin_cases a <;> rfl

lemma circUnitary_mapCirc {m n : ℕ} (e : Fin m ↪ Fin n) (c : List (Instr m)) :
    circUnitary (mapCirc e c) = embedOp (circUnitary c) e := by
  induction c with
  | nil => simp [mapCirc, circUnitary_nil, embedOp_one]
  | cons g c ih =>
    have hc1 : mapCirc e (g :: c) = [mapInstr e g] ++ mapCirc e c := rfl
    have hc2 : g :: c = [g] ++ c := rfl
    rw [hc1, hc2, circUnitary_append, circUnitary_append, ih, embedOp_mul]
    congr 1
    simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one]
    rw [instrApp_mapInstr, ← embedOp_trans]

def wire3 {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : Fin 3 ↪ Fin n :=
  ⟨![i, j, k], fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩

@[simp] lemma wire3_0 {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    wire3 i j k hij hik hjk 0 = i := rfl
@[simp] lemma wire3_1 {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    wire3 i j k hij hik hjk 1 = j := rfl
@[simp] lemma wire3_2 {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    wire3 i j k hij hik hjk 2 = k := rfl

lemma embedOp_wire3_ccx {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    embedOp (permMat (fun q : Qubits 3 => Function.update q 2 (xor (q 2) (q 0 && q 1))))
        (wire3 i j k hij hik hjk) =
      permMat (fun q : Qubits n => Function.update q k (xor (q k) (q i && q j))) := by
  let e := wire3 i j k hij hik hjk
  ext y z; simp only [embedOp, permMat, Matrix.of_apply]
  by_cases hy : y = Function.update z k (xor (z k) (z i && z j))
  · subst hy; rw [if_pos rfl, if_pos]
    · rw [if_pos]; ext a; fin_cases a <;> simp [hik, hjk]
    · intro a ha; have hak : a ≠ k := fun heq => ha ⟨2, by simp [heq]⟩; simp [hak]
  · rw [if_neg hy]
    by_cases h1 : ∀ a : Fin n, a ∉ Set.range e → y a = z a
    · rw [if_pos h1]
      by_cases h2 : y ∘ e = Function.update (z ∘ e) 2 (xor ((z ∘ e) 2) ((z ∘ e) 0 && (z ∘ e) 1))
      · exfalso; apply hy; funext a
        by_cases hak : a = k
        · subst hak; simpa [e] using congrFun h2 2
        · by_cases hai : a = i
          · subst hai; simpa [e, hak] using congrFun h2 0
          · by_cases haj : a = j
            · subst haj; simpa [e, hak] using congrFun h2 1
            · have ha_range : a ∉ Set.range e := by
                rintro ⟨b, hb⟩; fin_cases b
                · exact hai (by simpa [e] using hb.symm)
                · exact haj (by simpa [e] using hb.symm)
                · exact hak (by simpa [e] using hb.symm)
              simpa [hak] using h1 a ha_range
      · rw [if_neg h2]
    · rw [if_neg h1]

inductive RevGate (n : ℕ) where
  | x (i : Fin n)
  | cnot (i j : Fin n) (hij : i ≠ j)
  | ccx (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)

def RevGate.eval {n : ℕ} : RevGate n → Qubits n → Qubits n
  | .x i, q => Function.update q i (!q i)
  | .cnot i j _, q => Function.update q j (xor (q j) (q i))
  | .ccx i j k _ _ _, q => Function.update q k (xor (q k) (q i && q j))

@[simp] lemma eval_x {n : ℕ} (i : Fin n) (q : Qubits n) :
    (RevGate.x i).eval q = Function.update q i (!q i) := rfl
@[simp] lemma eval_cnot {n : ℕ} (i j : Fin n) (hij : i ≠ j) (q : Qubits n) :
    (RevGate.cnot i j hij).eval q = Function.update q j (xor (q j) (q i)) := rfl
@[simp] lemma eval_ccx {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (q : Qubits n) :
    (RevGate.ccx i j k hij hik hjk).eval q = Function.update q k (xor (q k) (q i && q j)) := rfl

lemma RevGate.eval_involutive {n : ℕ} (g : RevGate n) (q : Qubits n) :
    g.eval (g.eval q) = q := by
  cases g with
  | x i => funext a; by_cases ha : a = i <;> simp [ha]
  | cnot i j hij => funext a; by_cases ha : a = j <;> simp [ha, hij]
  | ccx i j k hij hik hjk => funext a; by_cases ha : a = k <;> simp [ha, hik, hjk]

def evalRev {n : ℕ} (gs : List (RevGate n)) (q : Qubits n) : Qubits n :=
  gs.foldl (fun s g => g.eval s) q

@[simp] lemma evalRev_nil {n : ℕ} (q : Qubits n) : evalRev [] q = q := rfl
@[simp] lemma evalRev_cons {n : ℕ} (g : RevGate n) (gs : List (RevGate n)) (q : Qubits n) :
    evalRev (g :: gs) q = evalRev gs (g.eval q) := rfl
@[simp] lemma evalRev_append {n : ℕ} (gs₁ gs₂ : List (RevGate n)) (q : Qubits n) :
    evalRev (gs₁ ++ gs₂) q = evalRev gs₂ (evalRev gs₁ q) := by
  simp [evalRev, List.foldl_append]

lemma evalRev_reverse {n : ℕ} (gs : List (RevGate n)) (q : Qubits n) :
    evalRev gs.reverse (evalRev gs q) = q := by
  induction gs generalizing q with
  | nil => rfl
  | cons g gs ih =>
    rw [List.reverse_cons, evalRev_cons, evalRev_append, ih, evalRev_cons, evalRev_nil,
      RevGate.eval_involutive]

def RevGate.compile {n : ℕ} : RevGate n → List (Instr n)
  | .x i => [.x i]
  | .cnot i j hij => [.cnot i j hij]
  | .ccx i j k hij hik hjk => mapCirc (wire3 i j k hij hik hjk) ccx3

def compileRev {n : ℕ} (gs : List (RevGate n)) : List (Instr n) :=
  gs.flatMap RevGate.compile

lemma compileRev_append {n : ℕ} (gs₁ gs₂ : List (RevGate n)) :
    compileRev (gs₁ ++ gs₂) = compileRev gs₁ ++ compileRev gs₂ := by
  simp [compileRev, List.flatMap_append]

lemma circUnitary_compile {n : ℕ} (g : RevGate n) :
    circUnitary g.compile = permMat g.eval := by
  cases g with
  | x i => exact instr_x_unitary i
  | cnot i j hij => exact instr_cnot_unitary i j hij
  | ccx i j k hij hik hjk =>
    dsimp [RevGate.compile, RevGate.eval]
    rw [circUnitary_mapCirc, circUnitary_ccx3, embedOp_wire3_ccx]; rfl

lemma circUnitary_compileRev {n : ℕ} (gs : List (RevGate n)) :
    circUnitary (compileRev gs) = permMat (evalRev gs) := by
  induction gs with
  | nil =>
    ext y z; by_cases h : y = z <;> simp [compileRev, evalRev, circUnitary_nil, permMat, h]
  | cons g gs ih =>
    have hcons : g :: gs = [g] ++ gs := rfl
    rw [hcons, compileRev_append, circUnitary_append, ih]
    have hg : compileRev [g] = g.compile := List.append_nil _
    rw [hg, circUnitary_compile, permMat_mul]; rfl

lemma ccx3_length : ccx3.length = 24 := by decide

lemma compileRev_length_le {n : ℕ} (gs : List (RevGate n)) :
    (compileRev gs).length ≤ 24 * gs.length := by
  induction gs with
  | nil => simp [compileRev]
  | cons g gs ih =>
    have hg : g.compile.length ≤ 24 := by
      cases g with
      | x i => simp [RevGate.compile]
      | cnot i j hij => simp [RevGate.compile]
      | ccx i j k hij hik hjk =>
        change (mapCirc (wire3 i j k hij hik hjk) ccx3).length ≤ 24
        change (ccx3.map (mapInstr (wire3 i j k hij hik hjk))).length ≤ 24
        rw [List.length_map, ccx3_length]
    simp only [compileRev, List.flatMap_cons, List.length_append, List.length_cons]
    have ih' : (compileRev gs).length ≤ 24 * gs.length := ih
    unfold compileRev at ih'
    omega

lemma implements_of_act_ket_perm {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
    (U : Matrix (Qubits n) (Qubits n) ℂ) (cin : X → Qubits n) (cout : Y → Qubits n)
    (f : X → Y) (h : ∀ x : X, act U (ket (cin x)) = ket (cout (f x))) (ε : ℝ) (hε : 0 ≤ ε) :
    Implements U cin cout (permMat f) ε := by
  intro ψ
  have hembed_in : embedVec cin ψ = ∑ x : X, ψ x • ket (cin x) := by
    apply WithLp.ofLp_injective; funext q; rw [ofLp_sum, Finset.sum_apply]
    simp only [embedVec, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul, ket_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : cin x = q <;> simp [hx, Ne.symm]
  have hembed_out : embedVec cout (WithLp.toLp 2 ((permMat f).mulVec (WithLp.ofLp ψ))) =
      ∑ x : X, ψ x • ket (cout (f x)) := by
    apply WithLp.ofLp_injective; funext q; rw [ofLp_sum, Finset.sum_apply]
    simp only [embedVec, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul, ket_apply,
      Matrix.mulVec, dotProduct, permMat, Matrix.of_apply]
    calc (∑ y : Y, if cout y = q then ∑ x : X, (if y = f x then (1 : ℂ) else 0) * ψ x else 0)
        = ∑ y : Y, ∑ x : X, (if cout y = q then if y = f x then ψ x else 0 else 0) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            split_ifs with hy
            · refine Finset.sum_congr rfl fun x _ => ?_; split_ifs <;> simp
            · simp
      _ = ∑ x : X, ∑ y : Y, (if y = f x then if cout y = q then ψ x else 0 else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            by_cases h1 : cout y = q <;> by_cases h2 : y = f x <;> simp [h1, h2]
      _ = ∑ x : X, if cout (f x) = q then ψ x else 0 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_eq_single (f x)]
            · simp
            · intro y _ hy; simp [hy]
            · intro hm; exact absurd (Finset.mem_univ (f x)) hm
      _ = ∑ x : X, ψ x * (if q = cout (f x) then 1 else 0) := by
            refine Finset.sum_congr rfl fun x _ => by
              by_cases hq : q = cout (f x) <;> simp [hq, eq_comm]
  have hact : act U (embedVec cin ψ) =
      embedVec cout (WithLp.toLp 2 ((permMat f).mulVec (WithLp.ofLp ψ))) := by
    rw [hembed_in, hembed_out, act_sum]
    refine Finset.sum_congr rfl fun x _ => ?_; rw [act_smul, h x]
  rw [hact, sub_self, norm_zero]
  exact mul_nonneg hε (norm_nonneg ψ)

/-! ### Part 2: `safeX`, `safeCnot`, `safeCcx`, `revLoop`, `gateAvoids`, Bennett, and `RawRev` -/

def safeX (W a : ℕ) : List (RevGate W) :=
  if h : a < W then [.x ⟨a, h⟩] else []

def safeCnot (W a b : ℕ) : List (RevGate W) :=
  if h : a < W ∧ b < W ∧ a ≠ b then
    [.cnot ⟨a, h.1⟩ ⟨b, h.2.1⟩ (by simpa [Fin.ext_iff] using h.2.2)]
  else []

def safeCcx (W a b c : ℕ) : List (RevGate W) :=
  if h : a < W ∧ b < W ∧ c < W ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c then
    [.ccx ⟨a, h.1⟩ ⟨b, h.2.1⟩ ⟨c, h.2.2.1⟩
      (by simpa [Fin.ext_iff] using h.2.2.2.1)
      (by simpa [Fin.ext_iff] using h.2.2.2.2.1)
      (by simpa [Fin.ext_iff] using h.2.2.2.2.2)]
  else []

lemma safeX_length (W a : ℕ) : (safeX W a).length ≤ 1 := by
  unfold safeX; split_ifs <;> simp

lemma safeCnot_length (W a b : ℕ) : (safeCnot W a b).length ≤ 1 := by
  unfold safeCnot; split_ifs <;> simp

lemma safeCcx_length (W a b c : ℕ) : (safeCcx W a b c).length ≤ 1 := by
  unfold safeCcx; split_ifs <;> simp

lemma evalRev_safeX {W a : ℕ} (ha : a < W) (q : Qubits W) :
    evalRev (safeX W a) q = Function.update q ⟨a, ha⟩ (!q ⟨a, ha⟩) := by
  simp [safeX, ha]

lemma evalRev_safeCnot {W a b : ℕ} (ha : a < W) (hb : b < W) (hab : a ≠ b) (q : Qubits W) :
    evalRev (safeCnot W a b) q = Function.update q ⟨b, hb⟩ (xor (q ⟨b, hb⟩) (q ⟨a, ha⟩)) := by
  simp [safeCnot, ha, hb, hab]

lemma evalRev_safeCcx {W a b c : ℕ} (ha : a < W) (hb : b < W) (hc : c < W)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (q : Qubits W) :
    evalRev (safeCcx W a b c) q =
      Function.update q ⟨c, hc⟩ (xor (q ⟨c, hc⟩) (q ⟨a, ha⟩ && q ⟨b, hb⟩)) := by
  simp [safeCcx, ha, hb, hc, hab, hac, hbc]

def gateAvoids {n : ℕ} (P : Fin n → Prop) : RevGate n → Prop
  | .x i => ¬ P i
  | .cnot c t _ => ¬ P c ∧ ¬ P t
  | .ccx a b t _ _ _ => ¬ P a ∧ ¬ P b ∧ ¬ P t

lemma safeX_avoid {W a : ℕ} (P : Fin W → Prop) (ha : ∀ h : a < W, ¬ P ⟨a, h⟩) :
    ∀ g ∈ safeX W a, gateAvoids P g := by
  unfold safeX; split_ifs with h
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg; exact ha h
  · intro g hg; simp at hg

lemma safeCnot_avoid {W a b : ℕ} (P : Fin W → Prop)
    (ha : ∀ h : a < W, ¬ P ⟨a, h⟩) (hb : ∀ h : b < W, ¬ P ⟨b, h⟩) :
    ∀ g ∈ safeCnot W a b, gateAvoids P g := by
  unfold safeCnot; split_ifs with h
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg; exact ⟨ha h.1, hb h.2.1⟩
  · intro g hg; simp at hg

lemma safeCcx_avoid {W a b c : ℕ} (P : Fin W → Prop)
    (ha : ∀ h : a < W, ¬ P ⟨a, h⟩) (hb : ∀ h : b < W, ¬ P ⟨b, h⟩) (hc : ∀ h : c < W, ¬ P ⟨c, h⟩) :
    ∀ g ∈ safeCcx W a b c, gateAvoids P g := by
  unfold safeCcx; split_ifs with h
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg; exact ⟨ha h.1, hb h.2.1, hc h.2.2.1⟩
  · intro g hg; simp at hg

lemma evalRev_gate_update_comm {n : ℕ} (P : Fin n → Prop) (g : RevGate n) (hg : gateAvoids P g)
    (q₁ q₂ : Qubits n) (hagree : ∀ z, ¬ P z → q₁ z = q₂ z) :
    (∀ z, ¬ P z → g.eval q₁ z = g.eval q₂ z) ∧ (∀ z, P z → g.eval q₂ z = q₂ z) := by
  cases g with
  | x i =>
    have hi : ¬ P i := hg
    constructor
    · intro z hz
      by_cases hzi : z = i
      · subst hzi; simp [hagree z hz]
      · simp [hzi, hagree z hz]
    · intro z hz
      have hne : z ≠ i := fun h => hi (h ▸ hz)
      simp [hne]
  | cnot c t hct =>
    have hc : ¬ P c := hg.1; have ht : ¬ P t := hg.2
    constructor
    · intro z hz
      by_cases hzt : z = t
      · rw [hzt, eval_cnot, eval_cnot, Function.update_self, Function.update_self, hagree c hc, hagree t ht]
      · simp [hzt, hagree z hz]
    · intro z hz
      have hne : z ≠ t := fun h => ht (h ▸ hz)
      simp [hne]
  | ccx a b t hab hat hbt =>
    have ha : ¬ P a := hg.1; have hb : ¬ P b := hg.2.1; have ht : ¬ P t := hg.2.2
    constructor
    · intro z hz
      by_cases hzt : z = t
      · rw [hzt, eval_ccx, eval_ccx, Function.update_self, Function.update_self,
          hagree a ha, hagree b hb, hagree t ht]
      · simp [hzt, hagree z hz]
    · intro z hz
      have hne : z ≠ t := fun h => ht (h ▸ hz)
      simp [hne]

lemma evalRev_list_update_comm {n : ℕ} (P : Fin n → Prop) (c : List (RevGate n))
    (hc : ∀ g ∈ c, gateAvoids P g) (q₁ q₂ : Qubits n)
    (hagree : ∀ z, ¬ P z → q₁ z = q₂ z) :
    (∀ z, ¬ P z → evalRev c q₁ z = evalRev c q₂ z) ∧
      (∀ z, P z → evalRev c q₂ z = q₂ z) := by
  induction c generalizing q₁ q₂ with
  | nil => exact ⟨hagree, fun _ _ => rfl⟩
  | cons g gs ih =>
    have hg : gateAvoids P g := hc g (by simp)
    have hgs : ∀ g' ∈ gs, gateAvoids P g' := fun g' hg' => hc g' (by simp [hg'])
    have hstep := evalRev_gate_update_comm P g hg q₁ q₂ hagree
    have ih' := ih hgs (g.eval q₁) (g.eval q₂) hstep.1
    refine ⟨ih'.1, fun z hz => ?_⟩
    rw [evalRev_cons, ih'.2 z hz, hstep.2 z hz]

lemma evalRev_avoid_eq {n : ℕ} (P : Fin n → Prop) (c : List (RevGate n))
    (hc : ∀ g ∈ c, gateAvoids P g) (q : Qubits n) (z : Fin n) (hz : P z) :
    evalRev c q z = q z :=
  (evalRev_list_update_comm P c hc q q (fun _ _ => rfl)).2 z hz

def revLoop {W : ℕ} (k : ℕ) (f : ℕ → List (RevGate W)) : List (RevGate W) :=
  (List.range k).flatMap f

lemma revLoop_zero {W : ℕ} (f : ℕ → List (RevGate W)) : revLoop 0 f = [] := rfl

lemma revLoop_succ {W : ℕ} (k : ℕ) (f : ℕ → List (RevGate W)) :
    revLoop (k + 1) f = revLoop k f ++ f k := by
  simp [revLoop, List.range_succ, List.flatMap_append]

lemma revLoop_length_le {W : ℕ} (k B : ℕ) (f : ℕ → List (RevGate W))
    (hf : ∀ j < k, (f j).length ≤ B) :
    (revLoop k f).length ≤ k * B := by
  induction k with
  | zero => simp [revLoop]
  | succ k ih =>
    rw [revLoop_succ, List.length_append, Nat.succ_mul]
    have h1 := ih (fun j hj => hf j (by omega))
    have h2 := hf k (Nat.lt_succ_self k)
    omega

lemma revLoop_avoid {W : ℕ} (P : Fin W → Prop) (k : ℕ) (f : ℕ → List (RevGate W))
    (hf : ∀ j < k, ∀ g ∈ f j, gateAvoids P g) :
    ∀ g ∈ revLoop k f, gateAvoids P g := by
  intro g hg
  simp only [revLoop, List.mem_flatMap, List.mem_range] at hg
  rcases hg with ⟨j, hj, hgj⟩
  exact hf j hj g hgj

def cnotCopy (W : ℕ) (src dst : ℕ → ℕ) (k : ℕ) : List (RevGate W) :=
  revLoop k (fun j => safeCnot W (src j) (dst j))

lemma cnotCopy_length_le (W : ℕ) (src dst : ℕ → ℕ) (k : ℕ) :
    (cnotCopy W src dst k).length ≤ k := by
  dsimp [cnotCopy]
  simpa using revLoop_length_le k 1 (fun j => safeCnot W (src j) (dst j)) (fun j _ => safeCnot_length W _ _)

lemma cnotCopy_avoid (W : ℕ) (P : Fin W → Prop) (src dst : ℕ → ℕ) (k : ℕ)
    (hs : ∀ j < k, ∀ h : src j < W, ¬ P ⟨src j, h⟩)
    (hd : ∀ j < k, ∀ h : dst j < W, ¬ P ⟨dst j, h⟩) :
    ∀ g ∈ cnotCopy W src dst k, gateAvoids P g :=
  revLoop_avoid P k _ (fun j hj => safeCnot_avoid P (hs j hj) (hd j hj))

lemma cnotCopy_spec (W : ℕ) (src dst : ℕ → ℕ) (k : ℕ)
    (hs_lt : ∀ j < k, src j < W) (hd_lt : ∀ j < k, dst j < W)
    (hsd : ∀ i < k, ∀ j < k, src i ≠ dst j)
    (hd_inj : ∀ i < k, ∀ j < k, dst i = dst j → i = j) (q : Qubits W) :
    let q' := evalRev (cnotCopy W src dst k) q
    (∀ z : Fin W, (∀ j < k, z.val ≠ dst j) → q' z = q z) ∧
      (∀ j (hj : j < k), q' ⟨dst j, hd_lt j hj⟩ = xor (q ⟨dst j, hd_lt j hj⟩) (q ⟨src j, hs_lt j hj⟩)) := by
  induction k with
  | zero =>
    refine ⟨fun _ _ => rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ m ih =>
    have ih' := ih (fun j hj => hs_lt j (by omega)) (fun j hj => hd_lt j (by omega))
      (fun i hi j hj => hsd i (by omega) j (by omega))
      (fun i hi j hj => hd_inj i (by omega) j (by omega))
    set q₁ := evalRev (cnotCopy W src dst m) q
    have hq' : evalRev (cnotCopy W src dst (m + 1)) q =
        evalRev (safeCnot W (src m) (dst m)) q₁ := by
      simp [cnotCopy, revLoop_succ, q₁]
    rw [hq', evalRev_safeCnot (hs_lt m (Nat.lt_succ_self m)) (hd_lt m (Nat.lt_succ_self m))
      (hsd m (Nat.lt_succ_self m) m (Nat.lt_succ_self m))]
    have hsrc_m : q₁ ⟨src m, hs_lt m (Nat.lt_succ_self m)⟩ = q ⟨src m, hs_lt m (Nat.lt_succ_self m)⟩ :=
      ih'.1 _ (fun j hj => hsd m (Nat.lt_succ_self m) j (by omega))
    constructor
    · intro z hz
      have hzm : z ≠ ⟨dst m, hd_lt m (Nat.lt_succ_self m)⟩ := fun h =>
        hz m (Nat.lt_succ_self m) (congrArg Fin.val h)
      rw [Function.update_of_ne hzm]
      exact ih'.1 z (fun j hj => hz j (by omega))
    · intro j hj
      by_cases hjm : j = m
      · subst hjm
        have hdst_j : q₁ ⟨dst j, hd_lt j hj⟩ = q ⟨dst j, hd_lt j hj⟩ :=
          ih'.1 _ (fun i hi heq => by
            have := hd_inj j (Nat.lt_succ_self j) i (by omega) heq; omega)
        rw [Function.update_self, hdst_j, hsrc_m]
      · have hj' : j < m := by omega
        have hne : (⟨dst j, hd_lt j hj⟩ : Fin W) ≠ ⟨dst m, hd_lt m (Nat.lt_succ_self m)⟩ := by
          intro heq; apply hjm; exact hd_inj j hj m (Nat.lt_succ_self m) (congrArg Fin.val heq)
        rw [Function.update_of_ne hne]
        exact ih'.2 j hj'

def bennett (W : ℕ) (body : List (RevGate W)) (src dst : ℕ → ℕ) (k : ℕ) : List (RevGate W) :=
  body ++ cnotCopy W src dst k ++ body.reverse

lemma bennett_length_le (W : ℕ) (body : List (RevGate W)) (src dst : ℕ → ℕ) (k : ℕ) :
    (bennett W body src dst k).length ≤ 2 * body.length + k := by
  simp only [bennett, List.length_append, List.length_reverse]
  have := cnotCopy_length_le W src dst k
  omega

lemma bennett_avoid (W : ℕ) (P : Fin W → Prop) (body : List (RevGate W)) (src dst : ℕ → ℕ) (k : ℕ)
    (hb : ∀ g ∈ body, gateAvoids P g)
    (hs : ∀ j < k, ∀ h : src j < W, ¬ P ⟨src j, h⟩)
    (hd : ∀ j < k, ∀ h : dst j < W, ¬ P ⟨dst j, h⟩) :
    ∀ g ∈ bennett W body src dst k, gateAvoids P g := by
  intro g hg
  simp only [bennett, List.mem_append, List.mem_reverse] at hg
  rcases hg with (hg | hg) | hg
  · exact hb g hg
  · exact cnotCopy_avoid W P src dst k hs hd g hg
  · exact hb g hg

lemma bennett_spec (W : ℕ) (Out : Fin W → Prop) (body : List (RevGate W)) (src dst : ℕ → ℕ) (k : ℕ)
    (hb : ∀ g ∈ body, gateAvoids Out g)
    (hs_lt : ∀ j < k, src j < W) (hd_lt : ∀ j < k, dst j < W)
    (hs_out : ∀ j (hj : j < k), ¬ Out ⟨src j, hs_lt j hj⟩)
    (hd_out : ∀ j (hj : j < k), Out ⟨dst j, hd_lt j hj⟩)
    (hd_inj : ∀ i < k, ∀ j < k, dst i = dst j → i = j) (q : Qubits W) :
    let q₁ := evalRev body q
    let q' := evalRev (bennett W body src dst k) q
    (∀ z : Fin W, ¬ Out z → q' z = q z) ∧
      (∀ j (hj : j < k), q' ⟨dst j, hd_lt j hj⟩ = xor (q ⟨dst j, hd_lt j hj⟩) (q₁ ⟨src j, hs_lt j hj⟩)) ∧
      (∀ z : Fin W, Out z → (∀ j < k, z.val ≠ dst j) → q' z = q z) := by
  intro q₁ q'
  have hsd : ∀ i < k, ∀ j < k, src i ≠ dst j := fun i hi j hj heq => by
    apply hs_out i hi
    have hfin : (⟨src i, hs_lt i hi⟩ : Fin W) = ⟨dst j, hd_lt j hj⟩ := Fin.ext heq
    rw [hfin]; exact hd_out j hj
  have hcopy := cnotCopy_spec W src dst k hs_lt hd_lt hsd hd_inj q₁
  set q₂ := evalRev (cnotCopy W src dst k) q₁
  have hq'_eq : q' = evalRev body.reverse q₂ := by
    simp [q', bennett, q₁, q₂]
  have hagree : ∀ z : Fin W, ¬ Out z → q₂ z = q₁ z := fun z hz =>
    hcopy.1 z (fun j hj heq => hz (by have hfin : z = ⟨dst j, hd_lt j hj⟩ := Fin.ext heq; rw [hfin]; exact hd_out j hj))
  have hb_rev : ∀ g ∈ body.reverse, gateAvoids Out g := fun g hg => hb g (List.mem_reverse.mp hg)
  have hcomm := evalRev_list_update_comm Out body.reverse hb_rev q₂ q₁ hagree
  have hq2_avoid : ∀ z : Fin W, Out z → evalRev body.reverse q₂ z = q₂ z :=
    evalRev_avoid_eq Out body.reverse hb_rev q₂
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    rw [hq'_eq, hcomm.1 z hz]
    exact congrFun (evalRev_reverse body q) z
  · intro j hj
    rw [hq'_eq, hq2_avoid _ (hd_out j hj), hcopy.2 j hj]
    have hq1_dst : q₁ ⟨dst j, hd_lt j hj⟩ = q ⟨dst j, hd_lt j hj⟩ :=
      evalRev_avoid_eq Out body hb q _ (hd_out j hj)
    rw [hq1_dst]
  · intro z hz hnz
    rw [hq'_eq, hq2_avoid z hz, hcopy.1 z hnz]
    exact evalRev_avoid_eq Out body hb q z hz

/-! ### Part 3: Register values & reversible arithmetic primitives -/

def regVal {n : ℕ} (q : Qubits n) (X : ℕ → Fin n) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, (q (X j)).toNat * 2 ^ j

@[simp] lemma regVal_zero {n : ℕ} (q : Qubits n) (X : ℕ → Fin n) : regVal q X 0 = 0 := rfl

lemma regVal_succ {n : ℕ} (q : Qubits n) (X : ℕ → Fin n) (k : ℕ) :
    regVal q X (k + 1) = regVal q X k + (q (X k)).toNat * 2 ^ k := by
  simp [regVal, Finset.sum_range_succ]

lemma regVal_lt {n : ℕ} (q : Qubits n) (X : ℕ → Fin n) (k : ℕ) : regVal q X k < 2 ^ k := by
  induction k with
  | zero => simp [regVal]
  | succ k ih => rw [regVal_succ, pow_succ]; cases q (X k) <;> simp <;> omega

lemma regVal_eq_of_eq {n : ℕ} {q₁ q₂ : Qubits n} {X : ℕ → Fin n} {k : ℕ}
    (h : ∀ j < k, q₁ (X j) = q₂ (X j)) : regVal q₁ X k = regVal q₂ X k := by
  refine Finset.sum_congr rfl fun j hj => ?_; rw [h j (Finset.mem_range.mp hj)]

lemma regVal_eq_zero_of_all_false {n : ℕ} {q : Qubits n} {X : ℕ → Fin n} {k : ℕ}
    (h : ∀ j < k, q (X j) = false) : regVal q X k = 0 := by
  simp only [regVal]; refine Finset.sum_eq_zero fun j hj => ?_; rw [h j (Finset.mem_range.mp hj)]; simp

lemma sum_bool_lt (f : ℕ → Bool) (k : ℕ) :
    ∑ j ∈ Finset.range k, (f j).toNat * 2 ^ j < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; cases f k <;> simp <;> omega

lemma sum_bits_testBit (f : ℕ → Bool) (k i : ℕ) :
    (∑ j ∈ Finset.range k, (f j).toNat * 2 ^ j).testBit i =
      if i < k then f i else false := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    set S := ∑ j ∈ Finset.range k, (f j).toNat * 2 ^ j
    have hS : S < 2 ^ k := sum_bool_lt f k
    have hS' : S + (f k).toNat * 2 ^ k < 2 ^ (k + 1) := by
      rw [pow_succ]; cases f k <;> simp <;> omega
    by_cases hik : i < k
    · rw [if_pos (by omega), Nat.testBit_eq_decide_div_mod_eq]
      have hk : k = i + 1 + (k - i - 1) := by omega
      have hpow : 2 ^ k = 2 ^ i * (2 * 2 ^ (k - i - 1)) := by
        calc 2 ^ k = 2 ^ (i + 1 + (k - i - 1)) := by rw [← hk]
          _ = 2 ^ (i + 1) * 2 ^ (k - i - 1) := pow_add 2 (i + 1) (k - i - 1)
          _ = (2 ^ i * 2) * 2 ^ (k - i - 1) := by rw [pow_succ]
          _ = 2 ^ i * (2 * 2 ^ (k - i - 1)) := by ring
      have hdiv : (S + (f k).toNat * 2 ^ k) / 2 ^ i =
          S / 2 ^ i + 2 * ((f k).toNat * 2 ^ (k - i - 1)) := by
        rw [hpow, show (f k).toNat * (2 ^ i * (2 * 2 ^ (k - i - 1))) =
            (2 * ((f k).toNat * 2 ^ (k - i - 1))) * 2 ^ i by ring,
          Nat.add_mul_div_right _ _ (by positivity)]
      rw [hdiv, Nat.add_mul_mod_self_left]
      have ih' := ih; rw [if_pos hik, Nat.testBit_eq_decide_div_mod_eq] at ih'; exact ih'
    · by_cases hieq : i = k
      · subst hieq; rw [if_pos (Nat.lt_succ_self i), Nat.testBit_eq_decide_div_mod_eq]
        rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hS, zero_add]
        cases f i <;> simp
      · have hgt : k + 1 ≤ i := by omega
        rw [if_neg (by omega)]; apply Nat.testBit_lt_two_pow
        have hpow : 2 ^ (k + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hgt; omega

lemma regVal_testBit {n : ℕ} (q : Qubits n) (X : ℕ → Fin n) {k j : ℕ} (hj : j < k) :
    (regVal q X k).testBit j = q (X j) := by
  unfold regVal; rw [sum_bits_testBit (fun t => q (X t)) k j, if_pos hj]

lemma regVal_eq_of_testBit {n : ℕ} {q : Qubits n} {X : ℕ → Fin n} {k m : ℕ}
    (hm : m < 2 ^ k) (h : ∀ j < k, q (X j) = m.testBit j) :
    regVal q X k = m := by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < k
  · rw [regVal_testBit q X hi, h i hi]
  · have h1 : regVal q X k < 2 ^ i := lt_of_lt_of_le (regVal_lt q X k)
      (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : m < 2 ^ i := lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

def qBit {n : ℕ} (q : Qubits n) (i : ℕ) : Bool :=
  if h : i < n then q ⟨i, h⟩ else false

lemma qBit_lt {n : ℕ} (q : Qubits n) {i : ℕ} (hi : i < n) :
    qBit q i = q ⟨i, hi⟩ := dif_pos hi

lemma qBit_update {n : ℕ} (q : Qubits n) {a : ℕ} (ha : a < n) (b : Bool) (i : ℕ) :
    qBit (Function.update q ⟨a, ha⟩ b) i = if i = a then b else qBit q i := by
  by_cases hi : i < n
  · simp only [qBit_lt _ hi]
    by_cases hia : i = a
    · subst hia; simp
    · simp [hia, Fin.ext_iff]
  · have hne : i ≠ a := fun h => hi (h ▸ ha)
    simp [qBit, hi, hne]

private lemma evalRev_safeX_ne' {W a : ℕ} (q : Qubits W) (z : Fin W) (hz : z.val ≠ a) :
    evalRev (safeX W a) q z = q z := by
  by_cases h : a < W
  · rw [evalRev_safeX h, Function.update_of_ne (by rw [ne_eq, Fin.ext_iff]; exact hz)]
  · simp [safeX, h]

private lemma evalRev_safeCnot_ne' {W c a : ℕ} (q : Qubits W) (z : Fin W) (hz : z.val ≠ a) :
    evalRev (safeCnot W c a) q z = q z := by
  by_cases h : c < W ∧ a < W ∧ c ≠ a
  · rw [evalRev_safeCnot h.1 h.2.1 h.2.2, Function.update_of_ne (by rw [ne_eq, Fin.ext_iff]; exact hz)]
  · simp [safeCnot, h]

private lemma evalRev_safeCcx_ne' {W a b c : ℕ} (q : Qubits W) (z : Fin W) (hz : z.val ≠ c) :
    evalRev (safeCcx W a b c) q z = q z := by
  by_cases h : a < W ∧ b < W ∧ c < W ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c
  · rw [evalRev_safeCcx h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2,
      Function.update_of_ne (by rw [ne_eq, Fin.ext_iff]; exact hz)]
  · simp [safeCcx, h]

private lemma qBit_evalRev_safeX_ne' {W a t : ℕ} (hne : t ≠ a) (q : Qubits W) :
    qBit (evalRev (safeX W a) q) t = qBit q t := by
  by_cases ht : t < W
  · rw [qBit_lt _ ht, evalRev_safeX_ne' q _ hne, ← qBit_lt q ht]
  · simp only [qBit, dif_neg ht]

private lemma qBit_evalRev_safeCnot_ne' {W c a t : ℕ} (hta : t ≠ a) (q : Qubits W) :
    qBit (evalRev (safeCnot W c a) q) t = qBit q t := by
  by_cases ht : t < W
  · rw [qBit_lt _ ht, evalRev_safeCnot_ne' q _ hta, ← qBit_lt q ht]
  · simp only [qBit, dif_neg ht]

private lemma qBit_evalRev_safeCcx_ne' {W a b c t : ℕ} (htc : t ≠ c) (q : Qubits W) :
    qBit (evalRev (safeCcx W a b c) q) t = qBit q t := by
  by_cases ht : t < W
  · rw [qBit_lt _ ht, evalRev_safeCcx_ne' q _ htc, ← qBit_lt q ht]
  · simp only [qBit, dif_neg ht]

private lemma qBit_evalRev_safeX_self' {W t : ℕ} (ht : t < W) (q : Qubits W) :
    qBit (evalRev (safeX W t) q) t = !(qBit q t) := by
  rw [qBit_lt _ ht, evalRev_safeX ht, Function.update_self, qBit_lt q ht]

private lemma qBit_evalRev_safeCnot_self' {W c t : ℕ} (hc : c < W) (ht : t < W) (hne : c ≠ t) (q : Qubits W) :
    qBit (evalRev (safeCnot W c t) q) t = xor (qBit q t) (qBit q c) := by
  rw [qBit_lt _ ht, evalRev_safeCnot hc ht hne, Function.update_self, qBit_lt q ht, qBit_lt q hc]

private lemma qBit_evalRev_safeCcx_self' {W a b t : ℕ} (ha : a < W) (hb : b < W) (ht : t < W)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (q : Qubits W) :
    qBit (evalRev (safeCcx W a b t) q) t = xor (qBit q t) (qBit q a && qBit q b) := by
  rw [qBit_lt _ ht, evalRev_safeCcx ha hb ht hab hat hbt, Function.update_self,
    qBit_lt q ht, qBit_lt q ha, qBit_lt q hb]

private lemma qBit_evalRev_safeX_off_self {W base N a : ℕ} (hN : base + N ≤ W) (ha : a < N)
    (q : Qubits W) :
    qBit (evalRev (safeX W (base + a)) q) (base + a) = !(qBit q (base + a)) :=
  qBit_evalRev_safeX_self' (lt_of_lt_of_le (Nat.add_lt_add_left ha base) hN) q

private lemma qBit_evalRev_safeCnot_off_self {W base N c t : ℕ} (hN : base + N ≤ W)
    (hc : c < N) (ht : t < N) (hne : c ≠ t) (q : Qubits W) :
    qBit (evalRev (safeCnot W (base + c) (base + t)) q) (base + t) =
      xor (qBit q (base + t)) (qBit q (base + c)) :=
  qBit_evalRev_safeCnot_self' (lt_of_lt_of_le (Nat.add_lt_add_left hc base) hN)
    (lt_of_lt_of_le (Nat.add_lt_add_left ht base) hN) (fun h => hne (Nat.add_left_cancel h)) q

private lemma qBit_evalRev_safeCcx_off_self {W base N a b t : ℕ} (hN : base + N ≤ W)
    (ha : a < N) (hb : b < N) (ht : t < N) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (q : Qubits W) :
    qBit (evalRev (safeCcx W (base + a) (base + b) (base + t)) q) (base + t) =
      xor (qBit q (base + t)) (qBit q (base + a) && qBit q (base + b)) :=
  qBit_evalRev_safeCcx_self' (lt_of_lt_of_le (Nat.add_lt_add_left ha base) hN)
    (lt_of_lt_of_le (Nat.add_lt_add_left hb base) hN)
    (lt_of_lt_of_le (Nat.add_lt_add_left ht base) hN)
    (fun h => hab (Nat.add_left_cancel h))
    (fun h => hat (Nat.add_left_cancel h))
    (fun h => hbt (Nat.add_left_cancel h)) q

private lemma qBit_evalRev_safeX_off_ne {W base a t : ℕ} (hta : t ≠ a) (q : Qubits W) :
    qBit (evalRev (safeX W (base + a)) q) (base + t) = qBit q (base + t) :=
  qBit_evalRev_safeX_ne' (fun h => hta (Nat.add_left_cancel h)) q

private lemma qBit_evalRev_safeCnot_off_ne {W base c a t : ℕ} (hta : t ≠ a) (q : Qubits W) :
    qBit (evalRev (safeCnot W (base + c) (base + a)) q) (base + t) = qBit q (base + t) :=
  qBit_evalRev_safeCnot_ne' (fun h => hta (Nat.add_left_cancel h)) q

private lemma qBit_evalRev_safeCcx_off_ne {W base a b c t : ℕ} (htc : t ≠ c) (q : Qubits W) :
    qBit (evalRev (safeCcx W (base + a) (base + b) (base + c)) q) (base + t) = qBit q (base + t) :=
  qBit_evalRev_safeCcx_ne' (fun h => htc (Nat.add_left_cancel h)) q

private lemma add_ne_add_right {a b c : ℕ} (h : b ≠ c) : a + b ≠ a + c :=
  fun e => h (Nat.add_left_cancel e)

private lemma qBit_congr_idx {W t : ℕ} (ht : t < W) {q₁ q₂ : Qubits W}
    (h : q₁ ⟨t, ht⟩ = q₂ ⟨t, ht⟩) : qBit q₁ t = qBit q₂ t := by
  rw [qBit_lt q₁ ht, h, ← qBit_lt q₂ ht]

private lemma qBit_eq_of_range {W a b : ℕ} {q₁ q₂ : Qubits W}
    (h : ∀ z : Fin W, z.val < a ∨ b ≤ z.val → q₁ z = q₂ z)
    (t : ℕ) (ht : t < W) (hr : t < a ∨ b ≤ t) : qBit q₁ t = qBit q₂ t := by
  rw [qBit_lt q₁ ht, h ⟨t, ht⟩ hr, ← qBit_lt q₂ ht]

private lemma qBit_eq_of_ge {W a : ℕ} {q₁ q₂ : Qubits W}
    (h : ∀ z : Fin W, a ≤ z.val → q₁ z = q₂ z)
    (t : ℕ) (ht : t < W) (ha : a ≤ t) : qBit q₁ t = qBit q₂ t := by
  rw [qBit_lt q₁ ht, h ⟨t, ht⟩ ha, ← qBit_lt q₂ ht]

def regValN {n : ℕ} (q : Qubits n) (X : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, (qBit q (X j)).toNat * 2 ^ j

@[simp] lemma regValN_zero {n : ℕ} (q : Qubits n) (X : ℕ → ℕ) : regValN q X 0 = 0 := rfl

lemma regValN_succ {n : ℕ} (q : Qubits n) (X : ℕ → ℕ) (k : ℕ) :
    regValN q X (k + 1) = regValN q X k + (qBit q (X k)).toNat * 2 ^ k := by
  simp [regValN, Finset.sum_range_succ]

lemma regValN_lt {n : ℕ} (q : Qubits n) (X : ℕ → ℕ) (k : ℕ) : regValN q X k < 2 ^ k :=
  sum_bool_lt (fun j => qBit q (X j)) k

lemma regValN_eq_of_eq {n : ℕ} {q₁ q₂ : Qubits n} {X : ℕ → ℕ} {k : ℕ}
    (h : ∀ j < k, qBit q₁ (X j) = qBit q₂ (X j)) : regValN q₁ X k = regValN q₂ X k := by
  refine Finset.sum_congr rfl fun j hj => ?_; rw [h j (Finset.mem_range.mp hj)]

lemma regValN_testBit {n : ℕ} (q : Qubits n) (X : ℕ → ℕ) {k j : ℕ} (hj : j < k) :
    (regValN q X k).testBit j = qBit q (X j) := by
  unfold regValN; rw [sum_bits_testBit (fun t => qBit q (X t)) k j, if_pos hj]

lemma regValN_eq_of_testBit {n : ℕ} {q : Qubits n} {X : ℕ → ℕ} {k m : ℕ}
    (hm : m < 2 ^ k) (h : ∀ j < k, qBit q (X j) = m.testBit j) :
    regValN q X k = m := by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < k
  · rw [regValN_testBit q X hi, h i hi]
  · have h1 : regValN q X k < 2 ^ i := lt_of_lt_of_le (regValN_lt q X k)
      (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : m < 2 ^ i := lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

-- 3.1 `initNatRev`: XOR bits of `M` (`k` bits) into `[base, base + k)`
def initNatRev (W M k base : ℕ) : List (RevGate W) :=
  revLoop k (fun j => if M.testBit j then safeX W (base + j) else [])

lemma initNatRev_length_le (W M k base : ℕ) : (initNatRev W M k base).length ≤ k := by
  dsimp [initNatRev]
  simpa using revLoop_length_le k 1 _ (fun j _ => by split_ifs <;> [exact safeX_length W _; simp])

lemma initNatRev_avoid (W : ℕ) (P : Fin W → Prop) (M k base : ℕ)
    (h : ∀ j < k, ∀ hlt : base + j < W, ¬ P ⟨base + j, hlt⟩) :
    ∀ g ∈ initNatRev W M k base, gateAvoids P g :=
  revLoop_avoid P k _ (fun j hj => by
    split_ifs
    · exact safeX_avoid P (h j hj)
    · intro g hg; simp at hg)

lemma initNatRev_spec (W M k base : ℕ) (hW : base + k ≤ W) (q : Qubits W) :
    let q' := evalRev (initNatRev W M k base) q
    (∀ z : Fin W, (z.val < base ∨ base + k ≤ z.val) → q' z = q z) ∧
      (∀ j < k, qBit q' (base + j) = xor (qBit q (base + j)) (M.testBit j)) := by
  induction k with
  | zero =>
    refine ⟨fun _ _ => rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ m ih =>
    have ih' := ih (by omega)
    set q₁ := evalRev (initNatRev W M m base) q
    have hq' : evalRev (initNatRev W M (m + 1) base) q =
        evalRev (if M.testBit m then safeX W (base + m) else []) q₁ := by
      simp [initNatRev, revLoop_succ, q₁]
    rw [hq']
    have h1m : q₁ ⟨base + m, by omega⟩ = q ⟨base + m, by omega⟩ :=
      ih'.1 _ (Or.inr (by simp))
    constructor
    · intro z hz
      have hzm : z ≠ ⟨base + m, by omega⟩ := by
        intro heq; have := congrArg Fin.val heq; simp at this; omega
      have hpre : q₁ z = q z := ih'.1 z (by rcases hz with h | h <;> [left; right] <;> omega)
      split_ifs
      · rw [evalRev_safeX (by omega), Function.update_of_ne hzm, hpre]
      · exact hpre
    · intro j hj
      by_cases hjm : j = m
      · subst hjm
        split_ifs with hb
        · rw [evalRev_safeX (by omega), qBit_update, if_pos rfl, h1m,
            qBit_lt _ (by omega), hb]
          cases q ⟨base + j, by omega⟩ <;> rfl
        · rw [evalRev_nil, qBit_lt _ (by omega), h1m, qBit_lt _ (by omega),
            Bool.eq_false_iff.mpr hb, Bool.xor_false]
      · have hj' : j < m := by omega
        split_ifs with hb
        · rw [evalRev_safeX (by omega), qBit_update, if_neg (by omega)]
          exact ih'.2 j hj'
        · exact ih'.2 j hj'

-- 3.2 `ctrlCopyN`: controlled XOR of `src j` into `dst j` for `j < k`
def ctrlCopyN (W ctrl : ℕ) (src dst : ℕ → ℕ) (k : ℕ) : List (RevGate W) :=
  revLoop k (fun j => safeCcx W ctrl (src j) (dst j))

lemma ctrlCopyN_length_le (W ctrl : ℕ) (src dst : ℕ → ℕ) (k : ℕ) :
    (ctrlCopyN W ctrl src dst k).length ≤ k := by
  dsimp [ctrlCopyN]
  simpa using revLoop_length_le k 1 _ (fun j _ => safeCcx_length W _ _ _)

lemma ctrlCopyN_avoid (W : ℕ) (P : Fin W → Prop) (ctrl : ℕ) (src dst : ℕ → ℕ) (k : ℕ)
    (hc : ∀ h : ctrl < W, ¬ P ⟨ctrl, h⟩)
    (hs : ∀ j < k, ∀ h : src j < W, ¬ P ⟨src j, h⟩)
    (hd : ∀ j < k, ∀ h : dst j < W, ¬ P ⟨dst j, h⟩) :
    ∀ g ∈ ctrlCopyN W ctrl src dst k, gateAvoids P g :=
  revLoop_avoid P k _ (fun j hj => safeCcx_avoid P hc (hs j hj) (hd j hj))

lemma ctrlCopyN_spec (W ctrl : ℕ) (src dst : ℕ → ℕ) (k : ℕ)
    (hc_lt : ctrl < W) (hs_lt : ∀ j < k, src j < W) (hd_lt : ∀ j < k, dst j < W)
    (hcs : ∀ j < k, ctrl ≠ src j) (hcd : ∀ j < k, ctrl ≠ dst j)
    (hsd : ∀ i < k, ∀ j < k, src i ≠ dst j)
    (hd_inj : ∀ i < k, ∀ j < k, dst i = dst j → i = j) (q : Qubits W) :
    let q' := evalRev (ctrlCopyN W ctrl src dst k) q
    (∀ z : Fin W, (∀ j < k, z.val ≠ dst j) → q' z = q z) ∧
      (∀ j < k, qBit q' (dst j) = xor (qBit q (dst j)) (qBit q ctrl && qBit q (src j))) := by
  induction k with
  | zero =>
    refine ⟨fun _ _ => rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ m ih =>
    have ih' := ih (fun j hj => hs_lt j (by omega)) (fun j hj => hd_lt j (by omega))
      (fun j hj => hcs j (by omega)) (fun j hj => hcd j (by omega))
      (fun i hi j hj => hsd i (by omega) j (by omega))
      (fun i hi j hj => hd_inj i (by omega) j (by omega))
    set q₁ := evalRev (ctrlCopyN W ctrl src dst m) q
    have hq' : evalRev (ctrlCopyN W ctrl src dst (m + 1)) q =
        evalRev (safeCcx W ctrl (src m) (dst m)) q₁ := by
      simp [ctrlCopyN, revLoop_succ, q₁]
    rw [hq', evalRev_safeCcx hc_lt (hs_lt m (Nat.lt_succ_self m)) (hd_lt m (Nat.lt_succ_self m))
      (hcs m (Nat.lt_succ_self m)) (hcd m (Nat.lt_succ_self m)) (hsd m (Nat.lt_succ_self m) m (Nat.lt_succ_self m))]
    have hctrl_m : q₁ ⟨ctrl, hc_lt⟩ = q ⟨ctrl, hc_lt⟩ :=
      ih'.1 _ (fun j hj => hcd j (by omega))
    have hsrc_m : q₁ ⟨src m, hs_lt m (Nat.lt_succ_self m)⟩ = q ⟨src m, hs_lt m (Nat.lt_succ_self m)⟩ :=
      ih'.1 _ (fun j hj => hsd m (Nat.lt_succ_self m) j (by omega))
    constructor
    · intro z hz
      have hzm : z ≠ ⟨dst m, hd_lt m (Nat.lt_succ_self m)⟩ := fun h =>
        hz m (Nat.lt_succ_self m) (congrArg Fin.val h)
      rw [Function.update_of_ne hzm]
      exact ih'.1 z (fun j hj => hz j (by omega))
    · intro j hj
      by_cases hjm : j = m
      · subst hjm
        have hdst_j : q₁ ⟨dst j, hd_lt j hj⟩ = q ⟨dst j, hd_lt j hj⟩ :=
          ih'.1 _ (fun i hi heq => by
            have := hd_inj j (Nat.lt_succ_self j) i (by omega) heq; omega)
        rw [qBit_update, if_pos rfl, qBit_lt _ (hd_lt j hj), qBit_lt _ hc_lt, qBit_lt _ (hs_lt j hj),
          hdst_j, hctrl_m, hsrc_m]
      · have hj' : j < m := by omega
        have hne : dst j ≠ dst m := fun heq => hjm (hd_inj j hj m (Nat.lt_succ_self m) heq)
        rw [qBit_update, if_neg hne]
        exact ih'.2 j hj'

private lemma ctrlCopyN_block_spec (W ctrl src dst L : ℕ)
    (hc_lt : ctrl < W) (hs_lt : src + L ≤ W) (hd_lt : dst + L ≤ W)
    (hcs : ctrl < src ∨ src + L ≤ ctrl) (hcd : ctrl < dst ∨ dst + L ≤ ctrl)
    (hsd : src + L ≤ dst ∨ dst + L ≤ src) (q : Qubits W) :
    let q' := evalRev (ctrlCopyN W ctrl (fun j => src + j) (fun j => dst + j) L) q
    (∀ z : Fin W, (z.val < dst ∨ dst + L ≤ z.val) → q' z = q z) ∧
      ∀ j < L, qBit q' (dst + j) = xor (qBit q (dst + j)) (qBit q ctrl && qBit q (src + j)) := by
  have hc := ctrlCopyN_spec W ctrl (fun j => src + j) (fun j => dst + j) L
    hc_lt (fun j hj => by omega) (fun j hj => by omega)
    (fun j hj => by omega) (fun j hj => by omega)
    (fun i hi j hj => by omega) (fun i hi j hj hij => by omega) q
  exact ⟨fun z hz => hc.1 z (fun j hj => by omega), hc.2⟩

-- 3.3 `swapRangeRev`: swap `[a, a+k)` and `[b, b+k)`
def swapGate (W a b : ℕ) : List (RevGate W) :=
  safeCnot W a b ++ safeCnot W b a ++ safeCnot W a b

lemma swapGate_length (W a b : ℕ) : (swapGate W a b).length ≤ 3 := by
  unfold swapGate
  simp only [List.length_append]
  have h1 := safeCnot_length W a b
  have h2 := safeCnot_length W b a
  omega

lemma evalRev_swapGate {W a b : ℕ} (ha : a < W) (hb : b < W) (hab : a ≠ b) (q : Qubits W) :
    evalRev (swapGate W a b) q =
      Function.update (Function.update q ⟨a, ha⟩ (q ⟨b, hb⟩)) ⟨b, hb⟩ (q ⟨a, ha⟩) := by
  simp only [swapGate, evalRev_append, evalRev_safeCnot ha hb hab, evalRev_safeCnot hb ha hab.symm]
  funext i
  have hne : (⟨a, ha⟩ : Fin W) ≠ ⟨b, hb⟩ := Fin.ne_of_val_ne hab
  by_cases hia : i = ⟨a, ha⟩
  · subst hia; cases hqa : q ⟨a, ha⟩ <;> cases hqb : q ⟨b, hb⟩ <;> simp [hne, hne.symm, hqa]
  · by_cases hib : i = ⟨b, hb⟩
    · subst hib; cases hqa : q ⟨a, ha⟩ <;> cases hqb : q ⟨b, hb⟩ <;> simp [hne, hne.symm, hqa]
    · simp [hia, hib]

def swapRangeRev (W a b k : ℕ) : List (RevGate W) :=
  revLoop k (fun j => swapGate W (a + j) (b + j))

lemma swapRangeRev_length_le (W a b k : ℕ) : (swapRangeRev W a b k).length ≤ 3 * k := by
  dsimp [swapRangeRev]
  simpa [Nat.mul_comm] using revLoop_length_le k 3 _ (fun j _ => swapGate_length W _ _)

lemma swapRangeRev_spec (W a b k : ℕ) (ha : a + k ≤ W) (hb : b + k ≤ W)
    (hab : a + k ≤ b ∨ b + k ≤ a) (q : Qubits W) :
    let q' := evalRev (swapRangeRev W a b k) q
    (∀ z : Fin W, (∀ j < k, z.val ≠ a + j ∧ z.val ≠ b + j) → q' z = q z) ∧
      (∀ j < k, qBit q' (a + j) = qBit q (b + j) ∧ qBit q' (b + j) = qBit q (a + j)) := by
  induction k with
  | zero =>
    refine ⟨fun _ _ => rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ m ih =>
    have ih' := ih (by omega) (by omega) (by rcases hab with h | h <;> [left; right] <;> omega)
    set q₁ := evalRev (swapRangeRev W a b m) q
    have hq' : evalRev (swapRangeRev W a b (m + 1)) q =
        evalRev (swapGate W (a + m) (b + m)) q₁ := by
      simp [swapRangeRev, revLoop_succ, q₁]
    have hne_ab : a + m ≠ b + m := by rcases hab with h | h <;> omega
    rw [hq', evalRev_swapGate (by omega) (by omega) hne_ab]
    have h1a : q₁ ⟨a + m, by omega⟩ = q ⟨a + m, by omega⟩ :=
      ih'.1 _ (fun j hj => ⟨by simp; omega, by simp; rcases hab with h | h <;> omega⟩)
    have h1b : q₁ ⟨b + m, by omega⟩ = q ⟨b + m, by omega⟩ :=
      ih'.1 _ (fun j hj => ⟨by simp; rcases hab with h | h <;> omega, by simp; omega⟩)
    constructor
    · intro z hz
      have hza : z ≠ ⟨a + m, by omega⟩ := fun h => (hz m (Nat.lt_succ_self m)).1 (congrArg Fin.val h)
      have hzb : z ≠ ⟨b + m, by omega⟩ := fun h => (hz m (Nat.lt_succ_self m)).2 (congrArg Fin.val h)
      rw [Function.update_of_ne hzb, Function.update_of_ne hza]
      exact ih'.1 z (fun j hj => hz j (by omega))
    · intro j hj
      by_cases hjm : j = m
      · subst hjm
        have hne_fin : (⟨a + j, by omega⟩ : Fin W) ≠ ⟨b + j, by omega⟩ := Fin.ne_of_val_ne hne_ab
        rw [qBit_lt _ (by omega), qBit_lt _ (by omega), qBit_lt _ (by omega), qBit_lt _ (by omega)]
        rw [Function.update_of_ne hne_fin, Function.update_self, Function.update_self, h1a, h1b]
        exact ⟨rfl, rfl⟩
      · have hj' : j < m := by omega
        have hne1 : a + j ≠ a + m := by omega
        have hne2 : a + j ≠ b + m := by rcases hab with h | h <;> omega
        have hne3 : b + j ≠ a + m := by rcases hab with h | h <;> omega
        have hne4 : b + j ≠ b + m := by omega
        rw [qBit_update, if_neg hne2, qBit_update, if_neg hne1,
          qBit_update, if_neg hne4, qBit_update, if_neg hne3]
        exact ih'.2 j hj'

-- 3.4 `mcxCascade`, `mcxEqConstRev`, `mcxEqRegRev`
def mcxCascade (W : ℕ) (bits : ℕ → ℕ) (anc k : ℕ) : List (RevGate W) :=
  if k < 2 then []
  else safeCcx W (bits 0) (bits 1) anc ++
    revLoop (k - 2) (fun j => safeCcx W (anc + j) (bits (j + 2)) (anc + (j + 1)))

lemma mcxCascade_length_le (W : ℕ) (bits : ℕ → ℕ) (anc k : ℕ) :
    (mcxCascade W bits anc k).length ≤ k := by
  unfold mcxCascade
  split_ifs with h
  · simp
  · rw [List.length_append]
    have h1 := safeCcx_length W (bits 0) (bits 1) anc
    have h2 := revLoop_length_le (k - 2) 1
      (fun j => safeCcx W (anc + j) (bits (j + 2)) (anc + (j + 1))) (fun j _ => safeCcx_length W _ _ _)
    omega

lemma mcxCascade_avoid (W : ℕ) (P : Fin W → Prop) (bits : ℕ → ℕ) (anc k : ℕ)
    (hb : ∀ j < k, ∀ h : bits j < W, ¬ P ⟨bits j, h⟩)
    (ha : ∀ j < k - 1, ∀ h : anc + j < W, ¬ P ⟨anc + j, h⟩) :
    ∀ g ∈ mcxCascade W bits anc k, gateAvoids P g := by
  unfold mcxCascade
  split_ifs with hk
  · intro g hg; simp at hg
  · intro g hg
    simp only [List.mem_append] at hg
    rcases hg with hg | hg
    · exact safeCcx_avoid P (hb 0 (by omega)) (hb 1 (by omega)) (ha 0 (by omega)) g hg
    · exact revLoop_avoid P (k - 2) _ (fun j hj =>
        safeCcx_avoid P (ha j (by omega)) (hb (j + 2) (by omega)) (ha (j + 1) (by omega))) g hg

lemma mcxCascade_spec (W : ℕ) (bits : ℕ → ℕ) (anc k : ℕ) (hk : 2 ≤ k)
    (hb_lt : ∀ j < k, bits j < W) (ha_lt : anc + (k - 1) ≤ W)
    (hb_inj : ∀ i < k, ∀ j < k, bits i = bits j → i = j)
    (hba : ∀ i < k, ∀ j < k - 1, bits i ≠ anc + j) (q : Qubits W)
    (ha0 : ∀ j < k - 1, qBit q (anc + j) = false) :
    let q' := evalRev (mcxCascade W bits anc k) q
    (∀ z : Fin W, (z.val < anc ∨ anc + (k - 1) ≤ z.val) → q' z = q z) ∧
      qBit q' (anc + (k - 2)) = decide (∀ j < k, qBit q (bits j) = true) := by
  have hloop : ∀ m (hm : m ≤ k - 2),
      let qm := evalRev (safeCcx W (bits 0) (bits 1) anc ++
        revLoop m (fun j => safeCcx W (anc + j) (bits (j + 2)) (anc + (j + 1)))) q
      (∀ z : Fin W, (z.val < anc ∨ anc + m + 1 ≤ z.val) → qm z = q z) ∧
        qBit qm (anc + m) = decide (∀ j < m + 2, qBit q (bits j) = true) := by
    intro m hm
    induction m with
    | zero =>
      simp only [revLoop_zero, List.append_nil]
      have h01 : bits 0 ≠ bits 1 := fun h => by have := hb_inj 0 (by omega) 1 (by omega) h; omega
      have h0a : bits 0 ≠ anc := hba 0 (by omega) 0 (by omega)
      have h1a : bits 1 ≠ anc := hba 1 (by omega) 0 (by omega)
      rw [evalRev_safeCcx (hb_lt 0 (by omega)) (hb_lt 1 (by omega)) (by omega) h01 h0a h1a]
      constructor
      · intro z hz
        have hne : z ≠ ⟨anc, by omega⟩ := fun h => by
          have := congrArg Fin.val h; simp at this; omega
        rw [Function.update_of_ne hne]
      · rw [Nat.add_zero, qBit_update, if_pos rfl, ← qBit_lt q (i := anc) (by omega),
          show qBit q anc = false by simpa using ha0 0 (by omega),
          Bool.false_xor, ← qBit_lt q (hb_lt 0 (by omega)), ← qBit_lt q (hb_lt 1 (by omega))]
        cases h0 : qBit q (bits 0) <;> cases h1 : qBit q (bits 1) <;> simp
        · exact ⟨0, by omega, h0⟩
        · exact ⟨0, by omega, h0⟩
        · exact ⟨1, by omega, h1⟩
        · intro j hj; have : j = 0 ∨ j = 1 := by omega
          rcases this with rfl | rfl <;> assumption
    | succ m ih =>
      have ih' := ih (by omega)
      set q₁ := evalRev (safeCcx W (bits 0) (bits 1) anc ++
        revLoop m (fun j => safeCcx W (anc + j) (bits (j + 2)) (anc + (j + 1)))) q
      have hq' : evalRev (safeCcx W (bits 0) (bits 1) anc ++
          revLoop (m + 1) (fun j => safeCcx W (anc + j) (bits (j + 2)) (anc + (j + 1)))) q =
          evalRev (safeCcx W (anc + m) (bits (m + 2)) (anc + (m + 1))) q₁ := by
        simp [revLoop_succ, q₁]
      have h_ab : anc + m ≠ bits (m + 2) := (hba (m + 2) (by omega) m (by omega)).symm
      have h_ac : anc + m ≠ anc + (m + 1) := by omega
      have h_bc : bits (m + 2) ≠ anc + (m + 1) := hba (m + 2) (by omega) (m + 1) (by omega)
      rw [hq', evalRev_safeCcx (by omega) (hb_lt (m + 2) (by omega)) (by omega) h_ab h_ac h_bc]
      have h_bm : q₁ ⟨bits (m + 2), hb_lt (m + 2) (by omega)⟩ = q ⟨bits (m + 2), hb_lt (m + 2) (by omega)⟩ :=
        ih'.1 _ (by
          have := hba (m + 2) (by omega)
          by_cases hlt : bits (m + 2) < anc
          · left; exact hlt
          · right
            by_contra hlt2
            have hidx : bits (m + 2) - anc < k - 1 := by simp at hlt2; omega
            exact this (bits (m + 2) - anc) hidx (by simp at hlt; omega))
      have h_anc_m1 : q₁ ⟨anc + (m + 1), by omega⟩ = false := by
        rw [ih'.1 _ (Or.inr (by dsimp; omega)), ← qBit_lt q (by omega)]
        exact ha0 (m + 1) (by omega)
      constructor
      · intro z hz
        have hne : z ≠ ⟨anc + (m + 1), by omega⟩ := fun h => by
          have := congrArg Fin.val h; simp at this; omega
        rw [Function.update_of_ne hne]
        exact ih'.1 z (by rcases hz with h | h <;> [left; right] <;> omega)
      · rw [qBit_update, if_pos rfl, h_anc_m1, Bool.false_xor,
          ← qBit_lt q₁ (by omega), ih'.2, h_bm,
          ← qBit_lt q (hb_lt (m + 2) (by omega))]
        cases h_all : decide (∀ j < m + 2, qBit q (bits j) = true) <;>
          cases h_new : qBit q (bits (m + 2)) <;> simp
        · exact ⟨m + 2, by omega, h_new⟩
        · have hne := of_decide_eq_false h_all; push Not at hne
          rcases hne with ⟨x, hx, hxf⟩
          exact ⟨x, by omega, Bool.eq_false_iff.mpr hxf⟩
        · exact ⟨m + 2, by omega, h_new⟩
        · intro j hj
          by_cases hjm : j < m + 2
          · exact (of_decide_eq_true h_all) j hjm
          · have : j = m + 2 := by omega
            subst this; exact h_new
  have hm := hloop (k - 2) le_rfl
  rw [Nat.sub_add_cancel hk] at hm
  have hmc : mcxCascade W bits anc k = safeCcx W (bits 0) (bits 1) anc ++
      revLoop (k - 2) (fun j => safeCcx W (anc + j) (bits (j + 2)) (anc + (j + 1))) := by
    unfold mcxCascade; rw [if_neg (by omega)]
  rw [hmc]
  simpa [show anc + (k - 2) + 1 = anc + (k - 1) by omega] using hm

def mcxEqConstRev (W reg anc tgt c k : ℕ) : List (RevGate W) :=
  if k < 2 then []
  else
    let flipZero := revLoop k (fun j => if !(c.testBit j) then safeX W (reg + j) else [])
    let body := flipZero ++ mcxCascade W (fun j => reg + j) anc k
    bennett W body (fun _ => anc + (k - 2)) (fun _ => tgt) 1

lemma mcxEqConstRev_length_le (W reg anc tgt c k : ℕ) :
    (mcxEqConstRev W reg anc tgt c k).length ≤ 4 * k + 1 := by
  unfold mcxEqConstRev
  split_ifs
  · simp
  · dsimp only
    have hb := bennett_length_le W
      (revLoop k (fun j => if !(c.testBit j) then safeX W (reg + j) else []) ++
        mcxCascade W (fun j => reg + j) anc k)
      (fun _ => anc + (k - 2)) (fun _ => tgt) 1
    have h1 := revLoop_length_le k 1
      (fun j => if !(c.testBit j) then safeX W (reg + j) else [])
      (fun j _ => by split_ifs <;> [exact safeX_length W _; simp])
    have h2 := mcxCascade_length_le W (fun j => reg + j) anc k
    simp only [List.length_append] at hb
    omega

lemma mcxEqConstRev_avoid (W : ℕ) (P : Fin W → Prop) (reg anc tgt c k : ℕ)
    (hr : ∀ j < k, ∀ h : reg + j < W, ¬ P ⟨reg + j, h⟩)
    (ha : ∀ j < k - 1, ∀ h : anc + j < W, ¬ P ⟨anc + j, h⟩)
    (ht : ∀ h : tgt < W, ¬ P ⟨tgt, h⟩) :
    ∀ g ∈ mcxEqConstRev W reg anc tgt c k, gateAvoids P g := by
  unfold mcxEqConstRev
  split_ifs with hk
  · intro g hg; simp at hg
  · apply bennett_avoid
    · intro g hg
      simp only [List.mem_append] at hg
      rcases hg with hg | hg
      · exact revLoop_avoid P k _ (fun j hj => by
          split_ifs
          · exact safeX_avoid P (hr j hj)
          · intro g' hg'; simp at hg') g hg
      · exact mcxCascade_avoid W P (fun j => reg + j) anc k hr ha g hg
    · intro _ _; exact ha (k - 2) (by omega)
    · intro _ _; exact ht

lemma mcxEqConstRev_spec (W reg anc tgt c k : ℕ) (hk : 2 ≤ k)
    (hr_lt : reg + k ≤ W) (ha_lt : anc + (k - 1) ≤ W) (ht_lt : tgt < W)
    (hra : reg + k ≤ anc ∨ anc + (k - 1) ≤ reg)
    (hrt : tgt < reg ∨ reg + k ≤ tgt) (hat : tgt < anc ∨ anc + (k - 1) ≤ tgt)
    (hc : c < 2 ^ k) (q : Qubits W) (ha0 : ∀ j < k - 1, qBit q (anc + j) = false) :
    let q' := evalRev (mcxEqConstRev W reg anc tgt c k) q
    (∀ z : Fin W, z.val ≠ tgt → q' z = q z) ∧
      qBit q' tgt = xor (qBit q tgt) (decide (regValN q (fun j => reg + j) k = c)) := by
  have hmc : mcxEqConstRev W reg anc tgt c k =
      bennett W
        (revLoop k (fun j => if !(c.testBit j) then safeX W (reg + j) else []) ++
          mcxCascade W (fun j => reg + j) anc k)
        (fun _ => anc + (k - 2)) (fun _ => tgt) 1 := by
    unfold mcxEqConstRev; rw [if_neg (by omega)]
  rw [hmc]
  set Out : Fin W → Prop := fun z => z.val = tgt
  set flipZero := revLoop k (fun j => if !(c.testBit j) then safeX W (reg + j) else [])
  set casc := mcxCascade W (fun j => reg + j) anc k
  have hflip_avoid : ∀ g ∈ flipZero, gateAvoids Out g := revLoop_avoid Out k _ (fun j hj => by
    split_ifs
    · exact safeX_avoid Out (fun h => by dsimp [Out]; omega)
    · intro g' hg'; simp at hg')
  have hflip_spec : ∀ j < k, qBit (evalRev flipZero q) (reg + j) =
      xor (qBit q (reg + j)) (!(c.testBit j)) := by
    have go : ∀ m ≤ k, ∀ j < m,
        qBit (evalRev (revLoop m (fun j => if !(c.testBit j) then safeX W (reg + j) else [])) q) (reg + j) =
          xor (qBit q (reg + j)) (!(c.testBit j)) := by
      intro m hm
      induction m with
      | zero => intro _ hj; omega
      | succ m ih =>
        intro j hj
        rw [revLoop_succ, evalRev_append]
        set qm := evalRev (revLoop m (fun j => if !(c.testBit j) then safeX W (reg + j) else [])) q
        have hqm_frame : ∀ a, m ≤ a → a < k → qBit qm (reg + a) = qBit q (reg + a) := by
          intro a ha1 ha2
          have hm_avoid : ∀ i < m, ∀ g ∈ (if !(c.testBit i) then safeX W (reg + i) else []),
              gateAvoids (fun z : Fin W => reg + m ≤ z.val) g := by
            intro i hi
            split_ifs
            · exact safeX_avoid _ (fun hlt => by simp; omega)
            · intro g' hg'; simp at hg'
          have h1 := evalRev_avoid_eq (fun z : Fin W => reg + m ≤ z.val) _
            (revLoop_avoid _ m _ hm_avoid) q ⟨reg + a, by omega⟩ (by simp; omega)
          dsimp only [qm]
          rw [qBit_lt _ (by omega), h1, ← qBit_lt q (by omega)]
        by_cases hjm : j = m
        · subst hjm
          have hqmj := hqm_frame j le_rfl (by omega)
          split_ifs with hb
          · rw [evalRev_safeX (by omega), qBit_update, if_pos rfl, ← qBit_lt qm (by omega), hqmj, hb]
            cases qBit q (reg + j) <;> rfl
          · rw [evalRev_nil, hqmj, Bool.eq_false_iff.mpr hb, Bool.xor_false]
        · have hj' : j < m := by omega
          have ih' := ih (by omega) j hj'
          split_ifs
          · rw [evalRev_safeX (by omega), qBit_update, if_neg (by omega)]
            exact ih'
          · exact ih'
    exact go k le_rfl
  have hflip_anc : ∀ j < k - 1, qBit (evalRev flipZero q) (anc + j) = false := by
    intro j hj
    have h_av : ∀ i < k, ∀ g ∈ (if !(c.testBit i) then safeX W (reg + i) else []),
        gateAvoids (fun z : Fin W => z.val = anc + j) g := by
      intro i hi
      split_ifs
      · exact safeX_avoid _ (fun hlt => by simp; rcases hra with h | h <;> omega)
      · intro g' hg'; simp at hg'
    have h1 := evalRev_avoid_eq (fun z : Fin W => z.val = anc + j) flipZero
      (revLoop_avoid _ k _ h_av) q ⟨anc + j, by omega⟩ rfl
    rw [qBit_lt _ (by omega), h1, ← qBit_lt q (by omega)]
    exact ha0 j hj
  have hcasc_spec := mcxCascade_spec W (fun j => reg + j) anc k hk
    (fun j hj => by omega) ha_lt (fun i _ j _ h => by omega)
    (fun i hi j hj => by rcases hra with h | h <;> omega) (evalRev flipZero q) hflip_anc
  have hben := bennett_spec W Out (flipZero ++ casc) (fun _ => anc + (k - 2)) (fun _ => tgt) 1
    (fun g hg => by
      simp only [List.mem_append] at hg
      rcases hg with hg | hg
      · exact hflip_avoid g hg
      · exact mcxCascade_avoid W Out (fun j => reg + j) anc k
          (fun j hj _ => by dsimp [Out]; rcases hrt with h | h <;> omega)
          (fun j hj _ => by dsimp [Out]; rcases hat with h | h <;> omega) g hg)
    (fun _ _ => by omega) (fun _ _ => ht_lt)
    (fun _ _ => by dsimp [Out]; rcases hat with h | h <;> omega)
    (fun _ _ => by dsimp [Out]) (fun i hi j hj _ => by omega) q
  refine ⟨fun z hz => hben.1 z hz, ?_⟩
  dsimp only at hben
  rw [qBit_lt _ ht_lt, hben.2.1 0 (by omega), evalRev_append, ← qBit_lt q ht_lt,
    ← qBit_lt (evalRev casc (evalRev flipZero q)) (by omega)]
  rw [hcasc_spec.2]
  congr 1
  have heq_iff : (∀ j < k, qBit (evalRev flipZero q) (reg + j) = true) ↔
      regValN q (fun j => reg + j) k = c := by
    constructor
    · intro h
      apply regValN_eq_of_testBit hc
      intro j hj
      have hj1 := h j hj
      rw [hflip_spec j hj] at hj1
      cases hb : qBit q (reg + j) <;> cases hcbit : c.testBit j <;>
        simp only [hb, hcbit, Bool.not_false, Bool.not_true, Bool.false_xor, Bool.true_xor] at hj1 ⊢ <;>
        first | rfl | exact False.elim (Bool.false_ne_true hj1)
    · intro h j hj
      rw [hflip_spec j hj, ← regValN_testBit q (fun i => reg + i) hj, h]
      cases c.testBit j <;> decide
  by_cases heq : regValN q (fun j => reg + j) k = c
  · rw [decide_eq_true heq, decide_eq_true (heq_iff.mpr heq)]
  · rw [decide_eq_false heq, decide_eq_false (mt heq_iff.mp heq)]

def mcxEqRegRev (W regA regB anc tgt k : ℕ) : List (RevGate W) :=
  if k < 2 then []
  else
    let eqBits := revLoop k (fun j =>
      safeX W (anc + j) ++ safeCnot W (regA + j) (anc + j) ++ safeCnot W (regB + j) (anc + j))
    let body := eqBits ++ mcxCascade W (fun j => anc + j) (anc + k) k
    bennett W body (fun _ => anc + k + (k - 2)) (fun _ => tgt) 1

lemma mcxEqRegRev_length_le (W regA regB anc tgt k : ℕ) :
    (mcxEqRegRev W regA regB anc tgt k).length ≤ 8 * k + 1 := by
  unfold mcxEqRegRev
  split_ifs
  · simp
  · dsimp only
    have hb := bennett_length_le W
      (revLoop k (fun j =>
        safeX W (anc + j) ++ safeCnot W (regA + j) (anc + j) ++ safeCnot W (regB + j) (anc + j)) ++
        mcxCascade W (fun j => anc + j) (anc + k) k)
      (fun _ => anc + k + (k - 2)) (fun _ => tgt) 1
    have h1 := revLoop_length_le k 3
      (fun j => safeX W (anc + j) ++ safeCnot W (regA + j) (anc + j) ++ safeCnot W (regB + j) (anc + j))
      (fun j _ => by
        simp only [List.length_append]
        have := safeX_length W (anc + j)
        have := safeCnot_length W (regA + j) (anc + j)
        have := safeCnot_length W (regB + j) (anc + j)
        omega)
    have h2 := mcxCascade_length_le W (fun j => anc + j) (anc + k) k
    simp only [List.length_append] at hb
    omega

lemma mcxEqRegRev_avoid (W : ℕ) (P : Fin W → Prop) (regA regB anc tgt k : ℕ)
    (hA : ∀ j < k, ∀ h : regA + j < W, ¬ P ⟨regA + j, h⟩)
    (hB : ∀ j < k, ∀ h : regB + j < W, ¬ P ⟨regB + j, h⟩)
    (ha : ∀ j < 2 * k - 1, ∀ h : anc + j < W, ¬ P ⟨anc + j, h⟩)
    (ht : ∀ h : tgt < W, ¬ P ⟨tgt, h⟩) :
    ∀ g ∈ mcxEqRegRev W regA regB anc tgt k, gateAvoids P g := by
  unfold mcxEqRegRev
  split_ifs with hk
  · intro g hg; simp at hg
  · apply bennett_avoid
    · intro g hg
      simp only [List.mem_append] at hg
      rcases hg with hg | hg
      · exact revLoop_avoid P k _ (fun j hj g' hg' => by
          simp only [List.mem_append] at hg'
          rcases hg' with (hg' | hg') | hg'
          · exact safeX_avoid P (ha j (by omega)) g' hg'
          · exact safeCnot_avoid P (hA j hj) (ha j (by omega)) g' hg'
          · exact safeCnot_avoid P (hB j hj) (ha j (by omega)) g' hg') g hg
      · exact mcxCascade_avoid W P (fun j => anc + j) (anc + k) k
          (fun j hj => ha j (by omega))
          (fun j hj h => by
            rw [show (⟨anc + k + j, h⟩ : Fin W) = ⟨anc + (k + j), by omega⟩ from Fin.ext (Nat.add_assoc _ _ _)]
            exact ha (k + j) (by omega) (by omega)) g hg
    · intro _ _ h
      rw [show (⟨anc + k + (k - 2), h⟩ : Fin W) = ⟨anc + (k + (k - 2)), by omega⟩ from Fin.ext (Nat.add_assoc _ _ _)]
      exact ha (k + (k - 2)) (by omega) (by omega)
    · intro _ _; exact ht

def gateWrites {n : ℕ} (P : Fin n → Prop) : RevGate n → Prop
  | .x i => P i
  | .cnot _ t _ => P t
  | .ccx _ _ t _ _ _ => P t

lemma safeX_writes {W a : ℕ} (P : Fin W → Prop) (ha : ∀ h : a < W, P ⟨a, h⟩) :
    ∀ g ∈ safeX W a, gateWrites P g := by
  unfold safeX; split_ifs with h
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg; exact ha h
  · intro g hg; simp at hg

lemma safeCnot_writes {W a b : ℕ} (P : Fin W → Prop) (hb : ∀ h : b < W, P ⟨b, h⟩) :
    ∀ g ∈ safeCnot W a b, gateWrites P g := by
  unfold safeCnot; split_ifs with h
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg; exact hb h.2.1
  · intro g hg; simp at hg

lemma safeCcx_writes {W a b c : ℕ} (P : Fin W → Prop) (hc : ∀ h : c < W, P ⟨c, h⟩) :
    ∀ g ∈ safeCcx W a b c, gateWrites P g := by
  unfold safeCcx; split_ifs with h
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg; exact hc h.2.2.1
  · intro g hg; simp at hg

lemma evalRev_preserves {n : ℕ} (P : Fin n → Prop) (c : List (RevGate n))
    (hc : ∀ g ∈ c, gateWrites P g) (q : Qubits n) (z : Fin n) (hz : ¬ P z) :
    evalRev c q z = q z := by
  induction c generalizing q with
  | nil => rfl
  | cons g gs ih =>
    rw [evalRev_cons, ih (fun g' hg' => hc g' (by simp [hg']))]
    have hg : gateWrites P g := hc g (by simp)
    cases g with
    | x i => have hne : z ≠ i := fun h => hz (h ▸ hg); simp [hne]
    | cnot _ t _ => have hne : z ≠ t := fun h => hz (h ▸ hg); simp [hne]
    | ccx _ _ t _ _ _ => have hne : z ≠ t := fun h => hz (h ▸ hg); simp [hne]

lemma mcxEqRegRev_spec (W regA regB anc tgt k : ℕ) (hk : 2 ≤ k)
    (hA_lt : regA + k ≤ W) (hB_lt : regB + k ≤ W)
    (ha_lt : anc + (2 * k - 1) ≤ W) (ht_lt : tgt < W)
    (hAa : regA + k ≤ anc ∨ anc + (2 * k - 1) ≤ regA)
    (hBa : regB + k ≤ anc ∨ anc + (2 * k - 1) ≤ regB)
    (hAt : tgt < regA ∨ regA + k ≤ tgt)
    (hBt : tgt < regB ∨ regB + k ≤ tgt)
    (hat : tgt < anc ∨ anc + (2 * k - 1) ≤ tgt)
    (q : Qubits W) (ha0 : ∀ j < 2 * k - 1, qBit q (anc + j) = false) :
    let q' := evalRev (mcxEqRegRev W regA regB anc tgt k) q
    (∀ z : Fin W, z.val ≠ tgt → q' z = q z) ∧
      qBit q' tgt = xor (qBit q tgt) (decide (∀ j < k, qBit q (regA + j) = qBit q (regB + j))) := by
  have hmc : mcxEqRegRev W regA regB anc tgt k =
      bennett W
        (revLoop k (fun j =>
          safeX W (anc + j) ++ safeCnot W (regA + j) (anc + j) ++ safeCnot W (regB + j) (anc + j)) ++
          mcxCascade W (fun j => anc + j) (anc + k) k)
        (fun _ => anc + k + (k - 2)) (fun _ => tgt) 1 := by
    unfold mcxEqRegRev; rw [if_neg (by omega)]
  rw [hmc]
  set Out : Fin W → Prop := fun z => z.val = tgt
  set eqBits := revLoop k (fun j =>
    safeX W (anc + j) ++ safeCnot W (regA + j) (anc + j) ++ safeCnot W (regB + j) (anc + j))
  set casc := mcxCascade W (fun j => anc + j) (anc + k) k
  have heq_writes : ∀ g ∈ eqBits, gateWrites (fun z : Fin W => anc ≤ z.val ∧ z.val < anc + k) g := by
    intro g hg
    simp only [eqBits, revLoop, List.mem_flatMap, List.mem_range] at hg
    rcases hg with ⟨j, hj, hgj⟩
    simp only [List.mem_append] at hgj
    rcases hgj with (hgj | hgj) | hgj
    · exact safeX_writes _ (fun _ => ⟨by simp, by simp; omega⟩) g hgj
    · exact safeCnot_writes _ (fun _ => ⟨by simp, by simp; omega⟩) g hgj
    · exact safeCnot_writes _ (fun _ => ⟨by simp, by simp; omega⟩) g hgj
  have heq_spec : ∀ j < k, qBit (evalRev eqBits q) (anc + j) =
      decide (qBit q (regA + j) = qBit q (regB + j)) := by
    have go : ∀ m ≤ k, ∀ j < m,
        qBit (evalRev (revLoop m (fun j =>
          safeX W (anc + j) ++ safeCnot W (regA + j) (anc + j) ++ safeCnot W (regB + j) (anc + j))) q)
          (anc + j) = decide (qBit q (regA + j) = qBit q (regB + j)) := by
      intro m hm
      induction m with
      | zero => intro _ hj; omega
      | succ m ih =>
        intro j hj
        rw [revLoop_succ, evalRev_append]
        set qm := evalRev (revLoop m (fun j =>
          safeX W (anc + j) ++ safeCnot W (regA + j) (anc + j) ++ safeCnot W (regB + j) (anc + j))) q
        have hqm_writes : ∀ g ∈ revLoop m (fun j =>
            safeX W (anc + j) ++ safeCnot W (regA + j) (anc + j) ++ safeCnot W (regB + j) (anc + j)),
            gateWrites (fun z : Fin W => anc ≤ z.val ∧ z.val < anc + m) g := by
          intro g hg
          simp only [revLoop, List.mem_flatMap, List.mem_range] at hg
          rcases hg with ⟨i, hi, hgi⟩
          simp only [List.mem_append] at hgi
          rcases hgi with (hgi | hgi) | hgi
          · exact safeX_writes _ (fun _ => ⟨by simp, by simp; omega⟩) g hgi
          · exact safeCnot_writes _ (fun _ => ⟨by simp, by simp; omega⟩) g hgi
          · exact safeCnot_writes _ (fun _ => ⟨by simp, by simp; omega⟩) g hgi
        by_cases hjm : j = m
        · subst hjm
          have hqm_anc : qm ⟨anc + j, by omega⟩ = false := by
            dsimp only [qm]
            rw [evalRev_preserves (fun z : Fin W => anc ≤ z.val ∧ z.val < anc + j) _ hqm_writes q
              ⟨anc + j, by omega⟩ (by simp), ← qBit_lt q (by omega)]
            exact ha0 j (by omega)
          have hqm_A : qm ⟨regA + j, by omega⟩ = q ⟨regA + j, by omega⟩ :=
            evalRev_preserves (fun z : Fin W => anc ≤ z.val ∧ z.val < anc + j) _ hqm_writes q
              ⟨regA + j, by omega⟩ (by simp; rcases hAa with h | h <;> omega)
          have hqm_B : qm ⟨regB + j, by omega⟩ = q ⟨regB + j, by omega⟩ :=
            evalRev_preserves (fun z : Fin W => anc ≤ z.val ∧ z.val < anc + j) _ hqm_writes q
              ⟨regB + j, by omega⟩ (by simp; rcases hBa with h | h <;> omega)
          have hne_Aa : regA + j ≠ anc + j := by rcases hAa with h | h <;> omega
          have hne_Ba : regB + j ≠ anc + j := by rcases hBa with h | h <;> omega
          rw [evalRev_append, evalRev_append, evalRev_safeX (by omega),
            evalRev_safeCnot (by omega) (by omega) hne_Aa,
            evalRev_safeCnot (by omega) (by omega) hne_Ba]
          have hfin_neA : (⟨regA + j, by omega⟩ : Fin W) ≠ ⟨anc + j, by omega⟩ :=
            Fin.ne_of_val_ne hne_Aa
          have hfin_neB : (⟨regB + j, by omega⟩ : Fin W) ≠ ⟨anc + j, by omega⟩ :=
            Fin.ne_of_val_ne hne_Ba
          rw [qBit_update, if_pos rfl, Function.update_of_ne hfin_neB, Function.update_of_ne hfin_neB,
            Function.update_self, Function.update_of_ne hfin_neA, Function.update_self,
            hqm_anc, hqm_A, hqm_B, qBit_lt q (by omega), qBit_lt q (by omega)]
          cases q ⟨regA + j, by omega⟩ <;> cases q ⟨regB + j, by omega⟩ <;> rfl
        · have hj' : j < m := by omega
          have ih' := ih (by omega) j hj'
          have hne_m : anc + j ≠ anc + m := by omega
          rw [evalRev_append, evalRev_append,
            evalRev_safeX (by omega), evalRev_safeCnot (by omega) (by omega) (by rcases hAa with h | h <;> omega),
            evalRev_safeCnot (by omega) (by omega) (by rcases hBa with h | h <;> omega)]
          rw [qBit_update, if_neg hne_m, qBit_update, if_neg hne_m, qBit_update, if_neg hne_m]
          exact ih'
    exact go k le_rfl
  have heq_casc_anc : ∀ j < k - 1, qBit (evalRev eqBits q) (anc + k + j) = false := by
    intro j hj
    rw [qBit_lt _ (by omega), evalRev_preserves (fun z : Fin W => anc ≤ z.val ∧ z.val < anc + k)
      eqBits heq_writes q ⟨anc + k + j, by omega⟩ (by dsimp only; omega), ← qBit_lt q (by omega), Nat.add_assoc]
    exact ha0 (k + j) (by omega)
  have hcasc_spec := mcxCascade_spec W (fun j => anc + j) (anc + k) k hk
    (fun j hj => by omega) (by omega) (fun i _ j _ h => by omega)
    (fun i hi j hj => by omega) (evalRev eqBits q) heq_casc_anc
  have heq_avoid : ∀ g ∈ eqBits, gateAvoids Out g :=
    revLoop_avoid Out k _ (fun j hj g hg => by
      simp only [List.mem_append] at hg
      rcases hg with (hg | hg) | hg
      · exact safeX_avoid Out (fun _ => by dsimp [Out]; rcases hat with h | h <;> omega) g hg
      · exact safeCnot_avoid Out (fun _ => by dsimp [Out]; rcases hAt with h | h <;> omega)
          (fun _ => by dsimp [Out]; rcases hat with h | h <;> omega) g hg
      · exact safeCnot_avoid Out (fun _ => by dsimp [Out]; rcases hBt with h | h <;> omega)
          (fun _ => by dsimp [Out]; rcases hat with h | h <;> omega) g hg)
  have hben := bennett_spec W Out (eqBits ++ casc) (fun _ => anc + k + (k - 2)) (fun _ => tgt) 1
    (fun g hg => by
      simp only [List.mem_append] at hg
      rcases hg with hg | hg
      · exact heq_avoid g hg
      · exact mcxCascade_avoid W Out (fun j => anc + j) (anc + k) k
          (fun j hj _ => by dsimp [Out]; rcases hat with h | h <;> omega)
          (fun j hj _ => by dsimp [Out]; rcases hat with h | h <;> omega) g hg)
    (fun _ _ => by omega) (fun _ _ => ht_lt)
    (fun _ _ => by dsimp [Out]; rcases hat with h | h <;> omega)
    (fun _ _ => by dsimp [Out]) (fun i hi j hj _ => by omega) q
  refine ⟨fun z hz => hben.1 z hz, ?_⟩
  dsimp only at hben
  rw [qBit_lt _ ht_lt, hben.2.1 0 (by omega), evalRev_append, ← qBit_lt q ht_lt,
    ← qBit_lt (evalRev casc (evalRev eqBits q)) (by omega)]
  rw [hcasc_spec.2]
  congr 1
  have heq_iff : (∀ j < k, qBit (evalRev eqBits q) (anc + j) = true) ↔
      (∀ j < k, qBit q (regA + j) = qBit q (regB + j)) := by
    constructor <;> intro h j hj
    · have := h j hj; rw [heq_spec j hj] at this; exact of_decide_eq_true this
    · rw [heq_spec j hj]; exact decide_eq_true (h j hj)
  by_cases heq : ∀ j < k, qBit q (regA + j) = qBit q (regB + j)
  · rw [decide_eq_true heq, decide_eq_true (heq_iff.mpr heq)]
  · rw [decide_eq_false heq, decide_eq_false (mt heq_iff.mp heq)]

-- 3.5 `rippleAddRev`, `addConstWithCarryRev`, `subIfGeConstRev`, `modAddConstRev`, `modReduceConstRev`
def rippleAddStep (W : ℕ) (A B S C : ℕ → ℕ) (j : ℕ) : List (RevGate W) :=
  safeCnot W (A j) (S j) ++
  safeCnot W (B j) (S j) ++
  safeCcx W (A j) (B j) (C (j + 1)) ++
  safeCcx W (C j) (S j) (C (j + 1)) ++
  safeCnot W (C j) (S j)

def rippleAddRev (W k : ℕ) (A B S C : ℕ → ℕ) : List (RevGate W) :=
  revLoop k (rippleAddStep W A B S C)

lemma rippleAddStep_length_le (W : ℕ) (A B S C : ℕ → ℕ) (j : ℕ) :
    (rippleAddStep W A B S C j).length ≤ 5 := by
  unfold rippleAddStep
  have := safeCnot_length W (A j) (S j)
  have := safeCnot_length W (B j) (S j)
  have := safeCcx_length W (A j) (B j) (C (j + 1))
  have := safeCcx_length W (C j) (S j) (C (j + 1))
  have := safeCnot_length W (C j) (S j)
  simp only [List.length_append]
  omega

lemma rippleAddRev_length_le (W k : ℕ) (A B S C : ℕ → ℕ) :
    (rippleAddRev W k A B S C).length ≤ 5 * k := by
  dsimp [rippleAddRev]
  simpa [Nat.mul_comm] using revLoop_length_le k 5 _ (fun j _ => rippleAddStep_length_le W _ _ _ _ j)

lemma rippleAddStep_avoid (W : ℕ) (P : Fin W → Prop) (A B S C : ℕ → ℕ) (j : ℕ)
    (hA : ∀ h : A j < W, ¬ P ⟨A j, h⟩) (hB : ∀ h : B j < W, ¬ P ⟨B j, h⟩)
    (hS : ∀ h : S j < W, ¬ P ⟨S j, h⟩) (hCj : ∀ h : C j < W, ¬ P ⟨C j, h⟩)
    (hCj1 : ∀ h : C (j + 1) < W, ¬ P ⟨C (j + 1), h⟩) :
    ∀ g ∈ rippleAddStep W A B S C j, gateAvoids P g := by
  intro g hg
  simp only [rippleAddStep, List.mem_append] at hg
  rcases hg with (((hg | hg) | hg) | hg) | hg
  · exact safeCnot_avoid P hA hS g hg
  · exact safeCnot_avoid P hB hS g hg
  · exact safeCcx_avoid P hA hB hCj1 g hg
  · exact safeCcx_avoid P hCj hS hCj1 g hg
  · exact safeCnot_avoid P hCj hS g hg

lemma rippleAddRev_avoid (W : ℕ) (P : Fin W → Prop) (k : ℕ) (A B S C : ℕ → ℕ)
    (hA : ∀ j < k, ∀ h : A j < W, ¬ P ⟨A j, h⟩)
    (hB : ∀ j < k, ∀ h : B j < W, ¬ P ⟨B j, h⟩)
    (hS : ∀ j < k, ∀ h : S j < W, ¬ P ⟨S j, h⟩)
    (hC : ∀ j ≤ k, ∀ h : C j < W, ¬ P ⟨C j, h⟩) :
    ∀ g ∈ rippleAddRev W k A B S C, gateAvoids P g :=
  revLoop_avoid P k _ (fun j hj =>
    rippleAddStep_avoid W P A B S C j (hA j hj) (hB j hj) (hS j hj) (hC j (by omega)) (hC (j + 1) (by omega)))

lemma rippleAddStep_writes (W : ℕ) (P : Fin W → Prop) (A B S C : ℕ → ℕ) (j : ℕ)
    (hS : ∀ h : S j < W, P ⟨S j, h⟩) (hCj1 : ∀ h : C (j + 1) < W, P ⟨C (j + 1), h⟩) :
    ∀ g ∈ rippleAddStep W A B S C j, gateWrites P g := by
  intro g hg
  simp only [rippleAddStep, List.mem_append] at hg
  rcases hg with (((hg | hg) | hg) | hg) | hg
  · exact safeCnot_writes P hS g hg
  · exact safeCnot_writes P hS g hg
  · exact safeCcx_writes P hCj1 g hg
  · exact safeCcx_writes P hCj1 g hg
  · exact safeCnot_writes P hS g hg

lemma evalRev_rippleAddStep (W : ℕ) (A B S C : ℕ → ℕ) (j : ℕ)
    (hA_lt : A j < W) (hB_lt : B j < W) (hS_lt : S j < W)
    (hC0_lt : C j < W) (hC1_lt : C (j + 1) < W)
    (hAB : A j ≠ B j) (hAS : A j ≠ S j) (hAC1 : A j ≠ C (j + 1))
    (hBS : B j ≠ S j) (hBC1 : B j ≠ C (j + 1))
    (hC0S : C j ≠ S j) (hC0C1 : C j ≠ C (j + 1)) (hSC1 : S j ≠ C (j + 1))
    (q : Qubits W) (hS0 : qBit q (S j) = false) (hC10 : qBit q (C (j + 1)) = false) :
    let q' := evalRev (rippleAddStep W A B S C j) q
    (∀ z : Fin W, z.val ≠ S j → z.val ≠ C (j + 1) → q' z = q z) ∧
      (qBit q' (S j)).toNat + 2 * (qBit q' (C (j + 1))).toNat =
        (qBit q (A j)).toNat + (qBit q (B j)).toNat + (qBit q (C j)).toNat := by
  intro q'
  constructor
  · intro z hzS hzC
    exact evalRev_preserves (fun x : Fin W => x.val = S j ∨ x.val = C (j + 1)) _
      (rippleAddStep_writes W _ A B S C j (fun _ => Or.inl rfl) (fun _ => Or.inr rfl))
      q z (by simp [hzS, hzC])
  · have hA_S : (⟨A j, hA_lt⟩ : Fin W) ≠ ⟨S j, hS_lt⟩ := Fin.ne_of_val_ne hAS
    have hB_S : (⟨B j, hB_lt⟩ : Fin W) ≠ ⟨S j, hS_lt⟩ := Fin.ne_of_val_ne hBS
    have hC0_S : (⟨C j, hC0_lt⟩ : Fin W) ≠ ⟨S j, hS_lt⟩ := Fin.ne_of_val_ne hC0S
    have hC1_S : (⟨C (j + 1), hC1_lt⟩ : Fin W) ≠ ⟨S j, hS_lt⟩ := Fin.ne_of_val_ne hSC1.symm
    have hA_C1 : (⟨A j, hA_lt⟩ : Fin W) ≠ ⟨C (j + 1), hC1_lt⟩ := Fin.ne_of_val_ne hAC1
    have hB_C1 : (⟨B j, hB_lt⟩ : Fin W) ≠ ⟨C (j + 1), hC1_lt⟩ := Fin.ne_of_val_ne hBC1
    have hC0_C1 : (⟨C j, hC0_lt⟩ : Fin W) ≠ ⟨C (j + 1), hC1_lt⟩ := Fin.ne_of_val_ne hC0C1
    rw [qBit_lt q' hS_lt, qBit_lt q' hC1_lt, qBit_lt q hA_lt, qBit_lt q hB_lt, qBit_lt q hC0_lt]
    rw [qBit_lt q hS_lt] at hS0
    rw [qBit_lt q hC1_lt] at hC10
    dsimp [q', rippleAddStep]
    simp only [evalRev_append, evalRev_safeCnot hA_lt hS_lt hAS,
      evalRev_safeCnot hB_lt hS_lt hBS,
      evalRev_safeCcx hA_lt hB_lt hC1_lt hAB hAC1 hBC1,
      evalRev_safeCcx hC0_lt hS_lt hC1_lt hC0S hC0C1 hSC1,
      evalRev_safeCnot hC0_lt hS_lt hC0S]
    simp only [Function.update_self, Function.update_of_ne hC1_S.symm,
      Function.update_of_ne hC1_S,
      Function.update_of_ne hA_S, Function.update_of_ne hB_S, Function.update_of_ne hC0_S,
      Function.update_of_ne hC0_C1, hS0, hC10]
    cases q ⟨A j, hA_lt⟩ <;> cases q ⟨B j, hB_lt⟩ <;> cases q ⟨C j, hC0_lt⟩ <;> rfl

lemma rippleAddRev_spec (W k : ℕ) (A B S C : ℕ → ℕ)
    (hA_lt : ∀ j < k, A j < W) (hB_lt : ∀ j < k, B j < W)
    (hS_lt : ∀ j < k, S j < W) (hC_lt : ∀ j ≤ k, C j < W)
    (hAB : ∀ j < k, A j ≠ B j)
    (hAS : ∀ i < k, ∀ j < k, A i ≠ S j)
    (hAC : ∀ i < k, ∀ j ≤ k, A i ≠ C j)
    (hBS : ∀ i < k, ∀ j < k, B i ≠ S j)
    (hBC : ∀ i < k, ∀ j ≤ k, B i ≠ C j)
    (hSC : ∀ i < k, ∀ j ≤ k, S i ≠ C j)
    (hS_inj : ∀ i < k, ∀ j < k, S i = S j → i = j)
    (hC_inj : ∀ i ≤ k, ∀ j ≤ k, C i = C j → i = j)
    (q : Qubits W)
    (hS0 : ∀ j < k, qBit q (S j) = false)
    (hC0 : ∀ j < k, qBit q (C (j + 1)) = false) :
    let q' := evalRev (rippleAddRev W k A B S C) q
    (∀ z : Fin W, (∀ j < k, z.val ≠ S j ∧ z.val ≠ C (j + 1)) → q' z = q z) ∧
      regValN q' S k + (qBit q' (C k)).toNat * 2 ^ k =
        regValN q A k + regValN q B k + (qBit q (C 0)).toNat := by
  have go : ∀ m ≤ k,
      let qm := evalRev (revLoop m (rippleAddStep W A B S C)) q
      (∀ z : Fin W, (∀ j < m, z.val ≠ S j ∧ z.val ≠ C (j + 1)) → qm z = q z) ∧
        regValN qm S m + (qBit qm (C m)).toNat * 2 ^ m =
          regValN q A m + regValN q B m + (qBit q (C 0)).toNat := by
    intro m hm
    induction m with
    | zero =>
      simp [revLoop_zero, regValN_zero]
    | succ m ih =>
      have ih' := ih (by omega)
      set qm := evalRev (revLoop m (rippleAddStep W A B S C)) q
      have hq' : evalRev (revLoop (m + 1) (rippleAddStep W A B S C)) q =
          evalRev (rippleAddStep W A B S C m) qm := by
        simp [revLoop_succ, qm]
      have hqm_S : qBit qm (S m) = false := by
        rw [qBit_lt qm (hS_lt m (by omega)), ih'.1 _ (fun j hj => by
          dsimp only; exact ⟨fun heq => by have := hS_inj m (by omega) j (by omega) heq; omega,
            fun heq => hSC m (by omega) (j + 1) (by omega) heq⟩),
          ← qBit_lt q (hS_lt m (by omega))]
        exact hS0 m (by omega)
      have hqm_C1 : qBit qm (C (m + 1)) = false := by
        rw [qBit_lt qm (hC_lt (m + 1) (by omega)), ih'.1 _ (fun j hj => by
          dsimp only; exact ⟨fun heq => hSC j (by omega) (m + 1) (by omega) heq.symm,
            fun heq => by have := hC_inj (m + 1) (by omega) (j + 1) (by omega) heq; omega⟩),
          ← qBit_lt q (hC_lt (m + 1) (by omega))]
        exact hC0 m (by omega)
      have hqm_A : qBit qm (A m) = qBit q (A m) := by
        rw [qBit_lt qm (hA_lt m (by omega)), ih'.1 _ (fun j hj => by
          dsimp only; exact ⟨hAS m (by omega) j (by omega), hAC m (by omega) (j + 1) (by omega)⟩),
          ← qBit_lt q (hA_lt m (by omega))]
      have hqm_B : qBit qm (B m) = qBit q (B m) := by
        rw [qBit_lt qm (hB_lt m (by omega)), ih'.1 _ (fun j hj => by
          dsimp only; exact ⟨hBS m (by omega) j (by omega), hBC m (by omega) (j + 1) (by omega)⟩),
          ← qBit_lt q (hB_lt m (by omega))]
      have hstep := evalRev_rippleAddStep W A B S C m
        (hA_lt m (by omega)) (hB_lt m (by omega)) (hS_lt m (by omega))
        (hC_lt m (by omega)) (hC_lt (m + 1) (by omega))
        (hAB m (by omega)) (hAS m (by omega) m (by omega)) (hAC m (by omega) (m + 1) (by omega))
        (hBS m (by omega) m (by omega)) (hBC m (by omega) (m + 1) (by omega))
        (fun heq => hSC m (by omega) m (by omega) heq.symm)
        (fun heq => by have := hC_inj m (by omega) (m + 1) (by omega) heq; omega)
        (hSC m (by omega) (m + 1) (by omega)) qm hqm_S hqm_C1
      rw [hq']
      constructor
      · intro z hz
        rw [hstep.1 z (hz m (Nat.lt_succ_self m)).1 (hz m (Nat.lt_succ_self m)).2]
        exact ih'.1 z (fun j hj => hz j (by omega))
      · have hS_frame : regValN (evalRev (rippleAddStep W A B S C m) qm) S m = regValN qm S m := by
          apply regValN_eq_of_eq
          intro j hj
          rw [qBit_lt _ (hS_lt j (by omega)), hstep.1 _
            (fun heq => by have := hS_inj j (by omega) m (by omega) heq; omega)
            (fun heq => hSC j (by omega) (m + 1) (by omega) heq),
            ← qBit_lt qm (hS_lt j (by omega))]
        rw [regValN_succ, hS_frame, regValN_succ q A m, regValN_succ q B m]
        have hstep_nat := hstep.2
        rw [hqm_A, hqm_B] at hstep_nat
        have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        rw [hpow]
        have hstep_scaled : ((qBit (evalRev (rippleAddStep W A B S C m) qm) (S m)).toNat +
            2 * (qBit (evalRev (rippleAddStep W A B S C m) qm) (C (m + 1))).toNat) * 2 ^ m =
            ((qBit q (A m)).toNat + (qBit q (B m)).toNat + (qBit qm (C m)).toNat) * 2 ^ m :=
          congrArg (· * 2 ^ m) hstep_nat
        linarith [ih'.2, hstep_scaled]
  exact go k le_rfl

lemma rippleAddRev_mod_and_carry (W k : ℕ) (A B S C : ℕ → ℕ)
    (hA_lt : ∀ j < k, A j < W) (hB_lt : ∀ j < k, B j < W)
    (hS_lt : ∀ j < k, S j < W) (hC_lt : ∀ j ≤ k, C j < W)
    (hAB : ∀ j < k, A j ≠ B j)
    (hAS : ∀ i < k, ∀ j < k, A i ≠ S j) (hAC : ∀ i < k, ∀ j ≤ k, A i ≠ C j)
    (hBS : ∀ i < k, ∀ j < k, B i ≠ S j) (hBC : ∀ i < k, ∀ j ≤ k, B i ≠ C j)
    (hSC : ∀ i < k, ∀ j ≤ k, S i ≠ C j)
    (hS_inj : ∀ i < k, ∀ j < k, S i = S j → i = j)
    (hC_inj : ∀ i ≤ k, ∀ j ≤ k, C i = C j → i = j)
    (q : Qubits W) (hS0 : ∀ j < k, qBit q (S j) = false)
    (hC0 : ∀ j < k, qBit q (C (j + 1)) = false) :
    let q' := evalRev (rippleAddRev W k A B S C) q
    regValN q' S k = (regValN q A k + regValN q B k + (qBit q (C 0)).toNat) % 2 ^ k ∧
      qBit q' (C k) = decide (2 ^ k ≤ regValN q A k + regValN q B k + (qBit q (C 0)).toNat) := by
  intro q'
  have hspec := (rippleAddRev_spec W k A B S C hA_lt hB_lt hS_lt hC_lt
    hAB hAS hAC hBS hBC hSC hS_inj hC_inj q hS0 hC0).2
  have hS_lt_pow : regValN q' S k < 2 ^ k := regValN_lt q' S k
  have hA_lt_pow : regValN q A k < 2 ^ k := regValN_lt q A k
  have hB_lt_pow : regValN q B k < 2 ^ k := regValN_lt q B k
  have hC0_le : (qBit q (C 0)).toNat ≤ 1 := Bool.toNat_le _
  constructor
  · have hmod := congrArg (· % 2 ^ k) hspec
    dsimp only [q']
    simpa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by simpa [q'] using hS_lt_pow)] using hmod
  · cases hc : qBit q' (C k)
    · rw [hc] at hspec; simp only [Bool.toNat_false, zero_mul, add_zero] at hspec
      have hspec' : regValN q' S k = regValN q A k + regValN q B k + (qBit q (C 0)).toNat := hspec
      simp [decide_eq_false (by omega : ¬ 2 ^ k ≤ regValN q A k + regValN q B k + (qBit q (C 0)).toNat)]
    · rw [hc] at hspec; simp only [Bool.toNat_true, one_mul] at hspec
      have hspec' : regValN q' S k + 2 ^ k = regValN q A k + regValN q B k + (qBit q (C 0)).toNat := hspec
      simp [decide_eq_true (by omega : 2 ^ k ≤ regValN q A k + regValN q B k + (qBit q (C 0)).toNat)]

lemma not_p_of_eq {W x y : ℕ} (hxy : x = y) {P : Fin W → Prop} {hx : x < W}
    (hp : ∀ hy : y < W, ¬ P ⟨y, hy⟩) : ¬ P ⟨x, hx⟩ := by
  subst hxy; exact hp hx

-- Constant addition / subtraction with carry-in:
-- `scr` uses `3 * k + 1` wires (`B: k`, `S: k`, `C: k + 1`).
def addConstWithCarryRev (W : ℕ) (reg : ℕ → ℕ) (bval : ℕ) (c0 : Bool) (scr dst k : ℕ) :
    List (RevGate W) :=
  let body := initNatRev W bval k scr ++
    (if c0 then safeX W (scr + 2 * k) else []) ++
    rippleAddRev W k reg (fun j => scr + j) (fun j => scr + k + j) (fun j => scr + 2 * k + j)
  bennett W body (fun j => scr + k + j) (fun j => dst + j) k

lemma addConstWithCarryRev_length_le (W : ℕ) (reg : ℕ → ℕ) (bval : ℕ) (c0 : Bool)
    (scr dst k : ℕ) :
    (addConstWithCarryRev W reg bval c0 scr dst k).length ≤ 13 * k + 2 := by
  unfold addConstWithCarryRev; dsimp only
  have hb := bennett_length_le W
    (initNatRev W bval k scr ++ (if c0 then safeX W (scr + 2 * k) else []) ++
      rippleAddRev W k reg (fun j => scr + j) (fun j => scr + k + j) (fun j => scr + 2 * k + j))
    (fun j => scr + k + j) (fun j => dst + j) k
  have h1 := initNatRev_length_le W bval k scr
  have h2 : (if c0 then safeX W (scr + 2 * k) else []).length ≤ 1 := by
    split_ifs <;> [exact safeX_length W _; simp]
  have h3 := rippleAddRev_length_le W k reg (fun j => scr + j)
    (fun j => scr + k + j) (fun j => scr + 2 * k + j)
  simp only [List.length_append] at hb
  omega

lemma addConstWithCarryRev_avoid (W : ℕ) (P : Fin W → Prop) (reg : ℕ → ℕ) (bval : ℕ)
    (c0 : Bool) (scr dst k : ℕ)
    (hr : ∀ j < k, ∀ h : reg j < W, ¬ P ⟨reg j, h⟩)
    (hs : ∀ j < 3 * k + 1, ∀ h : scr + j < W, ¬ P ⟨scr + j, h⟩)
    (hd : ∀ j < k, ∀ h : dst + j < W, ¬ P ⟨dst + j, h⟩) :
    ∀ g ∈ addConstWithCarryRev W reg bval c0 scr dst k, gateAvoids P g := by
  unfold addConstWithCarryRev
  apply bennett_avoid
  · intro g hg
    simp only [List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    · exact initNatRev_avoid W P bval k scr (fun j hj => hs j (by omega)) g hg
    · split_ifs at hg
      · exact safeX_avoid P (hs (2 * k) (by omega)) g hg
      · simp at hg
    · exact rippleAddRev_avoid W P k reg (fun j => scr + j) (fun j => scr + k + j)
        (fun j => scr + 2 * k + j) hr
        (fun j hj h => hs j (by omega) h)
        (fun j hj _ => not_p_of_eq (Nat.add_assoc _ _ _) (hs (k + j) (by omega)))
        (fun j hj _ => not_p_of_eq (Nat.add_assoc _ _ _) (hs (2 * k + j) (by omega)))
        g hg
  · intro j hj _; exact not_p_of_eq (Nat.add_assoc _ _ _) (hs (k + j) (by omega))
  · exact hd

lemma addConstWithCarryRev_spec (W : ℕ) (reg : ℕ → ℕ) (bval : ℕ) (c0 : Bool)
    (scr dst k : ℕ)
    (hr_lt : ∀ j < k, reg j < W) (hs_lt : scr + (3 * k + 1) ≤ W) (hd_lt : dst + k ≤ W)
    (hrs : ∀ i < k, ∀ j < 3 * k + 1, reg i ≠ scr + j)
    (hrd : ∀ i < k, ∀ j < k, reg i ≠ dst + j)
    (hsd : scr + (3 * k + 1) ≤ dst ∨ dst + k ≤ scr)
    (hbval : bval < 2 ^ k) (q : Qubits W)
    (hs0 : ∀ j < 3 * k + 1, qBit q (scr + j) = false) :
    let q' := evalRev (addConstWithCarryRev W reg bval c0 scr dst k) q
    (∀ z : Fin W, (z.val < dst ∨ dst + k ≤ z.val) → q' z = q z) ∧
      (∀ j < k, qBit q' (dst + j) = xor (qBit q (dst + j))
        (((regValN q reg k + bval + c0.toNat) % 2 ^ k).testBit j)) := by
  unfold addConstWithCarryRev
  set Out : Fin W → Prop := fun z => dst ≤ z.val ∧ z.val < dst + k
  set body := initNatRev W bval k scr ++
    (if c0 then safeX W (scr + 2 * k) else []) ++
    rippleAddRev W k reg (fun j => scr + j) (fun j => scr + k + j) (fun j => scr + 2 * k + j)
  have hbody_avoid : ∀ g ∈ body, gateAvoids Out g := by
    intro g hg
    simp only [body, List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    · exact initNatRev_avoid W Out bval k scr
        (fun j hj _ => by dsimp [Out]; rcases hsd with h | h <;> omega) g hg
    · split_ifs at hg
      · exact safeX_avoid Out (fun _ => by dsimp [Out]; rcases hsd with h | h <;> omega) g hg
      · simp at hg
    · exact rippleAddRev_avoid W Out k reg (fun j => scr + j) (fun j => scr + k + j)
        (fun j => scr + 2 * k + j)
        (fun i hi hlt => by
          dsimp [Out]; rintro ⟨h1, h2⟩
          exact hrd i hi (reg i - dst) (by omega) (by omega))
        (fun j hj _ => by dsimp [Out]; rcases hsd with h | h <;> omega)
        (fun j hj _ => by dsimp [Out]; rcases hsd with h | h <;> omega)
        (fun j hj _ => by dsimp [Out]; rcases hsd with h | h <;> omega) g hg
  have hben := bennett_spec W Out body (fun j => scr + k + j) (fun j => dst + j) k
    hbody_avoid
    (fun j hj => by omega) (fun j hj => by omega)
    (fun j hj => by dsimp [Out]; rcases hsd with h | h <;> omega)
    (fun j hj => by dsimp [Out]; omega)
    (fun i _ j _ h => by omega) q
  set q1 := evalRev (initNatRev W bval k scr) q
  set q2 := evalRev (if c0 then safeX W (scr + 2 * k) else []) q1
  set q3 := evalRev (rippleAddRev W k reg (fun j => scr + j) (fun j => scr + k + j) (fun j => scr + 2 * k + j)) q2
  have hq3_eq : evalRev body q = q3 := by simp [body, q1, q2, q3]
  have hq1_spec := initNatRev_spec W bval k scr (by omega) q
  have hq2_S0 : ∀ j < k, qBit q2 (scr + k + j) = false := by
    intro j hj
    have hq1_j : qBit q1 (scr + k + j) = false := by
      dsimp only [q1]
      rw [qBit_lt _ (by omega), hq1_spec.1 _ (Or.inr (by dsimp; omega)), ← qBit_lt q (by omega), Nat.add_assoc]
      exact hs0 (k + j) (by omega)
    dsimp [q2]; split_ifs
    · rw [evalRev_safeX (by omega), qBit_update, if_neg (by omega), hq1_j]
    · exact hq1_j
  have hq2_C0 : ∀ j < k, qBit q2 (scr + 2 * k + (j + 1)) = false := by
    intro j hj
    have hq1_j : qBit q1 (scr + 2 * k + (j + 1)) = false := by
      dsimp only [q1]
      rw [qBit_lt _ (by omega), hq1_spec.1 _ (Or.inr (by dsimp; omega)), ← qBit_lt q (by omega), Nat.add_assoc]
      exact hs0 (2 * k + (j + 1)) (by omega)
    dsimp [q2]; split_ifs
    · rw [evalRev_safeX (by omega), qBit_update, if_neg (by omega), hq1_j]
    · exact hq1_j
  have hq2_reg : regValN q2 reg k = regValN q reg k := by
    apply regValN_eq_of_eq; intro j hj
    have hq1_j : qBit q1 (reg j) = qBit q (reg j) := by
      dsimp only [q1]
      rw [qBit_lt _ (hr_lt j hj), hq1_spec.1 _ (by
        by_cases hlt : reg j < scr
        · exact Or.inl hlt
        · right; by_contra hge
          exact hrs j hj (reg j - scr) (by dsimp at hge; omega) (by dsimp at hge ⊢; omega)),
        ← qBit_lt q (hr_lt j hj)]
    dsimp [q2]; split_ifs
    · rw [evalRev_safeX (by omega), qBit_update, if_neg (fun h => hrs j hj (2 * k) (by omega) h), hq1_j]
    · exact hq1_j
  have hq2_B : regValN q2 (fun j => scr + j) k = bval := by
    apply regValN_eq_of_testBit hbval
    intro j hj
    have hq1_j : qBit q1 (scr + j) = bval.testBit j := by
      rw [hq1_spec.2 j hj, hs0 j (by omega), Bool.false_xor]
    dsimp [q2]; split_ifs
    · rw [evalRev_safeX (by omega), qBit_update, if_neg (by omega), hq1_j]
    · exact hq1_j
  have hq2_c0 : (qBit q2 (scr + 2 * k)).toNat = c0.toNat := by
    have hq1_c0 : qBit q1 (scr + 2 * k) = false := by
      dsimp only [q1]
      rw [qBit_lt _ (by omega), hq1_spec.1 _ (Or.inr (by dsimp; omega)), ← qBit_lt q (by omega)]
      exact hs0 (2 * k) (by omega)
    dsimp [q2]; split_ifs with hc
    · subst hc; rw [evalRev_safeX (by omega), qBit_update, if_pos rfl, ← qBit_lt q1 (by omega), hq1_c0]; rfl
    · rw [evalRev_nil, hq1_c0, Bool.eq_false_iff.mpr hc]
  have hq3_spec := (rippleAddRev_mod_and_carry W k reg (fun j => scr + j)
    (fun j => scr + k + j) (fun j => scr + 2 * k + j)
    hr_lt (fun j hj => by omega) (fun j hj => by omega) (fun j hj => by omega)
    (fun j hj h => hrs j hj j (by omega) h)
    (fun i hi j hj h => hrs i hi (k + j) (by omega) (by omega))
    (fun i hi j hj h => hrs i hi (2 * k + j) (by omega) (by omega))
    (fun i hi j hj h => by omega) (fun i hi j hj h => by omega) (fun i hi j hj h => by omega)
    (fun i hi j hj h => by omega) (fun i hi j hj h => by omega)
    q2 hq2_S0 hq2_C0).1
  rw [hq2_reg, hq2_B, show scr + 2 * k + 0 = scr + 2 * k from Nat.add_zero _, hq2_c0] at hq3_spec
  refine ⟨fun z hz => hben.1 z (by dsimp [Out]; omega), fun j hj => ?_⟩
  rw [qBit_lt _ (by omega), hben.2.1 j hj, qBit_lt q (by omega), hq3_eq]
  dsimp only [q3]
  rw [← qBit_lt (evalRev (rippleAddRev W k reg (fun j => scr + j) (fun j => scr + k + j)
    (fun j => scr + 2 * k + j)) q2) (by omega),
    ← regValN_testBit _ (fun i => scr + k + i) hj, hq3_spec]

-- Addition of two `k`-bit registers into `dst` (XORed): `scr` uses `2 * k + 1` wires (`S: k, C: k+1`).
def addRegRev (W : ℕ) (regA regB : ℕ → ℕ) (scr dst k : ℕ) : List (RevGate W) :=
  let body := rippleAddRev W k regA regB (fun j => scr + j) (fun j => scr + k + j)
  bennett W body (fun j => scr + j) (fun j => dst + j) k

lemma addRegRev_length_le (W : ℕ) (regA regB : ℕ → ℕ) (scr dst k : ℕ) :
    (addRegRev W regA regB scr dst k).length ≤ 11 * k := by
  unfold addRegRev; dsimp only
  have hb := bennett_length_le W (rippleAddRev W k regA regB (fun j => scr + j) (fun j => scr + k + j))
    (fun j => scr + j) (fun j => dst + j) k
  have hr := rippleAddRev_length_le W k regA regB (fun j => scr + j) (fun j => scr + k + j)
  omega

lemma addRegRev_avoid (W : ℕ) (P : Fin W → Prop) (regA regB : ℕ → ℕ) (scr dst k : ℕ)
    (hA : ∀ j < k, ∀ h : regA j < W, ¬ P ⟨regA j, h⟩)
    (hB : ∀ j < k, ∀ h : regB j < W, ¬ P ⟨regB j, h⟩)
    (hs : ∀ j < 2 * k + 1, ∀ h : scr + j < W, ¬ P ⟨scr + j, h⟩)
    (hd : ∀ j < k, ∀ h : dst + j < W, ¬ P ⟨dst + j, h⟩) :
    ∀ g ∈ addRegRev W regA regB scr dst k, gateAvoids P g := by
  unfold addRegRev
  apply bennett_avoid
  · exact rippleAddRev_avoid W P k regA regB (fun j => scr + j) (fun j => scr + k + j)
      hA hB (fun j hj h => hs j (by omega) h)
      (fun j hj _ => not_p_of_eq (Nat.add_assoc _ _ _) (hs (k + j) (by omega)))
  · intro j hj h; exact hs j (by omega) h
  · exact hd

lemma addRegRev_spec (W : ℕ) (regA regB : ℕ → ℕ) (scr dst k : ℕ)
    (hA_lt : ∀ j < k, regA j < W) (hB_lt : ∀ j < k, regB j < W)
    (hs_lt : scr + (2 * k + 1) ≤ W) (hd_lt : dst + k ≤ W)
    (hAB : ∀ j < k, regA j ≠ regB j)
    (hAs : ∀ i < k, ∀ j < 2 * k + 1, regA i ≠ scr + j)
    (hBs : ∀ i < k, ∀ j < 2 * k + 1, regB i ≠ scr + j)
    (hAd : ∀ i < k, ∀ j < k, regA i ≠ dst + j)
    (hBd : ∀ i < k, ∀ j < k, regB i ≠ dst + j)
    (hsd : scr + (2 * k + 1) ≤ dst ∨ dst + k ≤ scr)
    (q : Qubits W) (hs0 : ∀ j < 2 * k + 1, qBit q (scr + j) = false) :
    let q' := evalRev (addRegRev W regA regB scr dst k) q
    (∀ z : Fin W, (z.val < dst ∨ dst + k ≤ z.val) → q' z = q z) ∧
      (∀ j < k, qBit q' (dst + j) = xor (qBit q (dst + j))
        (((regValN q regA k + regValN q regB k) % 2 ^ k).testBit j)) := by
  unfold addRegRev
  set Out : Fin W → Prop := fun z => dst ≤ z.val ∧ z.val < dst + k
  set body := rippleAddRev W k regA regB (fun j => scr + j) (fun j => scr + k + j)
  have hbody_avoid : ∀ g ∈ body, gateAvoids Out g :=
    rippleAddRev_avoid W Out k regA regB (fun j => scr + j) (fun j => scr + k + j)
      (fun i hi hlt => by dsimp [Out]; rintro ⟨h1, h2⟩; exact hAd i hi (regA i - dst) (by omega) (by omega))
      (fun i hi hlt => by dsimp [Out]; rintro ⟨h1, h2⟩; exact hBd i hi (regB i - dst) (by omega) (by omega))
      (fun j hj _ => by dsimp [Out]; rcases hsd with h | h <;> omega)
      (fun j hj _ => by dsimp [Out]; rcases hsd with h | h <;> omega)
  have hben := bennett_spec W Out body (fun j => scr + j) (fun j => dst + j) k
    hbody_avoid (fun j hj => by omega) (fun j hj => by omega)
    (fun j hj => by dsimp [Out]; rcases hsd with h | h <;> omega)
    (fun j hj => by dsimp [Out]; omega)
    (fun i _ j _ h => by omega) q
  have hrip := (rippleAddRev_mod_and_carry W k regA regB (fun j => scr + j) (fun j => scr + k + j)
    hA_lt hB_lt (fun j hj => by omega) (fun j hj => by omega) hAB
    (fun i hi j hj h => hAs i hi j (by omega) h)
    (fun i hi j hj h => hAs i hi (k + j) (by omega) (by omega))
    (fun i hi j hj h => hBs i hi j (by omega) h)
    (fun i hi j hj h => hBs i hi (k + j) (by omega) (by omega))
    (fun i hi j hj h => by omega) (fun i hi j hj h => by omega) (fun i hi j hj h => by omega)
    q (fun j hj => hs0 j (by omega)) (fun j hj => by rw [Nat.add_assoc]; exact hs0 (k + (j + 1)) (by omega))).1
  rw [show scr + k + 0 = scr + k from Nat.add_zero _, hs0 k (by omega), Bool.toNat_false, Nat.add_zero] at hrip
  refine ⟨fun z hz => hben.1 z (by dsimp [Out]; omega), fun j hj => ?_⟩
  rw [qBit_lt _ (by omega), hben.2.1 j hj, qBit_lt q (by omega),
    ← qBit_lt (evalRev body q) (by omega), ← regValN_testBit _ (fun i => scr + i) hj, hrip]

-- Conditional subtraction: computes `(if M ≤ val inReg then val inReg - M else val inReg)` into `dst` (XORed).
-- `scr` uses `4 * k + 1` wires (`B: k`, `S: k`, `C: k + 1`, `D: k`).
def subIfGeConstRev (W : ℕ) (inReg : ℕ → ℕ) (M scr dst k : ℕ) : List (RevGate W) :=
  let b := scr
  let s := scr + k
  let c := scr + 2 * k
  let d := scr + 3 * k + 1
  let body := initNatRev W (2 ^ k - 1 - M) k b ++
    safeX W c ++
    rippleAddRev W k inReg (fun j => b + j) (fun j => s + j) (fun j => c + j) ++
    ctrlCopyN W (c + k) (fun j => s + j) (fun j => d + j) k ++
    safeX W (c + k) ++
    ctrlCopyN W (c + k) inReg (fun j => d + j) k
  bennett W body (fun j => d + j) (fun j => dst + j) k

lemma subIfGeConstRev_length_le (W : ℕ) (inReg : ℕ → ℕ) (M scr dst k : ℕ) :
    (subIfGeConstRev W inReg M scr dst k).length ≤ 17 * k + 4 := by
  unfold subIfGeConstRev; dsimp only
  have hb := bennett_length_le W
    (initNatRev W (2 ^ k - 1 - M) k scr ++ safeX W (scr + 2 * k) ++
      rippleAddRev W k inReg (fun j => scr + j) (fun j => scr + k + j) (fun j => scr + 2 * k + j) ++
      ctrlCopyN W (scr + 2 * k + k) (fun j => scr + k + j) (fun j => scr + 3 * k + 1 + j) k ++
      safeX W (scr + 2 * k + k) ++
      ctrlCopyN W (scr + 2 * k + k) inReg (fun j => scr + 3 * k + 1 + j) k)
    (fun j => scr + 3 * k + 1 + j) (fun j => dst + j) k
  have h1 := initNatRev_length_le W (2 ^ k - 1 - M) k scr
  have h2 := safeX_length W (scr + 2 * k)
  have h3 := rippleAddRev_length_le W k inReg (fun j => scr + j) (fun j => scr + k + j) (fun j => scr + 2 * k + j)
  have h4 := ctrlCopyN_length_le W (scr + 2 * k + k) (fun j => scr + k + j) (fun j => scr + 3 * k + 1 + j) k
  have h5 := safeX_length W (scr + 2 * k + k)
  have h6 := ctrlCopyN_length_le W (scr + 2 * k + k) inReg (fun j => scr + 3 * k + 1 + j) k
  simp only [List.length_append] at hb
  omega

lemma subIfGeConstRev_avoid (W : ℕ) (P : Fin W → Prop) (inReg : ℕ → ℕ) (M scr dst k : ℕ)
    (hi : ∀ j < k, ∀ h : inReg j < W, ¬ P ⟨inReg j, h⟩)
    (hs : ∀ j < 4 * k + 1, ∀ h : scr + j < W, ¬ P ⟨scr + j, h⟩)
    (hd : ∀ j < k, ∀ h : dst + j < W, ¬ P ⟨dst + j, h⟩) :
    ∀ g ∈ subIfGeConstRev W inReg M scr dst k, gateAvoids P g := by
  unfold subIfGeConstRev
  apply bennett_avoid
  · intro g hg
    simp only [List.mem_append] at hg
    rcases hg with ((((hg | hg) | hg) | hg) | hg) | hg
    · exact initNatRev_avoid W P _ k scr (fun j hj => hs j (by omega)) g hg
    · exact safeX_avoid P (hs (2 * k) (by omega)) g hg
    · exact rippleAddRev_avoid W P k inReg (fun j => scr + j) (fun j => scr + k + j)
        (fun j => scr + 2 * k + j) hi
        (fun j hj h => hs j (by omega) h)
        (fun j hj _ => not_p_of_eq (Nat.add_assoc _ _ _) (hs (k + j) (by omega)))
        (fun j hj _ => not_p_of_eq (Nat.add_assoc _ _ _) (hs (2 * k + j) (by omega)))
        g hg
    · exact ctrlCopyN_avoid W P (scr + 2 * k + k) (fun j => scr + k + j) (fun j => scr + 3 * k + 1 + j) k
        (fun _ => not_p_of_eq (by omega) (hs (3 * k) (by omega)))
        (fun j hj _ => not_p_of_eq (by omega) (hs (k + j) (by omega)))
        (fun j hj _ => not_p_of_eq (by omega) (hs (3 * k + 1 + j) (by omega)))
        g hg
    · exact safeX_avoid P (fun _ => not_p_of_eq (by omega) (hs (3 * k) (by omega))) g hg
    · exact ctrlCopyN_avoid W P (scr + 2 * k + k) inReg (fun j => scr + 3 * k + 1 + j) k
        (fun _ => not_p_of_eq (by omega) (hs (3 * k) (by omega)))
        hi
        (fun j hj _ => not_p_of_eq (by omega) (hs (3 * k + 1 + j) (by omega)))
        g hg
  · intro j hj _; exact not_p_of_eq (by omega) (hs (3 * k + 1 + j) (by omega))
  · exact hd

lemma subIfGeConstRev_spec (W : ℕ) (inReg : ℕ → ℕ) (M scr dst k : ℕ)
    (hi_lt : ∀ j < k, inReg j < W) (hs_lt : scr + (4 * k + 1) ≤ W) (hd_lt : dst + k ≤ W)
    (his : ∀ i < k, ∀ j < 4 * k + 1, inReg i ≠ scr + j)
    (hid : ∀ i < k, ∀ j < k, inReg i ≠ dst + j)
    (hsd : scr + (4 * k + 1) ≤ dst ∨ dst + k ≤ scr)
    (hM : M < 2 ^ k) (q : Qubits W)
    (hs0 : ∀ j < 4 * k + 1, qBit q (scr + j) = false) :
    let q' := evalRev (subIfGeConstRev W inReg M scr dst k) q
    (∀ z : Fin W, (z.val < dst ∨ dst + k ≤ z.val) → q' z = q z) ∧
      (∀ j < k, qBit q' (dst + j) = xor (qBit q (dst + j))
        ((if M ≤ regValN q inReg k then regValN q inReg k - M else regValN q inReg k).testBit j)) := by
  unfold subIfGeConstRev
  set Out : Fin W → Prop := fun z => dst ≤ z.val ∧ z.val < dst + k
  set b := scr
  set s := scr + k
  set c := scr + 2 * k
  set d := scr + 3 * k + 1
  set body := initNatRev W (2 ^ k - 1 - M) k b ++
    safeX W c ++
    rippleAddRev W k inReg (fun j => b + j) (fun j => s + j) (fun j => c + j) ++
    ctrlCopyN W (c + k) (fun j => s + j) (fun j => d + j) k ++
    safeX W (c + k) ++
    ctrlCopyN W (c + k) inReg (fun j => d + j) k
  have hbody_avoid : ∀ g ∈ body, gateAvoids Out g := by
    intro g hg
    simp only [body, List.mem_append] at hg
    rcases hg with ((((hg | hg) | hg) | hg) | hg) | hg
    · exact initNatRev_avoid W Out _ k b (fun j hj _ => by dsimp [Out]; rcases hsd with h | h <;> omega) g hg
    · exact safeX_avoid Out (fun _ => by dsimp [Out]; rcases hsd with h | h <;> omega) g hg
    · exact rippleAddRev_avoid W Out k inReg (fun j => b + j) (fun j => s + j) (fun j => c + j)
        (fun i hi hlt => by dsimp [Out]; rintro ⟨h1, h2⟩; exact hid i hi (inReg i - dst) (by omega) (by omega))
        (fun j hj _ => by dsimp [Out]; rcases hsd with h | h <;> omega)
        (fun j hj _ => by dsimp [Out]; rcases hsd with h | h <;> omega)
        (fun j hj _ => by dsimp [Out]; rcases hsd with h | h <;> omega) g hg
    · exact ctrlCopyN_avoid W Out (c + k) (fun j => s + j) (fun j => d + j) k
        (fun _ => by dsimp [Out]; rcases hsd with h | h <;> omega)
        (fun j hj _ => by dsimp [Out]; rcases hsd with h | h <;> omega)
        (fun j hj _ => by dsimp [Out]; rcases hsd with h | h <;> omega) g hg
    · exact safeX_avoid Out (fun _ => by dsimp [Out]; rcases hsd with h | h <;> omega) g hg
    · exact ctrlCopyN_avoid W Out (c + k) inReg (fun j => d + j) k
        (fun _ => by dsimp [Out]; rcases hsd with h | h <;> omega)
        (fun i hi hlt => by dsimp [Out]; rintro ⟨h1, h2⟩; exact hid i hi (inReg i - dst) (by omega) (by omega))
        (fun j hj _ => by dsimp [Out]; rcases hsd with h | h <;> omega) g hg
  have hben := bennett_spec W Out body (fun j => d + j) (fun j => dst + j) k
    hbody_avoid (fun j hj => by omega) (fun j hj => by omega)
    (fun j hj => by dsimp [Out]; rcases hsd with h | h <;> omega)
    (fun j hj => by dsimp [Out]; omega)
    (fun i _ j _ h => by omega) q
  set q1 := evalRev (initNatRev W (2 ^ k - 1 - M) k b) q
  set q2 := evalRev (safeX W c) q1
  set q3 := evalRev (rippleAddRev W k inReg (fun j => b + j) (fun j => s + j) (fun j => c + j)) q2
  set q4 := evalRev (ctrlCopyN W (c + k) (fun j => s + j) (fun j => d + j) k) q3
  set q5 := evalRev (safeX W (c + k)) q4
  set q6 := evalRev (ctrlCopyN W (c + k) inReg (fun j => d + j) k) q5
  have hq6_eq : evalRev body q = q6 := by simp [body, q1, q2, q3, q4, q5, q6]
  have hq1_spec := initNatRev_spec W (2 ^ k - 1 - M) k b (by omega) q
  have hq2_eq : q2 = Function.update q1 ⟨c, by omega⟩ (!q1 ⟨c, by omega⟩) :=
    evalRev_safeX (by omega) q1
  have hq2_in_bit : ∀ j < k, qBit q2 (inReg j) = qBit q (inReg j) := by
    intro j hj
    have hq1_j : qBit q1 (inReg j) = qBit q (inReg j) := by
      dsimp only [q1]
      rw [qBit_lt _ (hi_lt j hj), hq1_spec.1 _ (by
        by_cases hlt : inReg j < b
        · exact Or.inl hlt
        · right; by_contra hge
          exact his j hj (inReg j - scr) (by simp at hge ⊢; omega) (by omega)),
        ← qBit_lt q (hi_lt j hj)]
    rw [hq2_eq, qBit_lt _ (hi_lt j hj),
      Function.update_of_ne (Fin.ne_of_val_ne (his j hj (2 * k) (by omega))),
      ← qBit_lt q1 (hi_lt j hj), hq1_j]
  have hq2_in : regValN q2 inReg k = regValN q inReg k :=
    regValN_eq_of_eq hq2_in_bit
  have hbval_lt : 2 ^ k - 1 - M < 2 ^ k := by omega
  have hq2_B : regValN q2 (fun j => b + j) k = 2 ^ k - 1 - M := by
    apply regValN_eq_of_testBit hbval_lt; intro j hj
    rw [hq2_eq, qBit_update, if_neg (by omega), hq1_spec.2 j hj, hs0 j (by omega), Bool.false_xor]
  have hq2_S0 : ∀ j < k, qBit q2 (s + j) = false := by
    intro j hj
    have hq1_s : qBit q1 (s + j) = false := by
      dsimp only [q1]
      rw [qBit_lt _ (by omega), hq1_spec.1 _ (Or.inr (by dsimp; omega)), ← qBit_lt q (by omega), Nat.add_assoc]
      exact hs0 (k + j) (by omega)
    rw [hq2_eq, qBit_update, if_neg (by omega), hq1_s]
  have hq2_C0 : ∀ j < k, qBit q2 (c + (j + 1)) = false := by
    intro j hj
    have hq1_c : qBit q1 (c + (j + 1)) = false := by
      dsimp only [q1]
      rw [qBit_lt _ (by omega), hq1_spec.1 _ (Or.inr (by dsimp; omega)), ← qBit_lt q (by omega), Nat.add_assoc]
      exact hs0 (2 * k + (j + 1)) (by omega)
    rw [hq2_eq, qBit_update, if_neg (by omega), hq1_c]
  have hq2_c0 : qBit q2 c = true := by
    have hc0_1 : q1 ⟨c, by omega⟩ = false := by
      dsimp only [q1]
      rw [hq1_spec.1 _ (Or.inr (by dsimp; omega)), ← qBit_lt q (by omega)]
      exact hs0 (2 * k) (by omega)
    rw [hq2_eq, qBit_update, if_pos rfl, hc0_1]; rfl
  have hq3_spec := rippleAddRev_mod_and_carry W k inReg (fun j => b + j) (fun j => s + j) (fun j => c + j)
    hi_lt (fun j hj => by omega) (fun j hj => by omega) (fun j hj => by omega)
    (fun j hj h => his j hj j (by omega) h)
    (fun i hi j hj h => his i hi (k + j) (by omega) (by omega))
    (fun i hi j hj h => his i hi (2 * k + j) (by omega) (by omega))
    (fun i hi j hj h => by omega) (fun i hi j hj h => by omega) (fun i hi j hj h => by omega)
    (fun i hi j hj h => by omega) (fun i hi j hj h => by omega) q2 hq2_S0 hq2_C0
  have hq3_frame := (rippleAddRev_spec W k inReg (fun j => b + j) (fun j => s + j) (fun j => c + j)
    hi_lt (fun j hj => by omega) (fun j hj => by omega) (fun j hj => by omega)
    (fun j hj h => his j hj j (by omega) h)
    (fun i hi j hj h => his i hi (k + j) (by omega) (by omega))
    (fun i hi j hj h => his i hi (2 * k + j) (by omega) (by omega))
    (fun i hi j hj h => by omega) (fun i hi j hj h => by omega) (fun i hi j hj h => by omega)
    (fun i hi j hj h => by omega) (fun i hi j hj h => by omega) q2 hq2_S0 hq2_C0).1
  rw [hq2_in, hq2_B, show c + 0 = c from Nat.add_zero _, hq2_c0, Bool.toNat_true] at hq3_spec
  have hA_lt : regValN q inReg k < 2 ^ k := regValN_lt q inReg k
  have hq3_ck : qBit q3 (c + k) = decide (M ≤ regValN q inReg k) := by
    rw [hq3_spec.2]
    by_cases hMle : M ≤ regValN q inReg k
    · rw [decide_eq_true hMle, decide_eq_true (by omega)]
    · rw [decide_eq_false hMle, decide_eq_false (by omega)]
  have hq3_D0 : ∀ j < k, qBit q3 (d + j) = false := by
    intro j hj
    have hq1_d : q1 ⟨d + j, by omega⟩ = false := by
      dsimp only [q1]
      rw [hq1_spec.1 _ (Or.inr (by dsimp; omega)), ← qBit_lt q (by omega),
        show d + j = b + (3 * k + 1 + j) by omega]
      exact hs0 (3 * k + 1 + j) (by omega)
    dsimp only [q3]
    rw [qBit_lt _ (by omega), hq3_frame _ (fun i hi => by dsimp; omega),
      hq2_eq, Function.update_of_ne (by simp [Fin.ext_iff]; omega), hq1_d]
  have hq3_in : ∀ j < k, qBit q3 (inReg j) = qBit q (inReg j) := by
    intro j hj
    dsimp only [q3]
    rw [qBit_lt _ (hi_lt j hj), hq3_frame _ (fun i hi => by
      dsimp only; exact ⟨by have := his j hj (k + i) (by omega); omega,
        by have := his j hj (2 * k + (i + 1)) (by omega); omega⟩),
      ← qBit_lt q2 (hi_lt j hj), hq2_in_bit j hj]
  have hq4_spec := ctrlCopyN_spec W (c + k) (fun j => s + j) (fun j => d + j) k
    (by omega) (fun j hj => by omega) (fun j hj => by omega)
    (fun j hj => by omega) (fun j hj => by omega) (fun i hi j hj => by omega)
    (fun i _ j _ h => by omega) q3
  have hq4_ck : qBit q4 (c + k) = qBit q3 (c + k) := by
    dsimp only [q4]
    rw [qBit_lt _ (by omega), hq4_spec.1 _ (fun j hj => by rw [Fin.val_mk]; dsimp only [c, d]; omega),
      ← qBit_lt q3 (by omega)]
  have hq4_in : ∀ j < k, qBit q4 (inReg j) = qBit q (inReg j) := by
    intro j hj
    dsimp only [q4]
    rw [qBit_lt _ (hi_lt j hj), hq4_spec.1 _ (fun i hi => by
      dsimp only [d]; have := his j hj (3 * k + 1 + i) (by omega); dsimp only [b] at this; omega),
      ← qBit_lt q3 (hi_lt j hj), hq3_in j hj]
  have hq5_eq : q5 = Function.update q4 ⟨c + k, by omega⟩ (!q4 ⟨c + k, by omega⟩) :=
    evalRev_safeX (by omega) q4
  have hq5_ck : qBit q5 (c + k) = !qBit q3 (c + k) := by
    rw [hq5_eq, qBit_update, if_pos rfl, ← qBit_lt q4 (by omega), hq4_ck]
  have hq5_D : ∀ j < k, qBit q5 (d + j) = qBit q4 (d + j) := by
    intro j hj
    rw [hq5_eq, qBit_update, if_neg (by omega)]
  have hq5_in : ∀ j < k, qBit q5 (inReg j) = qBit q (inReg j) := by
    intro j hj
    rw [hq5_eq, qBit_lt _ (hi_lt j hj),
      Function.update_of_ne (Fin.ne_of_val_ne (by dsimp only [c, b]; have := his j hj (3 * k) (by omega); omega)),
      ← qBit_lt q4 (hi_lt j hj), hq4_in j hj]
  have hq6_spec := ctrlCopyN_spec W (c + k) inReg (fun j => d + j) k
    (by omega) hi_lt (fun j hj => by omega)
    (fun j hj => by dsimp only [c, b]; have := his j hj (3 * k) (by omega); omega)
    (fun j hj => by omega) (fun i hi j hj => by
      dsimp only [d, b]; have := his i hi (3 * k + 1 + j) (by omega); omega)
    (fun i _ j _ h => by omega) q5
  have hq6_D : ∀ j < k, qBit q6 (d + j) =
      (if M ≤ regValN q inReg k then regValN q inReg k - M else regValN q inReg k).testBit j := by
    intro j hj
    rw [hq6_spec.2 j hj, hq5_D j hj, hq4_spec.2 j hj, hq3_D0 j hj, Bool.false_xor,
      hq5_ck, hq5_in j hj, hq3_ck]
    by_cases hle : M ≤ regValN q inReg k
    · have hlt_mod : regValN q inReg k - M < 2 ^ k := by omega
      have hS_eq : regValN q3 (fun i => s + i) k = regValN q inReg k - M := by
        rw [hq3_spec.1]
        have hsum_eq : regValN q inReg k + (2 ^ k - 1 - M) + 1 = 2 ^ k + (regValN q inReg k - M) := by omega
        rw [hsum_eq, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hlt_mod]
      rw [if_pos hle, decide_eq_true hle, Bool.true_and, Bool.not_true, Bool.false_and,
        Bool.xor_false, ← regValN_testBit q3 (fun i => s + i) hj, hS_eq]
    · rw [if_neg hle, decide_eq_false hle, Bool.false_and, Bool.not_false, Bool.true_and,
        Bool.false_xor, regValN_testBit q inReg hj]
  refine ⟨fun z hz => hben.1 z (by dsimp [Out]; omega), fun j hj => ?_⟩
  rw [qBit_lt _ (by omega), hben.2.1 j hj, qBit_lt q (by omega), hq6_eq, ← qBit_lt q6 (by omega),
    hq6_D j hj]

-- Modular addition: `(regA + regB) % M` into `dst` (XORed), assuming `2 * M < 2 ^ k`.
-- `scr` uses `6 * k + 1` wires (`S1: k`, `restScr: 4 * k + 1`, `S2: k`).
def modAddConstRevClean (W regA regB M scr dst k : ℕ) : List (RevGate W) :=
  let s1 := scr
  let restScr := scr + k
  let s2 := scr + (5 * k + 1)
  let body := addRegRev W (fun j => regA + j) (fun j => regB + j) restScr s1 k ++
    subIfGeConstRev W (fun j => s1 + j) M restScr s2 k
  bennett W body (fun j => s2 + j) (fun j => dst + j) k

lemma modAddConstRevClean_length_le (W regA regB M scr dst k : ℕ) :
    (modAddConstRevClean W regA regB M scr dst k).length ≤ 57 * k + 8 := by
  unfold modAddConstRevClean; dsimp only
  have hb := bennett_length_le W
    (addRegRev W (fun j => regA + j) (fun j => regB + j) (scr + k) scr k ++
      subIfGeConstRev W (fun j => scr + j) M (scr + k) (scr + (5 * k + 1)) k)
    (fun j => scr + (5 * k + 1) + j) (fun j => dst + j) k
  have h1 := addRegRev_length_le W (fun j => regA + j) (fun j => regB + j) (scr + k) scr k
  have h2 := subIfGeConstRev_length_le W (fun j => scr + j) M (scr + k) (scr + (5 * k + 1)) k
  simp only [List.length_append] at hb
  omega

lemma modAddConstRevClean_avoid (W : ℕ) (P : Fin W → Prop) (regA regB M scr dst k : ℕ)
    (hA : ∀ j < k, ∀ h : regA + j < W, ¬ P ⟨regA + j, h⟩)
    (hB : ∀ j < k, ∀ h : regB + j < W, ¬ P ⟨regB + j, h⟩)
    (hs : ∀ j < 6 * k + 1, ∀ h : scr + j < W, ¬ P ⟨scr + j, h⟩)
    (hd : ∀ j < k, ∀ h : dst + j < W, ¬ P ⟨dst + j, h⟩) :
    ∀ g ∈ modAddConstRevClean W regA regB M scr dst k, gateAvoids P g := by
  unfold modAddConstRevClean
  apply bennett_avoid
  · intro g hg
    simp only [List.mem_append] at hg
    rcases hg with hg | hg
    · exact addRegRev_avoid W P (fun j => regA + j) (fun j => regB + j) (scr + k) scr k
        hA hB
        (fun j hj _ => not_p_of_eq (Nat.add_assoc _ _ _) (hs (k + j) (by omega)))
        (fun j hj h => hs j (by omega) h) g hg
    · exact subIfGeConstRev_avoid W P (fun j => scr + j) M (scr + k) (scr + (5 * k + 1)) k
        (fun j hj h => hs j (by omega) h)
        (fun j hj _ => not_p_of_eq (Nat.add_assoc _ _ _) (hs (k + j) (by omega)))
        (fun j hj _ => not_p_of_eq (Nat.add_assoc _ _ _) (hs (5 * k + 1 + j) (by omega)))
        g hg
  · intro j hj _; exact not_p_of_eq (Nat.add_assoc _ _ _) (hs (5 * k + 1 + j) (by omega))
  · exact hd

lemma modAddConstRevClean_spec (W regA regB M scr dst k : ℕ)
    (hA_lt : regA + k ≤ W) (hB_lt : regB + k ≤ W)
    (hs_lt : scr + (6 * k + 1) ≤ W) (hd_lt : dst + k ≤ W)
    (hAB : regA + k ≤ regB ∨ regB + k ≤ regA)
    (hAs : regA + k ≤ scr ∨ scr + (6 * k + 1) ≤ regA)
    (hBs : regB + k ≤ scr ∨ scr + (6 * k + 1) ≤ regB)
    (hAd : regA + k ≤ dst ∨ dst + k ≤ regA)
    (hBd : regB + k ≤ dst ∨ dst + k ≤ regB)
    (hsd : scr + (6 * k + 1) ≤ dst ∨ dst + k ≤ scr)
    (hM_pos : 0 < M) (h2M : 2 * M < 2 ^ k) (q : Qubits W)
    (hs0 : ∀ j < 6 * k + 1, qBit q (scr + j) = false)
    (hA_ltM : regValN q (fun j => regA + j) k < M)
    (hB_ltM : regValN q (fun j => regB + j) k < M) :
    let q' := evalRev (modAddConstRevClean W regA regB M scr dst k) q
    (∀ z : Fin W, (z.val < dst ∨ dst + k ≤ z.val) → q' z = q z) ∧
      (∀ j < k, qBit q' (dst + j) = xor (qBit q (dst + j))
        (((regValN q (fun i => regA + i) k + regValN q (fun i => regB + i) k) % M).testBit j)) := by
  unfold modAddConstRevClean
  set Out : Fin W → Prop := fun z => dst ≤ z.val ∧ z.val < dst + k
  set s1 := scr
  set restScr := scr + k
  set s2 := scr + (5 * k + 1)
  set c1 := addRegRev W (fun j => regA + j) (fun j => regB + j) restScr s1 k
  set c2 := subIfGeConstRev W (fun j => s1 + j) M restScr s2 k
  have hbody_avoid : ∀ g ∈ c1 ++ c2, gateAvoids Out g := by
    intro g hg; simp only [List.mem_append] at hg
    rcases hg with hg | hg
    · exact addRegRev_avoid W Out (fun j => regA + j) (fun j => regB + j) restScr s1 k
        (fun j hj _ => by dsimp [Out]; rcases hAd with h | h <;> omega)
        (fun j hj _ => by dsimp [Out]; rcases hBd with h | h <;> omega)
        (fun j hj _ => by dsimp [Out]; rcases hsd with h | h <;> omega)
        (fun j hj _ => by dsimp [Out]; rcases hsd with h | h <;> omega) g hg
    · exact subIfGeConstRev_avoid W Out (fun j => s1 + j) M restScr s2 k
        (fun j hj _ => by dsimp [Out]; rcases hsd with h | h <;> omega)
        (fun j hj _ => by dsimp [Out]; rcases hsd with h | h <;> omega)
        (fun j hj _ => by dsimp [Out]; rcases hsd with h | h <;> omega) g hg
  have hben := bennett_spec W Out (c1 ++ c2) (fun j => s2 + j) (fun j => dst + j) k
    hbody_avoid (fun j hj => by omega) (fun j hj => by omega)
    (fun j hj => by dsimp [Out]; rcases hsd with h | h <;> omega)
    (fun j hj => by dsimp [Out]; omega)
    (fun i _ j _ h => by omega) q
  set q1 := evalRev c1 q
  set q2 := evalRev c2 q1
  have hq1_spec := addRegRev_spec W (fun j => regA + j) (fun j => regB + j) restScr s1 k
    (fun j hj => by omega) (fun j hj => by omega) (by omega) (by omega)
    (fun j hj => by rcases hAB with h | h <;> omega)
    (fun i hi j hj => by rcases hAs with h | h <;> omega)
    (fun i hi j hj => by rcases hBs with h | h <;> omega)
    (fun i hi j hj => by rcases hAs with h | h <;> omega)
    (fun i hi j hj => by rcases hBs with h | h <;> omega)
    (Or.inr le_rfl) q (fun j hj => by
      dsimp only [restScr]
      rw [Nat.add_assoc]; exact hs0 (k + j) (by omega))
  have hq1_rest0 : ∀ j < 4 * k + 1, qBit q1 (restScr + j) = false := by
    intro j hj
    dsimp only [q1, c1]
    rw [qBit_lt _ (by omega), hq1_spec.1 _ (Or.inr (by rw [Fin.val_mk]; dsimp only [s1, restScr]; omega)),
      ← qBit_lt q (by omega), Nat.add_assoc]
    exact hs0 (k + j) (by omega)
  have hq1_s2_0 : ∀ j < k, qBit q1 (s2 + j) = false := by
    intro j hj
    dsimp only [q1, c1]
    rw [qBit_lt _ (by omega), hq1_spec.1 _ (Or.inr (by rw [Fin.val_mk]; dsimp only [s1, s2]; omega)),
      ← qBit_lt q (by omega), Nat.add_assoc]
    exact hs0 (5 * k + 1 + j) (by omega)
  have hq1_s1 : regValN q1 (fun j => s1 + j) k =
      regValN q (fun j => regA + j) k + regValN q (fun j => regB + j) k := by
    have hlt_pow : regValN q (fun j => regA + j) k + regValN q (fun j => regB + j) k < 2 ^ k := by omega
    apply regValN_eq_of_testBit hlt_pow
    intro j hj
    rw [hq1_spec.2 j hj, hs0 j (by omega), Bool.false_xor, Nat.mod_eq_of_lt hlt_pow]
  have hq2_spec := subIfGeConstRev_spec W (fun j => s1 + j) M restScr s2 k
    (fun j hj => by omega) (by omega) (by omega)
    (fun i hi j hj => by omega) (fun i hi j hj => by omega)
    (Or.inl (by omega)) (by omega) q1 hq1_rest0
  refine ⟨fun z hz => hben.1 z (by dsimp [Out]; omega), fun j hj => ?_⟩
  rw [qBit_lt _ (by omega), hben.2.1 j hj, evalRev_append]
  have hq2_bit := hq2_spec.2 j hj
  rw [← qBit_lt (evalRev (subIfGeConstRev W (fun j => s1 + j) M restScr s2 k) q1) (by omega),
    qBit_lt q (by omega), hq2_bit, hq1_s2_0 j hj, Bool.false_xor, hq1_s1]
  have hmod_eq : (if M ≤ regValN q (fun j => regA + j) k + regValN q (fun j => regB + j) k
      then regValN q (fun j => regA + j) k + regValN q (fun j => regB + j) k - M
      else regValN q (fun j => regA + j) k + regValN q (fun j => regB + j) k) =
      (regValN q (fun j => regA + j) k + regValN q (fun j => regB + j) k) % M := by
    split_ifs with hge
    · have hlt2 : regValN q (fun j => regA + j) k + regValN q (fun j => regB + j) k - M < M := by omega
      have hdiv : (regValN q (fun j => regA + j) k + regValN q (fun j => regB + j) k) / M = 1 :=
        Nat.div_eq_of_lt_le (by simpa using hge) (by omega)
      have hmod_div := Nat.mod_add_div (regValN q (fun j => regA + j) k + regValN q (fun j => regB + j) k) M
      rw [hdiv, mul_one] at hmod_div
      omega
    · exact (Nat.mod_eq_of_lt (by omega)).symm
  rw [hmod_eq]

-- Modular reduction: `(reg) % M` into `dst` (XORed), assuming `2 ≤ k`, `0 < M`, `2 * M < 2 ^ k`.
-- `scr` uses `(k + 1) * k + (4 * k + 1)` wires.
def modReduceStage (W reg M scr k i : ℕ) : List (RevGate W) :=
  let rPrev := scr + i * k
  let rNext := scr + (i + 1) * k
  let stepScr := scr + (k + 1) * k
  subIfGeConstRev W (fun j => if j = 0 then reg + (k - 1 - i) else rPrev + (j - 1)) M stepScr rNext k

def modReduceConstRev (W reg M scr dst k : ℕ) : List (RevGate W) :=
  let body := revLoop k (modReduceStage W reg M scr k)
  bennett W body (fun j => scr + k * k + j) (fun j => dst + j) k

lemma modReduceStage_length_le (W reg M scr k i : ℕ) :
    (modReduceStage W reg M scr k i).length ≤ 17 * k + 4 :=
  subIfGeConstRev_length_le W _ M _ _ k

lemma modReduceConstRev_length_le (W reg M scr dst k : ℕ) :
    (modReduceConstRev W reg M scr dst k).length ≤ 34 * k * k + 9 * k := by
  calc (modReduceConstRev W reg M scr dst k).length
      ≤ 2 * (revLoop k (modReduceStage W reg M scr k)).length + k := by
        unfold modReduceConstRev; exact bennett_length_le _ _ _ _ _
    _ ≤ 2 * (k * (17 * k + 4)) + k := by
        have h1 := revLoop_length_le k (17 * k + 4) (modReduceStage W reg M scr k)
          (fun i _ => modReduceStage_length_le W reg M scr k i)
        omega
    _ = 34 * k * k + 9 * k := by ring

lemma modReduceStage_avoid (W : ℕ) (P : Fin W → Prop) (reg M scr k i : ℕ) (hi : i < k)
    (hr : ∀ j < k, ∀ h : reg + j < W, ¬ P ⟨reg + j, h⟩)
    (hs : ∀ j < (k + 1) * k + (4 * k + 1), ∀ h : scr + j < W, ¬ P ⟨scr + j, h⟩) :
    ∀ g ∈ modReduceStage W reg M scr k i, gateAvoids P g := by
  unfold modReduceStage
  apply subIfGeConstRev_avoid
  · intro j hj h
    by_cases hj0 : j = 0
    · simp only [hj0, ↓reduceIte] at h ⊢
      exact hr (k - 1 - i) (by omega) h
    · simp only [hj0, ↓reduceIte] at h ⊢
      have hjm1 : j - 1 < k := by omega
      have hbd : i * k + (j - 1) < (k + 1) * k + (4 * k + 1) := by
        have h1 : i * k ≤ k * k := Nat.mul_le_mul_right k (Nat.le_of_lt hi)
        rw [Nat.add_mul, Nat.one_mul]; omega
      exact not_p_of_eq (Nat.add_assoc _ _ _) (hs (i * k + (j - 1)) hbd)
  · intro j hj _; exact not_p_of_eq (Nat.add_assoc _ _ _) (hs ((k + 1) * k + j) (by omega))
  · intro j hj _
    have hbd : (i + 1) * k + j < (k + 1) * k + (4 * k + 1) := by
      have h1 : (i + 1) * k ≤ k * k := Nat.mul_le_mul_right k hi
      have h2 : (k + 1) * k = k * k + k := by rw [Nat.add_mul, Nat.one_mul]
      omega
    exact not_p_of_eq (Nat.add_assoc _ _ _) (hs ((i + 1) * k + j) hbd)

lemma modReduceConstRev_avoid (W : ℕ) (P : Fin W → Prop) (reg M scr dst k : ℕ)
    (hr : ∀ j < k, ∀ h : reg + j < W, ¬ P ⟨reg + j, h⟩)
    (hs : ∀ j < (k + 1) * k + (4 * k + 1), ∀ h : scr + j < W, ¬ P ⟨scr + j, h⟩)
    (hd : ∀ j < k, ∀ h : dst + j < W, ¬ P ⟨dst + j, h⟩) :
    ∀ g ∈ modReduceConstRev W reg M scr dst k, gateAvoids P g := by
  unfold modReduceConstRev
  apply bennett_avoid
  · exact revLoop_avoid P k _ (fun i hi => modReduceStage_avoid W P reg M scr k i hi hr hs)
  · intro j hj _
    have hbd : k * k + j < (k + 1) * k + (4 * k + 1) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact not_p_of_eq (Nat.add_assoc _ _ _) (hs (k * k + j) hbd)
  · exact hd

lemma modReduceConstRev_spec (W reg M scr dst k : ℕ) (hk : 2 ≤ k)
    (hr_lt : reg + k ≤ W) (hs_lt : scr + ((k + 1) * k + (4 * k + 1)) ≤ W) (hd_lt : dst + k ≤ W)
    (hrs : reg + k ≤ scr ∨ scr + ((k + 1) * k + (4 * k + 1)) ≤ reg)
    (hrd : reg + k ≤ dst ∨ dst + k ≤ reg)
    (hsd : scr + ((k + 1) * k + (4 * k + 1)) ≤ dst ∨ dst + k ≤ scr)
    (hM_pos : 0 < M) (h2M : 2 * M < 2 ^ k) (q : Qubits W)
    (hs0 : ∀ j < (k + 1) * k + (4 * k + 1), qBit q (scr + j) = false) :
    let q' := evalRev (modReduceConstRev W reg M scr dst k) q
    (∀ z : Fin W, (z.val < dst ∨ dst + k ≤ z.val) → q' z = q z) ∧
      (∀ j < k, qBit q' (dst + j) = xor (qBit q (dst + j))
        ((regValN q (fun i => reg + i) k % M).testBit j)) := by
  unfold modReduceConstRev
  have hkk_eq : (k + 1) * k = k * k + k := Nat.succ_mul k k
  have hk_le : k ≤ k * k := Nat.le_mul_self k
  set Out : Fin W → Prop := fun z => dst ≤ z.val ∧ z.val < dst + k
  set body := revLoop k (modReduceStage W reg M scr k)
  have hbody_avoid : ∀ g ∈ body, gateAvoids Out g :=
    revLoop_avoid Out k _ (fun i hi =>
      modReduceStage_avoid W Out reg M scr k i hi
        (fun j hj _ => by dsimp [Out]; rcases hrd with h | h <;> omega)
        (fun j hj _ => by dsimp [Out]; rcases hsd with h | h <;> omega))
  have hben := bennett_spec W Out body (fun j => scr + k * k + j) (fun j => dst + j) k
    hbody_avoid
    (fun j hj => by rw [hkk_eq] at hs_lt; omega)
    (fun j hj => by omega)
    (fun j hj => by dsimp [Out]; rw [hkk_eq] at hsd; rcases hsd with h | h <;> omega)
    (fun j hj => by dsimp [Out]; omega)
    (fun i _ j _ h => by omega) q
  have hloop : ∀ m (hm : m ≤ k),
      let qm := evalRev (revLoop m (modReduceStage W reg M scr k)) q
      (∀ z : Fin W, (z.val < scr + k ∨ scr + (m + 1) * k ≤ z.val) → qm z = q z) ∧
        regValN qm (fun j => scr + m * k + j) k =
          (∑ j ∈ Finset.range m, (qBit q (reg + (k - m + j))).toNat * 2 ^ j) % M := by
    intro m hm
    induction m with
    | zero =>
      simp only [revLoop_zero, evalRev_nil, Finset.range_zero, Finset.sum_empty, Nat.zero_mod]
      refine ⟨fun _ _ => trivial, ?_⟩
      apply regValN_eq_of_testBit (Nat.two_pow_pos k)
      intro j hj
      rw [Nat.zero_mul, Nat.add_zero, hs0 j (by rw [hkk_eq]; omega), Nat.zero_testBit]
    | succ m ih =>
      have ih' := ih (by omega)
      have hm1k_eq : (m + 1) * k = m * k + k := Nat.succ_mul m k
      have hm1k_le : (m + 1) * k ≤ k * k := Nat.mul_le_mul_right k hm
      set qm := evalRev (revLoop m (modReduceStage W reg M scr k)) q
      have hqm1 : evalRev (revLoop (m + 1) (modReduceStage W reg M scr k)) q =
          evalRev (modReduceStage W reg M scr k m) qm := by
        simp [revLoop_succ, qm]
      set inReg : ℕ → ℕ := fun j => if j = 0 then reg + (k - 1 - m) else scr + m * k + (j - 1)
      have hi_lt : ∀ j < k, inReg j < W := fun j hj => by
        dsimp [inReg]; split_ifs
        · omega
        · rw [hkk_eq] at hs_lt; omega
      have his : ∀ i < k, ∀ j < 4 * k + 1, inReg i ≠ scr + (k + 1) * k + j := fun i hi j hj => by
        dsimp [inReg]; split_ifs
        · rcases hrs with h | h <;> omega
        · omega
      have hid : ∀ i < k, ∀ j < k, inReg i ≠ scr + (m + 1) * k + j := fun i hi j hj => by
        dsimp [inReg]; split_ifs
        · rw [hkk_eq] at hrs; rcases hrs with h | h <;> omega
        · omega
      have hsd_stage : scr + (k + 1) * k + (4 * k + 1) ≤ scr + (m + 1) * k ∨
          scr + (m + 1) * k + k ≤ scr + (k + 1) * k := by
        right; rw [hkk_eq]; omega
      have hqm_stepScr0 : ∀ j < 4 * k + 1, qBit qm (scr + (k + 1) * k + j) = false := by
        intro j hj
        rw [qBit_lt qm (by omega), ih'.1 _ (Or.inr (by
          rw [Fin.val_mk, hkk_eq]; omega)),
          ← qBit_lt q (by omega), Nat.add_assoc]
        exact hs0 ((k + 1) * k + j) (by omega)
      have hstage := subIfGeConstRev_spec W inReg M (scr + (k + 1) * k) (scr + (m + 1) * k) k
        hi_lt (by omega) (by rw [hkk_eq] at hs_lt; omega) his hid hsd_stage (by omega) qm hqm_stepScr0
      have hqm_rNext0 : ∀ j < k, qBit qm (scr + (m + 1) * k + j) = false := by
        intro j hj
        have hlt_bd : (m + 1) * k + j < (k + 1) * k + (4 * k + 1) := by rw [hkk_eq]; omega
        rw [qBit_lt qm (by omega), ih'.1 _ (Or.inr (by rw [Fin.val_mk]; omega)),
          ← qBit_lt q (by omega), Nat.add_assoc]
        exact hs0 ((m + 1) * k + j) hlt_bd
      have hqm_bit : qBit qm (reg + (k - 1 - m)) = qBit q (reg + (k - 1 - m)) := by
        rw [qBit_lt qm (by omega), ih'.1 _ (by
          rw [Fin.val_mk]; rw [hkk_eq] at hrs; rcases hrs with h | h <;> [left; right] <;> omega),
          ← qBit_lt q (by omega)]
      have hrem_ltM : regValN qm (fun j => scr + m * k + j) k < M := by
        rw [ih'.2]; exact Nat.mod_lt _ hM_pos
      have hrem_lt_half : regValN qm (fun j => scr + m * k + j) k < 2 ^ (k - 1) := by
        have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        omega
      have htop_zero : qBit qm (scr + m * k + (k - 1)) = false := by
        rw [← regValN_testBit qm (fun j => scr + m * k + j) (k := k) (j := k - 1) (by omega)]
        exact Nat.testBit_lt_two_pow hrem_lt_half
      have hrem_prefix : regValN qm (fun j => scr + m * k + j) (k - 1) =
          regValN qm (fun j => scr + m * k + j) k := by
        conv_rhs =>
          rw [show regValN qm (fun j => scr + m * k + j) k =
            regValN qm (fun j => scr + m * k + j) ((k - 1) + 1) from congrArg _ (by omega),
            regValN_succ]
        rw [htop_zero, Bool.toNat_false, Nat.zero_mul, Nat.add_zero]
      have hinReg_val : regValN qm inReg k =
          (qBit q (reg + (k - 1 - m))).toNat + 2 * regValN qm (fun j => scr + m * k + j) k := by
        rw [← hrem_prefix]
        rw [show regValN qm inReg k = regValN qm inReg ((k - 1) + 1) from congrArg _ (by omega)]
        dsimp [regValN]
        rw [Finset.sum_range_succ']
        have hin0 : qBit qm (inReg 0) = qBit q (reg + (k - 1 - m)) := by
          dsimp [inReg]; simp [hqm_bit]
        rw [pow_zero, Nat.mul_one, hin0, Nat.add_comm]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        have hj' : j < k - 1 := Finset.mem_range.mp hj
        dsimp [inReg]
        simp only [pow_succ']
        ring
      have hcand_lt : regValN qm inReg k < 2 * M := by
        have hb : (qBit q (reg + (k - 1 - m))).toNat ≤ 1 := Bool.toNat_le _
        omega
      have hmod_step : (if M ≤ regValN qm inReg k then regValN qm inReg k - M else regValN qm inReg k) =
          regValN qm inReg k % M := by
        split_ifs with hge
        · have hdiv : regValN qm inReg k / M = 1 :=
            Nat.div_eq_of_lt_le (by simpa using hge) (by omega)
          have hdm := Nat.div_add_mod (regValN qm inReg k) M
          rw [hdiv, Nat.mul_one] at hdm
          omega
        · exact (Nat.mod_eq_of_lt (by omega)).symm
      rw [hqm1]
      constructor
      · intro z hz
        have hkm : scr + (m + 1) * k + k = scr + (m + 1 + 1) * k := by ring
        have hk0 : scr + k ≤ scr + (m + 1) * k := by
          have : 1 * k ≤ (m + 1) * k := Nat.mul_le_mul_right k (by omega)
          omega
        dsimp only [modReduceStage]
        rw [hstage.1 z (by omega)]
        exact ih'.1 z (by omega)
      · have hval_eq : regValN (evalRev (modReduceStage W reg M scr k m) qm)
            (fun j => scr + (m + 1) * k + j) k = regValN qm inReg k % M := by
          apply regValN_eq_of_testBit (Nat.lt_trans (Nat.mod_lt _ hM_pos) (by omega))
          intro j hj
          have hspec_j := hstage.2 j hj
          dsimp only [modReduceStage]
          rw [hspec_j, hqm_rNext0 j hj, Bool.false_xor, hmod_step]
        rw [hval_eq, hinReg_val, ih'.2]
        have hsum_step : ∑ j ∈ Finset.range (m + 1), (qBit q (reg + (k - (m + 1) + j))).toNat * 2 ^ j =
            (qBit q (reg + (k - 1 - m))).toNat +
              2 * ∑ j ∈ Finset.range m, (qBit q (reg + (k - m + j))).toNat * 2 ^ j := by
          rw [Finset.sum_range_succ', pow_zero, Nat.mul_one, show k - (m + 1) + 0 = k - 1 - m by omega,
            Finset.mul_sum]
          rw [Nat.add_comm]
          congr 1
          apply Finset.sum_congr rfl
          intro j hj
          have hj' : j < m := Finset.mem_range.mp hj
          rw [show k - (m + 1) + (j + 1) = k - m + j by omega, pow_succ']
          ring
        rw [hsum_step]
        simp [Nat.add_mod, Nat.mul_mod]
  have hk_spec := hloop k le_rfl
  refine ⟨fun z hz => hben.1 z (by dsimp [Out]; omega), fun j hj => ?_⟩
  dsimp only at hben ⊢
  have hkk : scr + k * k + j < W := by
    rw [hkk_eq] at hs_lt; omega
  rw [qBit_lt _ (by omega), hben.2.1 j hj, ← qBit_lt (evalRev body q) hkk,
    ← regValN_testBit (evalRev body q) (fun i => scr + k * k + i) hj, ← qBit_lt q (by omega)]
  have hsum_k : ∑ j ∈ Finset.range k, (qBit q (reg + (k - k + j))).toNat * 2 ^ j =
      regValN q (fun i => reg + i) k := by
    apply Finset.sum_congr rfl; intro i _; simp
  rw [show evalRev body q = evalRev (revLoop k (modReduceStage W reg M scr k)) q from rfl,
    hk_spec.2, hsum_k]

/-! ### Part 4: Exact reversible circuit `mackeyReindexRev` and `Implements` proof -/

lemma two_le_labW (D : FieldData) : 2 ≤ D.labW := by
  unfold FieldData.labW
  have h4 : 4 ≤ D.q ^ 2 := by
    have hq := D.one_lt_q
    rw [sq]; exact Nat.mul_le_mul hq hq
  exact le_trans (by decide : 2 ≤ Nat.clog 2 4) (Nat.clog_mono_right 2 h4)

lemma q_sq_le_two_pow_labW (D : FieldData) : D.q ^ 2 ≤ 2 ^ D.labW := by
  unfold FieldData.labW
  exact (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl

lemma two_mul_q_sub_one_lt (D : FieldData) : 2 * (D.q - 1) < 2 ^ D.labW := by
  have hq := D.one_lt_q
  set t := D.q - 1
  have hqt : D.q = t + 1 := by omega
  have h1 : 2 * t < D.q ^ 2 := by
    rw [hqt, sq, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    have ht2 := Nat.zero_le (t * t)
    omega
  exact lt_of_lt_of_le h1 (q_sq_le_two_pow_labW D)

lemma q_sub_one_pos (D : FieldData) : 0 < D.q - 1 := by
  have hq := D.one_lt_q
  omega

lemma qBit_padTo_lt {W m : ℕ} (s : Qubits m) {i : ℕ} (him : i < m) (hiW : i < W) :
    qBit (padTo W s) i = s ⟨i, him⟩ := by
  rw [qBit_lt _ hiW]
  simp [padTo, him]

lemma qBit_padTo_ge {W m : ℕ} (s : Qubits m) {i : ℕ} (him : m ≤ i) (hiW : i < W) :
    qBit (padTo W s) i = false := by
  rw [qBit_lt _ hiW]
  simp [padTo, show ¬ i < m by omega]

lemma testBit_lt_two_pow_eq_false {x k j : ℕ} (hx : x < 2 ^ k) (hj : k ≤ j) :
    x.testBit j = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
  have hdiv : x / 2 ^ j = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hx hpow)
  simp [hdiv]

lemma regValN_lt_pow {W : ℕ} (q : Qubits W) (X : ℕ → ℕ) (k : ℕ) :
    regValN q X k < 2 ^ k := by
  induction k with
  | zero => unfold regValN; simp
  | succ k ih =>
      unfold regValN at ih ⊢
      rw [Finset.sum_range_succ, Nat.pow_succ']
      cases qBit q (X k) <;> simp <;> omega

lemma regValN_eq_of_bits {W : ℕ} (q : Qubits W) (X : ℕ → ℕ) (k v : ℕ)
    (hv : v < 2 ^ k) (hb : ∀ j < k, qBit q (X j) = v.testBit j) :
    regValN q X k = v := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < k
  · rw [regValN_testBit q X hj, hb j hj]
  · rw [testBit_lt_two_pow_eq_false (regValN_lt_pow q X k) (by omega),
      testBit_lt_two_pow_eq_false hv (by omega)]

lemma regValN_eq_iff {W : ℕ} (q : Qubits W) (a b k : ℕ) :
    regValN q (fun j => a + j) k = regValN q (fun j => b + j) k ↔
      ∀ j < k, qBit q (a + j) = qBit q (b + j) := by
  constructor
  · intro h j hj
    rw [← regValN_testBit q (fun i => a + i) hj, ← regValN_testBit q (fun i => b + i) hj, h]
  · intro h
    apply Nat.eq_of_testBit_eq; intro j
    by_cases hj : j < k
    · rw [regValN_testBit q (fun i => a + i) hj, regValN_testBit q (fun i => b + i) hj, h j hj]
    · rw [testBit_lt_two_pow_eq_false (regValN_lt_pow q _ k) (by omega),
        testBit_lt_two_pow_eq_false (regValN_lt_pow q _ k) (by omega)]

lemma regValN_congr_block {W : ℕ} (q₁ q₂ : Qubits W) (base k : ℕ) (hk : base + k ≤ W)
    (h : ∀ (j : ℕ) (hj : j < k), q₁ ⟨base + j, by omega⟩ = q₂ ⟨base + j, by omega⟩) :
    regValN q₁ (fun j => base + j) k = regValN q₂ (fun j => base + j) k := by
  unfold regValN
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  dsimp only
  rw [qBit_lt q₁ (by omega), qBit_lt q₂ (by omega), h j hj]

lemma regValN_congr_qBit {W : ℕ} (q₁ q₂ : Qubits W) (base k : ℕ)
    (h : ∀ j < k, qBit q₁ (base + j) = qBit q₂ (base + j)) :
    regValN q₁ (fun j => base + j) k = regValN q₂ (fun j => base + j) k := by
  unfold regValN
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  dsimp only
  rw [h j hj]

lemma packNat_val_eq {m W : ℕ} (v : Fin m → ℕ) (w : Fin m) (j : ℕ) (hj : j < W) :
    packNat m W v ⟨w.val * W + j, by
      calc w.val * W + j < w.val * W + W := Nat.add_lt_add_left hj _
        _ = (w.val + 1) * W := (Nat.succ_mul _ _).symm
        _ ≤ m * W := Nat.mul_le_mul_right W w.isLt⟩ = (v w).testBit j := by
  unfold packNat
  have hW : 0 < W := by omega
  have hdiv : (w.val * W + j) / W = w.val := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt hj, zero_add]
  have hmod : (w.val * W + j) % W = j := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  change Nat.testBit (v ⟨(w.val * W + j) / W, _⟩) ((w.val * W + j) % W) = Nat.testBit (v w) j
  rw [show (⟨(w.val * W + j) / W, Nat.div_lt_of_lt_mul (by
    calc w.val * W + j < w.val * W + W := Nat.add_lt_add_left hj _
      _ = (w.val + 1) * W := (Nat.succ_mul _ _).symm
      _ ≤ m * W := Nat.mul_le_mul_right W w.isLt
      _ = W * m := Nat.mul_comm m W)⟩ : Fin m) = w from
      Fin.ext hdiv, hmod]

def mackeyFields (D : FieldData) (m : MackeyOut D) : Fin 11 → ℕ :=
  ![(bbasLab D m.1.1.2.2 m.1.2.1).val,
    (bbasLab D m.1.1.1 m.1.2.2).val,
    birrFields D m.1.1.1 0, birrFields D m.1.1.1 1, birrFields D m.1.1.1 2,
    D.irrFields m.1.1.2.1 0, D.irrFields m.1.1.2.1 1, D.irrFields m.1.1.2.1 2,
    birrFields D m.1.1.2.2 0, birrFields D m.1.1.2.2 1, birrFields D m.1.1.2.2 2]

def outFields (D : FieldData) (o : D.OutLabel) : Fin 5 → ℕ :=
  ![D.irrFields o.1 0, D.irrFields o.1 1, D.irrFields o.1 2, D.basIdx o.1 o.2.1, D.basIdx o.1 o.2.2]

lemma qBit_mackeyOutCode {W : ℕ} (D : FieldData) (hW : 11 * D.labW ≤ W) (m : MackeyOut D)
    (w : Fin 11) {j : ℕ} (hj : j < D.labW) :
    qBit (padTo W (mackeyOutCode D m)) (w.val * D.labW + j) = (mackeyFields D m w).testBit j := by
  have hlt1 : w.val * D.labW + j < 2 * D.labW + 9 * D.labW := by
    calc w.val * D.labW + j < w.val * D.labW + D.labW := Nat.add_lt_add_left hj _
      _ = (w.val + 1) * D.labW := (Nat.succ_mul _ _).symm
      _ ≤ 11 * D.labW := Nat.mul_le_mul_right D.labW w.isLt
      _ = 2 * D.labW + 9 * D.labW := Nat.add_mul 2 9 D.labW
  have hltW : w.val * D.labW + j < W := by omega
  rw [qBit_padTo_lt _ hlt1 hltW]
  unfold mackeyOutCode appendCode mackeyOutEmb outCodeA mackeyFields
  fin_cases w <;> dsimp only
  · refine (Fin.append_left _ _ ⟨0 * D.labW + j, by omega⟩).trans ?_
    exact packNat_val_eq _ 0 j hj
  · refine (Fin.append_left _ _ ⟨1 * D.labW + j, by omega⟩).trans ?_
    exact packNat_val_eq _ 1 j hj
  · rw [show (⟨2 * D.labW + j, hlt1⟩ : Fin (2 * D.labW + 9 * D.labW)) =
        Fin.natAdd (2 * D.labW) ⟨0 * D.labW + j, by omega⟩ from
          Fin.ext (by rw [Fin.val_natAdd, Fin.val_mk, Fin.val_mk]; ring)]
    rw [Fin.append_right]; exact packNat_val_eq _ 0 j hj
  · rw [show (⟨3 * D.labW + j, hlt1⟩ : Fin (2 * D.labW + 9 * D.labW)) =
        Fin.natAdd (2 * D.labW) ⟨1 * D.labW + j, by omega⟩ from
          Fin.ext (by rw [Fin.val_natAdd, Fin.val_mk, Fin.val_mk]; ring)]
    rw [Fin.append_right]; exact packNat_val_eq _ 1 j hj
  · rw [show (⟨4 * D.labW + j, hlt1⟩ : Fin (2 * D.labW + 9 * D.labW)) =
        Fin.natAdd (2 * D.labW) ⟨2 * D.labW + j, by omega⟩ from
          Fin.ext (by rw [Fin.val_natAdd, Fin.val_mk, Fin.val_mk]; ring)]
    rw [Fin.append_right]; exact packNat_val_eq _ 2 j hj
  · rw [show (⟨5 * D.labW + j, hlt1⟩ : Fin (2 * D.labW + 9 * D.labW)) =
        Fin.natAdd (2 * D.labW) ⟨3 * D.labW + j, by omega⟩ from
          Fin.ext (by rw [Fin.val_natAdd, Fin.val_mk, Fin.val_mk]; ring)]
    rw [Fin.append_right]; exact packNat_val_eq _ 3 j hj
  · rw [show (⟨6 * D.labW + j, hlt1⟩ : Fin (2 * D.labW + 9 * D.labW)) =
        Fin.natAdd (2 * D.labW) ⟨4 * D.labW + j, by omega⟩ from
          Fin.ext (by rw [Fin.val_natAdd, Fin.val_mk, Fin.val_mk]; ring)]
    rw [Fin.append_right]; exact packNat_val_eq _ 4 j hj
  · rw [show (⟨7 * D.labW + j, hlt1⟩ : Fin (2 * D.labW + 9 * D.labW)) =
        Fin.natAdd (2 * D.labW) ⟨5 * D.labW + j, by omega⟩ from
          Fin.ext (by rw [Fin.val_natAdd, Fin.val_mk, Fin.val_mk]; ring)]
    rw [Fin.append_right]; exact packNat_val_eq _ 5 j hj
  · rw [show (⟨8 * D.labW + j, hlt1⟩ : Fin (2 * D.labW + 9 * D.labW)) =
        Fin.natAdd (2 * D.labW) ⟨6 * D.labW + j, by omega⟩ from
          Fin.ext (by rw [Fin.val_natAdd, Fin.val_mk, Fin.val_mk]; ring)]
    rw [Fin.append_right]; exact packNat_val_eq _ 6 j hj
  · rw [show (⟨9 * D.labW + j, hlt1⟩ : Fin (2 * D.labW + 9 * D.labW)) =
        Fin.natAdd (2 * D.labW) ⟨7 * D.labW + j, by omega⟩ from
          Fin.ext (by rw [Fin.val_natAdd, Fin.val_mk, Fin.val_mk]; ring)]
    rw [Fin.append_right]; exact packNat_val_eq _ 7 j hj
  · rw [show (⟨10 * D.labW + j, hlt1⟩ : Fin (2 * D.labW + 9 * D.labW)) =
        Fin.natAdd (2 * D.labW) ⟨8 * D.labW + j, by omega⟩ from
          Fin.ext (by rw [Fin.val_natAdd, Fin.val_mk, Fin.val_mk]; ring)]
    rw [Fin.append_right]; exact packNat_val_eq _ 8 j hj

lemma qBit_outCode {W : ℕ} (D : FieldData) (hW : 5 * D.labW ≤ W) (o : D.OutLabel)
    (w : Fin 5) {j : ℕ} (hj : j < D.labW) :
    qBit (padTo W (D.outCode o)) (w.val * D.labW + j) = (outFields D o w).testBit j := by
  have hlt1 : w.val * D.labW + j < 5 * D.labW := by
    calc w.val * D.labW + j < w.val * D.labW + D.labW := Nat.add_lt_add_left hj _
      _ = (w.val + 1) * D.labW := (Nat.succ_mul _ _).symm
      _ ≤ 5 * D.labW := Nat.mul_le_mul_right D.labW w.isLt
  have hltW : w.val * D.labW + j < W := by omega
  rw [qBit_padTo_lt _ hlt1 hltW]
  unfold FieldData.outCode outFields
  exact packNat_val_eq _ w j hj

lemma bbasLab_val_lt (D : FieldData) (ν : D.BIrr) (P : D.BBas ν) :
    (bbasLab D ν P).val < D.q - 1 := by
  cases ν with
  | inl _ => simp [bbasLab, q_sub_one_pos D]
  | inr γ => exact ZMod.val_lt P

lemma irrFields_lt (D : FieldData) (μ : D.Irr) (i : Fin 3) :
    D.irrFields μ i < 2 ^ D.labW := by
  have h2L : 4 ≤ 2 ^ D.labW :=
    le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (two_le_labW D))
  have hq2 := q_sq_le_two_pow_labW D
  have hM : D.q - 1 < 2 ^ D.labW := by
    have := two_mul_q_sub_one_lt D; omega
  rcases μ with α | α | ⟨⟨α, β⟩, _⟩ | ⟨k, _⟩ <;>
    rcases i with ⟨_ | _ | _ | i, hi⟩ <;> simp only [FieldData.irrFields]
  · change 0 < 2 ^ D.labW; omega
  · change α.val < 2 ^ D.labW; exact lt_of_lt_of_le (ZMod.val_lt α) (le_of_lt hM)
  · change 0 < 2 ^ D.labW; omega
  · omega
  · change 1 < 2 ^ D.labW; omega
  · change α.val < 2 ^ D.labW; exact lt_of_lt_of_le (ZMod.val_lt α) (le_of_lt hM)
  · change 0 < 2 ^ D.labW; omega
  · omega
  · change 2 < 2 ^ D.labW; omega
  · change α.val < 2 ^ D.labW; exact lt_of_lt_of_le (ZMod.val_lt α) (le_of_lt hM)
  · change β.val < 2 ^ D.labW; exact lt_of_lt_of_le (ZMod.val_lt β) (le_of_lt hM)
  · omega
  · change 3 < 2 ^ D.labW; omega
  · change k.val < 2 ^ D.labW
    exact lt_of_lt_of_le (ZMod.val_lt k) (by have : D.q ^ 2 - 1 ≤ D.q ^ 2 := Nat.sub_le _ _; omega)
  · change 0 < 2 ^ D.labW; omega
  · omega

lemma birrFields_lt (D : FieldData) (ν : D.BIrr) (i : Fin 3) :
    birrFields D ν i < 2 ^ D.labW := by
  have h2L : 4 ≤ 2 ^ D.labW :=
    le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (two_le_labW D))
  have hM : D.q - 1 < 2 ^ D.labW := by
    have := two_mul_q_sub_one_lt D; omega
  rcases ν with ⟨a, b⟩ | γ <;>
    rcases i with ⟨_ | _ | _ | i, hi⟩ <;> simp only [birrFields]
  · change 0 < 2 ^ D.labW; omega
  · change a.val < 2 ^ D.labW; exact lt_of_lt_of_le (ZMod.val_lt a) (le_of_lt hM)
  · change b.val < 2 ^ D.labW; exact lt_of_lt_of_le (ZMod.val_lt b) (le_of_lt hM)
  · omega
  · change 1 < 2 ^ D.labW; omega
  · change γ.val < 2 ^ D.labW; exact lt_of_lt_of_le (ZMod.val_lt γ) (le_of_lt hM)
  · change 0 < 2 ^ D.labW; omega
  · omega

lemma mackeyFields_lt (D : FieldData) (m : MackeyOut D) (w : Fin 11) :
    mackeyFields D m w < 2 ^ D.labW := by
  have hM : D.q - 1 < 2 ^ D.labW := by
    have := two_mul_q_sub_one_lt D; omega
  fin_cases w <;> simp only [mackeyFields]
  · exact lt_trans (bbasLab_val_lt D _ _) hM
  · exact lt_trans (bbasLab_val_lt D _ _) hM
  · exact birrFields_lt D _ 0
  · exact birrFields_lt D _ 1
  · exact birrFields_lt D _ 2
  · exact irrFields_lt D _ 0
  · exact irrFields_lt D _ 1
  · exact irrFields_lt D _ 2
  · exact birrFields_lt D _ 0
  · exact birrFields_lt D _ 1
  · exact birrFields_lt D _ 2

private lemma labMu_spec_eq (D : FieldData) (μ : D.Irr) (ν : D.BIrr) (P : D.BBas ν)
    (Q : D.Bas μ) (h : labMu D μ ν P = some Q) :
    let μ0 := D.irrFields μ 0; let μ1 := D.irrFields μ 1; let μ2 := D.irrFields μ 2
    let ν0 := birrFields D ν 0; let ν1 := birrFields D ν 1; let ν2 := birrFields D ν 2
    let b := (bbasLab D ν P).val
    let q := D.basIdx μ Q
    μ0 ≤ 3 ∧ (μ0 = 1 → μ1 < D.q - 1) ∧ (μ0 = 2 → μ1 < D.q - 1 ∧ μ2 < D.q - 1) ∧
    b + 2 < 2 ^ D.labW ∧
    q = (if μ0 = 1 ∧ ν0 = 1 then b + 1
         else if μ0 = 2 ∧ ν0 = 0 ∧ ν1 ≠ μ1 then 1
         else if μ0 = 2 ∧ ν0 = 1 then b + 2
         else if μ0 = 3 then b
         else 0) ∧
    ν0 = (if (μ0 = 1 ∧ q ≠ 0) ∨ (μ0 = 2 ∧ q ≠ 0 ∧ q ≠ 1) ∨ μ0 = 3 then 1 else 0) ∧
    b = (if μ0 = 1 ∧ q ≠ 0 then q - 1
         else if μ0 = 2 ∧ q ≠ 0 ∧ q ≠ 1 then q - 2
         else if μ0 = 3 then q
         else 0) ∧
    ν1 = (if μ0 = 0 ∨ (μ0 = 1 ∧ q = 0) ∨ (μ0 = 2 ∧ q = 0) then μ1
          else if μ0 = 1 ∧ q ≠ 0 then (μ1 + μ1) % (D.q - 1)
          else if μ0 = 2 ∧ q = 1 then μ2
          else if μ0 = 2 ∧ q ≠ 0 ∧ q ≠ 1 then (μ1 + μ2) % (D.q - 1)
          else μ1 % (D.q - 1)) ∧
    ν2 = (if μ0 = 0 ∨ (μ0 = 1 ∧ q = 0) ∨ (μ0 = 2 ∧ q = 1) then μ1
          else if μ0 = 2 ∧ q = 0 then μ2
          else 0) := by
  have hb_lt2 : (bbasLab D ν P).val + 2 < 2 ^ D.labW := by
    have hbM := bbasLab_val_lt D ν P
    have hq2 := q_sq_le_two_pow_labW D
    have hq1 := D.one_lt_q
    set t := D.q - 1
    have hqt : D.q = t + 1 := by omega
    have h1 : t + 2 ≤ D.q ^ 2 := by
      rw [hqt, sq, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      have ht2 := Nat.zero_le (t * t)
      omega
    omega
  rcases μ with α | α | ⟨⟨α, β⟩, hlt⟩ | ⟨k, hk⟩ <;> rcases ν with ⟨a, b⟩ | γ
  · simp only [labMu] at h
    split_ifs at h with hab
    · simp only [Prod.mk.injEq] at hab
      obtain ⟨rfl, rfl⟩ := hab
      cases Q
      simp only [FieldData.irrFields, birrFields, bbasLab, FieldData.basIdx,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ⟨by omega, fun h1 => by omega, fun h2 => by omega, hb_lt2, by simp, by simp, by simp,
        by simp, by simp⟩
  · simp [labMu] at h
  · simp only [labMu] at h
    split_ifs at h with hab
    · simp only [Prod.mk.injEq] at hab
      obtain ⟨rfl, rfl⟩ := hab
      cases h
      simp only [FieldData.irrFields, birrFields, bbasLab, FieldData.basIdx, FieldData.stIdx,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ⟨by omega, fun _ => ZMod.val_lt b, fun h2 => by omega, hb_lt2, by simp, by simp,
        by simp, by simp, by simp⟩
  · simp only [labMu] at h
    split_ifs at h with hγ
    · subst hγ
      cases h
      simp only [FieldData.irrFields, birrFields, bbasLab, FieldData.basIdx,
        FieldData.stIdx, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ⟨by omega, fun _ => ZMod.val_lt α, fun h2 => by omega, hb_lt2, by simp, by simp,
        by simp, ?_, by simp⟩
      simp only [one_ne_zero, false_or, ne_eq, Nat.add_eq_zero_iff, and_false, not_false_eq_true,
        and_self, ↓reduceIte]
      rw [two_mul, ZMod.val_add]
  · simp only [labMu] at h
    split_ifs at h with h1 h2
    · simp only [Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      cases h
      simp only [FieldData.irrFields, birrFields, bbasLab, FieldData.basIdx,
        FieldData.psIdx, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ⟨by omega, fun h2 => by omega, fun _ => ⟨ZMod.val_lt a, ZMod.val_lt b⟩, hb_lt2,
        by simp, by simp, by simp, by simp, by simp⟩
    · simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      dsimp only at hlt
      have hne : a.val ≠ b.val := by omega
      cases h
      simp only [FieldData.irrFields, birrFields, bbasLab, FieldData.basIdx,
        FieldData.psIdx, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ⟨by omega, fun h2 => by omega, fun _ => ⟨ZMod.val_lt b, ZMod.val_lt a⟩, hb_lt2,
        ?_, by simp, by simp, by simp, by simp⟩
      simp [hne]
  · simp only [labMu] at h
    split_ifs at h with hγ
    · subst hγ
      cases h
      simp only [FieldData.irrFields, birrFields, bbasLab, FieldData.basIdx,
        FieldData.psIdx, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ⟨by omega, fun h2 => by omega, fun _ => ⟨ZMod.val_lt α, ZMod.val_lt β⟩, hb_lt2,
        by simp, by simp, by simp, ?_, by simp⟩
      simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, false_and, false_or, ne_eq,
        Nat.add_eq_zero_iff, and_false, not_false_eq_true, and_self,
        ↓reduceIte, true_and]
      exact ZMod.val_add α β
  · simp [labMu] at h
  · simp only [labMu] at h
    split_ifs at h with hγ
    · subst hγ
      cases h
      simp only [FieldData.irrFields, birrFields, bbasLab, FieldData.basIdx,
        FieldData.restrLab, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ⟨by omega, fun h2 => by omega, fun h2 => by omega, hb_lt2, by simp, by simp, by simp,
        ?_, by simp⟩
      simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, false_and, false_or, ↓reduceIte]
      exact ZMod.val_natCast (D.q - 1) k.val

lemma labMu_spec_fields (D : FieldData) (μ : D.Irr) (ν : D.BIrr) (P : D.BBas ν)
    (h : (labMu D μ ν P).isSome) :
    let Q := Option.get _ h
    let μ0 := D.irrFields μ 0; let μ1 := D.irrFields μ 1; let μ2 := D.irrFields μ 2
    let ν0 := birrFields D ν 0; let ν1 := birrFields D ν 1; let ν2 := birrFields D ν 2
    let b := (bbasLab D ν P).val
    let q := D.basIdx μ Q
    μ0 ≤ 3 ∧ (μ0 = 1 → μ1 < D.q - 1) ∧ (μ0 = 2 → μ1 < D.q - 1 ∧ μ2 < D.q - 1) ∧
    b + 2 < 2 ^ D.labW ∧
    q = (if μ0 = 1 ∧ ν0 = 1 then b + 1
         else if μ0 = 2 ∧ ν0 = 0 ∧ ν1 ≠ μ1 then 1
         else if μ0 = 2 ∧ ν0 = 1 then b + 2
         else if μ0 = 3 then b
         else 0) ∧
    ν0 = (if (μ0 = 1 ∧ q ≠ 0) ∨ (μ0 = 2 ∧ q ≠ 0 ∧ q ≠ 1) ∨ μ0 = 3 then 1 else 0) ∧
    b = (if μ0 = 1 ∧ q ≠ 0 then q - 1
         else if μ0 = 2 ∧ q ≠ 0 ∧ q ≠ 1 then q - 2
         else if μ0 = 3 then q
         else 0) ∧
    ν1 = (if μ0 = 0 ∨ (μ0 = 1 ∧ q = 0) ∨ (μ0 = 2 ∧ q = 0) then μ1
          else if μ0 = 1 ∧ q ≠ 0 then (μ1 + μ1) % (D.q - 1)
          else if μ0 = 2 ∧ q = 1 then μ2
          else if μ0 = 2 ∧ q ≠ 0 ∧ q ≠ 1 then (μ1 + μ2) % (D.q - 1)
          else μ1 % (D.q - 1)) ∧
    ν2 = (if μ0 = 0 ∨ (μ0 = 1 ∧ q = 0) ∨ (μ0 = 2 ∧ q = 1) then μ1
          else if μ0 = 2 ∧ q = 0 then μ2
          else 0) :=
  labMu_spec_eq D μ ν P (Option.get _ h) (Option.some_get h).symm

private lemma embedVec_eq_sum {X : Type} [Fintype X] {n : ℕ} (code : X → Qubits n)
    (ψ : EuclideanSpace ℂ X) :
    embedVec code ψ = ∑ x : X, ψ x • ket (code x) := by
  apply WithLp.ofLp_injective; funext y
  rw [embedVec, WithLp.ofLp_toLp, ofLp_sum]
  simp only [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, ket, PiLp.single_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : code x = y <;> simp [h, Ne.symm]

private lemma implements_perm_zero {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] {n : ℕ}
    (c : List (Instr n)) (cin : X → Qubits n) (cout : Y → Qubits n) (f : X → Y) (ε : ℝ)
    (hε : 0 ≤ ε) (hact : ∀ x, act (circUnitary c) (ket (cin x)) = ket (cout (f x))) :
    Implements (circUnitary c) cin cout (permMat f) ε := by
  intro ψ
  have h1 : act (circUnitary c) (embedVec cin ψ) = ∑ x : X, ψ x • ket (cout (f x)) := by
    rw [embedVec_eq_sum, act_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [act_smul, hact x]
  have h2 : embedVec cout (WithLp.toLp 2 ((permMat f).mulVec (WithLp.ofLp ψ))) =
      ∑ x : X, ψ x • ket (cout (f x)) := by
    apply WithLp.ofLp_injective; funext q
    rw [embedVec, WithLp.ofLp_toLp, ofLp_sum]
    simp only [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, ket, PiLp.single_apply,
      Matrix.mulVec, dotProduct, permMat, Matrix.of_apply]
    have hlhs : (∑ y : Y, if cout y = q then ∑ x : X, (if y = f x then (1 : ℂ) else 0) * ψ x else 0) =
        ∑ y : Y, ∑ x : X, if y = f x then (if cout y = q then ψ x else 0) else 0 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs with hq
      · refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> simp
      · simp
    rw [hlhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_ite_eq' Finset.univ (f x) (fun y => if cout y = q then ψ x else 0)]
    simp only [Finset.mem_univ, ↓reduceIte, eq_comm (a := q)]
    split_ifs <;> simp
  rw [h1, h2, sub_self, norm_zero]
  exact mul_nonneg hε (norm_nonneg ψ)

def copyRange (W src dst k : ℕ) : List (RevGate W) :=
  revLoop k (fun j => safeCnot W (src + j) (dst + j))

lemma copyRange_length_le (W src dst k : ℕ) :
    (copyRange W src dst k).length ≤ k := by
  unfold copyRange
  induction k with
  | zero => simp [revLoop]
  | succ k ih =>
      rw [revLoop_succ, List.length_append]
      have h1 := safeCnot_length W (src + k) (dst + k)
      omega

lemma copyRange_avoid (W : ℕ) (P : Fin W → Prop) (src dst k : ℕ)
    (hs : ∀ j < k, ∀ h : src + j < W, ¬ P ⟨src + j, h⟩)
    (hd : ∀ j < k, ∀ h : dst + j < W, ¬ P ⟨dst + j, h⟩) :
    ∀ g ∈ copyRange W src dst k, gateAvoids P g := by
  unfold copyRange
  exact revLoop_avoid P k _ fun j hj => safeCnot_avoid P (hs j hj) (hd j hj)

lemma copyRange_spec (W src dst k : ℕ) (hs_lt : src + k ≤ W) (hd_lt : dst + k ≤ W)
    (hsd : src + k ≤ dst ∨ dst + k ≤ src) (q : Qubits W) :
    let q' := evalRev (copyRange W src dst k) q
    (∀ z : Fin W, z.val < dst ∨ dst + k ≤ z.val → q' z = q z) ∧
      ∀ j < k, qBit q' (dst + j) = xor (qBit q (dst + j)) (qBit q (src + j)) := by
  induction k with
  | zero =>
      simp only [copyRange, revLoop, evalRev]
      exact ⟨fun _ _ => rfl, fun j hj => by omega⟩
  | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih (by omega) (by omega) (by omega)
      dsimp only
      rw [show copyRange W src dst (k + 1) = copyRange W src dst k ++ safeCnot W (src + k) (dst + k) from
        revLoop_succ k _, evalRev_append]
      set q1 := evalRev (copyRange W src dst k) q
      have hs_k : src + k < W := by omega
      have hd_k : dst + k < W := by omega
      have hne : src + k ≠ dst + k := by omega
      have hc := evalRev_safeCnot hs_k hd_k hne q1
      have hsrc_stay : q1 ⟨src + k, hs_k⟩ = q ⟨src + k, hs_k⟩ := ih1 ⟨src + k, hs_k⟩ (by dsimp only; omega)
      constructor
      · intro z hz
        rw [hc]
        rw [Function.update_of_ne (by rw [ne_eq, Fin.ext_iff]; dsimp only; omega)]
        exact ih1 z (by omega)
      · intro j hj
        by_cases hjk : j = k
        · subst hjk
          rw [qBit_lt _ hd_k, hc]
          simp only [Function.update_self, qBit_lt _ hd_k, qBit_lt _ hs_k]
          rw [ih1 ⟨dst + j, hd_k⟩ (by dsimp only; omega), hsrc_stay]
        · have hj' : j < k := by omega
          have hdj : dst + j < W := by omega
          rw [qBit_lt _ hdj, hc, Function.update_of_ne (by rw [ne_eq, Fin.ext_iff]; dsimp only; omega),
            ← qBit_lt q1 hdj]
          exact ih2 j hj'

/-! #### `compBasIdxRev` -/

def compBasIdxFlags (W mu0 mu1 nu0 nu1 scr L : ℕ) : List (RevGate W) :=
  let f_mu1 := scr + L
  let f_mu2 := scr + L + 1
  let f_mu3 := scr + L + 2
  let f_nu0 := scr + L + 3
  let f_nu1 := scr + L + 4
  let f_eq  := scr + L + 5
  let g_11  := scr + L + 6
  let g_20  := scr + L + 7
  let g_20n := scr + L + 8
  let g_21  := scr + L + 9
  let work  := scr + 3 * L + 10
  mcxEqConstRev W mu0 work f_mu1 1 L ++
  mcxEqConstRev W mu0 work f_mu2 2 L ++
  mcxEqConstRev W mu0 work f_mu3 3 L ++
  mcxEqConstRev W nu0 work f_nu0 0 L ++
  mcxEqConstRev W nu0 work f_nu1 1 L ++
  mcxEqRegRev W nu1 mu1 work f_eq L ++
  safeCcx W f_mu1 f_nu1 g_11 ++
  safeCcx W f_mu2 f_nu0 g_20 ++
  safeX W f_eq ++
  safeCcx W g_20 f_eq g_20n ++
  safeCcx W f_mu2 f_nu1 g_21

def compBasIdxBody (W mu0 mu1 nu0 nu1 bbas scr L : ℕ) : List (RevGate W) :=
  let out_res := scr
  let f_mu3 := scr + L + 2
  let g_11  := scr + L + 6
  let g_20n := scr + L + 8
  let g_21  := scr + L + 9
  let bp1   := scr + L + 10
  let bp2   := scr + 2 * L + 10
  let work  := scr + 3 * L + 10
  compBasIdxFlags W mu0 mu1 nu0 nu1 scr L ++
  addConstWithCarryRev W (fun j => bbas + j) 1 false work bp1 L ++
  addConstWithCarryRev W (fun j => bbas + j) 2 false work bp2 L ++
  ctrlCopyN W g_11 (fun j => bp1 + j) (fun j => out_res + j) L ++
  safeCnot W g_20n out_res ++
  ctrlCopyN W g_21 (fun j => bp2 + j) (fun j => out_res + j) L ++
  ctrlCopyN W f_mu3 (fun j => bbas + j) (fun j => out_res + j) L

def compBasIdxRev (W mu0 mu1 nu0 nu1 bbas scr dst L : ℕ) : List (RevGate W) :=
  bennett W (compBasIdxBody W mu0 mu1 nu0 nu1 bbas scr L) (fun j => scr + j) (fun j => dst + j) L

lemma compBasIdxFlags_length_le (W mu0 mu1 nu0 nu1 scr L : ℕ) :
    (compBasIdxFlags W mu0 mu1 nu0 nu1 scr L).length ≤ 28 * L + 11 := by
  unfold compBasIdxFlags
  simp only [List.length_append]
  have h1 := mcxEqConstRev_length_le W mu0 (scr + 3 * L + 10) (scr + L) 1 L
  have h2 := mcxEqConstRev_length_le W mu0 (scr + 3 * L + 10) (scr + L + 1) 2 L
  have h3 := mcxEqConstRev_length_le W mu0 (scr + 3 * L + 10) (scr + L + 2) 3 L
  have h4 := mcxEqConstRev_length_le W nu0 (scr + 3 * L + 10) (scr + L + 3) 0 L
  have h5 := mcxEqConstRev_length_le W nu0 (scr + 3 * L + 10) (scr + L + 4) 1 L
  have h6 := mcxEqRegRev_length_le W nu1 mu1 (scr + 3 * L + 10) (scr + L + 5) L
  have h7 := safeCcx_length W (scr + L) (scr + L + 4) (scr + L + 6)
  have h8 := safeCcx_length W (scr + L + 1) (scr + L + 3) (scr + L + 7)
  have h9 := safeX_length W (scr + L + 5)
  have h10 := safeCcx_length W (scr + L + 7) (scr + L + 5) (scr + L + 8)
  have h11 := safeCcx_length W (scr + L + 1) (scr + L + 4) (scr + L + 9)
  omega

lemma compBasIdxBody_length_le (W mu0 mu1 nu0 nu1 bbas scr L : ℕ) :
    (compBasIdxBody W mu0 mu1 nu0 nu1 bbas scr L).length ≤ 57 * L + 16 := by
  unfold compBasIdxBody
  simp only [List.length_append]
  have hfl := compBasIdxFlags_length_le W mu0 mu1 nu0 nu1 scr L
  have ha1 := addConstWithCarryRev_length_le W (fun j => bbas + j) 1 false (scr + 3 * L + 10) (scr + L + 10) L
  have ha2 := addConstWithCarryRev_length_le W (fun j => bbas + j) 2 false (scr + 3 * L + 10) (scr + 2 * L + 10) L
  have hc1 := ctrlCopyN_length_le W (scr + L + 6) (fun j => scr + L + 10 + j) (fun j => scr + j) L
  have hcn := safeCnot_length W (scr + L + 8) scr
  have hc2 := ctrlCopyN_length_le W (scr + L + 9) (fun j => scr + 2 * L + 10 + j) (fun j => scr + j) L
  have hc3 := ctrlCopyN_length_le W (scr + L + 2) (fun j => bbas + j) (fun j => scr + j) L
  omega

lemma compBasIdxRev_length_le (W mu0 mu1 nu0 nu1 bbas scr dst L : ℕ) :
    (compBasIdxRev W mu0 mu1 nu0 nu1 bbas scr dst L).length ≤ 115 * L + 32 := by
  unfold compBasIdxRev
  have hb := bennett_length_le W (compBasIdxBody W mu0 mu1 nu0 nu1 bbas scr L) (fun j => scr + j)
    (fun j => dst + j) L
  have hbd := compBasIdxBody_length_le W mu0 mu1 nu0 nu1 bbas scr L
  omega

lemma compBasIdxFlags_avoid (W : ℕ) (P : Fin W → Prop) (mu0 mu1 nu0 nu1 scr L : ℕ)
    (hmu0 : ∀ j < L, ∀ h : mu0 + j < W, ¬ P ⟨mu0 + j, h⟩)
    (hmu1 : ∀ j < L, ∀ h : mu1 + j < W, ¬ P ⟨mu1 + j, h⟩)
    (hnu0 : ∀ j < L, ∀ h : nu0 + j < W, ¬ P ⟨nu0 + j, h⟩)
    (hnu1 : ∀ j < L, ∀ h : nu1 + j < W, ¬ P ⟨nu1 + j, h⟩)
    (hscr : ∀ j < 6 * L + 11, ∀ h : scr + j < W, ¬ P ⟨scr + j, h⟩) :
    ∀ g ∈ compBasIdxFlags W mu0 mu1 nu0 nu1 scr L, gateAvoids P g := by
  have hwork1 : ∀ j < L - 1, ∀ h : (scr + 3 * L + 10) + j < W, ¬ P ⟨(scr + 3 * L + 10) + j, h⟩ :=
    fun j hj h => not_p_of_eq (by ring) (hscr (3 * L + 10 + j) (by omega))
  have hwork2 : ∀ j < 2 * L - 1, ∀ h : (scr + 3 * L + 10) + j < W, ¬ P ⟨(scr + 3 * L + 10) + j, h⟩ :=
    fun j hj h => not_p_of_eq (by ring) (hscr (3 * L + 10 + j) (by omega))
  have hbit : ∀ t, t < 10 → ∀ h : scr + L + t < W, ¬ P ⟨scr + L + t, h⟩ :=
    fun t ht h => not_p_of_eq (by ring) (hscr (L + t) (by omega))
  intro g hg
  unfold compBasIdxFlags at hg
  simp only [List.mem_append] at hg
  rcases hg with (((((((((hg | hg) | hg) | hg) | hg) | hg) | hg) | hg) | hg) | hg) | hg
  · exact mcxEqConstRev_avoid W P mu0 (scr + 3 * L + 10) (scr + L) 1 L hmu0 hwork1 (hbit 0 (by omega)) g hg
  · exact mcxEqConstRev_avoid W P mu0 (scr + 3 * L + 10) (scr + L + 1) 2 L hmu0 hwork1 (hbit 1 (by omega)) g hg
  · exact mcxEqConstRev_avoid W P mu0 (scr + 3 * L + 10) (scr + L + 2) 3 L hmu0 hwork1 (hbit 2 (by omega)) g hg
  · exact mcxEqConstRev_avoid W P nu0 (scr + 3 * L + 10) (scr + L + 3) 0 L hnu0 hwork1 (hbit 3 (by omega)) g hg
  · exact mcxEqConstRev_avoid W P nu0 (scr + 3 * L + 10) (scr + L + 4) 1 L hnu0 hwork1 (hbit 4 (by omega)) g hg
  · exact mcxEqRegRev_avoid W P nu1 mu1 (scr + 3 * L + 10) (scr + L + 5) L hnu1 hmu1 hwork2 (hbit 5 (by omega)) g hg
  · exact safeCcx_avoid P (hbit 0 (by omega)) (hbit 4 (by omega)) (hbit 6 (by omega)) g hg
  · exact safeCcx_avoid P (hbit 1 (by omega)) (hbit 3 (by omega)) (hbit 7 (by omega)) g hg
  · exact safeX_avoid P (hbit 5 (by omega)) g hg
  · exact safeCcx_avoid P (hbit 7 (by omega)) (hbit 5 (by omega)) (hbit 8 (by omega)) g hg
  · exact safeCcx_avoid P (hbit 1 (by omega)) (hbit 4 (by omega)) (hbit 9 (by omega)) g hg

lemma compBasIdxBody_avoid (W : ℕ) (P : Fin W → Prop) (mu0 mu1 nu0 nu1 bbas scr L : ℕ)
    (hmu0 : ∀ j < L, ∀ h : mu0 + j < W, ¬ P ⟨mu0 + j, h⟩)
    (hmu1 : ∀ j < L, ∀ h : mu1 + j < W, ¬ P ⟨mu1 + j, h⟩)
    (hnu0 : ∀ j < L, ∀ h : nu0 + j < W, ¬ P ⟨nu0 + j, h⟩)
    (hnu1 : ∀ j < L, ∀ h : nu1 + j < W, ¬ P ⟨nu1 + j, h⟩)
    (hbbas : ∀ j < L, ∀ h : bbas + j < W, ¬ P ⟨bbas + j, h⟩)
    (hscr : ∀ j < 6 * L + 11, ∀ h : scr + j < W, ¬ P ⟨scr + j, h⟩) :
    ∀ g ∈ compBasIdxBody W mu0 mu1 nu0 nu1 bbas scr L, gateAvoids P g := by
  have hwork : ∀ j < 3 * L + 1, ∀ h : (scr + 3 * L + 10) + j < W, ¬ P ⟨(scr + 3 * L + 10) + j, h⟩ :=
    fun j hj h => not_p_of_eq (by ring) (hscr (3 * L + 10 + j) (by omega))
  have hout : ∀ j < L, ∀ h : scr + j < W, ¬ P ⟨scr + j, h⟩ :=
    fun j hj h => hscr j (by omega) h
  have hbp1 : ∀ j < L, ∀ h : (scr + L + 10) + j < W, ¬ P ⟨(scr + L + 10) + j, h⟩ :=
    fun j hj h => not_p_of_eq (by ring) (hscr (L + 10 + j) (by omega))
  have hbp2 : ∀ j < L, ∀ h : (scr + 2 * L + 10) + j < W, ¬ P ⟨(scr + 2 * L + 10) + j, h⟩ :=
    fun j hj h => not_p_of_eq (by ring) (hscr (2 * L + 10 + j) (by omega))
  have hbit : ∀ t, t < 10 → ∀ h : scr + L + t < W, ¬ P ⟨scr + L + t, h⟩ :=
    fun t ht h => not_p_of_eq (by ring) (hscr (L + t) (by omega))
  intro g hg
  unfold compBasIdxBody at hg
  simp only [List.mem_append] at hg
  rcases hg with (((((hg | hg) | hg) | hg) | hg) | hg) | hg
  · exact compBasIdxFlags_avoid W P mu0 mu1 nu0 nu1 scr L hmu0 hmu1 hnu0 hnu1 hscr g hg
  · exact addConstWithCarryRev_avoid W P (fun j => bbas + j) 1 false (scr + 3 * L + 10) (scr + L + 10) L
      hbbas hwork hbp1 g hg
  · exact addConstWithCarryRev_avoid W P (fun j => bbas + j) 2 false (scr + 3 * L + 10) (scr + 2 * L + 10) L
      hbbas hwork hbp2 g hg
  · exact ctrlCopyN_avoid W P (scr + L + 6) (fun j => scr + L + 10 + j) (fun j => scr + j) L
      (hbit 6 (by omega)) hbp1 hout g hg
  · exact safeCnot_avoid P (hbit 8 (by omega)) (fun h => hscr 0 (by omega) h) g hg
  · exact ctrlCopyN_avoid W P (scr + L + 9) (fun j => scr + 2 * L + 10 + j) (fun j => scr + j) L
      (hbit 9 (by omega)) hbp2 hout g hg
  · exact ctrlCopyN_avoid W P (scr + L + 2) (fun j => bbas + j) (fun j => scr + j) L
      (hbit 2 (by omega)) hbbas hout g hg

lemma compBasIdxRev_avoid (W : ℕ) (P : Fin W → Prop) (mu0 mu1 nu0 nu1 bbas scr dst L : ℕ)
    (hmu0 : ∀ j < L, ∀ h : mu0 + j < W, ¬ P ⟨mu0 + j, h⟩)
    (hmu1 : ∀ j < L, ∀ h : mu1 + j < W, ¬ P ⟨mu1 + j, h⟩)
    (hnu0 : ∀ j < L, ∀ h : nu0 + j < W, ¬ P ⟨nu0 + j, h⟩)
    (hnu1 : ∀ j < L, ∀ h : nu1 + j < W, ¬ P ⟨nu1 + j, h⟩)
    (hbbas : ∀ j < L, ∀ h : bbas + j < W, ¬ P ⟨bbas + j, h⟩)
    (hscr : ∀ j < 6 * L + 11, ∀ h : scr + j < W, ¬ P ⟨scr + j, h⟩)
    (hdst : ∀ j < L, ∀ h : dst + j < W, ¬ P ⟨dst + j, h⟩) :
    ∀ g ∈ compBasIdxRev W mu0 mu1 nu0 nu1 bbas scr dst L, gateAvoids P g :=
  bennett_avoid W P _ (fun j => scr + j) (fun j => dst + j) L
    (compBasIdxBody_avoid W P mu0 mu1 nu0 nu1 bbas scr L hmu0 hmu1 hnu0 hnu1 hbbas hscr)
    (fun j hj => hscr j (by omega)) hdst

private lemma compBasIdxFlags_spec (W mu0 mu1 nu0 nu1 scr L : ℕ) (hL : 2 ≤ L)
    (hmu0_lt : mu0 + L ≤ W) (hmu1_lt : mu1 + L ≤ W) (hnu0_lt : nu0 + L ≤ W) (hnu1_lt : nu1 + L ≤ W)
    (hscr_lt : scr + (6 * L + 11) ≤ W)
    (hmu0_s : mu0 + L ≤ scr ∨ scr + (6 * L + 11) ≤ mu0)
    (hmu1_s : mu1 + L ≤ scr ∨ scr + (6 * L + 11) ≤ mu1)
    (hnu0_s : nu0 + L ≤ scr ∨ scr + (6 * L + 11) ≤ nu0)
    (hnu1_s : nu1 + L ≤ scr ∨ scr + (6 * L + 11) ≤ nu1)
    (q : Qubits W) (hs0 : ∀ j < 6 * L + 11, qBit q (scr + j) = false) :
    let q' := evalRev (compBasIdxFlags W mu0 mu1 nu0 nu1 scr L) q
    let v_mu0 := regValN q (fun j => mu0 + j) L
    let v_mu1 := regValN q (fun j => mu1 + j) L
    let v_nu0 := regValN q (fun j => nu0 + j) L
    let v_nu1 := regValN q (fun j => nu1 + j) L
    (∀ z : Fin W, z.val < scr + L ∨ scr + L + 10 ≤ z.val → q' z = q z) ∧
      qBit q' (scr + L + 2) = decide (v_mu0 = 3) ∧
      qBit q' (scr + L + 6) = decide (v_mu0 = 1 ∧ v_nu0 = 1) ∧
      qBit q' (scr + L + 8) = decide (v_mu0 = 2 ∧ v_nu0 = 0 ∧ v_nu1 ≠ v_mu1) ∧
      qBit q' (scr + L + 9) = decide (v_mu0 = 2 ∧ v_nu0 = 1) := by
  have h2L : 4 ≤ 2 ^ L := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hL)
  unfold compBasIdxFlags
  rw [evalRev_append, evalRev_append, evalRev_append, evalRev_append, evalRev_append,
    evalRev_append, evalRev_append, evalRev_append, evalRev_append, evalRev_append]
  have h1 :=
    mcxEqConstRev_spec W mu0 (scr + 3 * L + 10) (scr + L) 1 L hL hmu0_lt (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) q (fun j hj => by
        simpa [Nat.add_assoc] using hs0 (3 * L + 10 + j) (by omega))
  dsimp only at h1
  generalize evalRev (mcxEqConstRev W mu0 (scr + 3 * L + 10) (scr + L) 1 L) q = q1 at h1 ⊢
  have h2 :=
    mcxEqConstRev_spec W mu0 (scr + 3 * L + 10) (scr + L + 1) 2 L hL hmu0_lt (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) q1 (fun j hj => by
        rw [qBit_lt _ (by omega), h1.1 _ (by dsimp only; omega), ← qBit_lt q (by omega)]
        simpa [Nat.add_assoc] using hs0 (3 * L + 10 + j) (by omega))
  dsimp only at h2
  generalize evalRev (mcxEqConstRev W mu0 (scr + 3 * L + 10) (scr + L + 1) 2 L) q1 = q2 at h2 ⊢
  have h3 :=
    mcxEqConstRev_spec W mu0 (scr + 3 * L + 10) (scr + L + 2) 3 L hL hmu0_lt (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) q2 (fun j hj => by
        rw [qBit_lt _ (by omega), h2.1 _ (by dsimp only; omega), h1.1 _ (by dsimp only; omega), ← qBit_lt q (by omega)]
        simpa [Nat.add_assoc] using hs0 (3 * L + 10 + j) (by omega))
  dsimp only at h3
  generalize evalRev (mcxEqConstRev W mu0 (scr + 3 * L + 10) (scr + L + 2) 3 L) q2 = q3 at h3 ⊢
  have h4 :=
    mcxEqConstRev_spec W nu0 (scr + 3 * L + 10) (scr + L + 3) 0 L hL hnu0_lt (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) q3 (fun j hj => by
        rw [qBit_lt _ (by omega), h3.1 _ (by dsimp only; omega), h2.1 _ (by dsimp only; omega),
          h1.1 _ (by dsimp only; omega), ← qBit_lt q (by omega)]
        simpa [Nat.add_assoc] using hs0 (3 * L + 10 + j) (by omega))
  dsimp only at h4
  generalize evalRev (mcxEqConstRev W nu0 (scr + 3 * L + 10) (scr + L + 3) 0 L) q3 = q4 at h4 ⊢
  have h5 :=
    mcxEqConstRev_spec W nu0 (scr + 3 * L + 10) (scr + L + 4) 1 L hL hnu0_lt (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) q4 (fun j hj => by
        rw [qBit_lt _ (by omega), h4.1 _ (by dsimp only; omega), h3.1 _ (by dsimp only; omega),
          h2.1 _ (by dsimp only; omega), h1.1 _ (by dsimp only; omega), ← qBit_lt q (by omega)]
        simpa [Nat.add_assoc] using hs0 (3 * L + 10 + j) (by omega))
  dsimp only at h5
  generalize evalRev (mcxEqConstRev W nu0 (scr + 3 * L + 10) (scr + L + 4) 1 L) q4 = q5 at h5 ⊢
  have h6 :=
    mcxEqRegRev_spec W nu1 mu1 (scr + 3 * L + 10) (scr + L + 5) L hL hnu1_lt hmu1_lt (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) q5 (fun j hj => by
        rw [qBit_lt _ (by omega), h5.1 _ (by dsimp only; omega), h4.1 _ (by dsimp only; omega),
          h3.1 _ (by dsimp only; omega), h2.1 _ (by dsimp only; omega), h1.1 _ (by dsimp only; omega),
          ← qBit_lt q (by omega)]
        simpa [Nat.add_assoc] using hs0 (3 * L + 10 + j) (by omega))
  dsimp only at h6
  generalize evalRev (mcxEqRegRev W nu1 mu1 (scr + 3 * L + 10) (scr + L + 5) L) q5 = q6 at h6 ⊢
  -- Preservation of input registers q .. q5
  have hq2_in : ∀ z : Fin W, (z.val < scr + L ∨ scr + L + 6 ≤ z.val) → q2 z = q z := fun z hz => by
    rw [h2.1 z (by omega), h1.1 z (by omega)]
  have hq3_in : ∀ z : Fin W, (z.val < scr + L ∨ scr + L + 6 ≤ z.val) → q3 z = q z := fun z hz => by
    rw [h3.1 z (by omega), hq2_in z hz]
  have hq4_in : ∀ z : Fin W, (z.val < scr + L ∨ scr + L + 6 ≤ z.val) → q4 z = q z := fun z hz => by
    rw [h4.1 z (by omega), hq3_in z hz]
  have hq5_in : ∀ z : Fin W, (z.val < scr + L ∨ scr + L + 6 ≤ z.val) → q5 z = q z := fun z hz => by
    rw [h5.1 z (by omega), hq4_in z hz]
  have hstay5 : ∀ z : Fin W, z.val < scr + L ∨ scr + L + 6 ≤ z.val → q6 z = q z := fun z hz => by
    rw [h6.1 z (by omega), hq5_in z hz]
  have hmu0_eq : regValN q1 (fun j => mu0 + j) L = regValN q (fun j => mu0 + j) L :=
    regValN_congr_block q1 q mu0 L hmu0_lt fun j hj => h1.1 _ (by dsimp only; omega)
  have hmu0_eq2 : regValN q2 (fun j => mu0 + j) L = regValN q (fun j => mu0 + j) L :=
    regValN_congr_block q2 q mu0 L hmu0_lt fun j hj => hq2_in _ (by dsimp only; omega)
  have hnu0_eq3 : regValN q3 (fun j => nu0 + j) L = regValN q (fun j => nu0 + j) L :=
    regValN_congr_block q3 q nu0 L hnu0_lt fun j hj => hq3_in _ (by dsimp only; omega)
  have hnu0_eq4 : regValN q4 (fun j => nu0 + j) L = regValN q (fun j => nu0 + j) L :=
    regValN_congr_block q4 q nu0 L hnu0_lt fun j hj => hq4_in _ (by dsimp only; omega)
  -- Flag values in q6
  have hf_mu1 : qBit q6 (scr + L) = decide (regValN q (fun j => mu0 + j) L = 1) := by
    rw [qBit_lt _ (by omega), h6.1 _ (by dsimp only; omega), h5.1 _ (by dsimp only; omega),
      h4.1 _ (by dsimp only; omega), h3.1 _ (by dsimp only; omega), h2.1 _ (by dsimp only; omega),
      ← qBit_lt q1 (by omega), h1.2, show qBit q (scr + L) = false from by
        simpa [Nat.add_assoc] using hs0 L (by omega), Bool.false_xor]
  have hf_mu2 : qBit q6 (scr + L + 1) = decide (regValN q (fun j => mu0 + j) L = 2) := by
    rw [qBit_lt _ (by omega), h6.1 _ (by dsimp only; omega), h5.1 _ (by dsimp only; omega),
      h4.1 _ (by dsimp only; omega), h3.1 _ (by dsimp only; omega), ← qBit_lt q2 (by omega), h2.2,
      qBit_lt _ (by omega), h1.1 _ (by dsimp only; omega), ← qBit_lt q (by omega),
      show qBit q (scr + L + 1) = false from by simpa [Nat.add_assoc] using hs0 (L + 1) (by omega),
      Bool.false_xor, hmu0_eq]
  have hf_mu3 : qBit q6 (scr + L + 2) = decide (regValN q (fun j => mu0 + j) L = 3) := by
    rw [qBit_lt _ (by omega), h6.1 _ (by dsimp only; omega), h5.1 _ (by dsimp only; omega),
      h4.1 _ (by dsimp only; omega), ← qBit_lt q3 (by omega), h3.2,
      qBit_lt _ (by omega), h2.1 _ (by dsimp only; omega), h1.1 _ (by dsimp only; omega), ← qBit_lt q (by omega),
      show qBit q (scr + L + 2) = false from by simpa [Nat.add_assoc] using hs0 (L + 2) (by omega),
      Bool.false_xor, hmu0_eq2]
  have hf_nu0 : qBit q6 (scr + L + 3) = decide (regValN q (fun j => nu0 + j) L = 0) := by
    rw [qBit_lt _ (by omega), h6.1 _ (by dsimp only; omega), h5.1 _ (by dsimp only; omega),
      ← qBit_lt q4 (by omega), h4.2,
      qBit_lt _ (by omega), h3.1 _ (by dsimp only; omega), h2.1 _ (by dsimp only; omega),
      h1.1 _ (by dsimp only; omega), ← qBit_lt q (by omega),
      show qBit q (scr + L + 3) = false from by simpa [Nat.add_assoc] using hs0 (L + 3) (by omega),
      Bool.false_xor, hnu0_eq3]
  have hf_nu1 : qBit q6 (scr + L + 4) = decide (regValN q (fun j => nu0 + j) L = 1) := by
    rw [qBit_lt _ (by omega), h6.1 _ (by dsimp only; omega), ← qBit_lt q5 (by omega), h5.2,
      qBit_lt _ (by omega), h4.1 _ (by dsimp only; omega), h3.1 _ (by dsimp only; omega),
      h2.1 _ (by dsimp only; omega), h1.1 _ (by dsimp only; omega), ← qBit_lt q (by omega),
      show qBit q (scr + L + 4) = false from by simpa [Nat.add_assoc] using hs0 (L + 4) (by omega),
      Bool.false_xor, hnu0_eq4]
  have hf_eq : qBit q6 (scr + L + 5) = decide (regValN q (fun j => nu1 + j) L = regValN q (fun j => mu1 + j) L) := by
    rw [h6.2, qBit_lt _ (by omega), h5.1 _ (by dsimp only; omega), h4.1 _ (by dsimp only; omega),
      h3.1 _ (by dsimp only; omega), h2.1 _ (by dsimp only; omega), h1.1 _ (by dsimp only; omega),
      ← qBit_lt q (by omega),
      show qBit q (scr + L + 5) = false from by simpa [Nat.add_assoc] using hs0 (L + 5) (by omega),
      Bool.false_xor]
    congr 1; apply propext; rw [← regValN_eq_iff]
    refine iff_of_eq (congrArg₂ (· = ·) (regValN_congr_block q5 q nu1 L hnu1_lt fun j hj =>
      hq5_in _ (by dsimp only; rcases hnu1_s with h | h <;> omega))
      (regValN_congr_block q5 q mu1 L hmu1_lt fun j hj =>
      hq5_in _ (by dsimp only; rcases hmu1_s with h | h <;> omega)))
  -- Now 5 elementary gates: g_11, g_20, !f_eq, g_20n, g_21
  have hscr_10 : scr + L + 10 ≤ W := by omega
  have hlt0 : scr + L < W := by omega
  have hlt10 : ∀ t < 10, scr + L + t < W := fun t ht => lt_of_lt_of_le (Nat.add_lt_add_left ht _) hscr_10
  have h0_ne : ∀ t, 0 < t → scr + L ≠ scr + L + t := fun t ht => by omega
  set q7 := evalRev (safeCcx W (scr + L) (scr + L + 4) (scr + L + 6)) q6
  set q8 := evalRev (safeCcx W (scr + L + 1) (scr + L + 3) (scr + L + 7)) q7
  set q9 := evalRev (safeX W (scr + L + 5)) q8
  set q10 := evalRev (safeCcx W (scr + L + 7) (scr + L + 5) (scr + L + 8)) q9
  set q11 := evalRev (safeCcx W (scr + L + 1) (scr + L + 4) (scr + L + 9)) q10
  have hstay11 : ∀ z : Fin W, z.val < scr + L + 5 ∨ scr + L + 10 ≤ z.val → q11 z = q6 z := fun z hz => by
    dsimp [q11, q10, q9, q8, q7]
    rw [evalRev_safeCcx_ne' _ z (by omega), evalRev_safeCcx_ne' _ z (by omega),
      evalRev_safeX_ne' _ z (by omega), evalRev_safeCcx_ne' _ z (by omega),
      evalRev_safeCcx_ne' _ z (by omega)]
  refine ⟨fun z hz => ?_, ?_, ?_, ?_, ?_⟩
  · rw [hstay11 z (by omega), hstay5 z (by omega)]
  · rw [qBit_congr_idx (hlt10 2 (by decide)) (hstay11 _ (Or.inl (Nat.add_lt_add_left (by decide) _))), hf_mu3]
  · dsimp [q11, q10, q9, q8, q7]
    rw [qBit_evalRev_safeCcx_off_ne (by decide), qBit_evalRev_safeCcx_off_ne (by decide),
      qBit_evalRev_safeX_off_ne (by decide), qBit_evalRev_safeCcx_off_ne (by decide),
      qBit_evalRev_safeCcx_self' hlt0 (hlt10 4 (by decide)) (hlt10 6 (by decide))
        (h0_ne 4 (by decide)) (h0_ne 6 (by decide)) (add_ne_add_right (by decide))]
    rw [qBit_congr_idx (hlt10 6 (by decide)) (hstay5 _ (Or.inr (Nat.add_le_add_left (by decide) _))),
      show qBit q (scr + L + 6) = false from by simpa [Nat.add_assoc] using hs0 (L + 6) (by omega),
      Bool.false_xor, hf_mu1, hf_nu1, Bool.decide_and]
  · dsimp [q11, q10]
    rw [qBit_evalRev_safeCcx_off_ne (by decide),
      qBit_evalRev_safeCcx_off_self hscr_10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    have hq9_7 : qBit q9 (scr + L + 7) =
        decide (regValN q (fun j => mu0 + j) L = 2 ∧ regValN q (fun j => nu0 + j) L = 0) := by
      dsimp [q9, q8, q7]
      rw [qBit_evalRev_safeX_off_ne (by decide),
        qBit_evalRev_safeCcx_off_self hscr_10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        qBit_evalRev_safeCcx_ne' (add_ne_add_right (by decide)),
        qBit_evalRev_safeCcx_ne' (add_ne_add_right (by decide)),
        qBit_evalRev_safeCcx_ne' (add_ne_add_right (by decide)),
        qBit_congr_idx (hlt10 7 (by decide)) (hstay5 _ (Or.inr (Nat.add_le_add_left (by decide) _))),
        show qBit q (scr + L + 7) = false from by simpa [Nat.add_assoc] using hs0 (L + 7) (by omega),
        Bool.false_xor, hf_mu2, hf_nu0, Bool.decide_and]
    have hq9_5 : qBit q9 (scr + L + 5) =
        !(decide (regValN q (fun j => nu1 + j) L = regValN q (fun j => mu1 + j) L)) := by
      dsimp [q9, q8, q7]
      rw [qBit_evalRev_safeX_off_self hscr_10 (by decide),
        qBit_evalRev_safeCcx_off_ne (by decide),
        qBit_evalRev_safeCcx_ne' (add_ne_add_right (by decide)), hf_eq]
    have hq9_8 : qBit q9 (scr + L + 8) = false := by
      dsimp [q9, q8, q7]
      rw [qBit_evalRev_safeX_off_ne (by decide), qBit_evalRev_safeCcx_off_ne (by decide),
        qBit_evalRev_safeCcx_ne' (add_ne_add_right (by decide)),
        qBit_congr_idx (hlt10 8 (by decide)) (hstay5 _ (Or.inr (Nat.add_le_add_left (by decide) _)))]
      simpa [Nat.add_assoc] using hs0 (L + 8) (by omega)
    rw [hq9_8, Bool.false_xor, hq9_7, hq9_5]
    simp [Bool.decide_and, Bool.and_assoc]
  · dsimp [q11]
    rw [qBit_evalRev_safeCcx_off_self hscr_10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    have hq10_9 : qBit q10 (scr + L + 9) = false := by
      dsimp [q10, q9, q8, q7]
      rw [qBit_evalRev_safeCcx_off_ne (by decide), qBit_evalRev_safeX_off_ne (by decide),
        qBit_evalRev_safeCcx_off_ne (by decide),
        qBit_evalRev_safeCcx_ne' (add_ne_add_right (by decide)),
        qBit_congr_idx (hlt10 9 (by decide)) (hstay5 _ (Or.inr (Nat.add_le_add_left (by decide) _)))]
      simpa [Nat.add_assoc] using hs0 (L + 9) (by omega)
    have hq10_1 : qBit q10 (scr + L + 1) = qBit q6 (scr + L + 1) := by
      dsimp [q10, q9, q8, q7]
      rw [qBit_evalRev_safeCcx_off_ne (by decide), qBit_evalRev_safeX_off_ne (by decide),
        qBit_evalRev_safeCcx_off_ne (by decide),
        qBit_evalRev_safeCcx_ne' (add_ne_add_right (by decide))]
    have hq10_4 : qBit q10 (scr + L + 4) = qBit q6 (scr + L + 4) := by
      dsimp [q10, q9, q8, q7]
      rw [qBit_evalRev_safeCcx_off_ne (by decide), qBit_evalRev_safeX_off_ne (by decide),
        qBit_evalRev_safeCcx_off_ne (by decide),
        qBit_evalRev_safeCcx_ne' (add_ne_add_right (by decide))]
    rw [hq10_9, Bool.false_xor, hq10_1, hq10_4, hf_mu2, hf_nu1, Bool.decide_and]

lemma compBasIdxRev_spec (W mu0 mu1 nu0 nu1 bbas scr dst L : ℕ) (hL : 2 ≤ L)
    (hmu0_lt : mu0 + L ≤ W) (hmu1_lt : mu1 + L ≤ W) (hnu0_lt : nu0 + L ≤ W) (hnu1_lt : nu1 + L ≤ W)
    (hbbas_lt : bbas + L ≤ W) (hscr_lt : scr + (6 * L + 11) ≤ W) (hdst_lt : dst + L ≤ W)
    (hmu0_s : mu0 + L ≤ scr ∨ scr + (6 * L + 11) ≤ mu0)
    (hmu1_s : mu1 + L ≤ scr ∨ scr + (6 * L + 11) ≤ mu1)
    (hnu0_s : nu0 + L ≤ scr ∨ scr + (6 * L + 11) ≤ nu0)
    (hnu1_s : nu1 + L ≤ scr ∨ scr + (6 * L + 11) ≤ nu1)
    (hbbas_s : bbas + L ≤ scr ∨ scr + (6 * L + 11) ≤ bbas)
    (hmu0_d : mu0 + L ≤ dst ∨ dst + L ≤ mu0)
    (hmu1_d : mu1 + L ≤ dst ∨ dst + L ≤ mu1)
    (hnu0_d : nu0 + L ≤ dst ∨ dst + L ≤ nu0)
    (hnu1_d : nu1 + L ≤ dst ∨ dst + L ≤ nu1)
    (hbbas_d : bbas + L ≤ dst ∨ dst + L ≤ bbas)
    (hsd : scr + (6 * L + 11) ≤ dst ∨ dst + L ≤ scr)
    (q : Qubits W) (hs0 : ∀ j < 6 * L + 11, qBit q (scr + j) = false) :
    let q' := evalRev (compBasIdxRev W mu0 mu1 nu0 nu1 bbas scr dst L) q
    let v_mu0 := regValN q (fun j => mu0 + j) L
    let v_mu1 := regValN q (fun j => mu1 + j) L
    let v_nu0 := regValN q (fun j => nu0 + j) L
    let v_nu1 := regValN q (fun j => nu1 + j) L
    let v_bbas := regValN q (fun j => bbas + j) L
    let outVal :=
      (if v_mu0 = 1 ∧ v_nu0 = 1 then v_bbas + 1
       else if v_mu0 = 2 ∧ v_nu0 = 0 ∧ v_nu1 ≠ v_mu1 then 1
       else if v_mu0 = 2 ∧ v_nu0 = 1 then v_bbas + 2
       else if v_mu0 = 3 then v_bbas
       else 0) % 2 ^ L
    (∀ z : Fin W, z.val < dst ∨ dst + L ≤ z.val → q' z = q z) ∧
      ∀ j < L, qBit q' (dst + j) = xor (qBit q (dst + j)) (outVal.testBit j) := by
  have h2L : 4 ≤ 2 ^ L := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hL)
  let Out : Fin W → Prop := fun z => dst ≤ z.val ∧ z.val < dst + L
  have hben := bennett_spec W Out (compBasIdxBody W mu0 mu1 nu0 nu1 bbas scr L)
    (fun j => scr + j) (fun j => dst + j) L
    (compBasIdxBody_avoid W Out mu0 mu1 nu0 nu1 bbas scr L
      (fun j hj h => by dsimp [Out]; omega) (fun j hj h => by dsimp [Out]; omega)
      (fun j hj h => by dsimp [Out]; omega) (fun j hj h => by dsimp [Out]; omega)
      (fun j hj h => by dsimp [Out]; omega) (fun j hj h => by dsimp [Out]; omega))
    (fun j hj => by omega) (fun j hj => by omega)
    (fun j hj => by dsimp [Out]; omega) (fun j hj => by dsimp [Out]; omega)
    (fun i hi j hj hij => by omega) q
  dsimp only [compBasIdxRev]
  refine ⟨fun z hz => hben.1 z (by dsimp [Out]; omega), fun j hj => ?_⟩
  rw [qBit_lt _ (by omega), hben.2.1 j hj, ← qBit_lt q (by omega)]
  set body := compBasIdxBody W mu0 mu1 nu0 nu1 bbas scr L
  have hbody : ∀ j < L, qBit (evalRev body q) (scr + j) =
      ((if regValN q (fun j => mu0 + j) L = 1 ∧ regValN q (fun j => nu0 + j) L = 1 then regValN q (fun j => bbas + j) L + 1
        else if regValN q (fun j => mu0 + j) L = 2 ∧ regValN q (fun j => nu0 + j) L = 0 ∧ regValN q (fun j => nu1 + j) L ≠ regValN q (fun j => mu1 + j) L then 1
        else if regValN q (fun j => mu0 + j) L = 2 ∧ regValN q (fun j => nu0 + j) L = 1 then regValN q (fun j => bbas + j) L + 2
        else if regValN q (fun j => mu0 + j) L = 3 then regValN q (fun j => bbas + j) L
        else 0) % 2 ^ L).testBit j := by
    dsimp [body, compBasIdxBody]
    rw [evalRev_append, evalRev_append, evalRev_append, evalRev_append, evalRev_append, evalRev_append]
    have hqf :=
      compBasIdxFlags_spec W mu0 mu1 nu0 nu1 scr L hL hmu0_lt hmu1_lt hnu0_lt hnu1_lt
        hscr_lt hmu0_s hmu1_s hnu0_s hnu1_s q hs0
    dsimp only at hqf
    generalize evalRev (compBasIdxFlags W mu0 mu1 nu0 nu1 scr L) q = qf at hqf ⊢
    have hqa1 :=
      addConstWithCarryRev_spec W (fun j => bbas + j) 1 false (scr + 3 * L + 10) (scr + L + 10) L
        (fun j hj => by omega) (by omega) (by omega) (fun i hi j hj => by omega) (fun i hi j hj => by omega)
        (by omega) (by omega) qf (fun j hj => by
          rw [qBit_lt _ (by omega), hqf.1 _ (by dsimp only; omega), ← qBit_lt q (by omega)]
          simpa [Nat.add_assoc] using hs0 (3 * L + 10 + j) (by omega))
    dsimp only at hqa1
    generalize evalRev (addConstWithCarryRev W (fun j => bbas + j) 1 false (scr + 3 * L + 10) (scr + L + 10) L) qf = qa1 at hqa1 ⊢
    have hqa2 :=
      addConstWithCarryRev_spec W (fun j => bbas + j) 2 false (scr + 3 * L + 10) (scr + 2 * L + 10) L
        (fun j hj => by omega) (by omega) (by omega) (fun i hi j hj => by omega) (fun i hi j hj => by omega)
        (by omega) (by omega) qa1 (fun j hj => by
          rw [qBit_lt _ (by omega), hqa1.1 _ (by dsimp only; omega), hqf.1 _ (by dsimp only; omega), ← qBit_lt q (by omega)]
          simpa [Nat.add_assoc] using hs0 (3 * L + 10 + j) (by omega))
    dsimp only at hqa2
    generalize evalRev (addConstWithCarryRev W (fun j => bbas + j) 2 false (scr + 3 * L + 10) (scr + 2 * L + 10) L) qa1 = qa2 at hqa2 ⊢
    have hqc1 :=
      ctrlCopyN_block_spec W (scr + L + 6) (scr + L + 10) scr L (by omega) (by omega) (by omega)
        (Or.inl (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) qa2
    dsimp only at hqc1
    generalize evalRev (ctrlCopyN W (scr + L + 6) (fun j => scr + L + 10 + j) (fun j => scr + j) L) qa2 = qc1 at hqc1 ⊢
    set qcn := evalRev (safeCnot W (scr + L + 8) scr) qc1
    have hqcn : qcn = Function.update qc1 ⟨scr, by omega⟩
        (xor (qc1 ⟨scr, by omega⟩) (qc1 ⟨scr + L + 8, by omega⟩)) :=
      evalRev_safeCnot (by omega : scr + L + 8 < W) (by omega : scr < W) (by omega : scr + L + 8 ≠ scr) qc1
    have hqc2 :=
      ctrlCopyN_block_spec W (scr + L + 9) (scr + 2 * L + 10) scr L (by omega) (by omega) (by omega)
        (Or.inl (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) qcn
    dsimp only at hqc2
    generalize evalRev (ctrlCopyN W (scr + L + 9) (fun j => scr + 2 * L + 10 + j) (fun j => scr + j) L) qcn = qc2 at hqc2 ⊢
    have hqc3 :=
      ctrlCopyN_block_spec W (scr + L + 2) bbas scr L (by omega) hbbas_lt (by omega)
        (by rcases hbbas_s with h | h <;> [right; left] <;> omega)
        (Or.inr (by omega)) (by rcases hbbas_s with h | h <;> [left; right] <;> omega) qc2
    dsimp only at hqc3
    generalize evalRev (ctrlCopyN W (scr + L + 2) (fun j => bbas + j) (fun j => scr + j) L) qc2 = qc3 at hqc3 ⊢
    -- Values of flags & registers in qa2
    have hqa2_qf : ∀ z : Fin W, (z.val < scr + L + 10 ∨ scr + 3 * L + 10 ≤ z.val) → qa2 z = qf z := fun z hz => by
      rw [hqa2.1 z (by omega), hqa1.1 z (by omega)]
    have hqc2_qf : ∀ z : Fin W, (z.val < scr ∨ scr + L ≤ z.val) → (z.val < scr + L + 10 ∨ scr + 3 * L + 10 ≤ z.val) →
        qc2 z = qf z := fun z hz1 hz2 => by
      rw [hqc2.1 z hz1, hqcn, Function.update_of_ne (by rw [ne_eq, Fin.ext_iff]; dsimp only; omega),
        hqc1.1 z hz1, hqa2_qf z hz2]
    have hstay_out : ∀ k < L, qBit qa2 (scr + k) = false := fun k hk => by
      rw [qBit_lt _ (by omega), hqa2_qf _ (by dsimp only; omega), hqf.1 _ (by dsimp only; omega),
        ← qBit_lt q (by omega), hs0 k (by omega)]
    have hbbas_qf : regValN qf (fun j => bbas + j) L = regValN q (fun j => bbas + j) L :=
      regValN_congr_block qf q bbas L hbbas_lt fun k hk => hqf.1 _ (by dsimp only; omega)
    have hbbas_qa1 : regValN qa1 (fun j => bbas + j) L = regValN q (fun j => bbas + j) L :=
      regValN_congr_block qa1 q bbas L hbbas_lt fun k hk => by
        rw [hqa1.1 _ (by dsimp only; omega), hqf.1 _ (by dsimp only; omega)]
    have hbbas_qc2 : ∀ k < L, qBit qc2 (bbas + k) = qBit q (bbas + k) := fun k hk => by
      rw [qBit_lt _ (by omega), hqc2_qf ⟨bbas + k, by omega⟩
        (by dsimp only; rcases hbbas_s with h | h <;> [left; right] <;> omega)
        (by dsimp only; rcases hbbas_s with h | h <;> [left; right] <;> omega),
        hqf.1 _ (by dsimp only; omega), ← qBit_lt q (by omega)]
    have hbp1_qa2 : ∀ k < L, qBit qa2 (scr + L + 10 + k) =
        ((regValN q (fun i => bbas + i) L + 1) % 2 ^ L).testBit k := fun k hk => by
      rw [qBit_lt _ (by omega), hqa2.1 _ (by dsimp only; omega), ← qBit_lt qa1 (by omega), hqa1.2 k hk,
        qBit_lt _ (by omega), hqf.1 _ (by dsimp only; omega), ← qBit_lt q (by omega),
        show qBit q (scr + L + 10 + k) = false from by simpa [Nat.add_assoc] using hs0 (L + 10 + k) (by omega),
        Bool.false_xor, hbbas_qf, Bool.toNat_false, Nat.add_zero]
    have hg11_qa2 : qBit qa2 (scr + L + 6) =
        decide (regValN q (fun i => mu0 + i) L = 1 ∧ regValN q (fun i => nu0 + i) L = 1) := by
      rw [qBit_lt _ (by omega), hqa2_qf _ (by dsimp only; omega), ← qBit_lt qf (by omega)]
      exact hqf.2.2.1
    have hg20n_qc1 : qBit qc1 (scr + L + 8) =
        decide (regValN q (fun i => mu0 + i) L = 2 ∧ regValN q (fun i => nu0 + i) L = 0 ∧
          regValN q (fun i => nu1 + i) L ≠ regValN q (fun i => mu1 + i) L) := by
      rw [qBit_lt _ (by omega), hqc1.1 ⟨scr + L + 8, by omega⟩ (Or.inr (by dsimp only; omega)),
        hqa2_qf _ (by dsimp only; omega), ← qBit_lt qf (by omega)]
      exact hqf.2.2.2.1
    have hg21_qcn : qBit qcn (scr + L + 9) =
        decide (regValN q (fun i => mu0 + i) L = 2 ∧ regValN q (fun i => nu0 + i) L = 1) := by
      rw [qBit_lt _ (by omega), hqcn, Function.update_of_ne (by rw [ne_eq, Fin.ext_iff]; dsimp only; omega),
        hqc1.1 ⟨scr + L + 9, by omega⟩ (Or.inr (by dsimp only; omega)),
        hqa2_qf _ (by dsimp only; omega), ← qBit_lt qf (by omega)]
      exact hqf.2.2.2.2
    have hmu3_qc2 : qBit qc2 (scr + L + 2) = decide (regValN q (fun i => mu0 + i) L = 3) := by
      rw [qBit_lt _ (by omega), hqc2_qf ⟨scr + L + 2, by omega⟩ (Or.inr (by dsimp only; omega)) (by dsimp only; omega),
        ← qBit_lt qf (by omega)]
      exact hqf.2.1
    have hbp2_qcn : ∀ k < L, qBit qcn (scr + 2 * L + 10 + k) =
        ((regValN q (fun i => bbas + i) L + 2) % 2 ^ L).testBit k := fun k hk => by
      rw [qBit_lt _ (by omega), hqcn, Function.update_of_ne (by rw [ne_eq, Fin.ext_iff]; dsimp only; omega),
        hqc1.1 ⟨scr + 2 * L + 10 + k, by omega⟩ (Or.inr (by dsimp only; omega)), ← qBit_lt qa2 (by omega), hqa2.2 k hk,
        qBit_lt _ (by omega), hqa1.1 _ (by dsimp only; omega), hqf.1 _ (by dsimp only; omega),
        ← qBit_lt q (by omega),
        show qBit q (scr + 2 * L + 10 + k) = false from by simpa [Nat.add_assoc] using hs0 (2 * L + 10 + k) (by omega),
        Bool.false_xor, hbbas_qa1, Bool.toNat_false, Nat.add_zero]
    intro j hj
    rw [hqc3.2 j hj, hqc2.2 j hj]
    have hqcn_j : qBit qcn (scr + j) =
        xor (qBit qc1 (scr + j)) (if j = 0 then qBit qc1 (scr + L + 8) else false) := by
      by_cases hj0 : j = 0
      · subst hj0; simp only [Nat.add_zero]
        rw [qBit_lt _ (by omega), hqcn, Function.update_self, qBit_lt _ (by omega), qBit_lt _ (by omega)]
        simp
      · rw [qBit_lt _ (by omega), hqcn, Function.update_of_ne (by rw [ne_eq, Fin.ext_iff]; dsimp only; omega),
          ← qBit_lt qc1 (by omega)]
        simp [hj0]
    rw [hqcn_j, hqc1.2 j hj, hstay_out j hj, hg11_qa2, hbp1_qa2 j hj, hg20n_qc1, hg21_qcn,
      hbp2_qcn j hj, hmu3_qc2, hbbas_qc2 j hj]
    set m0 := regValN q (fun i => mu0 + i) L
    set n0 := regValN q (fun i => nu0 + i) L
    set m1 := regValN q (fun i => mu1 + i) L
    set n1 := regValN q (fun i => nu1 + i) L
    set bb := regValN q (fun i => bbas + i) L
    by_cases c1 : m0 = 1 ∧ n0 = 1
    · simp only [c1.1, c1.2, and_self, false_and, decide_true, decide_false,
        ite_true, ite_false, ite_self, Bool.true_and, Bool.false_and, Bool.false_xor,
        Bool.xor_false, Nat.reduceEqDiff]
    · by_cases c2 : m0 = 2 ∧ n0 = 0 ∧ n1 ≠ m1
      · rcases c2 with ⟨hc2_1, hc2_2, hc2_3⟩
        by_cases hj0 : j = 0
        · subst hj0
          simp only [hc2_1, hc2_2, hc2_3, ne_eq, not_false_eq_true, and_self, true_and,
            decide_true, decide_false, ite_true, ite_false, Bool.false_and,
            Bool.false_xor, Bool.xor_false, Nat.reduceEqDiff, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ L)]
          rfl
        · rcases j with _ | k
          · exact absurd rfl hj0
          · simp only [hc2_1, hc2_2, hc2_3, ne_eq, not_false_eq_true, and_self, true_and,
              Nat.add_one_ne_zero, decide_true, decide_false, ite_true, ite_false,
              Bool.false_and, Bool.xor_false, Nat.reduceEqDiff,
              Nat.mod_eq_of_lt (by omega : 1 < 2 ^ L), Nat.testBit_succ, Nat.reduceDiv, Nat.zero_testBit]
      · by_cases c3 : m0 = 2 ∧ n0 = 1
        · simp only [c3.1, c3.2, and_self, true_and, false_and, decide_true, decide_false,
            ite_true, ite_false, ite_self, Bool.true_and, Bool.false_and, Bool.false_xor, Bool.xor_false, Nat.reduceEqDiff]
        · by_cases c4 : m0 = 3
          · simp only [c4, Nat.reduceEqDiff, false_and, decide_false, Bool.false_and,
              Bool.false_xor, decide_true, Bool.true_and, ite_self, ↓reduceIte]
            have hlt : bb < 2 ^ L := regValN_lt_pow q (fun i => bbas + i) L
            rw [Nat.mod_eq_of_lt hlt, ← regValN_testBit q (fun i => bbas + i) hj]
          · simp only [c1, c2, c3, c4, decide_false, ite_false, ite_self, Bool.false_and,
              Bool.false_xor, Nat.zero_mod, Nat.zero_testBit]
  rw [← qBit_lt (evalRev body q) (by omega), hbody j hj]

/-! #### `uncompNuAndBbasRev` -/

lemma evalRev_safeX_ne {W a : ℕ} (ha : a < W) (q : Qubits W) (z : Fin W) (hz : z.val ≠ a) :
    evalRev (safeX W a) q z = q z := by
  rw [evalRev_safeX ha, Function.update_of_ne (by rw [ne_eq, Fin.ext_iff]; dsimp only; omega)]

lemma evalRev_safeCnot_ne {W c a : ℕ} (hc : c < W) (ha : a < W) (hca : c ≠ a) (q : Qubits W)
    (z : Fin W) (hz : z.val ≠ a) : evalRev (safeCnot W c a) q z = q z := by
  rw [evalRev_safeCnot hc ha hca, Function.update_of_ne (by rw [ne_eq, Fin.ext_iff]; dsimp only; omega)]

lemma evalRev_safeCcx_ne {W a b c : ℕ} (ha : a < W) (hb : b < W) (hc : c < W)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (q : Qubits W) (z : Fin W) (hz : z.val ≠ c) :
    evalRev (safeCcx W a b c) q z = q z := by
  rw [evalRev_safeCcx ha hb hc hab hac hbc,
    Function.update_of_ne (by rw [ne_eq, Fin.ext_iff]; dsimp only; omega)]

lemma qBit_evalRev_safeX_self {W t : ℕ} (ht : t < W) (q : Qubits W) :
    qBit (evalRev (safeX W t) q) t = !(qBit q t) := by
  rw [qBit_lt _ ht, evalRev_safeX ht, Function.update_self, qBit_lt q ht]

lemma qBit_evalRev_safeX_ne {W a t : ℕ} (ha : a < W) (ht : t < W) (hne : t ≠ a) (q : Qubits W) :
    qBit (evalRev (safeX W a) q) t = qBit q t := by
  rw [qBit_lt _ ht, evalRev_safeX_ne ha q _ (by dsimp only; omega), ← qBit_lt q ht]

lemma qBit_evalRev_safeCnot_self {W c t : ℕ} (hc : c < W) (ht : t < W) (hne : c ≠ t) (q : Qubits W) :
    qBit (evalRev (safeCnot W c t) q) t = xor (qBit q t) (qBit q c) := by
  rw [qBit_lt _ ht, evalRev_safeCnot hc ht hne, Function.update_self, qBit_lt q ht, qBit_lt q hc]

lemma qBit_evalRev_safeCnot_ne {W c a t : ℕ} (hc : c < W) (ha : a < W) (ht : t < W)
    (hca : c ≠ a) (hta : t ≠ a) (q : Qubits W) :
    qBit (evalRev (safeCnot W c a) q) t = qBit q t := by
  rw [qBit_lt _ ht, evalRev_safeCnot_ne hc ha hca q _ (by dsimp only; omega), ← qBit_lt q ht]

lemma qBit_evalRev_safeCcx_self {W a b t : ℕ} (ha : a < W) (hb : b < W) (ht : t < W)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (q : Qubits W) :
    qBit (evalRev (safeCcx W a b t) q) t = xor (qBit q t) (qBit q a && qBit q b) := by
  rw [qBit_lt _ ht, evalRev_safeCcx ha hb ht hab hat hbt, Function.update_self,
    qBit_lt q ht, qBit_lt q ha, qBit_lt q hb]

lemma qBit_evalRev_safeCcx_ne {W a b c t : ℕ} (ha : a < W) (hb : b < W) (hc : c < W) (ht : t < W)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (htc : t ≠ c) (q : Qubits W) :
    qBit (evalRev (safeCcx W a b c) q) t = qBit q t := by
  rw [qBit_lt _ ht, evalRev_safeCcx_ne ha hb hc hab hac hbc q _ (by dsimp only; omega), ← qBit_lt q ht]

lemma xor_three_decide {p q r : Prop} [Decidable p] [Decidable q] [Decidable r]
    (hpq : ¬ (p ∧ q)) (hpr : ¬ (p ∧ r)) (hqr : ¬ (q ∧ r)) :
    xor (xor (decide p) (decide q)) (decide r) = decide (p ∨ q ∨ r) := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp_all

def block4Fun (d0 d1 d2 d3 L j : ℕ) : ℕ :=
  if j < L then d0 + j
  else if j < 2 * L then d1 + (j - L)
  else if j < 3 * L then d2 + (j - 2 * L)
  else d3 + (j - 3 * L)

def uncompNuMcx (W mu0 qIdx scr L : ℕ) : List (RevGate W) :=
  let u_mu0 := scr + 4 * L
  let u_mu1 := scr + 4 * L + 1
  let u_mu2 := scr + 4 * L + 2
  let u_mu3 := scr + 4 * L + 3
  let u_q0  := scr + 4 * L + 4
  let u_q1  := scr + 4 * L + 5
  let work  := scr + 12 * L + 17
  mcxEqConstRev W mu0 work u_mu0 0 L ++
  mcxEqConstRev W mu0 work u_mu1 1 L ++
  mcxEqConstRev W mu0 work u_mu2 2 L ++
  mcxEqConstRev W mu0 work u_mu3 3 L ++
  mcxEqConstRev W qIdx work u_q0 0 L ++
  mcxEqConstRev W qIdx work u_q1 1 L

def uncompNuComb (W scr L : ℕ) : List (RevGate W) :=
  let u_mu0    := scr + 4 * L
  let u_mu1    := scr + 4 * L + 1
  let u_mu2    := scr + 4 * L + 2
  let u_mu3    := scr + 4 * L + 3
  let u_q0     := scr + 4 * L + 4
  let u_q1     := scr + 4 * L + 5
  let u_nq0    := scr + 4 * L + 6
  let u_nq1    := scr + 4 * L + 7
  let u_nq01   := scr + 4 * L + 8
  let c_10     := scr + 4 * L + 9
  let c_1p     := scr + 4 * L + 10
  let c_20     := scr + 4 * L + 11
  let c_21     := scr + 4 * L + 12
  let c_2p     := scr + 4 * L + 13
  let c_borel  := scr + 4 * L + 14
  let c_v1_mu1 := scr + 4 * L + 15
  let c_v2_mu1 := scr + 4 * L + 16
  safeX W u_nq0 ++ safeCnot W u_q0 u_nq0 ++
  safeX W u_nq1 ++ safeCnot W u_q1 u_nq1 ++
  safeCcx W u_nq0 u_nq1 u_nq01 ++
  safeCcx W u_mu1 u_q0 c_10 ++
  safeCcx W u_mu1 u_nq0 c_1p ++
  safeCcx W u_mu2 u_q0 c_20 ++
  safeCcx W u_mu2 u_q1 c_21 ++
  safeCcx W u_mu2 u_nq01 c_2p ++
  safeCnot W c_1p c_borel ++ safeCnot W c_2p c_borel ++ safeCnot W u_mu3 c_borel ++
  safeCnot W u_mu0 c_v1_mu1 ++ safeCnot W c_10 c_v1_mu1 ++ safeCnot W c_20 c_v1_mu1 ++
  safeCnot W u_mu0 c_v2_mu1 ++ safeCnot W c_10 c_v2_mu1 ++ safeCnot W c_21 c_v2_mu1

def uncompNuArith (W M mu1 mu2 qIdx scr L : ℕ) : List (RevGate W) :=
  let qm1   := scr + 4 * L + 17
  let qm2   := scr + 5 * L + 17
  let c_mu1 := scr + 6 * L + 17
  let sum2  := scr + 7 * L + 17
  let mod2  := scr + 8 * L + 17
  let sum12 := scr + 9 * L + 17
  let mod12 := scr + 10 * L + 17
  let mod1  := scr + 11 * L + 17
  let work  := scr + 12 * L + 17
  addConstWithCarryRev W (fun j => qIdx + j) (2 ^ L - 1) false work qm1 L ++
  addConstWithCarryRev W (fun j => qIdx + j) (2 ^ L - 2) false work qm2 L ++
  copyRange W mu1 c_mu1 L ++
  addRegRev W (fun j => mu1 + j) (fun j => c_mu1 + j) work sum2 L ++
  modReduceConstRev W sum2 M work mod2 L ++
  addRegRev W (fun j => mu1 + j) (fun j => mu2 + j) work sum12 L ++
  modReduceConstRev W sum12 M work mod12 L ++
  modReduceConstRev W mu1 M work mod1 L

def uncompNuCopy (W mu1 mu2 qIdx scr L : ℕ) : List (RevGate W) :=
  let out_bbas := scr
  let out_v0   := scr + L
  let out_v1   := scr + 2 * L
  let out_v2   := scr + 3 * L
  let u_mu3    := scr + 4 * L + 3
  let c_1p     := scr + 4 * L + 10
  let c_20     := scr + 4 * L + 11
  let c_21     := scr + 4 * L + 12
  let c_2p     := scr + 4 * L + 13
  let c_borel  := scr + 4 * L + 14
  let c_v1_mu1 := scr + 4 * L + 15
  let c_v2_mu1 := scr + 4 * L + 16
  let qm1      := scr + 4 * L + 17
  let qm2      := scr + 5 * L + 17
  let mod2     := scr + 8 * L + 17
  let mod12    := scr + 10 * L + 17
  let mod1     := scr + 11 * L + 17
  ctrlCopyN W c_1p (fun j => qm1 + j) (fun j => out_bbas + j) L ++
  ctrlCopyN W c_2p (fun j => qm2 + j) (fun j => out_bbas + j) L ++
  ctrlCopyN W u_mu3 (fun j => qIdx + j) (fun j => out_bbas + j) L ++
  safeCnot W c_borel out_v0 ++
  ctrlCopyN W c_v1_mu1 (fun j => mu1 + j) (fun j => out_v1 + j) L ++
  ctrlCopyN W c_1p (fun j => mod2 + j) (fun j => out_v1 + j) L ++
  ctrlCopyN W c_21 (fun j => mu2 + j) (fun j => out_v1 + j) L ++
  ctrlCopyN W c_2p (fun j => mod12 + j) (fun j => out_v1 + j) L ++
  ctrlCopyN W u_mu3 (fun j => mod1 + j) (fun j => out_v1 + j) L ++
  ctrlCopyN W c_v2_mu1 (fun j => mu1 + j) (fun j => out_v2 + j) L ++
  ctrlCopyN W c_20 (fun j => mu2 + j) (fun j => out_v2 + j) L

def uncompNuBody (W M mu0 mu1 mu2 qIdx scr L : ℕ) : List (RevGate W) :=
  uncompNuMcx W mu0 qIdx scr L ++
  uncompNuComb W scr L ++
  uncompNuArith W M mu1 mu2 qIdx scr L ++
  uncompNuCopy W mu1 mu2 qIdx scr L

def uncompNuAndBbasRev (W M mu0 mu1 mu2 qIdx scr dstBbas dst0 dst1 dst2 L : ℕ) : List (RevGate W) :=
  bennett W (uncompNuBody W M mu0 mu1 mu2 qIdx scr L) (fun j => scr + j)
    (block4Fun dstBbas dst0 dst1 dst2 L) (4 * L)

lemma uncompNuMcx_length_le (W mu0 qIdx scr L : ℕ) :
    (uncompNuMcx W mu0 qIdx scr L).length ≤ 24 * L + 6 := by
  unfold uncompNuMcx
  simp only [List.length_append]
  have h1 := mcxEqConstRev_length_le W mu0 (scr + 12 * L + 17) (scr + 4 * L) 0 L
  have h2 := mcxEqConstRev_length_le W mu0 (scr + 12 * L + 17) (scr + 4 * L + 1) 1 L
  have h3 := mcxEqConstRev_length_le W mu0 (scr + 12 * L + 17) (scr + 4 * L + 2) 2 L
  have h4 := mcxEqConstRev_length_le W mu0 (scr + 12 * L + 17) (scr + 4 * L + 3) 3 L
  have h5 := mcxEqConstRev_length_le W qIdx (scr + 12 * L + 17) (scr + 4 * L + 4) 0 L
  have h6 := mcxEqConstRev_length_le W qIdx (scr + 12 * L + 17) (scr + 4 * L + 5) 1 L
  omega

lemma uncompNuComb_length_le (W scr L : ℕ) :
    (uncompNuComb W scr L).length ≤ 19 := by
  unfold uncompNuComb
  simp only [List.length_append]
  have h1 := safeX_length W (scr + 4 * L + 6)
  have h2 := safeCnot_length W (scr + 4 * L + 4) (scr + 4 * L + 6)
  have h3 := safeX_length W (scr + 4 * L + 7)
  have h4 := safeCnot_length W (scr + 4 * L + 5) (scr + 4 * L + 7)
  have h5 := safeCcx_length W (scr + 4 * L + 6) (scr + 4 * L + 7) (scr + 4 * L + 8)
  have h6 := safeCcx_length W (scr + 4 * L + 1) (scr + 4 * L + 4) (scr + 4 * L + 9)
  have h7 := safeCcx_length W (scr + 4 * L + 1) (scr + 4 * L + 6) (scr + 4 * L + 10)
  have h8 := safeCcx_length W (scr + 4 * L + 2) (scr + 4 * L + 4) (scr + 4 * L + 11)
  have h9 := safeCcx_length W (scr + 4 * L + 2) (scr + 4 * L + 5) (scr + 4 * L + 12)
  have h10 := safeCcx_length W (scr + 4 * L + 2) (scr + 4 * L + 8) (scr + 4 * L + 13)
  have h11 := safeCnot_length W (scr + 4 * L + 10) (scr + 4 * L + 14)
  have h12 := safeCnot_length W (scr + 4 * L + 13) (scr + 4 * L + 14)
  have h13 := safeCnot_length W (scr + 4 * L + 3) (scr + 4 * L + 14)
  have h14 := safeCnot_length W (scr + 4 * L) (scr + 4 * L + 15)
  have h15 := safeCnot_length W (scr + 4 * L + 9) (scr + 4 * L + 15)
  have h16 := safeCnot_length W (scr + 4 * L + 11) (scr + 4 * L + 15)
  have h17 := safeCnot_length W (scr + 4 * L) (scr + 4 * L + 16)
  have h18 := safeCnot_length W (scr + 4 * L + 9) (scr + 4 * L + 16)
  have h19 := safeCnot_length W (scr + 4 * L + 12) (scr + 4 * L + 16)
  omega

lemma uncompNuArith_length_le (W M mu1 mu2 qIdx scr L : ℕ) :
    (uncompNuArith W M mu1 mu2 qIdx scr L).length ≤ 102 * L * L + 76 * L + 4 := by
  unfold uncompNuArith
  simp only [List.length_append]
  have h1 := addConstWithCarryRev_length_le W (fun j => qIdx + j) (2 ^ L - 1) false (scr + 12 * L + 17) (scr + 4 * L + 17) L
  have h2 := addConstWithCarryRev_length_le W (fun j => qIdx + j) (2 ^ L - 2) false (scr + 12 * L + 17) (scr + 5 * L + 17) L
  have h3 := copyRange_length_le W mu1 (scr + 6 * L + 17) L
  have h4 := addRegRev_length_le W (fun j => mu1 + j) (fun j => scr + 6 * L + 17 + j) (scr + 12 * L + 17) (scr + 7 * L + 17) L
  have h5 := modReduceConstRev_length_le W (scr + 7 * L + 17) M (scr + 12 * L + 17) (scr + 8 * L + 17) L
  have h6 := addRegRev_length_le W (fun j => mu1 + j) (fun j => mu2 + j) (scr + 12 * L + 17) (scr + 9 * L + 17) L
  have h7 := modReduceConstRev_length_le W (scr + 9 * L + 17) M (scr + 12 * L + 17) (scr + 10 * L + 17) L
  have h8 := modReduceConstRev_length_le W mu1 M (scr + 12 * L + 17) (scr + 11 * L + 17) L
  simp only [Nat.mul_assoc] at h5 h7 h8 ⊢
  set LL := L * L
  omega

lemma uncompNuCopy_length_le (W mu1 mu2 qIdx scr L : ℕ) :
    (uncompNuCopy W mu1 mu2 qIdx scr L).length ≤ 10 * L + 1 := by
  unfold uncompNuCopy
  simp only [List.length_append]
  have h1 := ctrlCopyN_length_le W (scr + 4 * L + 10) (fun j => scr + 4 * L + 17 + j) (fun j => scr + j) L
  have h2 := ctrlCopyN_length_le W (scr + 4 * L + 13) (fun j => scr + 5 * L + 17 + j) (fun j => scr + j) L
  have h3 := ctrlCopyN_length_le W (scr + 4 * L + 3) (fun j => qIdx + j) (fun j => scr + j) L
  have h4 := safeCnot_length W (scr + 4 * L + 14) (scr + L)
  have h5 := ctrlCopyN_length_le W (scr + 4 * L + 15) (fun j => mu1 + j) (fun j => scr + 2 * L + j) L
  have h6 := ctrlCopyN_length_le W (scr + 4 * L + 10) (fun j => scr + 8 * L + 17 + j) (fun j => scr + 2 * L + j) L
  have h7 := ctrlCopyN_length_le W (scr + 4 * L + 12) (fun j => mu2 + j) (fun j => scr + 2 * L + j) L
  have h8 := ctrlCopyN_length_le W (scr + 4 * L + 13) (fun j => scr + 10 * L + 17 + j) (fun j => scr + 2 * L + j) L
  have h9 := ctrlCopyN_length_le W (scr + 4 * L + 3) (fun j => scr + 11 * L + 17 + j) (fun j => scr + 2 * L + j) L
  have h10 := ctrlCopyN_length_le W (scr + 4 * L + 16) (fun j => mu1 + j) (fun j => scr + 3 * L + j) L
  have h11 := ctrlCopyN_length_le W (scr + 4 * L + 11) (fun j => mu2 + j) (fun j => scr + 3 * L + j) L
  omega

lemma uncompNuAndBbasRev_length_le (W M mu0 mu1 mu2 qIdx scr dstBbas dst0 dst1 dst2 L : ℕ) :
    (uncompNuAndBbasRev W M mu0 mu1 mu2 qIdx scr dstBbas dst0 dst1 dst2 L).length ≤
      204 * L * L + 224 * L + 60 := by
  unfold uncompNuAndBbasRev
  have hb := bennett_length_le W (uncompNuBody W M mu0 mu1 mu2 qIdx scr L) (fun j => scr + j)
    (block4Fun dstBbas dst0 dst1 dst2 L) (4 * L)
  have hm : (uncompNuBody W M mu0 mu1 mu2 qIdx scr L).length ≤ 102 * L * L + 110 * L + 30 := by
    unfold uncompNuBody
    simp only [List.length_append]
    have hmcx := uncompNuMcx_length_le W mu0 qIdx scr L
    have hcomb := uncompNuComb_length_le W scr L
    have harith := uncompNuArith_length_le W M mu1 mu2 qIdx scr L
    have hcopy := uncompNuCopy_length_le W mu1 mu2 qIdx scr L
    simp only [Nat.mul_assoc] at harith ⊢
    set LL := L * L
    omega
  simp only [Nat.mul_assoc] at hm ⊢
  set LL := L * L
  omega

lemma uncompNuMcx_avoid (W : ℕ) (P : Fin W → Prop) (mu0 qIdx scr L : ℕ)
    (hmu0 : ∀ j < L, ∀ h : mu0 + j < W, ¬ P ⟨mu0 + j, h⟩)
    (hq : ∀ j < L, ∀ h : qIdx + j < W, ¬ P ⟨qIdx + j, h⟩)
    (hfl : ∀ t < 6, ∀ h : scr + 4 * L + t < W, ¬ P ⟨scr + 4 * L + t, h⟩)
    (hwork : ∀ j < L - 1, ∀ h : (scr + 12 * L + 17) + j < W, ¬ P ⟨(scr + 12 * L + 17) + j, h⟩) :
    ∀ g ∈ uncompNuMcx W mu0 qIdx scr L, gateAvoids P g := by
  intro g hg
  unfold uncompNuMcx at hg
  simp only [List.mem_append] at hg
  rcases hg with ((((hg | hg) | hg) | hg) | hg) | hg
  · exact mcxEqConstRev_avoid W P mu0 (scr + 12 * L + 17) (scr + 4 * L) 0 L hmu0 hwork (hfl 0 (by omega)) g hg
  · exact mcxEqConstRev_avoid W P mu0 (scr + 12 * L + 17) (scr + 4 * L + 1) 1 L hmu0 hwork (hfl 1 (by omega)) g hg
  · exact mcxEqConstRev_avoid W P mu0 (scr + 12 * L + 17) (scr + 4 * L + 2) 2 L hmu0 hwork (hfl 2 (by omega)) g hg
  · exact mcxEqConstRev_avoid W P mu0 (scr + 12 * L + 17) (scr + 4 * L + 3) 3 L hmu0 hwork (hfl 3 (by omega)) g hg
  · exact mcxEqConstRev_avoid W P qIdx (scr + 12 * L + 17) (scr + 4 * L + 4) 0 L hq hwork (hfl 4 (by omega)) g hg
  · exact mcxEqConstRev_avoid W P qIdx (scr + 12 * L + 17) (scr + 4 * L + 5) 1 L hq hwork (hfl 5 (by omega)) g hg

lemma uncompNuComb_avoid (W : ℕ) (P : Fin W → Prop) (scr L : ℕ)
    (hfl : ∀ t < 17, ∀ h : scr + 4 * L + t < W, ¬ P ⟨scr + 4 * L + t, h⟩) :
    ∀ g ∈ uncompNuComb W scr L, gateAvoids P g := by
  intro g hg
  unfold uncompNuComb at hg
  simp only [List.mem_append] at hg
  rcases hg with (((((((((((((((((hg | hg) | hg) | hg) | hg) | hg) | hg) | hg) | hg) | hg) | hg) | hg) | hg) | hg) | hg) | hg) | hg) | hg) | hg
  · exact safeX_avoid P (hfl 6 (by omega)) g hg
  · exact safeCnot_avoid P (hfl 4 (by omega)) (hfl 6 (by omega)) g hg
  · exact safeX_avoid P (hfl 7 (by omega)) g hg
  · exact safeCnot_avoid P (hfl 5 (by omega)) (hfl 7 (by omega)) g hg
  · exact safeCcx_avoid P (hfl 6 (by omega)) (hfl 7 (by omega)) (hfl 8 (by omega)) g hg
  · exact safeCcx_avoid P (hfl 1 (by omega)) (hfl 4 (by omega)) (hfl 9 (by omega)) g hg
  · exact safeCcx_avoid P (hfl 1 (by omega)) (hfl 6 (by omega)) (hfl 10 (by omega)) g hg
  · exact safeCcx_avoid P (hfl 2 (by omega)) (hfl 4 (by omega)) (hfl 11 (by omega)) g hg
  · exact safeCcx_avoid P (hfl 2 (by omega)) (hfl 5 (by omega)) (hfl 12 (by omega)) g hg
  · exact safeCcx_avoid P (hfl 2 (by omega)) (hfl 8 (by omega)) (hfl 13 (by omega)) g hg
  · exact safeCnot_avoid P (hfl 10 (by omega)) (hfl 14 (by omega)) g hg
  · exact safeCnot_avoid P (hfl 13 (by omega)) (hfl 14 (by omega)) g hg
  · exact safeCnot_avoid P (hfl 3 (by omega)) (hfl 14 (by omega)) g hg
  · exact safeCnot_avoid P (hfl 0 (by omega)) (hfl 15 (by omega)) g hg
  · exact safeCnot_avoid P (hfl 9 (by omega)) (hfl 15 (by omega)) g hg
  · exact safeCnot_avoid P (hfl 11 (by omega)) (hfl 15 (by omega)) g hg
  · exact safeCnot_avoid P (hfl 0 (by omega)) (hfl 16 (by omega)) g hg
  · exact safeCnot_avoid P (hfl 9 (by omega)) (hfl 16 (by omega)) g hg
  · exact safeCnot_avoid P (hfl 12 (by omega)) (hfl 16 (by omega)) g hg

lemma uncompNuArith_avoid (W : ℕ) (P : Fin W → Prop) (M mu1 mu2 qIdx scr L : ℕ)
    (hmu1 : ∀ j < L, ∀ h : mu1 + j < W, ¬ P ⟨mu1 + j, h⟩)
    (hmu2 : ∀ j < L, ∀ h : mu2 + j < W, ¬ P ⟨mu2 + j, h⟩)
    (hq : ∀ j < L, ∀ h : qIdx + j < W, ¬ P ⟨qIdx + j, h⟩)
    (hregs : ∀ j < 8 * L, ∀ h : (scr + 4 * L + 17) + j < W, ¬ P ⟨(scr + 4 * L + 17) + j, h⟩)
    (hwork : ∀ j < (L + 1) * L + (4 * L + 1), ∀ h : (scr + 12 * L + 17) + j < W,
      ¬ P ⟨(scr + 12 * L + 17) + j, h⟩) :
    ∀ g ∈ uncompNuArith W M mu1 mu2 qIdx scr L, gateAvoids P g := by
  have hb : ∀ k < 8, ∀ j < L, ∀ h : (scr + (4 + k) * L + 17) + j < W,
      ¬ P ⟨(scr + (4 + k) * L + 17) + j, h⟩ :=
    fun k hk j hj h => not_p_of_eq (by ring) (hregs (k * L + j) (by
      calc k * L + j < k * L + L := Nat.add_lt_add_left hj _
        _ = (k + 1) * L := (Nat.succ_mul k L).symm
        _ ≤ 8 * L := Nat.mul_le_mul_right L hk))
  have hw3 : ∀ j < 3 * L + 1, ∀ h : (scr + 12 * L + 17) + j < W, ¬ P ⟨(scr + 12 * L + 17) + j, h⟩ :=
    fun j hj h => hwork j (by have := Nat.zero_le (L * L); rw [Nat.add_mul, Nat.one_mul]; omega) h
  have hw2 : ∀ j < 2 * L + 1, ∀ h : (scr + 12 * L + 17) + j < W, ¬ P ⟨(scr + 12 * L + 17) + j, h⟩ :=
    fun j hj h => hwork j (by have := Nat.zero_le (L * L); rw [Nat.add_mul, Nat.one_mul]; omega) h
  intro g hg
  unfold uncompNuArith at hg
  simp only [List.mem_append] at hg
  rcases hg with ((((((hg | hg) | hg) | hg) | hg) | hg) | hg) | hg
  · exact addConstWithCarryRev_avoid W P (fun j => qIdx + j) (2 ^ L - 1) false (scr + 12 * L + 17)
      (scr + 4 * L + 17) L hq hw3 (by simpa [Nat.add_assoc] using hb 0 (by omega)) g hg
  · exact addConstWithCarryRev_avoid W P (fun j => qIdx + j) (2 ^ L - 2) false (scr + 12 * L + 17)
      (scr + 5 * L + 17) L hq hw3 (by simpa [Nat.add_assoc] using hb 1 (by omega)) g hg
  · exact copyRange_avoid W P mu1 (scr + 6 * L + 17) L hmu1 (by simpa [Nat.add_assoc] using hb 2 (by omega)) g hg
  · exact addRegRev_avoid W P (fun j => mu1 + j) (fun j => scr + 6 * L + 17 + j) (scr + 12 * L + 17)
      (scr + 7 * L + 17) L hmu1 (fun j hj h => not_p_of_eq (by ring) (hb 2 (by omega) j hj))
      hw2 (by simpa [Nat.add_assoc] using hb 3 (by omega)) g hg
  · exact modReduceConstRev_avoid W P (scr + 7 * L + 17) M (scr + 12 * L + 17) (scr + 8 * L + 17) L
      (by simpa [Nat.add_assoc] using hb 3 (by omega)) hwork (by simpa [Nat.add_assoc] using hb 4 (by omega)) g hg
  · exact addRegRev_avoid W P (fun j => mu1 + j) (fun j => mu2 + j) (scr + 12 * L + 17)
      (scr + 9 * L + 17) L hmu1 hmu2 hw2 (by simpa [Nat.add_assoc] using hb 5 (by omega)) g hg
  · exact modReduceConstRev_avoid W P (scr + 9 * L + 17) M (scr + 12 * L + 17) (scr + 10 * L + 17) L
      (by simpa [Nat.add_assoc] using hb 5 (by omega)) hwork (by simpa [Nat.add_assoc] using hb 6 (by omega)) g hg
  · exact modReduceConstRev_avoid W P mu1 M (scr + 12 * L + 17) (scr + 11 * L + 17) L
      hmu1 hwork (by simpa [Nat.add_assoc] using hb 7 (by omega)) g hg

lemma uncompNuCopy_avoid (W : ℕ) (P : Fin W → Prop) (mu1 mu2 qIdx scr L : ℕ) (hL : 1 ≤ L)
    (hmu1 : ∀ j < L, ∀ h : mu1 + j < W, ¬ P ⟨mu1 + j, h⟩)
    (hmu2 : ∀ j < L, ∀ h : mu2 + j < W, ¬ P ⟨mu2 + j, h⟩)
    (hq : ∀ j < L, ∀ h : qIdx + j < W, ¬ P ⟨qIdx + j, h⟩)
    (hout : ∀ j < 4 * L, ∀ h : scr + j < W, ¬ P ⟨scr + j, h⟩)
    (hfl : ∀ t < 17, ∀ h : scr + 4 * L + t < W, ¬ P ⟨scr + 4 * L + t, h⟩)
    (hregs : ∀ j < 8 * L, ∀ h : (scr + 4 * L + 17) + j < W, ¬ P ⟨(scr + 4 * L + 17) + j, h⟩) :
    ∀ g ∈ uncompNuCopy W mu1 mu2 qIdx scr L, gateAvoids P g := by
  have ho : ∀ k < 4, ∀ j < L, ∀ h : (scr + k * L) + j < W, ¬ P ⟨(scr + k * L) + j, h⟩ :=
    fun k hk j hj h => not_p_of_eq (by ring) (hout (k * L + j) (by
      calc k * L + j < k * L + L := Nat.add_lt_add_left hj _
        _ = (k + 1) * L := (Nat.succ_mul k L).symm
        _ ≤ 4 * L := Nat.mul_le_mul_right L hk))
  have hr : ∀ k < 8, ∀ j < L, ∀ h : (scr + (4 + k) * L + 17) + j < W,
      ¬ P ⟨(scr + (4 + k) * L + 17) + j, h⟩ :=
    fun k hk j hj h => not_p_of_eq (by ring) (hregs (k * L + j) (by
      calc k * L + j < k * L + L := Nat.add_lt_add_left hj _
        _ = (k + 1) * L := (Nat.succ_mul k L).symm
        _ ≤ 8 * L := Nat.mul_le_mul_right L hk))
  intro g hg
  unfold uncompNuCopy at hg
  simp only [List.mem_append] at hg
  rcases hg with (((((((((hg | hg) | hg) | hg) | hg) | hg) | hg) | hg) | hg) | hg) | hg
  · exact ctrlCopyN_avoid W P (scr + 4 * L + 10) (fun j => scr + 4 * L + 17 + j) (fun j => scr + j) L
      (hfl 10 (by omega)) (by simpa [Nat.add_assoc] using hr 0 (by omega)) (fun j hj h => hout j (by omega) h) g hg
  · exact ctrlCopyN_avoid W P (scr + 4 * L + 13) (fun j => scr + 5 * L + 17 + j) (fun j => scr + j) L
      (hfl 13 (by omega)) (by simpa [Nat.add_assoc] using hr 1 (by omega)) (fun j hj h => hout j (by omega) h) g hg
  · exact ctrlCopyN_avoid W P (scr + 4 * L + 3) (fun j => qIdx + j) (fun j => scr + j) L
      (hfl 3 (by omega)) hq (fun j hj h => hout j (by omega) h) g hg
  · exact safeCnot_avoid P (hfl 14 (by omega)) (fun h => hout L (by omega) h) g hg
  · exact ctrlCopyN_avoid W P (scr + 4 * L + 15) (fun j => mu1 + j) (fun j => scr + 2 * L + j) L
      (hfl 15 (by omega)) hmu1 (by simpa [Nat.add_assoc] using ho 2 (by omega)) g hg
  · exact ctrlCopyN_avoid W P (scr + 4 * L + 10) (fun j => scr + 8 * L + 17 + j) (fun j => scr + 2 * L + j) L
      (hfl 10 (by omega)) (by simpa [Nat.add_assoc] using hr 4 (by omega)) (by simpa [Nat.add_assoc] using ho 2 (by omega)) g hg
  · exact ctrlCopyN_avoid W P (scr + 4 * L + 12) (fun j => mu2 + j) (fun j => scr + 2 * L + j) L
      (hfl 12 (by omega)) hmu2 (by simpa [Nat.add_assoc] using ho 2 (by omega)) g hg
  · exact ctrlCopyN_avoid W P (scr + 4 * L + 13) (fun j => scr + 10 * L + 17 + j) (fun j => scr + 2 * L + j) L
      (hfl 13 (by omega)) (by simpa [Nat.add_assoc] using hr 6 (by omega)) (by simpa [Nat.add_assoc] using ho 2 (by omega)) g hg
  · exact ctrlCopyN_avoid W P (scr + 4 * L + 3) (fun j => scr + 11 * L + 17 + j) (fun j => scr + 2 * L + j) L
      (hfl 3 (by omega)) (by simpa [Nat.add_assoc] using hr 7 (by omega)) (by simpa [Nat.add_assoc] using ho 2 (by omega)) g hg
  · exact ctrlCopyN_avoid W P (scr + 4 * L + 16) (fun j => mu1 + j) (fun j => scr + 3 * L + j) L
      (hfl 16 (by omega)) hmu1 (by simpa [Nat.add_assoc] using ho 3 (by omega)) g hg
  · exact ctrlCopyN_avoid W P (scr + 4 * L + 11) (fun j => mu2 + j) (fun j => scr + 3 * L + j) L
      (hfl 11 (by omega)) hmu2 (by simpa [Nat.add_assoc] using ho 3 (by omega)) g hg

lemma uncompNuBody_avoid (W : ℕ) (P : Fin W → Prop) (M mu0 mu1 mu2 qIdx scr L : ℕ) (hL : 1 ≤ L)
    (hmu0 : ∀ j < L, ∀ h : mu0 + j < W, ¬ P ⟨mu0 + j, h⟩)
    (hmu1 : ∀ j < L, ∀ h : mu1 + j < W, ¬ P ⟨mu1 + j, h⟩)
    (hmu2 : ∀ j < L, ∀ h : mu2 + j < W, ¬ P ⟨mu2 + j, h⟩)
    (hq : ∀ j < L, ∀ h : qIdx + j < W, ¬ P ⟨qIdx + j, h⟩)
    (hscr : ∀ j < L * L + 17 * L + 18, ∀ h : scr + j < W, ¬ P ⟨scr + j, h⟩) :
    ∀ g ∈ uncompNuBody W M mu0 mu1 mu2 qIdx scr L, gateAvoids P g := by
  have hLL0 := Nat.zero_le (L * L)
  have hout : ∀ j < 4 * L, ∀ h : scr + j < W, ¬ P ⟨scr + j, h⟩ :=
    fun j hj h => hscr j (by omega) h
  have hfl : ∀ t < 17, ∀ h : scr + 4 * L + t < W, ¬ P ⟨scr + 4 * L + t, h⟩ :=
    fun t ht h => not_p_of_eq (Nat.add_assoc _ _ _) (hscr (4 * L + t) (by omega))
  have hregs : ∀ j < 8 * L, ∀ h : (scr + 4 * L + 17) + j < W, ¬ P ⟨(scr + 4 * L + 17) + j, h⟩ :=
    fun j hj h => not_p_of_eq (by rw [← Nat.add_assoc, ← Nat.add_assoc]) (hscr (4 * L + 17 + j) (by omega))
  have hwork : ∀ j < (L + 1) * L + (4 * L + 1), ∀ h : (scr + 12 * L + 17) + j < W,
      ¬ P ⟨(scr + 12 * L + 17) + j, h⟩ :=
    fun j hj h => not_p_of_eq (by rw [← Nat.add_assoc, ← Nat.add_assoc])
      (hscr (12 * L + 17 + j) (by rw [Nat.add_mul, Nat.one_mul] at hj; omega))
  intro g hg
  unfold uncompNuBody at hg
  simp only [List.mem_append] at hg
  rcases hg with ((hg | hg) | hg) | hg
  · exact uncompNuMcx_avoid W P mu0 qIdx scr L hmu0 hq (fun t ht => hfl t (by omega))
      (fun j hj => hwork j (by have : L - 1 ≤ L := Nat.sub_le L 1; rw [Nat.add_mul, Nat.one_mul]; omega)) g hg
  · exact uncompNuComb_avoid W P scr L hfl g hg
  · exact uncompNuArith_avoid W P M mu1 mu2 qIdx scr L hmu1 hmu2 hq hregs hwork g hg
  · exact uncompNuCopy_avoid W P mu1 mu2 qIdx scr L hL hmu1 hmu2 hq hout hfl hregs g hg

private lemma uncompNuMcx_spec (W mu0 qIdx scr L : ℕ) (hL : 2 ≤ L)
    (hmu0_lt : mu0 + L ≤ W) (hq_lt : qIdx + L ≤ W)
    (hscr_lt : scr + (L * L + 17 * L + 18) ≤ W)
    (hmu0_s : mu0 + L ≤ scr ∨ scr + (L * L + 17 * L + 18) ≤ mu0)
    (hq_s : qIdx + L ≤ scr ∨ scr + (L * L + 17 * L + 18) ≤ qIdx)
    (q : Qubits W) (hs0 : ∀ j < L * L + 17 * L + 18, qBit q (scr + j) = false) :
    let q' := evalRev (uncompNuMcx W mu0 qIdx scr L) q
    let m0 := regValN q (fun j => mu0 + j) L
    let vq := regValN q (fun j => qIdx + j) L
    (∀ z : Fin W, z.val < scr + 4 * L ∨ scr + 4 * L + 6 ≤ z.val → q' z = q z) ∧
      qBit q' (scr + 4 * L) = decide (m0 = 0) ∧
      qBit q' (scr + 4 * L + 1) = decide (m0 = 1) ∧
      qBit q' (scr + 4 * L + 2) = decide (m0 = 2) ∧
      qBit q' (scr + 4 * L + 3) = decide (m0 = 3) ∧
      qBit q' (scr + 4 * L + 4) = decide (vq = 0) ∧
      qBit q' (scr + 4 * L + 5) = decide (vq = 1) := by
  have h2L : 4 ≤ 2 ^ L := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hL)
  have hLL0 : 0 ≤ L * L := Nat.zero_le _
  have hL1 : L - 1 ≤ L := Nat.sub_le L 1
  have hwk_le : scr + (12 * L + 17 + (L - 1)) ≤ W := by omega
  have hmu0_w : mu0 + L ≤ scr + 12 * L + 17 ∨ scr + 12 * L + 17 + (L - 1) ≤ mu0 := by
    rcases hmu0_s with h | h <;> [left; right] <;> omega
  have hq_w : qIdx + L ≤ scr + 12 * L + 17 ∨ scr + 12 * L + 17 + (L - 1) ≤ qIdx := by
    rcases hq_s with h | h <;> [left; right] <;> omega
  unfold uncompNuMcx
  rw [evalRev_append, evalRev_append, evalRev_append, evalRev_append, evalRev_append]
  have h1 :=
    mcxEqConstRev_spec W mu0 (scr + 12 * L + 17) (scr + 4 * L) 0 L hL hmu0_lt (by omega)
      (by omega) hmu0_w (by omega) (by omega) (by omega) q (fun j hj => by
        simpa [Nat.add_assoc] using hs0 (12 * L + 17 + j) (by omega))
  dsimp only at h1
  generalize evalRev (mcxEqConstRev W mu0 (scr + 12 * L + 17) (scr + 4 * L) 0 L) q = q1 at h1 ⊢
  have hq1_in : ∀ z : Fin W, z.val < scr + 4 * L ∨ scr + 4 * L + 6 ≤ z.val → q1 z = q z := fun z hz =>
    h1.1 z (by omega)
  have h2 :=
    mcxEqConstRev_spec W mu0 (scr + 12 * L + 17) (scr + 4 * L + 1) 1 L hL hmu0_lt (by omega)
      (by omega) hmu0_w (by omega) (by omega) (by omega) q1 (fun j hj => by
        rw [qBit_eq_of_range hq1_in (scr + 12 * L + 17 + j) (by omega) (Or.inr (by omega))]
        simpa [Nat.add_assoc] using hs0 (12 * L + 17 + j) (by omega))
  dsimp only at h2
  generalize evalRev (mcxEqConstRev W mu0 (scr + 12 * L + 17) (scr + 4 * L + 1) 1 L) q1 = q2 at h2 ⊢
  have hq2_in : ∀ z : Fin W, z.val < scr + 4 * L ∨ scr + 4 * L + 6 ≤ z.val → q2 z = q z := fun z hz => by
    rw [h2.1 z (by omega), hq1_in z hz]
  have h3 :=
    mcxEqConstRev_spec W mu0 (scr + 12 * L + 17) (scr + 4 * L + 2) 2 L hL hmu0_lt (by omega)
      (by omega) hmu0_w (by omega) (by omega) (by omega) q2 (fun j hj => by
        rw [qBit_eq_of_range hq2_in (scr + 12 * L + 17 + j) (by omega) (Or.inr (by omega))]
        simpa [Nat.add_assoc] using hs0 (12 * L + 17 + j) (by omega))
  dsimp only at h3
  generalize evalRev (mcxEqConstRev W mu0 (scr + 12 * L + 17) (scr + 4 * L + 2) 2 L) q2 = q3 at h3 ⊢
  have hq3_in : ∀ z : Fin W, z.val < scr + 4 * L ∨ scr + 4 * L + 6 ≤ z.val → q3 z = q z := fun z hz => by
    rw [h3.1 z (by omega), hq2_in z hz]
  have h4 :=
    mcxEqConstRev_spec W mu0 (scr + 12 * L + 17) (scr + 4 * L + 3) 3 L hL hmu0_lt (by omega)
      (by omega) hmu0_w (by omega) (by omega) (by omega) q3 (fun j hj => by
        rw [qBit_eq_of_range hq3_in (scr + 12 * L + 17 + j) (by omega) (Or.inr (by omega))]
        simpa [Nat.add_assoc] using hs0 (12 * L + 17 + j) (by omega))
  dsimp only at h4
  generalize evalRev (mcxEqConstRev W mu0 (scr + 12 * L + 17) (scr + 4 * L + 3) 3 L) q3 = q4 at h4 ⊢
  have hq4_in : ∀ z : Fin W, z.val < scr + 4 * L ∨ scr + 4 * L + 6 ≤ z.val → q4 z = q z := fun z hz => by
    rw [h4.1 z (by omega), hq3_in z hz]
  have h5 :=
    mcxEqConstRev_spec W qIdx (scr + 12 * L + 17) (scr + 4 * L + 4) 0 L hL hq_lt (by omega)
      (by omega) hq_w (by omega) (by omega) (by omega) q4 (fun j hj => by
        rw [qBit_eq_of_range hq4_in (scr + 12 * L + 17 + j) (by omega) (Or.inr (by omega))]
        simpa [Nat.add_assoc] using hs0 (12 * L + 17 + j) (by omega))
  dsimp only at h5
  generalize evalRev (mcxEqConstRev W qIdx (scr + 12 * L + 17) (scr + 4 * L + 4) 0 L) q4 = q5 at h5 ⊢
  have hq5_in : ∀ z : Fin W, z.val < scr + 4 * L ∨ scr + 4 * L + 6 ≤ z.val → q5 z = q z := fun z hz => by
    rw [h5.1 z (by omega), hq4_in z hz]
  have h6 :=
    mcxEqConstRev_spec W qIdx (scr + 12 * L + 17) (scr + 4 * L + 5) 1 L hL hq_lt (by omega)
      (by omega) hq_w (by omega) (by omega) (by omega) q5 (fun j hj => by
        rw [qBit_eq_of_range hq5_in (scr + 12 * L + 17 + j) (by omega) (Or.inr (by omega))]
        simpa [Nat.add_assoc] using hs0 (12 * L + 17 + j) (by omega))
  dsimp only at h6
  generalize evalRev (mcxEqConstRev W qIdx (scr + 12 * L + 17) (scr + 4 * L + 5) 1 L) q5 = q6 at h6 ⊢
  dsimp only
  have hm1 : regValN q1 (fun j => mu0 + j) L = regValN q (fun j => mu0 + j) L :=
    regValN_congr_block q1 q mu0 L hmu0_lt fun j hj =>
      hq1_in ⟨mu0 + j, by omega⟩ (by dsimp only; rcases hmu0_s with h | h <;> [left; right] <;> omega)
  have hm2 : regValN q2 (fun j => mu0 + j) L = regValN q (fun j => mu0 + j) L :=
    regValN_congr_block q2 q mu0 L hmu0_lt fun j hj =>
      hq2_in ⟨mu0 + j, by omega⟩ (by dsimp only; rcases hmu0_s with h | h <;> [left; right] <;> omega)
  have hm3 : regValN q3 (fun j => mu0 + j) L = regValN q (fun j => mu0 + j) L :=
    regValN_congr_block q3 q mu0 L hmu0_lt fun j hj =>
      hq3_in ⟨mu0 + j, by omega⟩ (by dsimp only; rcases hmu0_s with h | h <;> [left; right] <;> omega)
  have hq4 : regValN q4 (fun j => qIdx + j) L = regValN q (fun j => qIdx + j) L :=
    regValN_congr_block q4 q qIdx L hq_lt fun j hj =>
      hq4_in ⟨qIdx + j, by omega⟩ (by dsimp only; rcases hq_s with h | h <;> [left; right] <;> omega)
  have hq5 : regValN q5 (fun j => qIdx + j) L = regValN q (fun j => qIdx + j) L :=
    regValN_congr_block q5 q qIdx L hq_lt fun j hj =>
      hq5_in ⟨qIdx + j, by omega⟩ (by dsimp only; rcases hq_s with h | h <;> [left; right] <;> omega)
  refine ⟨fun z hz => by rw [h6.1 z (by omega), hq5_in z hz], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [qBit_lt _ (by omega), h6.1 _ (by dsimp only; omega), h5.1 _ (by dsimp only; omega),
      h4.1 _ (by dsimp only; omega), h3.1 _ (by dsimp only; omega), h2.1 _ (by dsimp only; omega),
      ← qBit_lt q1 (by omega), h1.2,
      show qBit q (scr + 4 * L) = false from by simpa [Nat.add_assoc] using hs0 (4 * L) (by omega),
      Bool.false_xor]
  · rw [qBit_lt _ (by omega), h6.1 _ (by dsimp only; omega), h5.1 _ (by dsimp only; omega),
      h4.1 _ (by dsimp only; omega), h3.1 _ (by dsimp only; omega), ← qBit_lt q2 (by omega), h2.2,
      qBit_lt q1 (by omega), h1.1 _ (by dsimp only; omega), ← qBit_lt q (by omega),
      show qBit q (scr + 4 * L + 1) = false from by simpa [Nat.add_assoc] using hs0 (4 * L + 1) (by omega),
      Bool.false_xor, hm1]
  · rw [qBit_lt _ (by omega), h6.1 _ (by dsimp only; omega), h5.1 _ (by dsimp only; omega),
      h4.1 _ (by dsimp only; omega), ← qBit_lt q3 (by omega), h3.2,
      qBit_lt q2 (by omega), h2.1 _ (by dsimp only; omega), h1.1 _ (by dsimp only; omega),
      ← qBit_lt q (by omega),
      show qBit q (scr + 4 * L + 2) = false from by simpa [Nat.add_assoc] using hs0 (4 * L + 2) (by omega),
      Bool.false_xor, hm2]
  · rw [qBit_lt _ (by omega), h6.1 _ (by dsimp only; omega), h5.1 _ (by dsimp only; omega),
      ← qBit_lt q4 (by omega), h4.2,
      qBit_lt q3 (by omega), h3.1 _ (by dsimp only; omega), h2.1 _ (by dsimp only; omega),
      h1.1 _ (by dsimp only; omega), ← qBit_lt q (by omega),
      show qBit q (scr + 4 * L + 3) = false from by simpa [Nat.add_assoc] using hs0 (4 * L + 3) (by omega),
      Bool.false_xor, hm3]
  · rw [qBit_lt _ (by omega), h6.1 _ (by dsimp only; omega), ← qBit_lt q5 (by omega), h5.2,
      qBit_lt q4 (by omega), h4.1 _ (by dsimp only; omega), h3.1 _ (by dsimp only; omega),
      h2.1 _ (by dsimp only; omega), h1.1 _ (by dsimp only; omega), ← qBit_lt q (by omega),
      show qBit q (scr + 4 * L + 4) = false from by simpa [Nat.add_assoc] using hs0 (4 * L + 4) (by omega),
      Bool.false_xor, hq4]
  · rw [h6.2,
      qBit_lt q5 (by omega), h5.1 _ (by dsimp only; omega), h4.1 _ (by dsimp only; omega),
      h3.1 _ (by dsimp only; omega), h2.1 _ (by dsimp only; omega), h1.1 _ (by dsimp only; omega),
      ← qBit_lt q (by omega),
      show qBit q (scr + 4 * L + 5) = false from by simpa [Nat.add_assoc] using hs0 (4 * L + 5) (by omega),
      Bool.false_xor, hq5]

private lemma uncompNuComb_spec (W scr L : ℕ) (hscr_lt : scr + (4 * L + 17) ≤ W)
    (q : Qubits W) (hinit : ∀ t, 6 ≤ t → t < 17 → qBit q (scr + 4 * L + t) = false) :
    let q' := evalRev (uncompNuComb W scr L) q
    (∀ z : Fin W, z.val < scr + 4 * L + 6 ∨ scr + 4 * L + 17 ≤ z.val → q' z = q z) ∧
      qBit q' (scr + 4 * L + 3) = qBit q (scr + 4 * L + 3) ∧
      qBit q' (scr + 4 * L + 10) = (qBit q (scr + 4 * L + 1) && !(qBit q (scr + 4 * L + 4))) ∧
      qBit q' (scr + 4 * L + 11) = (qBit q (scr + 4 * L + 2) && qBit q (scr + 4 * L + 4)) ∧
      qBit q' (scr + 4 * L + 12) = (qBit q (scr + 4 * L + 2) && qBit q (scr + 4 * L + 5)) ∧
      qBit q' (scr + 4 * L + 13) = (qBit q (scr + 4 * L + 2) && (!(qBit q (scr + 4 * L + 4)) && !(qBit q (scr + 4 * L + 5)))) ∧
      qBit q' (scr + 4 * L + 14) = xor (xor (qBit q (scr + 4 * L + 1) && !(qBit q (scr + 4 * L + 4)))
        (qBit q (scr + 4 * L + 2) && (!(qBit q (scr + 4 * L + 4)) && !(qBit q (scr + 4 * L + 5)))))
        (qBit q (scr + 4 * L + 3)) ∧
      qBit q' (scr + 4 * L + 15) = xor (xor (qBit q (scr + 4 * L)) (qBit q (scr + 4 * L + 1) && qBit q (scr + 4 * L + 4)))
        (qBit q (scr + 4 * L + 2) && qBit q (scr + 4 * L + 4)) ∧
      qBit q' (scr + 4 * L + 16) = xor (xor (qBit q (scr + 4 * L)) (qBit q (scr + 4 * L + 1) && qBit q (scr + 4 * L + 4)))
        (qBit q (scr + 4 * L + 2) && qBit q (scr + 4 * L + 5)) := by
  -- Group `uncompNuComb` into 7 small pieces writing to disjoint target sets
  let c1 := safeX W (scr + 4 * L + 6) ++ safeCnot W (scr + 4 * L + 4) (scr + 4 * L + 6)
  let c2 := safeX W (scr + 4 * L + 7) ++ safeCnot W (scr + 4 * L + 5) (scr + 4 * L + 7)
  let c3 := safeCcx W (scr + 4 * L + 6) (scr + 4 * L + 7) (scr + 4 * L + 8)
  let c4 := safeCcx W (scr + 4 * L + 1) (scr + 4 * L + 4) (scr + 4 * L + 9) ++
            safeCcx W (scr + 4 * L + 1) (scr + 4 * L + 6) (scr + 4 * L + 10) ++
            safeCcx W (scr + 4 * L + 2) (scr + 4 * L + 4) (scr + 4 * L + 11) ++
            safeCcx W (scr + 4 * L + 2) (scr + 4 * L + 5) (scr + 4 * L + 12) ++
            safeCcx W (scr + 4 * L + 2) (scr + 4 * L + 8) (scr + 4 * L + 13)
  let c5 := safeCnot W (scr + 4 * L + 10) (scr + 4 * L + 14) ++
            safeCnot W (scr + 4 * L + 13) (scr + 4 * L + 14) ++
            safeCnot W (scr + 4 * L + 3) (scr + 4 * L + 14)
  let c6 := safeCnot W (scr + 4 * L) (scr + 4 * L + 15) ++
            safeCnot W (scr + 4 * L + 9) (scr + 4 * L + 15) ++
            safeCnot W (scr + 4 * L + 11) (scr + 4 * L + 15)
  let c7 := safeCnot W (scr + 4 * L) (scr + 4 * L + 16) ++
            safeCnot W (scr + 4 * L + 9) (scr + 4 * L + 16) ++
            safeCnot W (scr + 4 * L + 12) (scr + 4 * L + 16)
  have hbase_lt : (scr + 4 * L) + 17 ≤ W := by omega
  have hlt0 : scr + 4 * L < W := by omega
  have hlt : ∀ t < 17, scr + 4 * L + t < W := fun t ht =>
    lt_of_lt_of_le (Nat.add_lt_add_left ht _) hbase_lt
  have h0_ne : ∀ t, 0 < t → scr + 4 * L ≠ scr + 4 * L + t := fun t ht => by omega
  have hdecomp : uncompNuComb W scr L = c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 := by
    unfold uncompNuComb; simp only [c1, c2, c3, c4, c5, c6, c7, List.append_assoc]
  have hc1_av : ∀ (q0 : Qubits W) (z : Fin W), z.val ≠ scr + 4 * L + 6 → evalRev c1 q0 z = q0 z :=
    fun q0 z hz => by
      dsimp [c1]; rw [evalRev_append, evalRev_safeCnot_ne' _ z hz, evalRev_safeX_ne' _ z hz]
  have hc2_av : ∀ (q0 : Qubits W) (z : Fin W), z.val ≠ scr + 4 * L + 7 → evalRev c2 q0 z = q0 z :=
    fun q0 z hz => by
      dsimp [c2]; rw [evalRev_append, evalRev_safeCnot_ne' _ z hz, evalRev_safeX_ne' _ z hz]
  have hc3_av : ∀ (q0 : Qubits W) (z : Fin W), z.val ≠ scr + 4 * L + 8 → evalRev c3 q0 z = q0 z :=
    fun q0 z hz => by
      dsimp [c3]; exact evalRev_safeCcx_ne' _ z hz
  have hc4_av : ∀ (q0 : Qubits W) (z : Fin W),
      (z.val < scr + 4 * L + 9 ∨ scr + 4 * L + 13 < z.val) → evalRev c4 q0 z = q0 z := fun q0 z hz => by
    dsimp [c4]; iterate 4 rw [evalRev_append]
    rw [evalRev_safeCcx_ne' _ z (by omega), evalRev_safeCcx_ne' _ z (by omega),
      evalRev_safeCcx_ne' _ z (by omega), evalRev_safeCcx_ne' _ z (by omega)]
    exact evalRev_safeCcx_ne' _ z (by omega)
  have hc5_av : ∀ (q0 : Qubits W) (z : Fin W), z.val ≠ scr + 4 * L + 14 → evalRev c5 q0 z = q0 z :=
    fun q0 z hz => by
      dsimp [c5]; iterate 2 rw [evalRev_append]
      rw [evalRev_safeCnot_ne' _ z hz, evalRev_safeCnot_ne' _ z hz]
      exact evalRev_safeCnot_ne' _ z hz
  have hc6_av : ∀ (q0 : Qubits W) (z : Fin W), z.val ≠ scr + 4 * L + 15 → evalRev c6 q0 z = q0 z :=
    fun q0 z hz => by
      dsimp [c6]; iterate 2 rw [evalRev_append]
      rw [evalRev_safeCnot_ne' _ z hz, evalRev_safeCnot_ne' _ z hz]
      exact evalRev_safeCnot_ne' _ z hz
  have hc7_av : ∀ (q0 : Qubits W) (z : Fin W), z.val ≠ scr + 4 * L + 16 → evalRev c7 q0 z = q0 z :=
    fun q0 z hz => by
      dsimp [c7]; iterate 2 rw [evalRev_append]
      rw [evalRev_safeCnot_ne' _ z hz, evalRev_safeCnot_ne' _ z hz]
      exact evalRev_safeCnot_ne' _ z hz
  have hc1_6 : ∀ q0 : Qubits W, qBit q0 (scr + 4 * L + 6) = false →
      qBit (evalRev c1 q0) (scr + 4 * L + 6) = !(qBit q0 (scr + 4 * L + 4)) := fun q0 h0 => by
    dsimp [c1]; rw [evalRev_append,
      qBit_evalRev_safeCnot_off_self hbase_lt (by decide) (by decide) (by decide),
      qBit_evalRev_safeX_off_self hbase_lt (by decide), h0, Bool.not_false,
      qBit_evalRev_safeX_off_ne (by decide), Bool.true_xor]
  have hc2_7 : ∀ q0 : Qubits W, qBit q0 (scr + 4 * L + 7) = false →
      qBit (evalRev c2 q0) (scr + 4 * L + 7) = !(qBit q0 (scr + 4 * L + 5)) := fun q0 h0 => by
    dsimp [c2]; rw [evalRev_append,
      qBit_evalRev_safeCnot_off_self hbase_lt (by decide) (by decide) (by decide),
      qBit_evalRev_safeX_off_self hbase_lt (by decide), h0, Bool.not_false,
      qBit_evalRev_safeX_off_ne (by decide), Bool.true_xor]
  have hc3_8 : ∀ q0 : Qubits W, qBit q0 (scr + 4 * L + 8) = false →
      qBit (evalRev c3 q0) (scr + 4 * L + 8) = (qBit q0 (scr + 4 * L + 6) && qBit q0 (scr + 4 * L + 7)) :=
    fun q0 h0 => by
      dsimp [c3]; rw [qBit_evalRev_safeCcx_off_self hbase_lt (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), h0, Bool.false_xor]
  have hc4_spec : ∀ q0 : Qubits W, (∀ t, 9 ≤ t → t ≤ 13 → qBit q0 (scr + 4 * L + t) = false) →
      qBit (evalRev c4 q0) (scr + 4 * L + 9) = (qBit q0 (scr + 4 * L + 1) && qBit q0 (scr + 4 * L + 4)) ∧
      qBit (evalRev c4 q0) (scr + 4 * L + 10) = (qBit q0 (scr + 4 * L + 1) && qBit q0 (scr + 4 * L + 6)) ∧
      qBit (evalRev c4 q0) (scr + 4 * L + 11) = (qBit q0 (scr + 4 * L + 2) && qBit q0 (scr + 4 * L + 4)) ∧
      qBit (evalRev c4 q0) (scr + 4 * L + 12) = (qBit q0 (scr + 4 * L + 2) && qBit q0 (scr + 4 * L + 5)) ∧
      qBit (evalRev c4 q0) (scr + 4 * L + 13) = (qBit q0 (scr + 4 * L + 2) && qBit q0 (scr + 4 * L + 8)) := by
    intro q0 h0
    dsimp [c4]; iterate 4 rw [evalRev_append]
    set u1 := evalRev (safeCcx W (scr + 4 * L + 1) (scr + 4 * L + 4) (scr + 4 * L + 9)) q0
    have hu1_9 : qBit u1 (scr + 4 * L + 9) = (qBit q0 (scr + 4 * L + 1) && qBit q0 (scr + 4 * L + 4)) := by
      rw [qBit_evalRev_safeCcx_off_self hbase_lt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        h0 9 (by decide) (by decide), Bool.false_xor]
    have hu1_lt9 : ∀ t < 9, qBit u1 (scr + 4 * L + t) = qBit q0 (scr + 4 * L + t) := fun t ht =>
      qBit_evalRev_safeCcx_off_ne (Nat.ne_of_lt ht) q0
    set u2 := evalRev (safeCcx W (scr + 4 * L + 1) (scr + 4 * L + 6) (scr + 4 * L + 10)) u1
    have hu2_10 : qBit u2 (scr + 4 * L + 10) = (qBit q0 (scr + 4 * L + 1) && qBit q0 (scr + 4 * L + 6)) := by
      rw [qBit_evalRev_safeCcx_off_self hbase_lt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        qBit_evalRev_safeCcx_off_ne (by decide), hu1_lt9 1 (by decide), hu1_lt9 6 (by decide),
        h0 10 (by decide) (by decide), Bool.false_xor]
    have hu2_lt9 : ∀ t < 9, qBit u2 (scr + 4 * L + t) = qBit q0 (scr + 4 * L + t) := fun t ht => by
      rw [qBit_evalRev_safeCcx_off_ne (Nat.ne_of_lt (lt_trans ht (by decide))) u1, hu1_lt9 t ht]
    set u3 := evalRev (safeCcx W (scr + 4 * L + 2) (scr + 4 * L + 4) (scr + 4 * L + 11)) u2
    have hu3_11 : qBit u3 (scr + 4 * L + 11) = (qBit q0 (scr + 4 * L + 2) && qBit q0 (scr + 4 * L + 4)) := by
      rw [qBit_evalRev_safeCcx_off_self hbase_lt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        qBit_evalRev_safeCcx_off_ne (by decide), qBit_evalRev_safeCcx_off_ne (by decide),
        hu2_lt9 2 (by decide), hu2_lt9 4 (by decide), h0 11 (by decide) (by decide), Bool.false_xor]
    have hu3_lt9 : ∀ t < 9, qBit u3 (scr + 4 * L + t) = qBit q0 (scr + 4 * L + t) := fun t ht => by
      rw [qBit_evalRev_safeCcx_off_ne (Nat.ne_of_lt (lt_trans ht (by decide))) u2, hu2_lt9 t ht]
    set u4 := evalRev (safeCcx W (scr + 4 * L + 2) (scr + 4 * L + 5) (scr + 4 * L + 12)) u3
    have hu4_12 : qBit u4 (scr + 4 * L + 12) = (qBit q0 (scr + 4 * L + 2) && qBit q0 (scr + 4 * L + 5)) := by
      rw [qBit_evalRev_safeCcx_off_self hbase_lt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        qBit_evalRev_safeCcx_off_ne (by decide), qBit_evalRev_safeCcx_off_ne (by decide),
        qBit_evalRev_safeCcx_off_ne (by decide), hu3_lt9 2 (by decide), hu3_lt9 5 (by decide),
        h0 12 (by decide) (by decide), Bool.false_xor]
    have hu4_lt9 : ∀ t < 9, qBit u4 (scr + 4 * L + t) = qBit q0 (scr + 4 * L + t) := fun t ht => by
      rw [qBit_evalRev_safeCcx_off_ne (Nat.ne_of_lt (lt_trans ht (by decide))) u3, hu3_lt9 t ht]
    set u5 := evalRev (safeCcx W (scr + 4 * L + 2) (scr + 4 * L + 8) (scr + 4 * L + 13)) u4
    have hu5_13 : qBit u5 (scr + 4 * L + 13) = (qBit q0 (scr + 4 * L + 2) && qBit q0 (scr + 4 * L + 8)) := by
      rw [qBit_evalRev_safeCcx_off_self hbase_lt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        qBit_evalRev_safeCcx_off_ne (by decide), qBit_evalRev_safeCcx_off_ne (by decide),
        qBit_evalRev_safeCcx_off_ne (by decide), qBit_evalRev_safeCcx_off_ne (by decide),
        hu4_lt9 2 (by decide), hu4_lt9 8 (by decide), h0 13 (by decide) (by decide), Bool.false_xor]
    refine ⟨?_, ?_, ?_, ?_, hu5_13⟩
    · rw [qBit_evalRev_safeCcx_off_ne (by decide), qBit_evalRev_safeCcx_off_ne (by decide),
        qBit_evalRev_safeCcx_off_ne (by decide), qBit_evalRev_safeCcx_off_ne (by decide), hu1_9]
    · rw [qBit_evalRev_safeCcx_off_ne (by decide), qBit_evalRev_safeCcx_off_ne (by decide),
        qBit_evalRev_safeCcx_off_ne (by decide), hu2_10]
    · rw [qBit_evalRev_safeCcx_off_ne (by decide), qBit_evalRev_safeCcx_off_ne (by decide), hu3_11]
    · rw [qBit_evalRev_safeCcx_off_ne (by decide), hu4_12]
  have hc5_14 : ∀ q0 : Qubits W, qBit q0 (scr + 4 * L + 14) = false →
      qBit (evalRev c5 q0) (scr + 4 * L + 14) =
        xor (xor (qBit q0 (scr + 4 * L + 10)) (qBit q0 (scr + 4 * L + 13))) (qBit q0 (scr + 4 * L + 3)) :=
    fun q0 h0 => by
      dsimp [c5]; iterate 2 rw [evalRev_append]
      iterate 3 rw [qBit_evalRev_safeCnot_off_self hbase_lt (by decide) (by decide) (by decide)]
      rw [qBit_evalRev_safeCnot_off_ne (by decide), qBit_evalRev_safeCnot_off_ne (by decide),
        qBit_evalRev_safeCnot_off_ne (by decide), h0, Bool.false_xor]
  have hc6_15 : ∀ q0 : Qubits W, qBit q0 (scr + 4 * L + 15) = false →
      qBit (evalRev c6 q0) (scr + 4 * L + 15) =
        xor (xor (qBit q0 (scr + 4 * L)) (qBit q0 (scr + 4 * L + 9))) (qBit q0 (scr + 4 * L + 11)) :=
    fun q0 h0 => by
      dsimp [c6]; iterate 2 rw [evalRev_append]
      rw [qBit_evalRev_safeCnot_off_self hbase_lt (by decide) (by decide) (by decide),
        qBit_evalRev_safeCnot_off_self hbase_lt (by decide) (by decide) (by decide),
        qBit_evalRev_safeCnot_self' hlt0 (hlt 15 (by decide)) (h0_ne 15 (by decide))]
      rw [qBit_evalRev_safeCnot_off_ne (by decide),
        qBit_evalRev_safeCnot_ne' (add_ne_add_right (by decide)),
        qBit_evalRev_safeCnot_ne' (add_ne_add_right (by decide)), h0, Bool.false_xor]
  have hc7_16 : ∀ q0 : Qubits W, qBit q0 (scr + 4 * L + 16) = false →
      qBit (evalRev c7 q0) (scr + 4 * L + 16) =
        xor (xor (qBit q0 (scr + 4 * L)) (qBit q0 (scr + 4 * L + 9))) (qBit q0 (scr + 4 * L + 12)) :=
    fun q0 h0 => by
      dsimp [c7]; iterate 2 rw [evalRev_append]
      rw [qBit_evalRev_safeCnot_off_self hbase_lt (by decide) (by decide) (by decide),
        qBit_evalRev_safeCnot_off_self hbase_lt (by decide) (by decide) (by decide),
        qBit_evalRev_safeCnot_self' hlt0 (hlt 16 (by decide)) (h0_ne 16 (by decide))]
      rw [qBit_evalRev_safeCnot_off_ne (by decide),
        qBit_evalRev_safeCnot_ne' (add_ne_add_right (by decide)),
        qBit_evalRev_safeCnot_ne' (add_ne_add_right (by decide)), h0, Bool.false_xor]
  have hstep7 : ∀ (xs1 xs2 xs3 xs4 xs5 xs6 xs7 : List (RevGate W)) (q0 : Qubits W),
      evalRev (xs1 ++ xs2 ++ xs3 ++ xs4 ++ xs5 ++ xs6 ++ xs7) q0 =
        evalRev xs7 (evalRev xs6 (evalRev xs5 (evalRev xs4 (evalRev xs3 (evalRev xs2 (evalRev xs1 q0)))))) := by
    intro xs1 xs2 xs3 xs4 xs5 xs6 xs7 q0; simp only [evalRev_append]
  rw [hdecomp, hstep7 c1 c2 c3 c4 c5 c6 c7 q]
  have hs1_av := hc1_av q
  have hbit_6 := hc1_6 q (hinit 6 (by decide) (by decide))
  generalize evalRev c1 q = s1 at hs1_av hbit_6 ⊢
  have hs2_av := hc2_av s1
  have hbit_7 := hc2_7 s1 (by
    rw [qBit_congr_idx (hlt 7 (by decide)) (hs1_av _ (add_ne_add_right (by decide)))]
    exact hinit 7 (by decide) (by decide))
  rw [qBit_congr_idx (hlt 5 (by decide)) (hs1_av _ (add_ne_add_right (by decide)))] at hbit_7
  generalize evalRev c2 s1 = s2 at hs2_av hbit_7 ⊢
  have hs3_av := hc3_av s2
  have hbit_8 := hc3_8 s2 (by
    rw [qBit_congr_idx (hlt 8 (by decide)) (hs2_av _ (add_ne_add_right (by decide))),
      qBit_congr_idx (hlt 8 (by decide)) (hs1_av _ (add_ne_add_right (by decide)))]
    exact hinit 8 (by decide) (by decide))
  rw [qBit_congr_idx (hlt 6 (by decide)) (hs2_av _ (add_ne_add_right (by decide))), hbit_6, hbit_7] at hbit_8
  generalize evalRev c3 s2 = s3 at hs3_av hbit_8 ⊢
  have hs3_base : ∀ t < 6, qBit s3 (scr + 4 * L + t) = qBit q (scr + 4 * L + t) := fun t ht => by
    have ht17 : t < 17 := lt_trans ht (by decide)
    rw [qBit_congr_idx (hlt t ht17) (hs3_av _ (add_ne_add_right (Nat.ne_of_lt (lt_trans ht (by decide : 6 < 8))))),
      qBit_congr_idx (hlt t ht17) (hs2_av _ (add_ne_add_right (Nat.ne_of_lt (lt_trans ht (by decide : 6 < 7))))),
      qBit_congr_idx (hlt t ht17) (hs1_av _ (add_ne_add_right (Nat.ne_of_lt ht)))]
  have hs3_t0 : ∀ t, 9 ≤ t → t < 17 → qBit s3 (scr + 4 * L + t) = false := fun t ht1 ht2 => by
    rw [qBit_congr_idx (hlt t ht2) (hs3_av _ (add_ne_add_right (Nat.ne_of_gt (lt_of_lt_of_le (by decide) ht1)))),
      qBit_congr_idx (hlt t ht2) (hs2_av _ (add_ne_add_right (Nat.ne_of_gt (lt_of_lt_of_le (by decide) ht1)))),
      qBit_congr_idx (hlt t ht2) (hs1_av _ (add_ne_add_right (Nat.ne_of_gt (lt_of_lt_of_le (by decide) ht1))))]
    exact hinit t (le_trans (by decide) ht1) ht2
  have hs3_6 : qBit s3 (scr + 4 * L + 6) = !(qBit q (scr + 4 * L + 4)) := by
    rw [qBit_congr_idx (hlt 6 (by decide)) (hs3_av _ (add_ne_add_right (by decide))),
      qBit_congr_idx (hlt 6 (by decide)) (hs2_av _ (add_ne_add_right (by decide))), hbit_6]
  have hs4_av := hc4_av s3
  obtain ⟨hs4_9, hs4_10, hs4_11, hs4_12, hs4_13⟩ := hc4_spec s3 (fun t ht1 ht2 => hs3_t0 t ht1 (lt_of_le_of_lt ht2 (by decide)))
  rw [hs3_base 1 (by decide), hs3_base 4 (by decide)] at hs4_9
  rw [hs3_base 1 (by decide), hs3_6] at hs4_10
  rw [hs3_base 2 (by decide), hs3_base 4 (by decide)] at hs4_11
  rw [hs3_base 2 (by decide), hs3_base 5 (by decide)] at hs4_12
  rw [hs3_base 2 (by decide), hbit_8] at hs4_13
  generalize evalRev c4 s3 = s4 at hs4_av hs4_9 hs4_10 hs4_11 hs4_12 hs4_13 ⊢
  have hs4_base : ∀ t < 6, qBit s4 (scr + 4 * L + t) = qBit q (scr + 4 * L + t) := fun t ht => by
    rw [qBit_congr_idx (hlt t (lt_trans ht (by decide)))
      (hs4_av _ (Or.inl (Nat.add_lt_add_left (lt_trans ht (by decide)) _))), hs3_base t ht]
  have hs4_t0 : ∀ t, 14 ≤ t → t < 17 → qBit s4 (scr + 4 * L + t) = false := fun t ht1 ht2 => by
    rw [qBit_congr_idx (hlt t ht2) (hs4_av _ (Or.inr (Nat.add_lt_add_left (lt_of_lt_of_le (by decide) ht1) _)))]
    exact hs3_t0 t (le_trans (by decide) ht1) ht2
  have hs5_av := hc5_av s4
  have hs5_14 := hc5_14 s4 (hs4_t0 14 (by decide) (by decide))
  rw [hs4_10, hs4_13, hs4_base 3 (by decide)] at hs5_14
  generalize evalRev c5 s4 = s5 at hs5_av hs5_14 ⊢
  have hs6_av := hc6_av s5
  have hs6_15 := hc6_15 s5 (by
    rw [qBit_congr_idx (hlt 15 (by decide)) (hs5_av _ (add_ne_add_right (by decide)))]
    exact hs4_t0 15 (by decide) (by decide))
  rw [show qBit s5 (scr + 4 * L) = qBit q (scr + 4 * L) from by
        rw [qBit_congr_idx hlt0 (hs5_av _ (h0_ne 14 (by decide)))]; exact hs4_base 0 (by decide),
      show qBit s5 (scr + 4 * L + 9) = (qBit q (scr + 4 * L + 1) && qBit q (scr + 4 * L + 4)) from by
        rw [qBit_congr_idx (hlt 9 (by decide)) (hs5_av _ (add_ne_add_right (by decide)))]; exact hs4_9,
      show qBit s5 (scr + 4 * L + 11) = (qBit q (scr + 4 * L + 2) && qBit q (scr + 4 * L + 4)) from by
        rw [qBit_congr_idx (hlt 11 (by decide)) (hs5_av _ (add_ne_add_right (by decide)))]; exact hs4_11] at hs6_15
  generalize evalRev c6 s5 = s6 at hs6_av hs6_15 ⊢
  have hs7_av := hc7_av s6
  have hs7_16 := hc7_16 s6 (by
    rw [qBit_congr_idx (hlt 16 (by decide)) (hs6_av _ (add_ne_add_right (by decide))),
      qBit_congr_idx (hlt 16 (by decide)) (hs5_av _ (add_ne_add_right (by decide)))]
    exact hs4_t0 16 (by decide) (by decide))
  rw [show qBit s6 (scr + 4 * L) = qBit q (scr + 4 * L) from by
        rw [qBit_congr_idx hlt0 (hs6_av _ (h0_ne 15 (by decide))),
          qBit_congr_idx hlt0 (hs5_av _ (h0_ne 14 (by decide)))]; exact hs4_base 0 (by decide),
      show qBit s6 (scr + 4 * L + 9) = (qBit q (scr + 4 * L + 1) && qBit q (scr + 4 * L + 4)) from by
        rw [qBit_congr_idx (hlt 9 (by decide)) (hs6_av _ (add_ne_add_right (by decide))),
          qBit_congr_idx (hlt 9 (by decide)) (hs5_av _ (add_ne_add_right (by decide)))]; exact hs4_9,
      show qBit s6 (scr + 4 * L + 12) = (qBit q (scr + 4 * L + 2) && qBit q (scr + 4 * L + 5)) from by
        rw [qBit_congr_idx (hlt 12 (by decide)) (hs6_av _ (add_ne_add_right (by decide))),
          qBit_congr_idx (hlt 12 (by decide)) (hs5_av _ (add_ne_add_right (by decide)))]; exact hs4_12] at hs7_16
  generalize evalRev c7 s6 = s7 at hs7_av hs7_16 ⊢
  dsimp only
  have hstay : ∀ z : Fin W, z.val < scr + 4 * L + 6 ∨ scr + 4 * L + 17 ≤ z.val → s7 z = q z := fun z hz => by
    rw [hs7_av z (by omega), hs6_av z (by omega), hs5_av z (by omega), hs4_av z (by omega),
      hs3_av z (by omega), hs2_av z (by omega), hs1_av z (by omega)]
  refine ⟨hstay, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [qBit_congr_idx (hlt 3 (by decide)) (hs7_av _ (add_ne_add_right (by decide))),
      qBit_congr_idx (hlt 3 (by decide)) (hs6_av _ (add_ne_add_right (by decide))),
      qBit_congr_idx (hlt 3 (by decide)) (hs5_av _ (add_ne_add_right (by decide))),
      qBit_congr_idx (hlt 3 (by decide)) (hs4_av _ (Or.inl (Nat.add_lt_add_left (by decide) _))),
      hs3_base 3 (by decide)]
  · rw [qBit_congr_idx (hlt 10 (by decide)) (hs7_av _ (add_ne_add_right (by decide))),
      qBit_congr_idx (hlt 10 (by decide)) (hs6_av _ (add_ne_add_right (by decide))),
      qBit_congr_idx (hlt 10 (by decide)) (hs5_av _ (add_ne_add_right (by decide))), hs4_10]
  · rw [qBit_congr_idx (hlt 11 (by decide)) (hs7_av _ (add_ne_add_right (by decide))),
      qBit_congr_idx (hlt 11 (by decide)) (hs6_av _ (add_ne_add_right (by decide))),
      qBit_congr_idx (hlt 11 (by decide)) (hs5_av _ (add_ne_add_right (by decide))), hs4_11]
  · rw [qBit_congr_idx (hlt 12 (by decide)) (hs7_av _ (add_ne_add_right (by decide))),
      qBit_congr_idx (hlt 12 (by decide)) (hs6_av _ (add_ne_add_right (by decide))),
      qBit_congr_idx (hlt 12 (by decide)) (hs5_av _ (add_ne_add_right (by decide))), hs4_12]
  · rw [qBit_congr_idx (hlt 13 (by decide)) (hs7_av _ (add_ne_add_right (by decide))),
      qBit_congr_idx (hlt 13 (by decide)) (hs6_av _ (add_ne_add_right (by decide))),
      qBit_congr_idx (hlt 13 (by decide)) (hs5_av _ (add_ne_add_right (by decide))), hs4_13]
  · rw [qBit_congr_idx (hlt 14 (by decide)) (hs7_av _ (add_ne_add_right (by decide))),
      qBit_congr_idx (hlt 14 (by decide)) (hs6_av _ (add_ne_add_right (by decide))), hs5_14]
  · rw [qBit_congr_idx (hlt 15 (by decide)) (hs7_av _ (add_ne_add_right (by decide))), hs6_15]
  · exact hs7_16

private lemma uncompNuArith_spec (W M mu1 mu2 qIdx scr L : ℕ) (hL : 2 ≤ L)
    (hmu1_lt : mu1 + L ≤ W) (hmu2_lt : mu2 + L ≤ W) (hq_lt : qIdx + L ≤ W)
    (hscr_lt : scr + (L * L + 17 * L + 18) ≤ W)
    (hmu12 : mu1 + L ≤ mu2 ∨ mu2 + L ≤ mu1)
    (hmu1_s : mu1 + L ≤ scr ∨ scr + (L * L + 17 * L + 18) ≤ mu1)
    (hmu2_s : mu2 + L ≤ scr ∨ scr + (L * L + 17 * L + 18) ≤ mu2)
    (hq_s : qIdx + L ≤ scr ∨ scr + (L * L + 17 * L + 18) ≤ qIdx)
    (hM_pos : 0 < M) (h2M : 2 * M < 2 ^ L) (q : Qubits W)
    (hinit : ∀ j < 8 * L + ((L + 1) * L + (4 * L + 1)), qBit q (scr + 4 * L + 17 + j) = false) :
    let q' := evalRev (uncompNuArith W M mu1 mu2 qIdx scr L) q
    let v1 := regValN q (fun j => mu1 + j) L
    let v2 := regValN q (fun j => mu2 + j) L
    let vq := regValN q (fun j => qIdx + j) L
    (∀ z : Fin W, z.val < scr + 4 * L + 17 ∨ scr + 12 * L + 17 ≤ z.val → q' z = q z) ∧
      (∀ j < L, qBit q' (scr + 4 * L + 17 + j) = ((vq + (2 ^ L - 1)) % 2 ^ L).testBit j) ∧
      (∀ j < L, qBit q' (scr + 5 * L + 17 + j) = ((vq + (2 ^ L - 2)) % 2 ^ L).testBit j) ∧
      (∀ j < L, qBit q' (scr + 8 * L + 17 + j) = (((v1 + v1) % 2 ^ L) % M).testBit j) ∧
      (∀ j < L, qBit q' (scr + 10 * L + 17 + j) = (((v1 + v2) % 2 ^ L) % M).testBit j) ∧
      (∀ j < L, qBit q' (scr + 11 * L + 17 + j) = (v1 % M).testBit j) := by
  have h2L : 4 ≤ 2 ^ L := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hL)
  have hLL : (L + 1) * L = L * L + L := by ring
  have hwk_lt : scr + 12 * L + 17 + ((L + 1) * L + (4 * L + 1)) ≤ W := by omega
  have hmu1_w : mu1 + L ≤ scr + 12 * L + 17 ∨ scr + 12 * L + 17 + ((L + 1) * L + (4 * L + 1)) ≤ mu1 := by
    cases hmu1_s with | inl h => exact Or.inl (by omega) | inr h => exact Or.inr (by omega)
  have hmu2_w : mu2 + L ≤ scr + 12 * L + 17 ∨ scr + 12 * L + 17 + ((L + 1) * L + (4 * L + 1)) ≤ mu2 := by
    cases hmu2_s with | inl h => exact Or.inl (by omega) | inr h => exact Or.inr (by omega)
  have hq_w : qIdx + L ≤ scr + 12 * L + 17 ∨ scr + 12 * L + 17 + ((L + 1) * L + (4 * L + 1)) ≤ qIdx := by
    cases hq_s with | inl h => exact Or.inl (by omega) | inr h => exact Or.inr (by omega)
  have hinit_wk : ∀ j < (L + 1) * L + (4 * L + 1), qBit q (scr + 12 * L + 17 + j) = false := fun j hj => by
    rw [show scr + 12 * L + 17 + j = scr + 4 * L + 17 + (8 * L + j) by omega]
    exact hinit (8 * L + j) (by omega)
  have hq_dw : ∀ i < L, ∀ j < (L + 1) * L + (4 * L + 1), qIdx + i ≠ (scr + 12 * L + 17) + j := fun i hi j hj => by
    rcases hq_w with h | h <;> omega
  have hq_ds : ∀ k, 4 ≤ k → k ≤ 11 → ∀ i < L, ∀ j < L, qIdx + i ≠ (scr + k * L + 17) + j :=
    fun k hk1 hk2 i hi j hj => by
      have hk1' : 4 * L ≤ k * L := Nat.mul_le_mul_right L hk1
      have hk2' : k * L + L ≤ 12 * L := calc k * L + L = (k + 1) * L := by ring
        _ ≤ 12 * L := Nat.mul_le_mul_right L (Nat.succ_le_succ hk2)
      rcases hq_s with h | h <;> omega
  have hmu1_dw : ∀ i < L, ∀ j < (L + 1) * L + (4 * L + 1), mu1 + i ≠ (scr + 12 * L + 17) + j := fun i hi j hj => by
    rcases hmu1_w with h | h <;> omega
  have hmu2_dw : ∀ i < L, ∀ j < (L + 1) * L + (4 * L + 1), mu2 + i ≠ (scr + 12 * L + 17) + j := fun i hi j hj => by
    rcases hmu2_w with h | h <;> omega
  have hmu1_ds : ∀ k, 4 ≤ k → k ≤ 11 → ∀ i < L, ∀ j < L, mu1 + i ≠ (scr + k * L + 17) + j :=
    fun k hk1 hk2 i hi j hj => by
      have hk1' : 4 * L ≤ k * L := Nat.mul_le_mul_right L hk1
      have hk2' : k * L + L ≤ 12 * L := calc k * L + L = (k + 1) * L := by ring
        _ ≤ 12 * L := Nat.mul_le_mul_right L (Nat.succ_le_succ hk2)
      rcases hmu1_s with h | h <;> omega
  have hmu2_ds : ∀ k, 4 ≤ k → k ≤ 11 → ∀ i < L, ∀ j < L, mu2 + i ≠ (scr + k * L + 17) + j :=
    fun k hk1 hk2 i hi j hj => by
      have hk1' : 4 * L ≤ k * L := Nat.mul_le_mul_right L hk1
      have hk2' : k * L + L ≤ 12 * L := calc k * L + L = (k + 1) * L := by ring
        _ ≤ 12 * L := Nat.mul_le_mul_right L (Nat.succ_le_succ hk2)
      rcases hmu2_s with h | h <;> omega
  unfold uncompNuArith
  rw [evalRev_append, evalRev_append, evalRev_append, evalRev_append, evalRev_append,
    evalRev_append, evalRev_append]
  have h1 :=
    addConstWithCarryRev_spec W (fun j => qIdx + j) (2 ^ L - 1) false (scr + 12 * L + 17) (scr + 4 * L + 17) L
      (fun j hj => by omega) (by omega) (by omega)
      (fun i hi j hj => hq_dw i hi j (by omega)) (hq_ds 4 (by decide) (by decide))
      (by omega) (by omega) q (fun j hj => hinit_wk j (by omega))
  dsimp only at h1
  generalize evalRev (addConstWithCarryRev W (fun j => qIdx + j) (2 ^ L - 1) false (scr + 12 * L + 17) (scr + 4 * L + 17) L) q = q1 at h1 ⊢
  have hq1_in : ∀ z : Fin W, (z.val < scr + 4 * L + 17 ∨ scr + 12 * L + 17 ≤ z.val) → q1 z = q z := fun z hz =>
    h1.1 z (by omega)
  have h2 :=
    addConstWithCarryRev_spec W (fun j => qIdx + j) (2 ^ L - 2) false (scr + 12 * L + 17) (scr + 5 * L + 17) L
      (fun j hj => by omega) (by omega) (by omega)
      (fun i hi j hj => hq_dw i hi j (by omega)) (hq_ds 5 (by decide) (by decide))
      (by omega) (by omega) q1 (fun j hj => by
        rw [qBit_eq_of_range hq1_in (scr + 12 * L + 17 + j) (by omega) (Or.inr (by omega))]
        exact hinit_wk j (by omega))
  dsimp only at h2
  generalize evalRev (addConstWithCarryRev W (fun j => qIdx + j) (2 ^ L - 2) false (scr + 12 * L + 17) (scr + 5 * L + 17) L) q1 = q2 at h2 ⊢
  have hq2_in : ∀ z : Fin W, (z.val < scr + 4 * L + 17 ∨ scr + 12 * L + 17 ≤ z.val) → q2 z = q z := fun z hz => by
    rw [h2.1 z (by omega), hq1_in z hz]
  have h3 :=
    copyRange_spec W mu1 (scr + 6 * L + 17) L hmu1_lt (by omega)
      (by cases hmu1_s with | inl h => exact Or.inl (by omega) | inr h => exact Or.inr (by omega)) q2
  dsimp only at h3
  generalize evalRev (copyRange W mu1 (scr + 6 * L + 17) L) q2 = q3 at h3 ⊢
  have hq3_in : ∀ z : Fin W, (z.val < scr + 4 * L + 17 ∨ scr + 12 * L + 17 ≤ z.val) → q3 z = q z := fun z hz => by
    rw [h3.1 z (by omega), hq2_in z hz]
  have h4 :=
    addRegRev_spec W (fun j => mu1 + j) (fun j => scr + 6 * L + 17 + j) (scr + 12 * L + 17) (scr + 7 * L + 17) L
      (fun j hj => by omega) (fun j hj => by omega) (by omega) (by omega)
      (fun j hj => hmu1_ds 6 (by decide) (by decide) j hj j hj) (fun i hi j hj => hmu1_dw i hi j (by omega))
      (fun i hi j hj => by omega) (hmu1_ds 7 (by decide) (by decide))
      (fun i hi j hj => by omega) (Or.inr (by omega)) q3 (fun j hj => by
        rw [qBit_eq_of_range hq3_in (scr + 12 * L + 17 + j) (by omega) (Or.inr (by omega))]
        exact hinit_wk j (by omega))
  dsimp only at h4
  generalize evalRev (addRegRev W (fun j => mu1 + j) (fun j => scr + 6 * L + 17 + j) (scr + 12 * L + 17) (scr + 7 * L + 17) L) q3 = q4 at h4 ⊢
  have hq4_in : ∀ z : Fin W, (z.val < scr + 4 * L + 17 ∨ scr + 12 * L + 17 ≤ z.val) → q4 z = q z := fun z hz => by
    rw [h4.1 z (by omega), hq3_in z hz]
  have h5 :=
    modReduceConstRev_spec W (scr + 7 * L + 17) M (scr + 12 * L + 17) (scr + 8 * L + 17) L hL
      (by omega) hwk_lt (by omega) (by omega) (by omega) (by omega) hM_pos h2M q4 (fun j hj => by
        rw [qBit_eq_of_range hq4_in (scr + 12 * L + 17 + j) (by omega) (Or.inr (by omega))]
        exact hinit_wk j (by omega))
  dsimp only at h5
  generalize evalRev (modReduceConstRev W (scr + 7 * L + 17) M (scr + 12 * L + 17) (scr + 8 * L + 17) L) q4 = q5 at h5 ⊢
  have hq5_in : ∀ z : Fin W, (z.val < scr + 4 * L + 17 ∨ scr + 12 * L + 17 ≤ z.val) → q5 z = q z := fun z hz => by
    rw [h5.1 z (by omega), hq4_in z hz]
  have h6 :=
    addRegRev_spec W (fun j => mu1 + j) (fun j => mu2 + j) (scr + 12 * L + 17) (scr + 9 * L + 17) L
      (fun j hj => by omega) (fun j hj => by omega) (by omega) (by omega)
      (fun j hj => by rcases hmu12 with h | h <;> omega)
      (fun i hi j hj => hmu1_dw i hi j (by omega)) (fun i hi j hj => hmu2_dw i hi j (by omega))
      (hmu1_ds 9 (by decide) (by decide)) (hmu2_ds 9 (by decide) (by decide))
      (Or.inr (by omega)) q5 (fun j hj => by
        rw [qBit_eq_of_range hq5_in (scr + 12 * L + 17 + j) (by omega) (Or.inr (by omega))]
        exact hinit_wk j (by omega))
  dsimp only at h6
  generalize evalRev (addRegRev W (fun j => mu1 + j) (fun j => mu2 + j) (scr + 12 * L + 17) (scr + 9 * L + 17) L) q5 = q6 at h6 ⊢
  have hq6_in : ∀ z : Fin W, (z.val < scr + 4 * L + 17 ∨ scr + 12 * L + 17 ≤ z.val) → q6 z = q z := fun z hz => by
    rw [h6.1 z (by omega), hq5_in z hz]
  have h7 :=
    modReduceConstRev_spec W (scr + 9 * L + 17) M (scr + 12 * L + 17) (scr + 10 * L + 17) L hL
      (by omega) hwk_lt (by omega) (by omega) (by omega) (by omega) hM_pos h2M q6 (fun j hj => by
        rw [qBit_eq_of_range hq6_in (scr + 12 * L + 17 + j) (by omega) (Or.inr (by omega))]
        exact hinit_wk j (by omega))
  dsimp only at h7
  generalize evalRev (modReduceConstRev W (scr + 9 * L + 17) M (scr + 12 * L + 17) (scr + 10 * L + 17) L) q6 = q7 at h7 ⊢
  have hq7_in : ∀ z : Fin W, (z.val < scr + 4 * L + 17 ∨ scr + 12 * L + 17 ≤ z.val) → q7 z = q z := fun z hz => by
    rw [h7.1 z (by omega), hq6_in z hz]
  have h8 :=
    modReduceConstRev_spec W mu1 M (scr + 12 * L + 17) (scr + 11 * L + 17) L hL
      hmu1_lt hwk_lt (by omega) hmu1_w (by rcases hmu1_s with h | h <;> omega) (by omega)
      hM_pos h2M q7 (fun j hj => by
        rw [qBit_eq_of_range hq7_in (scr + 12 * L + 17 + j) (by omega) (Or.inr (by omega))]
        exact hinit_wk j (by omega))
  dsimp only at h8
  generalize evalRev (modReduceConstRev W mu1 M (scr + 12 * L + 17) (scr + 11 * L + 17) L) q7 = q8 at h8 ⊢
  dsimp only
  have hstay_out : ∀ z : Fin W, z.val < scr + 4 * L + 17 ∨ scr + 12 * L + 17 ≤ z.val → q8 z = q z := fun z hz => by
    rw [h8.1 z (by omega), hq7_in z hz]
  have hq_stay1 : regValN q1 (fun j => qIdx + j) L = regValN q (fun j => qIdx + j) L :=
    regValN_congr_block q1 q qIdx L hq_lt fun j hj => by
      rw [hq1_in ⟨qIdx + j, by omega⟩ (by dsimp only; rcases hq_s with h | h <;> [left; right] <;> omega)]
  have hmu1_q3 : regValN q3 (fun j => mu1 + j) L = regValN q (fun j => mu1 + j) L :=
    regValN_congr_block q3 q mu1 L hmu1_lt fun j hj =>
      hq3_in ⟨mu1 + j, by omega⟩ (by dsimp only; rcases hmu1_s with h | h <;> [left; right] <;> omega)
  have hmu1_q5 : regValN q5 (fun j => mu1 + j) L = regValN q (fun j => mu1 + j) L :=
    regValN_congr_block q5 q mu1 L hmu1_lt fun j hj =>
      hq5_in ⟨mu1 + j, by omega⟩ (by dsimp only; rcases hmu1_s with h | h <;> [left; right] <;> omega)
  have hmu2_q5 : regValN q5 (fun j => mu2 + j) L = regValN q (fun j => mu2 + j) L :=
    regValN_congr_block q5 q mu2 L hmu2_lt fun j hj =>
      hq5_in ⟨mu2 + j, by omega⟩ (by dsimp only; rcases hmu2_s with h | h <;> [left; right] <;> omega)
  have hmu1_q7 : regValN q7 (fun j => mu1 + j) L = regValN q (fun j => mu1 + j) L :=
    regValN_congr_block q7 q mu1 L hmu1_lt fun j hj =>
      hq7_in ⟨mu1 + j, by omega⟩ (by dsimp only; rcases hmu1_s with h | h <;> [left; right] <;> omega)
  have hq3_cmu1 : regValN q3 (fun j => scr + 6 * L + 17 + j) L = regValN q (fun j => mu1 + j) L := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [h3.2 j hj]
    have hs1 : qBit q2 (scr + 6 * L + 17 + j) = false := by
      rw [qBit_lt _ (by omega), h2.1 _ (by dsimp only; omega), h1.1 _ (by dsimp only; omega),
        ← qBit_lt q (by omega), show scr + 6 * L + 17 + j = scr + 4 * L + 17 + (2 * L + j) by ring]
      exact hinit (2 * L + j) (by omega)
    have hs2 : qBit q2 (mu1 + j) = qBit q (mu1 + j) :=
      qBit_eq_of_range hq2_in (mu1 + j) (by omega) (by rcases hmu1_s with h | h <;> [left; right] <;> omega)
    rw [hs1, hs2, Bool.false_xor]
  have hq4_sum2 : regValN q4 (fun j => scr + 7 * L + 17 + j) L =
      (regValN q (fun j => mu1 + j) L + regValN q (fun j => mu1 + j) L) % 2 ^ L := by
    refine regValN_eq_of_bits q4 (fun j => scr + 7 * L + 17 + j) L _ (Nat.mod_lt _ (by omega)) fun j hj => ?_
    rw [h4.2 j hj]
    have h0 : qBit q3 (scr + 7 * L + 17 + j) = false := by
      rw [qBit_lt _ (by omega), h3.1 _ (by dsimp only; omega), h2.1 _ (by dsimp only; omega),
        h1.1 _ (by dsimp only; omega), ← qBit_lt q (by omega),
        show scr + 7 * L + 17 + j = scr + 4 * L + 17 + (3 * L + j) by ring]
      exact hinit (3 * L + j) (by omega)
    rw [h0, Bool.false_xor, hmu1_q3, hq3_cmu1]
  have hq6_sum12 : regValN q6 (fun j => scr + 9 * L + 17 + j) L =
      (regValN q (fun j => mu1 + j) L + regValN q (fun j => mu2 + j) L) % 2 ^ L := by
    refine regValN_eq_of_bits q6 (fun j => scr + 9 * L + 17 + j) L _ (Nat.mod_lt _ (by omega)) fun j hj => ?_
    rw [h6.2 j hj]
    have h0 : qBit q5 (scr + 9 * L + 17 + j) = false := by
      rw [qBit_lt _ (by omega), h5.1 _ (by dsimp only; omega), h4.1 _ (by dsimp only; omega),
        h3.1 _ (by dsimp only; omega), h2.1 _ (by dsimp only; omega), h1.1 _ (by dsimp only; omega),
        ← qBit_lt q (by omega),
        show scr + 9 * L + 17 + j = scr + 4 * L + 17 + (5 * L + j) by ring]
      exact hinit (5 * L + j) (by omega)
    rw [h0, Bool.false_xor, hmu1_q5, hmu2_q5]
  refine ⟨hstay_out, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [qBit_lt _ (by omega), h8.1 _ (by dsimp only; omega), h7.1 _ (by dsimp only; omega),
      h6.1 _ (by dsimp only; omega), h5.1 _ (by dsimp only; omega), h4.1 _ (by dsimp only; omega),
      h3.1 _ (by dsimp only; omega), h2.1 _ (by dsimp only; omega), ← qBit_lt q1 (by omega),
      h1.2 j hj]
    have : qBit q (scr + 4 * L + 17 + j) = false := by
      simpa [Nat.add_assoc] using hinit j (by omega)
    rw [this, Bool.false_xor, Bool.toNat_false, Nat.add_zero]
  · rw [qBit_lt _ (by omega), h8.1 _ (by dsimp only; omega), h7.1 _ (by dsimp only; omega),
      h6.1 _ (by dsimp only; omega), h5.1 _ (by dsimp only; omega), h4.1 _ (by dsimp only; omega),
      h3.1 _ (by dsimp only; omega), ← qBit_lt q2 (by omega), h2.2 j hj,
      qBit_lt _ (by omega), h1.1 _ (by dsimp only; omega), ← qBit_lt q (by omega)]
    have : qBit q (scr + 5 * L + 17 + j) = false := by
      rw [show scr + 5 * L + 17 + j = scr + 4 * L + 17 + (L + j) by ring]
      exact hinit (L + j) (by omega)
    rw [this, Bool.false_xor, hq_stay1, Bool.toNat_false, Nat.add_zero]
  · rw [qBit_lt _ (by omega), h8.1 _ (by dsimp only; omega), h7.1 _ (by dsimp only; omega),
      h6.1 _ (by dsimp only; omega), ← qBit_lt q5 (by omega), h5.2 j hj,
      qBit_lt _ (by omega), h4.1 _ (by dsimp only; omega), h3.1 _ (by dsimp only; omega),
      h2.1 _ (by dsimp only; omega), h1.1 _ (by dsimp only; omega), ← qBit_lt q (by omega)]
    have : qBit q (scr + 8 * L + 17 + j) = false := by
      rw [show scr + 8 * L + 17 + j = scr + 4 * L + 17 + (4 * L + j) by ring]
      exact hinit (4 * L + j) (by omega)
    rw [this, Bool.false_xor, hq4_sum2]
  · rw [qBit_lt _ (by omega), h8.1 _ (by dsimp only; omega), ← qBit_lt q7 (by omega), h7.2 j hj,
      qBit_lt _ (by omega), h6.1 _ (by dsimp only; omega), h5.1 _ (by dsimp only; omega),
      h4.1 _ (by dsimp only; omega), h3.1 _ (by dsimp only; omega), h2.1 _ (by dsimp only; omega),
      h1.1 _ (by dsimp only; omega), ← qBit_lt q (by omega)]
    have : qBit q (scr + 10 * L + 17 + j) = false := by
      rw [show scr + 10 * L + 17 + j = scr + 4 * L + 17 + (6 * L + j) by ring]
      exact hinit (6 * L + j) (by omega)
    rw [this, Bool.false_xor, hq6_sum12]
  · rw [h8.2 j hj, qBit_lt _ (by omega), h7.1 _ (by dsimp only; omega), h6.1 _ (by dsimp only; omega),
      h5.1 _ (by dsimp only; omega), h4.1 _ (by dsimp only; omega), h3.1 _ (by dsimp only; omega),
      h2.1 _ (by dsimp only; omega), h1.1 _ (by dsimp only; omega), ← qBit_lt q (by omega)]
    have : qBit q (scr + 11 * L + 17 + j) = false := by
      rw [show scr + 11 * L + 17 + j = scr + 4 * L + 17 + (7 * L + j) by ring]
      exact hinit (7 * L + j) (by omega)
    rw [this, Bool.false_xor, hmu1_q7]

lemma uncompNuAndBbasRev_avoid (W : ℕ) (P : Fin W → Prop) (M mu0 mu1 mu2 qIdx scr dstBbas dst0 dst1 dst2 L : ℕ) (hL : 1 ≤ L)
    (hmu0 : ∀ j < L, ∀ h : mu0 + j < W, ¬ P ⟨mu0 + j, h⟩)
    (hmu1 : ∀ j < L, ∀ h : mu1 + j < W, ¬ P ⟨mu1 + j, h⟩)
    (hmu2 : ∀ j < L, ∀ h : mu2 + j < W, ¬ P ⟨mu2 + j, h⟩)
    (hq : ∀ j < L, ∀ h : qIdx + j < W, ¬ P ⟨qIdx + j, h⟩)
    (hscr : ∀ j < L * L + 17 * L + 18, ∀ h : scr + j < W, ¬ P ⟨scr + j, h⟩)
    (hdB : ∀ j < L, ∀ h : dstBbas + j < W, ¬ P ⟨dstBbas + j, h⟩)
    (hd0 : ∀ j < L, ∀ h : dst0 + j < W, ¬ P ⟨dst0 + j, h⟩)
    (hd1 : ∀ j < L, ∀ h : dst1 + j < W, ¬ P ⟨dst1 + j, h⟩)
    (hd2 : ∀ j < L, ∀ h : dst2 + j < W, ¬ P ⟨dst2 + j, h⟩) :
    ∀ g ∈ uncompNuAndBbasRev W M mu0 mu1 mu2 qIdx scr dstBbas dst0 dst1 dst2 L, gateAvoids P g := by
  refine bennett_avoid W P _ (fun j => scr + j) (block4Fun dstBbas dst0 dst1 dst2 L) (4 * L)
    (uncompNuBody_avoid W P M mu0 mu1 mu2 qIdx scr L hL hmu0 hmu1 hmu2 hq hscr)
    (fun j hj => hscr j (by omega)) (fun j hj h => ?_)
  dsimp [block4Fun] at h ⊢
  split_ifs at h ⊢ with h1 h2 h3
  · exact hdB j h1 h
  · exact hd0 (j - L) (by omega) h
  · exact hd1 (j - 2 * L) (by omega) h
  · exact hd2 (j - 3 * L) (by omega) h

private lemma ctrlCopyN_ne_dst (W ctrl : ℕ) (src dst : ℕ → ℕ) (k : ℕ) (q : Qubits W) (z : Fin W)
    (hz : ∀ j < k, z.val ≠ dst j) :
    evalRev (ctrlCopyN W ctrl src dst k) q z = q z := by
  induction k generalizing q with
  | zero => rfl
  | succ m ih =>
    rw [ctrlCopyN, revLoop_succ, evalRev_append]
    have hz_m : z.val ≠ dst m := hz m (Nat.lt_succ_self m)
    have hstep : ∀ q1 : Qubits W, evalRev (safeCcx W ctrl (src m) (dst m)) q1 z = q1 z := fun q1 => by
      by_cases h : ctrl < W ∧ src m < W ∧ dst m < W ∧ ctrl ≠ src m ∧ ctrl ≠ dst m ∧ src m ≠ dst m
      · exact evalRev_safeCcx_ne h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 q1 z hz_m
      · simp [safeCcx, h]
    rw [hstep]
    exact ih q (fun j hj => hz j (by omega))

private lemma uncompNuCopy_spec (W mu1 mu2 qIdx scr L : ℕ) (hL : 2 ≤ L)
    (hmu1_lt : mu1 + L ≤ W) (hmu2_lt : mu2 + L ≤ W) (hq_lt : qIdx + L ≤ W)
    (hscr_lt : scr + (L * L + 17 * L + 18) ≤ W)
    (hmu1_s : mu1 + L ≤ scr ∨ scr + (L * L + 17 * L + 18) ≤ mu1)
    (hmu2_s : mu2 + L ≤ scr ∨ scr + (L * L + 17 * L + 18) ≤ mu2)
    (hq_s : qIdx + L ≤ scr ∨ scr + (L * L + 17 * L + 18) ≤ qIdx)
    (q : Qubits W) (hout0 : ∀ j < 4 * L, qBit q (scr + j) = false) :
    let q' := evalRev (uncompNuCopy W mu1 mu2 qIdx scr L) q
    (∀ j < L, qBit q' (scr + j) =
      xor (xor (qBit q (scr + 4 * L + 10) && qBit q (scr + 4 * L + 17 + j))
               (qBit q (scr + 4 * L + 13) && qBit q (scr + 5 * L + 17 + j)))
               (qBit q (scr + 4 * L + 3) && qBit q (qIdx + j))) ∧
    (∀ j < L, qBit q' (scr + L + j) = (if j = 0 then qBit q (scr + 4 * L + 14) else false)) ∧
    (∀ j < L, qBit q' (scr + 2 * L + j) =
      xor (xor (xor (xor (qBit q (scr + 4 * L + 15) && qBit q (mu1 + j))
                         (qBit q (scr + 4 * L + 10) && qBit q (scr + 8 * L + 17 + j)))
                         (qBit q (scr + 4 * L + 12) && qBit q (mu2 + j)))
                         (qBit q (scr + 4 * L + 13) && qBit q (scr + 10 * L + 17 + j)))
                         (qBit q (scr + 4 * L + 3) && qBit q (scr + 11 * L + 17 + j))) ∧
    (∀ j < L, qBit q' (scr + 3 * L + j) =
      xor (qBit q (scr + 4 * L + 16) && qBit q (mu1 + j))
          (qBit q (scr + 4 * L + 11) && qBit q (mu2 + j))) := by
  let g_bbas := ctrlCopyN W (scr + 4 * L + 10) (fun j => scr + 4 * L + 17 + j) (fun j => scr + j) L ++
                ctrlCopyN W (scr + 4 * L + 13) (fun j => scr + 5 * L + 17 + j) (fun j => scr + j) L ++
                ctrlCopyN W (scr + 4 * L + 3) (fun j => qIdx + j) (fun j => scr + j) L
  let g_v0   := safeCnot W (scr + 4 * L + 14) (scr + L)
  let g_v1   := ctrlCopyN W (scr + 4 * L + 15) (fun j => mu1 + j) (fun j => scr + 2 * L + j) L ++
                ctrlCopyN W (scr + 4 * L + 10) (fun j => scr + 8 * L + 17 + j) (fun j => scr + 2 * L + j) L ++
                ctrlCopyN W (scr + 4 * L + 12) (fun j => mu2 + j) (fun j => scr + 2 * L + j) L ++
                ctrlCopyN W (scr + 4 * L + 13) (fun j => scr + 10 * L + 17 + j) (fun j => scr + 2 * L + j) L ++
                ctrlCopyN W (scr + 4 * L + 3) (fun j => scr + 11 * L + 17 + j) (fun j => scr + 2 * L + j) L
  let g_v2   := ctrlCopyN W (scr + 4 * L + 16) (fun j => mu1 + j) (fun j => scr + 3 * L + j) L ++
                ctrlCopyN W (scr + 4 * L + 11) (fun j => mu2 + j) (fun j => scr + 3 * L + j) L
  have hdec : uncompNuCopy W mu1 mu2 qIdx scr L = g_bbas ++ g_v0 ++ g_v1 ++ g_v2 := by
    unfold uncompNuCopy; simp only [g_bbas, g_v0, g_v1, g_v2, List.append_assoc]
  have hstep4 : ∀ (xs1 xs2 xs3 xs4 : List (RevGate W)) (q0 : Qubits W),
      evalRev (xs1 ++ xs2 ++ xs3 ++ xs4) q0 =
        evalRev xs4 (evalRev xs3 (evalRev xs2 (evalRev xs1 q0))) := by
    intro xs1 xs2 xs3 xs4 q0; simp only [evalRev_append]
  rw [hdec, hstep4 g_bbas g_v0 g_v1 g_v2 q]
  set qA := evalRev g_bbas q
  set qB := evalRev g_v0 qA
  set qC := evalRev g_v1 qB
  set qD := evalRev g_v2 qC
  have h_stay_from_bb : ∀ z : Fin W, scr + L ≤ z.val → qA z = q z := fun z hz => by
    dsimp [qA, g_bbas]; rw [evalRev_append, evalRev_append,
      ctrlCopyN_ne_dst _ _ _ _ _ _ z (fun j hj => by omega),
      ctrlCopyN_ne_dst _ _ _ _ _ _ z (fun j hj => by omega),
      ctrlCopyN_ne_dst _ _ _ _ _ _ z (fun j hj => by omega)]
  have hb_av : ∀ z : Fin W, z.val ≠ scr + L → qB z = qA z := fun z hz => by
    dsimp [qB, g_v0]
    exact evalRev_safeCnot_ne' qA z hz
  have hc_av : ∀ z : Fin W, (z.val < scr + 2 * L ∨ scr + 3 * L ≤ z.val) → qC z = qB z := fun z hz => by
    dsimp [qC, g_v1]; iterate 4 rw [evalRev_append]
    iterate 5 rw [ctrlCopyN_ne_dst _ _ _ _ _ _ z (fun j hj => by omega)]
  have hd_av : ∀ z : Fin W, (z.val < scr + 3 * L ∨ scr + 4 * L ≤ z.val) → qD z = qC z := fun z hz => by
    dsimp [qD, g_v2]; rw [evalRev_append]
    iterate 2 rw [ctrlCopyN_ne_dst _ _ _ _ _ _ z (fun j hj => by omega)]
  have hkeep : ∀ (i : ℕ), scr + 4 * L ≤ i → (hi2 : i < W) → qB ⟨i, hi2⟩ = q ⟨i, hi2⟩ := fun i hi1 hi2 => by
    rw [hb_av _ (by dsimp only; omega), h_stay_from_bb _ (by dsimp only; omega)]
  have hkeepC : ∀ (i : ℕ), scr + 4 * L ≤ i → (hi2 : i < W) → qC ⟨i, hi2⟩ = q ⟨i, hi2⟩ := fun i hi1 hi2 => by
    rw [hc_av _ (by dsimp only; omega), hkeep i hi1 hi2]
  have hkeep_ext : ∀ (i : ℕ), (i < scr ∨ scr + 4 * L ≤ i) → (hi2 : i < W) →
      qC ⟨i, hi2⟩ = q ⟨i, hi2⟩ := fun i hi1 hi2 => by
    rcases hi1 with h | h
    · have ha_lo : qA ⟨i, by omega⟩ = q ⟨i, by omega⟩ := by
        dsimp [qA, g_bbas]; rw [evalRev_append, evalRev_append]
        iterate 3 rw [ctrlCopyN_ne_dst _ _ _ _ _ _ _ (fun j hj => by dsimp only; omega)]
      rw [hc_av _ (by dsimp only; omega), hb_av _ (by dsimp only; omega), ha_lo]
    · exact hkeepC i h hi2
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · -- out_bbas
    rw [qBit_lt _ (by omega), hd_av _ (by dsimp only; omega), hc_av _ (by dsimp only; omega),
      hb_av _ (by dsimp only; omega), ← qBit_lt qA (by omega)]
    dsimp [qA, g_bbas]; rw [evalRev_append, evalRev_append]
    have ha1 := ctrlCopyN_block_spec W (scr + 4 * L + 10) (scr + 4 * L + 17) scr L
      (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) q
    dsimp only at ha1
    generalize evalRev (ctrlCopyN W (scr + 4 * L + 10) (fun j => scr + 4 * L + 17 + j) (fun j => scr + j) L) q = a1 at ha1 ⊢
    have ha2 := ctrlCopyN_block_spec W (scr + 4 * L + 13) (scr + 5 * L + 17) scr L
      (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) a1
    dsimp only at ha2
    generalize evalRev (ctrlCopyN W (scr + 4 * L + 13) (fun j => scr + 5 * L + 17 + j) (fun j => scr + j) L) a1 = a2 at ha2 ⊢
    have ha3 := ctrlCopyN_block_spec W (scr + 4 * L + 3) qIdx scr L
      (by omega) hq_lt (by omega)
      (by rcases hq_s with h | h <;> [right; left] <;> omega)
      (Or.inr (by omega)) (by rcases hq_s with h | h <;> [left; right] <;> omega) a2
    dsimp only at ha3
    rw [ha3.2 j hj, ha2.2 j hj, ha1.2 j hj, hout0 j (by omega), Bool.false_xor]
    have hx : qBit a1 (scr + 4 * L + 13) = qBit q (scr + 4 * L + 13) :=
      qBit_eq_of_range ha1.1 (scr + 4 * L + 13) (by omega) (Or.inr (by omega))
    have hy : qBit a1 (scr + 5 * L + 17 + j) = qBit q (scr + 5 * L + 17 + j) :=
      qBit_eq_of_range ha1.1 (scr + 5 * L + 17 + j) (by omega) (Or.inr (by omega))
    have hz1 : qBit a2 (scr + 4 * L + 3) = qBit q (scr + 4 * L + 3) := by
      rw [qBit_eq_of_range ha2.1 (scr + 4 * L + 3) (by omega) (Or.inr (by omega)),
        qBit_eq_of_range ha1.1 (scr + 4 * L + 3) (by omega) (Or.inr (by omega))]
    have hz2 : qBit a2 (qIdx + j) = qBit q (qIdx + j) := by
      have hqs : (qIdx + j < scr ∨ scr + L ≤ qIdx + j) := by rcases hq_s with h | h <;> [left; right] <;> omega
      rw [qBit_eq_of_range ha2.1 (qIdx + j) (by omega) hqs, qBit_eq_of_range ha1.1 (qIdx + j) (by omega) hqs]
    rw [hx, hy, hz1, hz2]
  · -- out_v0
    rw [qBit_lt _ (by omega), hd_av _ (by dsimp only; omega), hc_av _ (by dsimp only; omega), ← qBit_lt qB (by omega)]
    dsimp [qB, g_v0]
    by_cases hj0 : j = 0
    · subst hj0; simp only [Nat.add_zero, ↓reduceIte]
      have hL0 : qBit qA (scr + L) = qBit q (scr + L) :=
        qBit_eq_of_ge h_stay_from_bb (scr + L) (by omega) (le_refl _)
      have h14 : qBit qA (scr + 4 * L + 14) = qBit q (scr + 4 * L + 14) :=
        qBit_eq_of_ge h_stay_from_bb (scr + 4 * L + 14) (by omega) (by omega)
      rw [qBit_evalRev_safeCnot_self' (by omega) (by omega) (by omega), hL0, h14,
        hout0 L (by omega), Bool.false_xor]
    · simp only [hj0, ↓reduceIte]
      rw [qBit_evalRev_safeCnot_ne' (by omega),
        qBit_eq_of_ge h_stay_from_bb (scr + L + j) (by omega) (by omega)]
      simpa [Nat.add_assoc] using hout0 (L + j) (by omega)
  · -- out_v1
    rw [qBit_lt _ (by omega), hd_av _ (by dsimp only; omega), ← qBit_lt qC (by omega)]
    dsimp [qC, g_v1]; iterate 4 rw [evalRev_append]
    have hv1 := ctrlCopyN_block_spec W (scr + 4 * L + 15) mu1 (scr + 2 * L) L
      (by omega) hmu1_lt (by omega)
      (by rcases hmu1_s with h | h <;> [right; left] <;> omega)
      (Or.inr (by omega)) (by rcases hmu1_s with h | h <;> [left; right] <;> omega) qB
    dsimp only at hv1
    generalize evalRev (ctrlCopyN W (scr + 4 * L + 15) (fun j => mu1 + j) (fun j => scr + 2 * L + j) L) qB = v1 at hv1 ⊢
    have hv2 := ctrlCopyN_block_spec W (scr + 4 * L + 10) (scr + 8 * L + 17) (scr + 2 * L) L
      (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) v1
    dsimp only at hv2
    generalize evalRev (ctrlCopyN W (scr + 4 * L + 10) (fun j => scr + 8 * L + 17 + j) (fun j => scr + 2 * L + j) L) v1 = v2 at hv2 ⊢
    have hv3 := ctrlCopyN_block_spec W (scr + 4 * L + 12) mu2 (scr + 2 * L) L
      (by omega) hmu2_lt (by omega)
      (by rcases hmu2_s with h | h <;> [right; left] <;> omega)
      (Or.inr (by omega)) (by rcases hmu2_s with h | h <;> [left; right] <;> omega) v2
    dsimp only at hv3
    generalize evalRev (ctrlCopyN W (scr + 4 * L + 12) (fun j => mu2 + j) (fun j => scr + 2 * L + j) L) v2 = v3 at hv3 ⊢
    have hv4 := ctrlCopyN_block_spec W (scr + 4 * L + 13) (scr + 10 * L + 17) (scr + 2 * L) L
      (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) v3
    dsimp only at hv4
    generalize evalRev (ctrlCopyN W (scr + 4 * L + 13) (fun j => scr + 10 * L + 17 + j) (fun j => scr + 2 * L + j) L) v3 = v4 at hv4 ⊢
    have hv5 := ctrlCopyN_block_spec W (scr + 4 * L + 3) (scr + 11 * L + 17) (scr + 2 * L) L
      (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) v4
    dsimp only at hv5
    rw [hv5.2 j hj, hv4.2 j hj, hv3.2 j hj, hv2.2 j hj, hv1.2 j hj]
    have h0B : qBit qB (scr + 2 * L + j) = false := by
      rw [qBit_lt _ (by omega), hb_av _ (by dsimp only; omega), h_stay_from_bb _ (by dsimp only; omega),
        ← qBit_lt q (by omega)]
      simpa [Nat.add_assoc] using hout0 (2 * L + j) (by omega)
    have hqb_keep : ∀ k, scr + 4 * L ≤ k → (hk : k < W) → qBit qB k = qBit q k := fun k hk1 hk2 =>
      qBit_congr_idx hk2 (hkeep k hk1 hk2)
    have hqb_mu1 : qBit qB (mu1 + j) = qBit q (mu1 + j) := by
      rw [qBit_lt _ (by omega), hb_av _ (by dsimp only; omega)]
      have : qA ⟨mu1 + j, by omega⟩ = q ⟨mu1 + j, by omega⟩ := by
        dsimp [qA, g_bbas]; rw [evalRev_append, evalRev_append]
        iterate 3 rw [ctrlCopyN_ne_dst _ _ _ _ _ _ _ (fun _ _ => by dsimp only; rcases hmu1_s with hs | hs <;> omega)]
      rw [this, ← qBit_lt q (by omega)]
    have hqb_mu2 : qBit qB (mu2 + j) = qBit q (mu2 + j) := by
      rw [qBit_lt _ (by omega), hb_av _ (by dsimp only; omega)]
      have : qA ⟨mu2 + j, by omega⟩ = q ⟨mu2 + j, by omega⟩ := by
        dsimp [qA, g_bbas]; rw [evalRev_append, evalRev_append]
        iterate 3 rw [ctrlCopyN_ne_dst _ _ _ _ _ _ _ (fun _ _ => by dsimp only; rcases hmu2_s with hs | hs <;> omega)]
      rw [this, ← qBit_lt q (by omega)]
    have h1_out := hv1.1
    have h2_out : ∀ z : Fin W, (z.val < scr + 2 * L ∨ scr + 3 * L ≤ z.val) → v2 z = qB z := fun z hz => by
      rw [hv2.1 z (by omega), h1_out z (by omega)]
    have h3_out : ∀ z : Fin W, (z.val < scr + 2 * L ∨ scr + 3 * L ≤ z.val) → v3 z = qB z := fun z hz => by
      rw [hv3.1 z (by omega), h2_out z hz]
    have h4_out : ∀ z : Fin W, (z.val < scr + 2 * L ∨ scr + 3 * L ≤ z.val) → v4 z = qB z := fun z hz => by
      rw [hv4.1 z (by omega), h3_out z hz]
    have h1_c10 : qBit v1 (scr + 4 * L + 10) = qBit q (scr + 4 * L + 10) := by
      rw [qBit_eq_of_range h1_out (scr + 4 * L + 10) (by omega) (Or.inr (by omega)), hqb_keep _ (by omega) (by omega)]
    have h1_m2 : qBit v1 (scr + 8 * L + 17 + j) = qBit q (scr + 8 * L + 17 + j) := by
      rw [qBit_eq_of_range h1_out (scr + 8 * L + 17 + j) (by omega) (Or.inr (by omega)), hqb_keep _ (by omega) (by omega)]
    have h2_c12 : qBit v2 (scr + 4 * L + 12) = qBit q (scr + 4 * L + 12) := by
      rw [qBit_eq_of_range h2_out (scr + 4 * L + 12) (by omega) (Or.inr (by omega)), hqb_keep _ (by omega) (by omega)]
    have h2_mu2 : qBit v2 (mu2 + j) = qBit q (mu2 + j) := by
      rw [qBit_eq_of_range h2_out (mu2 + j) (by omega) (by rcases hmu2_s with h | h <;> [left; right] <;> omega), hqb_mu2]
    have h3_c13 : qBit v3 (scr + 4 * L + 13) = qBit q (scr + 4 * L + 13) := by
      rw [qBit_eq_of_range h3_out (scr + 4 * L + 13) (by omega) (Or.inr (by omega)), hqb_keep _ (by omega) (by omega)]
    have h3_m12 : qBit v3 (scr + 10 * L + 17 + j) = qBit q (scr + 10 * L + 17 + j) := by
      rw [qBit_eq_of_range h3_out (scr + 10 * L + 17 + j) (by omega) (Or.inr (by omega)), hqb_keep _ (by omega) (by omega)]
    have h4_mu3 : qBit v4 (scr + 4 * L + 3) = qBit q (scr + 4 * L + 3) := by
      rw [qBit_eq_of_range h4_out (scr + 4 * L + 3) (by omega) (Or.inr (by omega)), hqb_keep _ (by omega) (by omega)]
    have h4_m1 : qBit v4 (scr + 11 * L + 17 + j) = qBit q (scr + 11 * L + 17 + j) := by
      rw [qBit_eq_of_range h4_out (scr + 11 * L + 17 + j) (by omega) (Or.inr (by omega)), hqb_keep _ (by omega) (by omega)]
    rw [h0B, Bool.false_xor, hqb_keep _ (by omega) (by omega), hqb_mu1, h1_c10, h1_m2, h2_c12, h2_mu2, h3_c13, h3_m12, h4_mu3, h4_m1]
  · -- out_v2
    dsimp [qD, g_v2]; rw [evalRev_append]
    have hw1 := ctrlCopyN_block_spec W (scr + 4 * L + 16) mu1 (scr + 3 * L) L
      (by omega) hmu1_lt (by omega)
      (by rcases hmu1_s with h | h <;> [right; left] <;> omega)
      (Or.inr (by omega)) (by rcases hmu1_s with h | h <;> [left; right] <;> omega) qC
    dsimp only at hw1
    generalize evalRev (ctrlCopyN W (scr + 4 * L + 16) (fun j => mu1 + j) (fun j => scr + 3 * L + j) L) qC = w1 at hw1 ⊢
    have hw2 := ctrlCopyN_block_spec W (scr + 4 * L + 11) mu2 (scr + 3 * L) L
      (by omega) hmu2_lt (by omega)
      (by rcases hmu2_s with h | h <;> [right; left] <;> omega)
      (Or.inr (by omega)) (by rcases hmu2_s with h | h <;> [left; right] <;> omega) w1
    dsimp only at hw2
    rw [hw2.2 j hj, hw1.2 j hj]
    have h0C : qBit qC (scr + 3 * L + j) = false := by
      rw [qBit_lt _ (by omega), hc_av _ (by dsimp only; omega), hb_av _ (by dsimp only; omega),
        h_stay_from_bb _ (by dsimp only; omega), ← qBit_lt q (by omega)]
      simpa [Nat.add_assoc] using hout0 (3 * L + j) (by omega)
    have hc_16 : qBit qC (scr + 4 * L + 16) = qBit q (scr + 4 * L + 16) :=
      qBit_congr_idx (by omega) (hkeepC _ (by omega) (by omega))
    have hc_mu1 : qBit qC (mu1 + j) = qBit q (mu1 + j) :=
      qBit_congr_idx (by omega) (hkeep_ext _ (by cases hmu1_s with | inl h => exact Or.inl (by omega) | inr h => exact Or.inr (by omega)) (by omega))
    have hw1_11 : qBit w1 (scr + 4 * L + 11) = qBit q (scr + 4 * L + 11) := by
      rw [qBit_eq_of_range hw1.1 (scr + 4 * L + 11) (by omega) (Or.inr (by omega)),
        qBit_lt _ (by omega), hkeepC _ (by omega) (by omega), ← qBit_lt q (by omega)]
    have hw1_mu2 : qBit w1 (mu2 + j) = qBit q (mu2 + j) := by
      rw [qBit_eq_of_range hw1.1 (mu2 + j) (by omega) (by rcases hmu2_s with h | h <;> [left; right] <;> omega),
        qBit_lt _ (by omega),
        hkeep_ext (mu2 + j) (by cases hmu2_s with | inl h => exact Or.inl (by omega) | inr h => exact Or.inr (by omega)) (by omega),
        ← qBit_lt q (by omega)]
    rw [h0C, Bool.false_xor, hc_16, hc_mu1, hw1_11, hw1_mu2]

private lemma block4Fun_inj (dstBbas dst0 dst1 dst2 L : ℕ)
    (hd_disj : (dstBbas + L ≤ dst0 ∨ dst0 + L ≤ dstBbas) ∧ (dstBbas + L ≤ dst1 ∨ dst1 + L ≤ dstBbas) ∧
              (dstBbas + L ≤ dst2 ∨ dst2 + L ≤ dstBbas) ∧ (dst0 + L ≤ dst1 ∨ dst1 + L ≤ dst0) ∧
              (dst0 + L ≤ dst2 ∨ dst2 + L ≤ dst0) ∧ (dst1 + L ≤ dst2 ∨ dst2 + L ≤ dst1))
    (i : ℕ) (hi : i < 4 * L) (j : ℕ) (hj : j < 4 * L)
    (hij : block4Fun dstBbas dst0 dst1 dst2 L i = block4Fun dstBbas dst0 dst1 dst2 L j) : i = j := by
  dsimp [block4Fun] at hij
  rcases hd_disj with ⟨d01, d02, d03, d12, d13, d23⟩
  split_ifs at hij <;> omega

private lemma cA_disj_aux {m0 vq : ℕ} (h : m0 = 0 ∨ (m0 = 1 ∧ vq = 0) ∨ (m0 = 2 ∧ vq = 0)) :
    ¬(m0 = 1 ∧ vq ≠ 0) ∧ ¬(m0 = 2 ∧ vq = 1) ∧ ¬(m0 = 2 ∧ vq ≠ 0 ∧ vq ≠ 1) ∧ m0 ≠ 3 := by
  omega

lemma uncompNuAndBbasRev_spec (W M mu0 mu1 mu2 qIdx scr dstBbas dst0 dst1 dst2 L : ℕ) (hL : 2 ≤ L)
    (hmu0_lt : mu0 + L ≤ W) (hmu1_lt : mu1 + L ≤ W) (hmu2_lt : mu2 + L ≤ W) (hq_lt : qIdx + L ≤ W)
    (hscr_lt : scr + (L * L + 17 * L + 18) ≤ W)
    (hdB_lt : dstBbas + L ≤ W) (hd0_lt : dst0 + L ≤ W) (hd1_lt : dst1 + L ≤ W) (hd2_lt : dst2 + L ≤ W)
    (hmu12 : mu1 + L ≤ mu2 ∨ mu2 + L ≤ mu1)
    (hmu0_s : mu0 + L ≤ scr ∨ scr + (L * L + 17 * L + 18) ≤ mu0)
    (hmu1_s : mu1 + L ≤ scr ∨ scr + (L * L + 17 * L + 18) ≤ mu1)
    (hmu2_s : mu2 + L ≤ scr ∨ scr + (L * L + 17 * L + 18) ≤ mu2)
    (hq_s : qIdx + L ≤ scr ∨ scr + (L * L + 17 * L + 18) ≤ qIdx)
    (hmu0_d : (mu0 + L ≤ dstBbas ∨ dstBbas + L ≤ mu0) ∧ (mu0 + L ≤ dst0 ∨ dst0 + L ≤ mu0) ∧
              (mu0 + L ≤ dst1 ∨ dst1 + L ≤ mu0) ∧ (mu0 + L ≤ dst2 ∨ dst2 + L ≤ mu0))
    (hmu1_d : (mu1 + L ≤ dstBbas ∨ dstBbas + L ≤ mu1) ∧ (mu1 + L ≤ dst0 ∨ dst0 + L ≤ mu1) ∧
              (mu1 + L ≤ dst1 ∨ dst1 + L ≤ mu1) ∧ (mu1 + L ≤ dst2 ∨ dst2 + L ≤ mu1))
    (hmu2_d : (mu2 + L ≤ dstBbas ∨ dstBbas + L ≤ mu2) ∧ (mu2 + L ≤ dst0 ∨ dst0 + L ≤ mu2) ∧
              (mu2 + L ≤ dst1 ∨ dst1 + L ≤ mu2) ∧ (mu2 + L ≤ dst2 ∨ dst2 + L ≤ mu2))
    (hq_d : (qIdx + L ≤ dstBbas ∨ dstBbas + L ≤ qIdx) ∧ (qIdx + L ≤ dst0 ∨ dst0 + L ≤ qIdx) ∧
            (qIdx + L ≤ dst1 ∨ dst1 + L ≤ qIdx) ∧ (qIdx + L ≤ dst2 ∨ dst2 + L ≤ qIdx))
    (hs_d : (scr + (L * L + 17 * L + 18) ≤ dstBbas ∨ dstBbas + L ≤ scr) ∧
            (scr + (L * L + 17 * L + 18) ≤ dst0 ∨ dst0 + L ≤ scr) ∧
            (scr + (L * L + 17 * L + 18) ≤ dst1 ∨ dst1 + L ≤ scr) ∧
            (scr + (L * L + 17 * L + 18) ≤ dst2 ∨ dst2 + L ≤ scr))
    (hd_disj : (dstBbas + L ≤ dst0 ∨ dst0 + L ≤ dstBbas) ∧ (dstBbas + L ≤ dst1 ∨ dst1 + L ≤ dstBbas) ∧
              (dstBbas + L ≤ dst2 ∨ dst2 + L ≤ dstBbas) ∧ (dst0 + L ≤ dst1 ∨ dst1 + L ≤ dst0) ∧
              (dst0 + L ≤ dst2 ∨ dst2 + L ≤ dst0) ∧ (dst1 + L ≤ dst2 ∨ dst2 + L ≤ dst1))
    (hM_pos : 0 < M) (h2M : 2 * M < 2 ^ L)
    (q : Qubits W) (hs0 : ∀ j < L * L + 17 * L + 18, qBit q (scr + j) = false)
    (hm0_le : regValN q (fun j => mu0 + j) L ≤ 3)
    (hm_1 : regValN q (fun j => mu0 + j) L = 1 → regValN q (fun j => mu1 + j) L < M)
    (hm_2 : regValN q (fun j => mu0 + j) L = 2 →
      regValN q (fun j => mu1 + j) L < M ∧ regValN q (fun j => mu2 + j) L < M) :
    let q' := evalRev (uncompNuAndBbasRev W M mu0 mu1 mu2 qIdx scr dstBbas dst0 dst1 dst2 L) q
    let m0 := regValN q (fun j => mu0 + j) L
    let m1 := regValN q (fun j => mu1 + j) L
    let m2 := regValN q (fun j => mu2 + j) L
    let vq := regValN q (fun j => qIdx + j) L
    let valB : ℕ := if m0 = 1 ∧ vq ≠ 0 then vq - 1 else if m0 = 2 ∧ vq ≠ 0 ∧ vq ≠ 1 then vq - 2 else if m0 = 3 then vq else 0
    let val0 : ℕ := if (m0 = 1 ∧ vq ≠ 0) ∨ (m0 = 2 ∧ vq ≠ 0 ∧ vq ≠ 1) ∨ m0 = 3 then 1 else 0
    let val1 : ℕ := if m0 = 0 ∨ (m0 = 1 ∧ vq = 0) ∨ (m0 = 2 ∧ vq = 0) then m1
                else if m0 = 1 ∧ vq ≠ 0 then (m1 + m1) % M
                else if m0 = 2 ∧ vq = 1 then m2
                else if m0 = 2 ∧ vq ≠ 0 ∧ vq ≠ 1 then (m1 + m2) % M
                else m1 % M
    let val2 : ℕ := if m0 = 0 ∨ (m0 = 1 ∧ vq = 0) ∨ (m0 = 2 ∧ vq = 1) then m1
                else if m0 = 2 ∧ vq = 0 then m2
                else 0
    (∀ z : Fin W, (z.val < dstBbas ∨ dstBbas + L ≤ z.val) → (z.val < dst0 ∨ dst0 + L ≤ z.val) →
                  (z.val < dst1 ∨ dst1 + L ≤ z.val) → (z.val < dst2 ∨ dst2 + L ≤ z.val) → q' z = q z) ∧
      (∀ j < L, qBit q' (dstBbas + j) = xor (qBit q (dstBbas + j)) (valB.testBit j)) ∧
      (∀ j < L, qBit q' (dst0 + j) = xor (qBit q (dst0 + j)) (val0.testBit j)) ∧
      (∀ j < L, qBit q' (dst1 + j) = xor (qBit q (dst1 + j)) (val1.testBit j)) ∧
      (∀ j < L, qBit q' (dst2 + j) = xor (qBit q (dst2 + j)) (val2.testBit j)) := by
  have h2L : 4 ≤ 2 ^ L := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hL)
  let Out : Fin W → Prop := fun z =>
    (dstBbas ≤ z.val ∧ z.val < dstBbas + L) ∨ (dst0 ≤ z.val ∧ z.val < dst0 + L) ∨
    (dst1 ≤ z.val ∧ z.val < dst1 + L) ∨ (dst2 ≤ z.val ∧ z.val < dst2 + L)
  have hnotOut : ∀ (a : ℕ) (ha : (a + L ≤ dstBbas ∨ dstBbas + L ≤ a) ∧ (a + L ≤ dst0 ∨ dst0 + L ≤ a) ∧
      (a + L ≤ dst1 ∨ dst1 + L ≤ a) ∧ (a + L ≤ dst2 ∨ dst2 + L ≤ a)),
      ∀ j < L, ∀ h : a + j < W, ¬ Out ⟨a + j, h⟩ := fun a ha j hj h hz => by
    dsimp [Out] at hz; omega
  have hs_out : ∀ j < L * L + 17 * L + 18, ∀ h : scr + j < W, ¬ Out ⟨scr + j, h⟩ :=
    fun j hj h hz => by dsimp [Out] at hz; rcases hs_d with ⟨h1, h2, h3, h4⟩; omega
  have hbd_lt : ∀ j < 4 * L, block4Fun dstBbas dst0 dst1 dst2 L j < W := fun j hj => by
    dsimp [block4Fun]; split_ifs <;> omega
  have hbd_out : ∀ j (hj : j < 4 * L), Out ⟨block4Fun dstBbas dst0 dst1 dst2 L j, hbd_lt j hj⟩ := fun j hj => by
    dsimp [Out, block4Fun]
    by_cases h1 : j < L
    · rw [if_pos h1]; left; omega
    · rw [if_neg h1]
      by_cases h2 : j < 2 * L
      · rw [if_pos h2]; right; left; omega
      · rw [if_neg h2]
        by_cases h3 : j < 3 * L
        · rw [if_pos h3]; right; right; left; omega
        · rw [if_neg h3]; right; right; right; omega
  have hbd_inj : ∀ i < 4 * L, ∀ j < 4 * L,
      block4Fun dstBbas dst0 dst1 dst2 L i = block4Fun dstBbas dst0 dst1 dst2 L j → i = j :=
    block4Fun_inj dstBbas dst0 dst1 dst2 L hd_disj
  have hben := bennett_spec W Out (uncompNuBody W M mu0 mu1 mu2 qIdx scr L)
    (fun j => scr + j) (block4Fun dstBbas dst0 dst1 dst2 L) (4 * L)
    (uncompNuBody_avoid W Out M mu0 mu1 mu2 qIdx scr L (by omega)
      (hnotOut mu0 hmu0_d) (hnotOut mu1 hmu1_d) (hnotOut mu2 hmu2_d) (hnotOut qIdx hq_d) hs_out)
    (fun j hj => by omega) hbd_lt (fun j hj => hs_out j (by omega) _) hbd_out hbd_inj q
  -- Evaluate `uncompNuBody` on q
  set body := uncompNuBody W M mu0 mu1 mu2 qIdx scr L
  have hbody_eq : evalRev body q =
      evalRev (uncompNuCopy W mu1 mu2 qIdx scr L)
        (evalRev (uncompNuArith W M mu1 mu2 qIdx scr L)
          (evalRev (uncompNuComb W scr L)
            (evalRev (uncompNuMcx W mu0 qIdx scr L) q))) := by
    dsimp [body, uncompNuBody]; simp only [evalRev_append]
  have hM :=
    uncompNuMcx_spec W mu0 qIdx scr L hL hmu0_lt hq_lt hscr_lt hmu0_s hq_s q hs0
  dsimp only at hM
  generalize evalRev (uncompNuMcx W mu0 qIdx scr L) q = qM at hM hbody_eq
  have hF :=
    uncompNuComb_spec W scr L (by omega) qM (fun t ht1 ht2 => by
      rw [qBit_lt _ (by omega), hM.1 _ (by dsimp only; omega), ← qBit_lt q (by omega)]
      simpa [Nat.add_assoc] using hs0 (4 * L + t) (by omega))
  dsimp only at hF
  generalize evalRev (uncompNuComb W scr L) qM = qF at hF hbody_eq
  have hmu1_qF : regValN qF (fun j => mu1 + j) L = regValN q (fun j => mu1 + j) L :=
    regValN_congr_block qF q mu1 L hmu1_lt fun j hj => by
      rw [hF.1 _ (by cases hmu1_s with | inl h => exact Or.inl (by dsimp only; omega) | inr h => exact Or.inr (by dsimp only; omega)),
        hM.1 _ (by cases hmu1_s with | inl h => exact Or.inl (by dsimp only; omega) | inr h => exact Or.inr (by dsimp only; omega))]
  have hmu2_qF : regValN qF (fun j => mu2 + j) L = regValN q (fun j => mu2 + j) L :=
    regValN_congr_block qF q mu2 L hmu2_lt fun j hj => by
      rw [hF.1 _ (by cases hmu2_s with | inl h => exact Or.inl (by dsimp only; omega) | inr h => exact Or.inr (by dsimp only; omega)),
        hM.1 _ (by cases hmu2_s with | inl h => exact Or.inl (by dsimp only; omega) | inr h => exact Or.inr (by dsimp only; omega))]
  have hq_qF : regValN qF (fun j => qIdx + j) L = regValN q (fun j => qIdx + j) L :=
    regValN_congr_block qF q qIdx L hq_lt fun j hj => by
      rw [hF.1 _ (by cases hq_s with | inl h => exact Or.inl (by dsimp only; omega) | inr h => exact Or.inr (by dsimp only; omega)),
        hM.1 _ (by cases hq_s with | inl h => exact Or.inl (by dsimp only; omega) | inr h => exact Or.inr (by dsimp only; omega))]
  have hLL : (L + 1) * L = L * L + L := by ring
  have hA :=
    uncompNuArith_spec W M mu1 mu2 qIdx scr L hL hmu1_lt hmu2_lt hq_lt hscr_lt
      hmu12 hmu1_s hmu2_s hq_s hM_pos h2M qF (fun j hj => by
        rw [qBit_lt _ (by omega), hF.1 _ (by dsimp only; omega), hM.1 _ (by dsimp only; omega), ← qBit_lt q (by omega)]
        simpa [Nat.add_assoc] using hs0 (4 * L + 17 + j) (by omega))
  dsimp only at hA
  generalize evalRev (uncompNuArith W M mu1 mu2 qIdx scr L) qF = qA at hA hbody_eq
  have hC :=
    uncompNuCopy_spec W mu1 mu2 qIdx scr L hL hmu1_lt hmu2_lt hq_lt hscr_lt
      hmu1_s hmu2_s hq_s qA (fun j hj => by
        rw [qBit_lt _ (by omega), hA.1 _ (by dsimp only; omega), hF.1 _ (by dsimp only; omega),
          hM.1 _ (by dsimp only; omega), ← qBit_lt q (by omega)]
        exact hs0 j (by omega))
  dsimp only at hC
  generalize evalRev (uncompNuCopy W mu1 mu2 qIdx scr L) qA = qC at hC hbody_eq
  -- Helper: read all flags in qA cleanly!
  have hkeepA : ∀ z : Fin W, z.val < scr + 4 * L + 17 → z.val ≥ scr + 4 * L → qA z = qF z := fun z hz1 hz2 =>
    hA.1 z (by omega)
  have hf_3 : qBit qA (scr + 4 * L + 3) = decide (regValN q (fun j => mu0 + j) L = 3) := by
    rw [qBit_lt _ (by omega), hkeepA _ (by dsimp only; omega) (by dsimp only; omega), ← qBit_lt qF (by omega),
      hF.2.1, hM.2.2.2.2.1]
  have hf_1p : qBit qA (scr + 4 * L + 10) =
      decide (regValN q (fun j => mu0 + j) L = 1 ∧ regValN q (fun j => qIdx + j) L ≠ 0) := by
    rw [qBit_lt _ (by omega), hkeepA _ (by dsimp only; omega) (by dsimp only; omega), ← qBit_lt qF (by omega),
      hF.2.2.1, hM.2.2.1, hM.2.2.2.2.2.1]; simp [Bool.decide_and]
  have hf_20 : qBit qA (scr + 4 * L + 11) =
      decide (regValN q (fun j => mu0 + j) L = 2 ∧ regValN q (fun j => qIdx + j) L = 0) := by
    rw [qBit_lt _ (by omega), hkeepA _ (by dsimp only; omega) (by dsimp only; omega), ← qBit_lt qF (by omega),
      hF.2.2.2.1, hM.2.2.2.1, hM.2.2.2.2.2.1]; simp [Bool.decide_and]
  have hf_21 : qBit qA (scr + 4 * L + 12) =
      decide (regValN q (fun j => mu0 + j) L = 2 ∧ regValN q (fun j => qIdx + j) L = 1) := by
    rw [qBit_lt _ (by omega), hkeepA _ (by dsimp only; omega) (by dsimp only; omega), ← qBit_lt qF (by omega),
      hF.2.2.2.2.1, hM.2.2.2.1, hM.2.2.2.2.2.2]; simp [Bool.decide_and]
  have hf_2p : qBit qA (scr + 4 * L + 13) =
      decide (regValN q (fun j => mu0 + j) L = 2 ∧ regValN q (fun j => qIdx + j) L ≠ 0 ∧
        regValN q (fun j => qIdx + j) L ≠ 1) := by
    rw [qBit_lt _ (by omega), hkeepA _ (by dsimp only; omega) (by dsimp only; omega), ← qBit_lt qF (by omega),
      hF.2.2.2.2.2.1, hM.2.2.2.1, hM.2.2.2.2.2.1, hM.2.2.2.2.2.2]; simp [Bool.decide_and]
  have hf_br : qBit qA (scr + 4 * L + 14) =
      decide ((regValN q (fun j => mu0 + j) L = 1 ∧ regValN q (fun j => qIdx + j) L ≠ 0) ∨
        (regValN q (fun j => mu0 + j) L = 2 ∧ regValN q (fun j => qIdx + j) L ≠ 0 ∧
          regValN q (fun j => qIdx + j) L ≠ 1) ∨
        regValN q (fun j => mu0 + j) L = 3) := by
    rw [qBit_lt _ (by omega), hkeepA _ (by dsimp only; omega) (by dsimp only; omega), ← qBit_lt qF (by omega),
      hF.2.2.2.2.2.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2.1, hM.2.2.2.2.2.1, hM.2.2.2.2.2.2]
    rw [show (!decide (regValN q (fun j => qIdx + j) L = 0)) = decide (regValN q (fun j => qIdx + j) L ≠ 0) by simp,
      show (!decide (regValN q (fun j => qIdx + j) L = 1)) = decide (regValN q (fun j => qIdx + j) L ≠ 1) by simp]
    simp only [← Bool.decide_and]
    exact xor_three_decide (fun ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ => absurd (h1.symm.trans h2) (by decide))
      (fun ⟨⟨h1, _⟩, h3⟩ => absurd (h1.symm.trans h3) (by decide))
      (fun ⟨⟨h2, _⟩, h3⟩ => absurd (h2.symm.trans h3) (by decide))
  have hf_v1m : qBit qA (scr + 4 * L + 15) =
      decide (regValN q (fun j => mu0 + j) L = 0 ∨
        (regValN q (fun j => mu0 + j) L = 1 ∧ regValN q (fun j => qIdx + j) L = 0) ∨
        (regValN q (fun j => mu0 + j) L = 2 ∧ regValN q (fun j => qIdx + j) L = 0)) := by
    rw [qBit_lt _ (by omega), hkeepA _ (by dsimp only; omega) (by dsimp only; omega), ← qBit_lt qF (by omega),
      hF.2.2.2.2.2.2.2.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2.2.1]
    simp only [← Bool.decide_and]
    exact xor_three_decide (fun ⟨h0, ⟨h1, _⟩⟩ => absurd (h0.symm.trans h1) (by decide))
      (fun ⟨h0, ⟨h2, _⟩⟩ => absurd (h0.symm.trans h2) (by decide))
      (fun ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ => absurd (h1.symm.trans h2) (by decide))
  have hf_v2m : qBit qA (scr + 4 * L + 16) =
      decide (regValN q (fun j => mu0 + j) L = 0 ∨
        (regValN q (fun j => mu0 + j) L = 1 ∧ regValN q (fun j => qIdx + j) L = 0) ∨
        (regValN q (fun j => mu0 + j) L = 2 ∧ regValN q (fun j => qIdx + j) L = 1)) := by
    rw [qBit_lt _ (by omega), hkeepA _ (by dsimp only; omega) (by dsimp only; omega), ← qBit_lt qF (by omega),
      hF.2.2.2.2.2.2.2.2, hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2.2.1, hM.2.2.2.2.2.2]
    simp only [← Bool.decide_and]
    exact xor_three_decide (fun ⟨h0, ⟨h1, _⟩⟩ => absurd (h0.symm.trans h1) (by decide))
      (fun ⟨h0, ⟨h2, _⟩⟩ => absurd (h0.symm.trans h2) (by decide))
      (fun ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ => absurd (h1.symm.trans h2) (by decide))
  have hkeepA_in : ∀ (a : ℕ), (a + L ≤ scr ∨ scr + (L * L + 17 * L + 18) ≤ a) → a + L ≤ W →
      ∀ j < L, qBit qA (a + j) = qBit q (a + j) := fun a ha hlt j hj => by
    rw [qBit_lt _ (by omega),
      hA.1 _ (by cases ha with | inl h => exact Or.inl (by dsimp only; omega) | inr h => exact Or.inr (by dsimp only; omega)),
      hF.1 _ (by cases ha with | inl h => exact Or.inl (by dsimp only; omega) | inr h => exact Or.inr (by dsimp only; omega)),
      hM.1 _ (by cases ha with | inl h => exact Or.inl (by dsimp only; omega) | inr h => exact Or.inr (by dsimp only; omega)),
      ← qBit_lt q (by omega)]
  dsimp only [uncompNuAndBbasRev]
  refine ⟨fun z hzB hz0 hz1 hz2 => hben.1 z (by dsimp [Out]; omega), fun j hj => ?_, fun j hj => ?_,
    fun j hj => ?_, fun j hj => ?_⟩
  · -- dstBbas
    have hdj : dstBbas + j = block4Fun dstBbas dst0 dst1 dst2 L j := by dsimp [block4Fun]; simp [hj]
    have hlt_d := hbd_lt j (by omega)
    rw [qBit_lt _ (by omega), show (⟨dstBbas + j, by omega⟩ : Fin W) =
      ⟨block4Fun dstBbas dst0 dst1 dst2 L j, hlt_d⟩ from Fin.ext hdj, hben.2.1 j (by omega),
      ← qBit_lt q (by omega), ← hdj, ← qBit_lt (evalRev body q) (by omega), hbody_eq, hC.1 j hj,
      hf_1p, hf_2p, hf_3, hA.2.1 j hj, hA.2.2.1 j hj,
      hkeepA_in qIdx hq_s hq_lt j hj, hq_qF]
    set m0 := regValN q (fun j => mu0 + j) L
    set vq := regValN q (fun j => qIdx + j) L
    have hvq_lt : vq < 2 ^ L := regValN_lt_pow q (fun j => qIdx + j) L
    by_cases c1 : m0 = 1 ∧ vq ≠ 0
    · rw [show (vq + (2 ^ L - 1)) % 2 ^ L = vq - 1 by
        rw [show vq + (2 ^ L - 1) = (vq - 1) + 2 ^ L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]]
      simp [c1.1, c1.2]
    · by_cases c2 : m0 = 2 ∧ vq ≠ 0 ∧ vq ≠ 1
      · rw [show (vq + (2 ^ L - 2)) % 2 ^ L = vq - 2 by
          rw [show vq + (2 ^ L - 2) = (vq - 2) + 2 ^ L by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]]
        simp [c2.1, c2.2.1, c2.2.2]
      · by_cases c3 : m0 = 3
        · simp [c3, ← regValN_testBit q (fun i => qIdx + i) hj]
          rfl
        · simp [c1, c2, c3]
  · -- dst0
    have hdj : dst0 + j = block4Fun dstBbas dst0 dst1 dst2 L (L + j) := by
      dsimp [block4Fun]; split_ifs <;> omega
    have hlt_d := hbd_lt (L + j) (by omega)
    rw [qBit_lt _ (by omega), show (⟨dst0 + j, by omega⟩ : Fin W) =
      ⟨block4Fun dstBbas dst0 dst1 dst2 L (L + j), hlt_d⟩ from Fin.ext hdj,
      hben.2.1 (L + j) (by omega), ← qBit_lt q (by omega), ← hdj, ← qBit_lt (evalRev _ q) (by omega),
      hbody_eq]
    simp only [← Nat.add_assoc]
    rw [hC.2.1 j hj, hf_br]
    congr 1
    by_cases hbr : (regValN q (fun j => mu0 + j) L = 1 ∧ regValN q (fun j => qIdx + j) L ≠ 0) ∨
        (regValN q (fun j => mu0 + j) L = 2 ∧ regValN q (fun j => qIdx + j) L ≠ 0 ∧
          regValN q (fun j => qIdx + j) L ≠ 1) ∨
        regValN q (fun j => mu0 + j) L = 3
    · simp only [hbr, decide_true, ↓reduceIte]
      cases j with
      | zero => decide
      | succ k => simp [Nat.testBit_succ, Nat.zero_testBit]
    · simp only [hbr, decide_false, ↓reduceIte, Nat.zero_testBit, Bool.if_false_right]
      simp
  · -- dst1
    have hdj : dst1 + j = block4Fun dstBbas dst0 dst1 dst2 L (2 * L + j) := by
      dsimp [block4Fun]; split_ifs <;> omega
    have hlt_d := hbd_lt (2 * L + j) (by omega)
    rw [qBit_lt _ (by omega), show (⟨dst1 + j, by omega⟩ : Fin W) =
      ⟨block4Fun dstBbas dst0 dst1 dst2 L (2 * L + j), hlt_d⟩ from Fin.ext hdj,
      hben.2.1 (2 * L + j) (by omega), ← qBit_lt q (by omega), ← hdj, ← qBit_lt (evalRev _ q) (by omega),
      hbody_eq]
    simp only [← Nat.add_assoc]
    rw [hC.2.2.1 j hj, hf_v1m, hf_1p, hf_21, hf_2p, hf_3,
      hkeepA_in mu1 hmu1_s hmu1_lt j hj, hkeepA_in mu2 hmu2_s hmu2_lt j hj,
      hA.2.2.2.1 j hj, hA.2.2.2.2.1 j hj, hA.2.2.2.2.2 j hj, hmu1_qF, hmu2_qF]
    set m0 := regValN q (fun j => mu0 + j) L
    set m1 := regValN q (fun j => mu1 + j) L
    set m2 := regValN q (fun j => mu2 + j) L
    set vq := regValN q (fun j => qIdx + j) L
    by_cases cA : m0 = 0 ∨ (m0 = 1 ∧ vq = 0) ∨ (m0 = 2 ∧ vq = 0)
    · obtain ⟨n1p, n21, n2p, n3⟩ := cA_disj_aux cA
      simp [cA, n1p, n21, n2p, n3, ← regValN_testBit q (fun i => mu1 + i) hj]
      rfl
    · by_cases cB : m0 = 1 ∧ vq ≠ 0
      · have hm1_M := hm_1 cB.1
        have hlt2 : m1 + m1 < 2 ^ L := by omega
        simp [cB.1, cB.2, Nat.mod_eq_of_lt hlt2]
      · by_cases cC : m0 = 2 ∧ vq = 1
        · have n2p : ¬ (m0 = 2 ∧ vq ≠ 0 ∧ vq ≠ 1) := fun h => by omega
          have n3 : ¬ (m0 = 3) := fun h => by omega
          simp [cC.1, cC.2, ← regValN_testBit q (fun i => mu2 + i) hj]
          rfl
        · by_cases cD : m0 = 2 ∧ vq ≠ 0 ∧ vq ≠ 1
          · have n3 : ¬ (m0 = 3) := fun h => by omega
            have hm12_M := hm_2 cD.1
            have hlt12 : m1 + m2 < 2 ^ L := by omega
            simp [cD.1, cD.2.1, cD.2.2, Nat.mod_eq_of_lt hlt12]
          · have cE : m0 = 3 := by omega
            simp [cE]
  · -- dst2
    have hdj : dst2 + j = block4Fun dstBbas dst0 dst1 dst2 L (3 * L + j) := by
      dsimp [block4Fun]; split_ifs <;> omega
    have hlt_d := hbd_lt (3 * L + j) (by omega)
    rw [qBit_lt _ (by omega), show (⟨dst2 + j, by omega⟩ : Fin W) =
      ⟨block4Fun dstBbas dst0 dst1 dst2 L (3 * L + j), hlt_d⟩ from Fin.ext hdj,
      hben.2.1 (3 * L + j) (by omega), ← qBit_lt q (by omega), ← hdj, ← qBit_lt (evalRev _ q) (by omega),
      hbody_eq]
    simp only [← Nat.add_assoc]
    rw [hC.2.2.2 j hj, hf_v2m, hf_20,
      hkeepA_in mu1 hmu1_s hmu1_lt j hj, hkeepA_in mu2 hmu2_s hmu2_lt j hj]
    set m0 := regValN q (fun j => mu0 + j) L
    set vq := regValN q (fun j => qIdx + j) L
    by_cases cA : m0 = 0 ∨ (m0 = 1 ∧ vq = 0) ∨ (m0 = 2 ∧ vq = 1)
    · have n20 : ¬ (m0 = 2 ∧ vq = 0) := fun h => by rcases cA with h0 | ⟨h1, hq⟩ | ⟨h2, hq⟩ <;> omega
      simp [cA, n20, ← regValN_testBit q (fun i => mu1 + i) hj]
    · by_cases cB : m0 = 2 ∧ vq = 0
      · simp [cB.1, cB.2, ← regValN_testBit q (fun i => mu2 + i) hj]
      · simp [cA, cB, Nat.zero_testBit]

/-! #### `mackeyReindexRev` and `mackeyReindex_implements` -/

def mackeyReindexW (D : FieldData) : ℕ :=
  D.labW * D.labW + 30 * D.labW + 18

def mackeyReindexRev (D : FieldData) : List (RevGate (mackeyReindexW D)) :=
  let L := D.labW
  let M := D.q - 1
  let W := mackeyReindexW D
  let scr := 13 * L
  compBasIdxRev W (5 * L) (6 * L) (8 * L) (9 * L) (0 * L) scr (11 * L) L ++
  compBasIdxRev W (5 * L) (6 * L) (2 * L) (3 * L) (1 * L) scr (12 * L) L ++
  uncompNuAndBbasRev W M (5 * L) (6 * L) (7 * L) (11 * L) scr (0 * L) (8 * L) (9 * L) (10 * L) L ++
  uncompNuAndBbasRev W M (5 * L) (6 * L) (7 * L) (12 * L) scr (1 * L) (2 * L) (3 * L) (4 * L) L ++
  swapRangeRev W (0 * L) (5 * L) (3 * L) ++
  swapRangeRev W (3 * L) (11 * L) L ++
  swapRangeRev W (4 * L) (12 * L) L

lemma mackeyReindexRev_length_le (D : FieldData) :
    (mackeyReindexRev D).length ≤ 408 * D.labW * D.labW + 693 * D.labW + 184 := by
  unfold mackeyReindexRev
  simp only [List.length_append]
  have h1 := compBasIdxRev_length_le (mackeyReindexW D) (5 * D.labW) (6 * D.labW) (8 * D.labW) (9 * D.labW)
    (0 * D.labW) (13 * D.labW) (11 * D.labW) D.labW
  have h2 := compBasIdxRev_length_le (mackeyReindexW D) (5 * D.labW) (6 * D.labW) (2 * D.labW) (3 * D.labW)
    (1 * D.labW) (13 * D.labW) (12 * D.labW) D.labW
  have h3 := uncompNuAndBbasRev_length_le (mackeyReindexW D) (D.q - 1) (5 * D.labW) (6 * D.labW)
    (7 * D.labW) (11 * D.labW) (13 * D.labW) (0 * D.labW) (8 * D.labW) (9 * D.labW) (10 * D.labW) D.labW
  have h4 := uncompNuAndBbasRev_length_le (mackeyReindexW D) (D.q - 1) (5 * D.labW) (6 * D.labW)
    (7 * D.labW) (12 * D.labW) (13 * D.labW) (1 * D.labW) (2 * D.labW) (3 * D.labW) (4 * D.labW) D.labW
  have h5 := swapRangeRev_length_le (mackeyReindexW D) (0 * D.labW) (5 * D.labW) (3 * D.labW)
  have h6 := swapRangeRev_length_le (mackeyReindexW D) (3 * D.labW) (11 * D.labW) D.labW
  have h7 := swapRangeRev_length_le (mackeyReindexW D) (4 * D.labW) (12 * D.labW) D.labW
  simp only [Nat.mul_assoc] at h3 h4 ⊢
  set LL := D.labW * D.labW
  omega

private lemma mulL_add_le {a b L : ℕ} (h : a + 1 ≤ b) : a * L + L ≤ b * L := by
  calc a * L + L = (a + 1) * L := by ring
    _ ≤ b * L := Nat.mul_le_mul_right L h

private lemma mulL_0_le {b L : ℕ} (h : 1 ≤ b) : 0 + L ≤ b * L := by
  simpa using mulL_add_le (a := 0) (b := b) (L := L) h

private lemma mulL_1_le {b L : ℕ} (h : 2 ≤ b) : L + L ≤ b * L := by
  simpa using mulL_add_le (a := 1) (b := b) (L := L) h

private lemma mulL_disjL {a b L : ℕ} (h : a + 1 ≤ b) : a * L + L ≤ b * L ∨ b * L + L ≤ a * L :=
  Or.inl (mulL_add_le h)

private lemma mulL_disjR {a b L : ℕ} (h : b + 1 ≤ a) : a * L + L ≤ b * L ∨ b * L + L ≤ a * L :=
  Or.inr (mulL_add_le h)

private lemma mulL_disj0L {b L : ℕ} (h : 1 ≤ b) : 0 + L ≤ b * L ∨ b * L + L ≤ 0 :=
  Or.inl (mulL_0_le h)

private lemma mulL_disj1L {b L : ℕ} (h : 2 ≤ b) : L + L ≤ b * L ∨ b * L + L ≤ L :=
  Or.inl (mulL_1_le h)

private lemma mulL_disj1R {a L : ℕ} (h : 2 ≤ a) : a * L + L ≤ L ∨ L + L ≤ a * L :=
  Or.inr (mulL_1_le h)

private lemma mackeyReindex_stage12 (D : FieldData) (m : MackeyOut D) :
    let L := D.labW
    let W := mackeyReindexW D
    let q0 := padTo W (mackeyOutCode D m)
    let c1 := compBasIdxRev W (5 * L) (6 * L) (8 * L) (9 * L) 0 (13 * L) (11 * L) L
    let c2 := compBasIdxRev W (5 * L) (6 * L) (2 * L) (3 * L) L (13 * L) (12 * L) L
    let q2 := evalRev c2 (evalRev c1 q0)
    (∀ z : Fin W, z.val < 11 * L ∨ 13 * L ≤ z.val → q2 z = q0 z) ∧
      (∀ j < L, qBit q2 (11 * L + j) = (D.basIdx m.1.1.2.1 (Option.get _ m.2.1)).testBit j) ∧
      (∀ j < L, qBit q2 (12 * L + j) = (D.basIdx m.1.1.2.1 (Option.get _ m.2.2)).testBit j) := by
  dsimp only
  set L := D.labW
  set W := mackeyReindexW D
  set q0 : Qubits W := padTo W (mackeyOutCode D m)
  have hL : 2 ≤ L := two_le_labW D
  have h2L : 4 ≤ 2 ^ L := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hL)
  have hW_eq : W = L * L + 30 * L + 18 := rfl
  have hscrA_le : 13 * L + (6 * L + 11) ≤ W := by rw [hW_eq]; omega
  have h11_le : 11 * L ≤ W := by rw [hW_eq]; omega
  have h13_le : 13 * L ≤ W := by rw [hW_eq]; omega
  have hq0_reg : ∀ w : Fin 11, regValN q0 (fun j => w.val * L + j) L = mackeyFields D m w := fun w =>
    regValN_eq_of_bits q0 _ L _ (mackeyFields_lt D m w) (fun j hj => qBit_mackeyOutCode D h11_le m w hj)
  have hq0_hi : ∀ i, 11 * L ≤ i → i < W → qBit q0 i = false := fun i hi1 hi2 =>
    qBit_padTo_ge _ (by have h29 : 2 * D.labW + 9 * D.labW = 11 * D.labW := by { ring }; omega) hi2
  have hlt_spec := labMu_spec_fields D m.1.1.2.1 m.1.1.2.2 m.1.2.1 m.2.1
  have hl_spec := labMu_spec_fields D m.1.1.2.1 m.1.1.1 m.1.2.2 m.2.2
  dsimp only at hlt_spec hl_spec
  have hb_W : ∀ k, k + 1 ≤ 13 → k * L + L ≤ W := fun k hk => le_trans (mulL_add_le hk) h13_le
  have h1 :=
    compBasIdxRev_spec W (5 * L) (6 * L) (8 * L) (9 * L) 0 (13 * L) (11 * L) L hL
      (hb_W 5 (by decide)) (hb_W 6 (by decide)) (hb_W 8 (by decide)) (hb_W 9 (by decide))
      (le_trans (mulL_0_le (by decide)) h13_le) hscrA_le (hb_W 11 (by decide))
      (Or.inl (by apply mulL_add_le; decide)) (Or.inl (by apply mulL_add_le; decide))
      (Or.inl (by apply mulL_add_le; decide)) (Or.inl (by apply mulL_add_le; decide))
      (Or.inl (mulL_0_le (by decide)))
      (Or.inl (by apply mulL_add_le; decide)) (Or.inl (by apply mulL_add_le; decide))
      (Or.inl (by apply mulL_add_le; decide)) (Or.inl (by apply mulL_add_le; decide))
      (Or.inl (mulL_0_le (by decide)))
      (Or.inr (mulL_add_le (by decide)))
      q0 (fun j hj => hq0_hi (13 * L + j) (by omega) (by omega))
  dsimp only at h1
  generalize evalRev (compBasIdxRev W (5 * L) (6 * L) (8 * L) (9 * L) 0 (13 * L) (11 * L) L) q0 = q1 at h1 ⊢
  have h2 :=
    compBasIdxRev_spec W (5 * L) (6 * L) (2 * L) (3 * L) L (13 * L) (12 * L) L hL
      (hb_W 5 (by decide)) (hb_W 6 (by decide)) (hb_W 2 (by decide)) (hb_W 3 (by decide))
      (le_trans (mulL_1_le (by decide)) h13_le) hscrA_le (hb_W 12 (by decide))
      (Or.inl (by apply mulL_add_le; decide)) (Or.inl (by apply mulL_add_le; decide))
      (Or.inl (by apply mulL_add_le; decide)) (Or.inl (by apply mulL_add_le; decide))
      (Or.inl (mulL_1_le (by decide)))
      (Or.inl (by apply mulL_add_le; decide)) (Or.inl (by apply mulL_add_le; decide))
      (Or.inl (by apply mulL_add_le; decide)) (Or.inl (by apply mulL_add_le; decide))
      (Or.inl (mulL_1_le (by decide)))
      (Or.inr (mulL_add_le (by decide)))
      q1 (fun j hj => by
        rw [qBit_lt _ (by omega), h1.1 _ (by dsimp only; omega), ← qBit_lt q0 (by omega)]
        exact hq0_hi (13 * L + j) (by omega) (by omega))
  dsimp only at h2
  generalize evalRev (compBasIdxRev W (5 * L) (6 * L) (2 * L) (3 * L) L (13 * L) (12 * L) L) q1 = q2 at h2 ⊢
  have hq1_w : ∀ w : Fin 11, regValN q1 (fun j => w.val * L + j) L = mackeyFields D m w := fun w => by
    rw [← hq0_reg w]
    have hwl : w.val * L + L ≤ 11 * L :=
      calc w.val * L + L = (w.val + 1) * L := by ring
        _ ≤ 11 * L := Nat.mul_le_mul_right L w.isLt
    refine regValN_congr_block q1 q0 (w.val * L) L (by omega) fun j hj => ?_
    exact h1.1 _ (Or.inl (by dsimp only; omega))
  have hq1_qt : ∀ j < L, qBit q1 (11 * L + j) = (D.basIdx m.1.1.2.1 (Option.get _ m.2.1)).testBit j := fun j hj => by
    rw [h1.2 j hj, hq0_hi (11 * L + j) (by omega) (by omega), Bool.false_xor]
    congr 1
    have hr0 : regValN q0 (fun j => 0 + j) L = mackeyFields D m ⟨0, by decide⟩ := by
      simpa using hq0_reg ⟨0, by decide⟩
    have hr5 : regValN q0 (fun j => 5 * L + j) L = mackeyFields D m ⟨5, by decide⟩ := by
      simpa using hq0_reg ⟨5, by decide⟩
    have hr6 : regValN q0 (fun j => 6 * L + j) L = mackeyFields D m ⟨6, by decide⟩ := by
      simpa using hq0_reg ⟨6, by decide⟩
    have hr8 : regValN q0 (fun j => 8 * L + j) L = mackeyFields D m ⟨8, by decide⟩ := by
      simpa using hq0_reg ⟨8, by decide⟩
    have hr9 : regValN q0 (fun j => 9 * L + j) L = mackeyFields D m ⟨9, by decide⟩ := by
      simpa using hq0_reg ⟨9, by decide⟩
    rw [hr5, hr6, hr8, hr9, hr0]
    simp only [mackeyFields, Fin.isValue]
    rcases hlt_spec with ⟨_, _, _, hb2, hqt, _⟩
    have hb2' : ZMod.val (bbasLab D m.1.1.2.2 m.1.2.1) + 2 < 2 ^ L := hb2
    rw [hqt]
    have hlt_pow : (if D.irrFields m.1.1.2.1 0 = 1 ∧ birrFields D m.1.1.2.2 0 = 1 then (bbasLab D m.1.1.2.2 m.1.2.1).val + 1
      else if D.irrFields m.1.1.2.1 0 = 2 ∧ birrFields D m.1.1.2.2 0 = 0 ∧ birrFields D m.1.1.2.2 1 ≠ D.irrFields m.1.1.2.1 1 then 1
      else if D.irrFields m.1.1.2.1 0 = 2 ∧ birrFields D m.1.1.2.2 0 = 1 then (bbasLab D m.1.1.2.2 m.1.2.1).val + 2
      else if D.irrFields m.1.1.2.1 0 = 3 then (bbasLab D m.1.1.2.2 m.1.2.1).val
      else 0) < 2 ^ L := by split_ifs <;> omega
    exact Nat.mod_eq_of_lt hlt_pow
  refine ⟨fun z hz => by rw [h2.1 z (by omega), h1.1 z (by omega)],
    fun j hj => by rw [qBit_lt _ (by omega), h2.1 _ (by dsimp only; omega), ← qBit_lt q1 (by omega), hq1_qt j hj],
    fun j hj => ?_⟩
  rw [h2.2 j hj, qBit_lt _ (by omega), h1.1 _ (by dsimp only; omega), ← qBit_lt q0 (by omega),
    hq0_hi (12 * L + j) (by omega) (by omega), Bool.false_xor]
  congr 1
  have hr1 : regValN q1 (fun j => L + j) L = mackeyFields D m ⟨1, by decide⟩ := by
    simpa [Nat.one_mul] using hq1_w ⟨1, by decide⟩
  have hr2 : regValN q1 (fun j => 2 * L + j) L = mackeyFields D m ⟨2, by decide⟩ := by
    simpa using hq1_w ⟨2, by decide⟩
  have hr3 : regValN q1 (fun j => 3 * L + j) L = mackeyFields D m ⟨3, by decide⟩ := by
    simpa using hq1_w ⟨3, by decide⟩
  have hr5 : regValN q1 (fun j => 5 * L + j) L = mackeyFields D m ⟨5, by decide⟩ := by
    simpa using hq1_w ⟨5, by decide⟩
  have hr6 : regValN q1 (fun j => 6 * L + j) L = mackeyFields D m ⟨6, by decide⟩ := by
    simpa using hq1_w ⟨6, by decide⟩
  rw [hr5, hr6, hr2, hr3, hr1]
  simp only [mackeyFields, Fin.isValue]
  rcases hl_spec with ⟨_, _, _, hb2, hq, _⟩
  have hb2' : ZMod.val (bbasLab D m.1.1.1 m.1.2.2) + 2 < 2 ^ L := hb2
  rw [hq]
  have hlt_pow : (if D.irrFields m.1.1.2.1 0 = 1 ∧ birrFields D m.1.1.1 0 = 1 then (bbasLab D m.1.1.1 m.1.2.2).val + 1
    else if D.irrFields m.1.1.2.1 0 = 2 ∧ birrFields D m.1.1.1 0 = 0 ∧ birrFields D m.1.1.1 1 ≠ D.irrFields m.1.1.2.1 1 then 1
    else if D.irrFields m.1.1.2.1 0 = 2 ∧ birrFields D m.1.1.1 0 = 1 then (bbasLab D m.1.1.1 m.1.2.2).val + 2
    else if D.irrFields m.1.1.2.1 0 = 3 then (bbasLab D m.1.1.1 m.1.2.2).val
    else 0) < 2 ^ L := by split_ifs <;> omega
  exact Nat.mod_eq_of_lt hlt_pow

private lemma mackeyReindex_stage34 (D : FieldData) (m : MackeyOut D) (q2 : Qubits (mackeyReindexW D))
    (hq2_av : ∀ z : Fin (mackeyReindexW D), z.val < 11 * D.labW ∨ 13 * D.labW ≤ z.val →
      q2 z = padTo (mackeyReindexW D) (mackeyOutCode D m) z)
    (hq2_11 : ∀ j < D.labW, qBit q2 (11 * D.labW + j) = (D.basIdx m.1.1.2.1 (Option.get _ m.2.1)).testBit j)
    (hq2_12 : ∀ j < D.labW, qBit q2 (12 * D.labW + j) = (D.basIdx m.1.1.2.1 (Option.get _ m.2.2)).testBit j) :
    let L := D.labW
    let M := D.q - 1
    let W := mackeyReindexW D
    let c3 := uncompNuAndBbasRev W M (5 * L) (6 * L) (7 * L) (11 * L) (13 * L) 0 (8 * L) (9 * L) (10 * L) L
    let c4 := uncompNuAndBbasRev W M (5 * L) (6 * L) (7 * L) (12 * L) (13 * L) L (2 * L) (3 * L) (4 * L) L
    let q4 := evalRev c4 (evalRev c3 q2)
    (∀ z : Fin W, (5 * L ≤ z.val ∧ z.val < 8 * L) ∨ 11 * L ≤ z.val → q4 z = q2 z) ∧
      (∀ i < 5 * L, qBit q4 i = false) ∧
      (∀ i, 8 * L ≤ i → i < 11 * L → qBit q4 i = false) := by
  dsimp only
  revert q2 hq2_av hq2_11 hq2_12
  set L := D.labW
  set M := D.q - 1
  set W := mackeyReindexW D
  intro q2 hq2_av hq2_11 hq2_12
  have hL : 2 ≤ L := two_le_labW D
  have h2L : 4 ≤ 2 ^ L := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hL)
  have hM_pos : 0 < M := q_sub_one_pos D
  have h2M : 2 * M < 2 ^ L := two_mul_q_sub_one_lt D
  have hW_eq : W = L * L + 30 * L + 18 := rfl
  have hscr_le : 13 * L + (L * L + 17 * L + 18) ≤ W := by rw [hW_eq]; omega
  have h11_le : 11 * L ≤ W := by rw [hW_eq]; omega
  have h13_le : 13 * L ≤ W := by rw [hW_eq]; omega
  have hq2_w : ∀ w : Fin 11, regValN q2 (fun j => w.val * L + j) L = mackeyFields D m w := fun w => by
    have hwl : w.val * L + L ≤ 11 * L :=
      calc w.val * L + L = (w.val + 1) * L := by ring
        _ ≤ 11 * L := Nat.mul_le_mul_right L w.isLt
    refine regValN_eq_of_bits q2 _ L _ (mackeyFields_lt D m w) fun j hj => ?_
    rw [qBit_lt _ (by omega), hq2_av _ (Or.inl (by dsimp only; omega)),
      ← qBit_lt (padTo W (mackeyOutCode D m)) (by omega)]
    exact qBit_mackeyOutCode D h11_le m w hj
  have hw5 : regValN q2 (fun j => 5 * L + j) L = D.irrFields m.1.1.2.1 0 := by
    simpa [mackeyFields] using hq2_w ⟨5, by decide⟩
  have hw6 : regValN q2 (fun j => 6 * L + j) L = D.irrFields m.1.1.2.1 1 := by
    simpa [mackeyFields] using hq2_w ⟨6, by decide⟩
  have hw7 : regValN q2 (fun j => 7 * L + j) L = D.irrFields m.1.1.2.1 2 := by
    simpa [mackeyFields] using hq2_w ⟨7, by decide⟩
  have hq2_hi : ∀ i, 13 * L ≤ i → i < W → qBit q2 i = false := fun i hi1 hi2 => by
    rw [qBit_lt _ hi2, hq2_av _ (Or.inr hi1), ← qBit_lt (padTo W (mackeyOutCode D m)) hi2]
    exact qBit_padTo_ge _ (by have h29 : 2 * D.labW + 9 * D.labW = 11 * D.labW := by { ring }; omega) hi2
  have hlt_spec := labMu_spec_fields D m.1.1.2.1 m.1.1.2.2 m.1.2.1 m.2.1
  have hl_spec := labMu_spec_fields D m.1.1.2.1 m.1.1.1 m.1.2.2 m.2.2
  dsimp only at hlt_spec hl_spec
  let QtIdx := D.basIdx m.1.1.2.1 (Option.get _ m.2.1)
  let QIdx := D.basIdx m.1.1.2.1 (Option.get _ m.2.2)
  have hQt_lt : QtIdx < 2 ^ L := by
    rcases hlt_spec with ⟨_, _, _, hb2, hqt, _⟩
    have hb2' : ZMod.val (bbasLab D m.1.1.2.2 m.1.2.1) + 2 < 2 ^ L := hb2
    dsimp only [QtIdx]; rw [hqt]; split_ifs <;> omega
  have hQ_lt : QIdx < 2 ^ L := by
    rcases hl_spec with ⟨_, _, _, hb2, hq, _⟩
    have hb2' : ZMod.val (bbasLab D m.1.1.1 m.1.2.2) + 2 < 2 ^ L := hb2
    dsimp only [QIdx]; rw [hq]; split_ifs <;> omega
  have hq2_qt : regValN q2 (fun j => 11 * L + j) L = QtIdx :=
    regValN_eq_of_bits q2 (fun j => 11 * L + j) L QtIdx hQt_lt hq2_11
  have hq2_q : regValN q2 (fun j => 12 * L + j) L = QIdx :=
    regValN_eq_of_bits q2 (fun j => 12 * L + j) L QIdx hQ_lt hq2_12
  have h13_le : 13 * L ≤ W := by rw [hW_eq]; omega
  have hb_W : ∀ k, k + 1 ≤ 13 → k * L + L ≤ W := fun k hk => le_trans (mulL_add_le hk) h13_le
  have h3 :=
    uncompNuAndBbasRev_spec W M (5 * L) (6 * L) (7 * L) (11 * L) (13 * L) 0 (8 * L) (9 * L) (10 * L) L
      hL (hb_W 5 (by decide)) (hb_W 6 (by decide)) (hb_W 7 (by decide)) (hb_W 11 (by decide)) hscr_le
      (le_trans (mulL_0_le (by decide : 1 ≤ 13)) h13_le) (hb_W 8 (by decide)) (hb_W 9 (by decide)) (hb_W 10 (by decide))
      (Or.inl (by apply mulL_add_le; decide)) (Or.inl (by apply mulL_add_le; decide))
      (Or.inl (by apply mulL_add_le; decide)) (Or.inl (by apply mulL_add_le; decide))
      (Or.inl (by apply mulL_add_le; decide))
      ⟨Or.inr (by apply mulL_0_le; decide), Or.inl (by apply mulL_add_le; decide),
       Or.inl (by apply mulL_add_le; decide), Or.inl (by apply mulL_add_le; decide)⟩
      ⟨Or.inr (by apply mulL_0_le; decide), Or.inl (by apply mulL_add_le; decide),
       Or.inl (by apply mulL_add_le; decide), Or.inl (by apply mulL_add_le; decide)⟩
      ⟨Or.inr (by apply mulL_0_le; decide), Or.inl (by apply mulL_add_le; decide),
       Or.inl (by apply mulL_add_le; decide), Or.inl (by apply mulL_add_le; decide)⟩
      ⟨Or.inr (by apply mulL_0_le; decide), Or.inr (by apply mulL_add_le; decide),
       Or.inr (by apply mulL_add_le; decide), Or.inr (by apply mulL_add_le; decide)⟩
      ⟨Or.inr (by apply mulL_0_le; decide), Or.inr (by apply mulL_add_le; decide),
       Or.inr (by apply mulL_add_le; decide), Or.inr (by apply mulL_add_le; decide)⟩
      ⟨Or.inl (by apply mulL_0_le; decide), Or.inl (by apply mulL_0_le; decide),
       Or.inl (by apply mulL_0_le; decide), Or.inl (by apply mulL_add_le; decide),
       Or.inl (by apply mulL_add_le; decide), Or.inl (by apply mulL_add_le; decide)⟩
      hM_pos h2M q2 (fun j hj => hq2_hi (13 * L + j) (by omega) (by omega))
      (by rw [hw5]; exact hlt_spec.1)
      (fun h => by rw [hw5] at h; rw [hw6]; exact hlt_spec.2.1 h)
      (fun h => by rw [hw5] at h; rw [hw6, hw7]; exact hlt_spec.2.2.1 h)
  generalize evalRev (uncompNuAndBbasRev W M (5 * L) (6 * L) (7 * L) (11 * L) (13 * L) 0 (8 * L) (9 * L) (10 * L) L) q2 = q3 at h3 ⊢
  have h3_keep : ∀ z : Fin W, (L ≤ z.val ∧ z.val < 8 * L) ∨ 11 * L ≤ z.val → q3 z = q2 z := fun z hz =>
    h3.1 z (by omega) (by omega) (by omega) (by omega)
  have hq3_w5 : regValN q3 (fun j => 5 * L + j) L = D.irrFields m.1.1.2.1 0 := by
    rw [← hw5]
    exact regValN_congr_block q3 q2 (5 * L) L (by omega) fun j hj => h3_keep _ (Or.inl (by dsimp only; omega))
  have hq3_w6 : regValN q3 (fun j => 6 * L + j) L = D.irrFields m.1.1.2.1 1 := by
    rw [← hw6]
    exact regValN_congr_block q3 q2 (6 * L) L (by omega) fun j hj => h3_keep _ (Or.inl (by dsimp only; omega))
  have hq3_w7 : regValN q3 (fun j => 7 * L + j) L = D.irrFields m.1.1.2.1 2 := by
    rw [← hw7]
    exact regValN_congr_block q3 q2 (7 * L) L (by omega) fun j hj => h3_keep _ (Or.inl (by dsimp only; omega))
  have hq3_q : regValN q3 (fun j => 12 * L + j) L = QIdx := by
    rw [← hq2_q]
    exact regValN_congr_block q3 q2 (12 * L) L (by omega) fun j hj => h3_keep _ (Or.inr (by dsimp only; omega))
  have h4 :=
    uncompNuAndBbasRev_spec W M (5 * L) (6 * L) (7 * L) (12 * L) (13 * L) L (2 * L) (3 * L) (4 * L) L
      hL (hb_W 5 (by decide)) (hb_W 6 (by decide)) (hb_W 7 (by decide)) (hb_W 12 (by decide)) hscr_le
      (le_trans (mulL_1_le (by decide : 2 ≤ 13)) h13_le) (hb_W 2 (by decide)) (hb_W 3 (by decide)) (hb_W 4 (by decide))
      (Or.inl (by apply mulL_add_le; decide)) (Or.inl (by apply mulL_add_le; decide))
      (Or.inl (by apply mulL_add_le; decide)) (Or.inl (by apply mulL_add_le; decide))
      (Or.inl (by apply mulL_add_le; decide))
      ⟨Or.inr (by apply mulL_1_le; decide), Or.inr (by apply mulL_add_le; decide),
       Or.inr (by apply mulL_add_le; decide), Or.inr (by apply mulL_add_le; decide)⟩
      ⟨Or.inr (by apply mulL_1_le; decide), Or.inr (by apply mulL_add_le; decide),
       Or.inr (by apply mulL_add_le; decide), Or.inr (by apply mulL_add_le; decide)⟩
      ⟨Or.inr (by apply mulL_1_le; decide), Or.inr (by apply mulL_add_le; decide),
       Or.inr (by apply mulL_add_le; decide), Or.inr (by apply mulL_add_le; decide)⟩
      ⟨Or.inr (by apply mulL_1_le; decide), Or.inr (by apply mulL_add_le; decide),
       Or.inr (by apply mulL_add_le; decide), Or.inr (by apply mulL_add_le; decide)⟩
      ⟨Or.inr (by apply mulL_1_le; decide), Or.inr (by apply mulL_add_le; decide),
       Or.inr (by apply mulL_add_le; decide), Or.inr (by apply mulL_add_le; decide)⟩
      ⟨Or.inl (by apply mulL_1_le; decide), Or.inl (by apply mulL_1_le; decide),
       Or.inl (by apply mulL_1_le; decide), Or.inl (by apply mulL_add_le; decide),
       Or.inl (by apply mulL_add_le; decide), Or.inl (by apply mulL_add_le; decide)⟩
      hM_pos h2M q3
      (fun j hj => by
        rw [qBit_lt _ (by omega), h3_keep _ (Or.inr (by dsimp only; omega)), ← qBit_lt q2 (by omega)]
        exact hq2_hi (13 * L + j) (by omega) (by omega))
      (by rw [hq3_w5]; exact hl_spec.1)
      (fun h => by rw [hq3_w5] at h; rw [hq3_w6]; exact hl_spec.2.1 h)
      (fun h => by rw [hq3_w5] at h; rw [hq3_w6, hq3_w7]; exact hl_spec.2.2.1 h)
  generalize evalRev (uncompNuAndBbasRev W M (5 * L) (6 * L) (7 * L) (12 * L) (13 * L) L (2 * L) (3 * L) (4 * L) L) q3 = q4 at h4 ⊢
  have hq2_m : ∀ (w : Fin 11) (j : ℕ), j < L → qBit q2 (w.val * L + j) = (mackeyFields D m w).testBit j := fun w j hj => by
    have hwl : w.val * L + L ≤ 11 * L :=
      calc w.val * L + L = (w.val + 1) * L := by ring
        _ ≤ 11 * L := Nat.mul_le_mul_right L w.isLt
    rw [qBit_lt _ (by omega), hq2_av _ (Or.inl (by dsimp only; omega)),
      ← qBit_lt (padTo W (mackeyOutCode D m)) (by omega)]
    exact qBit_mackeyOutCode D h11_le m w hj
  have hq2_0 : ∀ j < L, qBit q2 j = (bbasLab D m.1.1.2.2 m.1.2.1).val.testBit j := fun j hj => by
    simpa [mackeyFields] using hq2_m ⟨0, by decide⟩ j hj
  have hq2_8 : ∀ j < L, qBit q2 (8 * L + j) = (birrFields D m.1.1.2.2 0).testBit j := fun j hj => by
    simpa [mackeyFields] using hq2_m ⟨8, by decide⟩ j hj
  have hq2_9 : ∀ j < L, qBit q2 (9 * L + j) = (birrFields D m.1.1.2.2 1).testBit j := fun j hj => by
    simpa [mackeyFields] using hq2_m ⟨9, by decide⟩ j hj
  have hq2_10 : ∀ j < L, qBit q2 (10 * L + j) = (birrFields D m.1.1.2.2 2).testBit j := fun j hj => by
    simpa [mackeyFields] using hq2_m ⟨10, by decide⟩ j hj
  have hq3_zero_0 : ∀ j < L, qBit q3 j = false := fun j hj => by
    have hs := h3.2.1 j hj
    simp only [Nat.zero_add] at hs
    rw [hs, hq2_0 j hj, hw5, hq2_qt]
    rcases hlt_spec with ⟨_, _, _, _, _, _, hbb, _, _⟩
    rw [hbb]; exact Bool.xor_self _
  have hq3_zero_8 : ∀ j < L, qBit q3 (8 * L + j) = false := fun j hj => by
    have hs := h3.2.2.1 j hj
    rw [hs, hq2_8 j hj, hw5, hq2_qt]
    rcases hlt_spec with ⟨_, _, _, _, _, hv0, _, _, _⟩
    rw [hv0]; exact Bool.xor_self _
  have hq3_zero_9 : ∀ j < L, qBit q3 (9 * L + j) = false := fun j hj => by
    have hs := h3.2.2.2.1 j hj
    rw [hs, hq2_9 j hj, hw5, hw6, hw7, hq2_qt]
    rcases hlt_spec with ⟨_, _, _, _, _, _, _, hv1, _⟩
    rw [hv1]; exact Bool.xor_self _
  have hq3_zero_10 : ∀ j < L, qBit q3 (10 * L + j) = false := fun j hj => by
    have hs := h3.2.2.2.2 j hj
    rw [hs, hq2_10 j hj, hw5, hw6, hw7, hq2_qt]
    rcases hlt_spec with ⟨_, _, _, _, _, _, _, _, hv2⟩
    rw [hv2]; exact Bool.xor_self _
  have hq3_m : ∀ (w : Fin 5) (j : ℕ), w.val ≥ 1 → j < L →
      qBit q3 (w.val * L + j) = (mackeyFields D m ⟨w.val, by omega⟩).testBit j :=
    fun w j hw hj => by
      have hwL : L ≤ w.val * L :=
        calc L = 1 * L := (Nat.one_mul L).symm
          _ ≤ w.val * L := Nat.mul_le_mul_right L hw
      have hwl : w.val * L + L ≤ 5 * L :=
        calc w.val * L + L = (w.val + 1) * L := by ring
          _ ≤ 5 * L := Nat.mul_le_mul_right L w.isLt
      rw [qBit_lt _ (by omega), h3_keep _ (Or.inl (by dsimp only; omega)), ← qBit_lt q2 (by omega)]
      exact hq2_m ⟨w.val, by omega⟩ j hj
  have hq3_1 : ∀ j < L, qBit q3 (L + j) = (bbasLab D m.1.1.1 m.1.2.2).val.testBit j := fun j hj => by
    simpa [Nat.one_mul, mackeyFields] using hq3_m ⟨1, by decide⟩ j (by decide) hj
  have hq3_2 : ∀ j < L, qBit q3 (2 * L + j) = (birrFields D m.1.1.1 0).testBit j := fun j hj => by
    simpa [mackeyFields] using hq3_m ⟨2, by decide⟩ j (by decide) hj
  have hq3_3 : ∀ j < L, qBit q3 (3 * L + j) = (birrFields D m.1.1.1 1).testBit j := fun j hj => by
    simpa [mackeyFields] using hq3_m ⟨3, by decide⟩ j (by decide) hj
  have hq3_4 : ∀ j < L, qBit q3 (4 * L + j) = (birrFields D m.1.1.1 2).testBit j := fun j hj => by
    simpa [mackeyFields] using hq3_m ⟨4, by decide⟩ j (by decide) hj
  have hq4_zero_1 : ∀ j < L, qBit q4 (L + j) = false := fun j hj => by
    have hs := h4.2.1 j hj
    rw [hs, hq3_1 j hj, hq3_w5, hq3_q]
    rcases hl_spec with ⟨_, _, _, _, _, _, hbb, _, _⟩
    rw [hbb]; exact Bool.xor_self _
  have hq4_zero_2 : ∀ j < L, qBit q4 (2 * L + j) = false := fun j hj => by
    have hs := h4.2.2.1 j hj
    rw [hs, hq3_2 j hj, hq3_w5, hq3_q]
    rcases hl_spec with ⟨_, _, _, _, _, hv0, _, _, _⟩
    rw [hv0]; exact Bool.xor_self _
  have hq4_zero_3 : ∀ j < L, qBit q4 (3 * L + j) = false := fun j hj => by
    have hs := h4.2.2.2.1 j hj
    rw [hs, hq3_3 j hj, hq3_w5, hq3_w6, hq3_w7, hq3_q]
    rcases hl_spec with ⟨_, _, _, _, _, _, _, hv1, _⟩
    rw [hv1]; exact Bool.xor_self _
  have hq4_zero_4 : ∀ j < L, qBit q4 (4 * L + j) = false := fun j hj => by
    have hs := h4.2.2.2.2 j hj
    rw [hs, hq3_4 j hj, hq3_w5, hq3_w6, hq3_w7, hq3_q]
    rcases hl_spec with ⟨_, _, _, _, _, _, _, _, hv2⟩
    rw [hv2]; exact Bool.xor_self _
  have h4_keep : ∀ z : Fin W, z.val < L ∨ 5 * L ≤ z.val → q4 z = q3 z := fun z hz =>
    h4.1 z (by omega) (by omega) (by omega) (by omega)
  refine ⟨fun z hz => ?_, fun i hi => ?_, fun i hi1 hi2 => ?_⟩
  · rw [h4_keep z (by rcases hz with h | h <;> right <;> omega), h3_keep z (by rcases hz with h | h <;> [left; right] <;> omega)]
  · rcases lt_or_ge i L with hi1 | hi1
    · rw [qBit_lt _ (by omega), h4_keep _ (Or.inl (by dsimp only; omega)), ← qBit_lt q3 (by omega)]
      exact hq3_zero_0 i hi1
    · rcases lt_or_ge i (2 * L) with hi2 | hi2
      · rw [show i = L + (i - L) by omega]; exact hq4_zero_1 (i - L) (by omega)
      · rcases lt_or_ge i (3 * L) with hi3 | hi3
        · rw [show i = 2 * L + (i - 2 * L) by omega]; exact hq4_zero_2 (i - 2 * L) (by omega)
        · rcases lt_or_ge i (4 * L) with hi4 | hi4
          · rw [show i = 3 * L + (i - 3 * L) by omega]; exact hq4_zero_3 (i - 3 * L) (by omega)
          · rw [show i = 4 * L + (i - 4 * L) by omega]; exact hq4_zero_4 (i - 4 * L) (by omega)
  · rw [qBit_lt _ (by omega), h4_keep _ (Or.inr (by dsimp only; omega)), ← qBit_lt q3 (by omega)]
    rcases lt_or_ge i (9 * L) with hi9 | hi9
    · rw [show i = 8 * L + (i - 8 * L) by omega]; exact hq3_zero_8 (i - 8 * L) (by omega)
    · rcases lt_or_ge i (10 * L) with hi10 | hi10
      · rw [show i = 9 * L + (i - 9 * L) by omega]; exact hq3_zero_9 (i - 9 * L) (by omega)
      · rw [show i = 10 * L + (i - 10 * L) by omega]; exact hq3_zero_10 (i - 10 * L) (by omega)

lemma mackeyReindex_implements (D : FieldData) (ε : ℝ) (hε : 0 ≤ ε) :
    Implements (circUnitary (compileRev (mackeyReindexRev D)))
      (fun m => padTo (mackeyReindexW D) (mackeyOutCode D m))
      (fun o => padTo (mackeyReindexW D) (D.outCode o))
      (mackeyReindexMat D) ε := by
  unfold mackeyReindexMat
  convert implements_perm_zero (compileRev (mackeyReindexRev D)) _ _ (mackeyReindexFun D) ε hε ?_
  intro m
  rw [circUnitary_compileRev, act_permMat]
  apply congrArg ket
  set L := D.labW
  set M := D.q - 1
  set W := mackeyReindexW D
  have hL : 2 ≤ L := two_le_labW D
  have hW_eq : W = L * L + 30 * L + 18 := rfl
  have h11_le : 11 * L ≤ W := by rw [hW_eq]; omega
  have h5_le : 5 * L ≤ W := by rw [hW_eq]; omega
  have h13_le : 13 * L ≤ W := by rw [hW_eq]; omega
  let q0 := padTo W (mackeyOutCode D m)
  let c1 := compBasIdxRev W (5 * L) (6 * L) (8 * L) (9 * L) 0 (13 * L) (11 * L) L
  let c2 := compBasIdxRev W (5 * L) (6 * L) (2 * L) (3 * L) L (13 * L) (12 * L) L
  let c3 := uncompNuAndBbasRev W M (5 * L) (6 * L) (7 * L) (11 * L) (13 * L) 0 (8 * L) (9 * L) (10 * L) L
  let c4 := uncompNuAndBbasRev W M (5 * L) (6 * L) (7 * L) (12 * L) (13 * L) L (2 * L) (3 * L) (4 * L) L
  let c5 := swapRangeRev W 0 (5 * L) (3 * L)
  let c6 := swapRangeRev W (3 * L) (11 * L) L
  let c7 := swapRangeRev W (4 * L) (12 * L) L
  have hm_eq : mackeyReindexRev D = c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 := by
    unfold mackeyReindexRev; simp only [Nat.zero_mul, Nat.one_mul]; rfl
  rw [hm_eq, evalRev_append, evalRev_append, evalRev_append, evalRev_append, evalRev_append, evalRev_append]
  have hs12 : (∀ z : Fin W, z.val < 11 * L ∨ 13 * L ≤ z.val → evalRev c2 (evalRev c1 q0) z = q0 z) ∧
      (∀ j < L, qBit (evalRev c2 (evalRev c1 q0)) (11 * L + j) = (D.basIdx m.1.1.2.1 (Option.get _ m.2.1)).testBit j) ∧
      (∀ j < L, qBit (evalRev c2 (evalRev c1 q0)) (12 * L + j) = (D.basIdx m.1.1.2.1 (Option.get _ m.2.2)).testBit j) :=
    mackeyReindex_stage12 D m
  generalize evalRev c2 (evalRev c1 q0) = q2 at hs12 ⊢
  have hs34 : (∀ z : Fin W, (5 * L ≤ z.val ∧ z.val < 8 * L) ∨ 11 * L ≤ z.val → evalRev c4 (evalRev c3 q2) z = q2 z) ∧
      (∀ i < 5 * L, qBit (evalRev c4 (evalRev c3 q2)) i = false) ∧
      (∀ i, 8 * L ≤ i → i < 11 * L → qBit (evalRev c4 (evalRev c3 q2)) i = false) :=
    mackeyReindex_stage34 D m q2 hs12.1 hs12.2.1 hs12.2.2
  generalize evalRev c4 (evalRev c3 q2) = q4 at hs34 ⊢
  have h5 :
      (∀ z : Fin W, (∀ j < 3 * L, z.val ≠ 0 + j ∧ z.val ≠ 5 * L + j) → evalRev c5 q4 z = q4 z) ∧
        ∀ j < 3 * L, qBit (evalRev c5 q4) (0 + j) = qBit q4 (5 * L + j) ∧ qBit (evalRev c5 q4) (5 * L + j) = qBit q4 (0 + j) :=
    swapRangeRev_spec W 0 (5 * L) (3 * L) (by omega) (by omega) (by omega) q4
  generalize evalRev c5 q4 = q5 at h5 ⊢
  have h6 :
      (∀ z : Fin W, (∀ j < L, z.val ≠ 3 * L + j ∧ z.val ≠ 11 * L + j) → evalRev c6 q5 z = q5 z) ∧
        ∀ j < L, qBit (evalRev c6 q5) (3 * L + j) = qBit q5 (11 * L + j) ∧ qBit (evalRev c6 q5) (11 * L + j) = qBit q5 (3 * L + j) :=
    swapRangeRev_spec W (3 * L) (11 * L) L (by omega) (by omega) (by omega) q5
  generalize evalRev c6 q5 = q6 at h6 ⊢
  have h7 :
      (∀ z : Fin W, (∀ j < L, z.val ≠ 4 * L + j ∧ z.val ≠ 12 * L + j) → evalRev c7 q6 z = q6 z) ∧
        ∀ j < L, qBit (evalRev c7 q6) (4 * L + j) = qBit q6 (12 * L + j) ∧ qBit (evalRev c7 q6) (12 * L + j) = qBit q6 (4 * L + j) :=
    swapRangeRev_spec W (4 * L) (12 * L) L (by omega) (by omega) (by omega) q6
  generalize evalRev c7 q6 = q7 at h7 ⊢
  funext z
  rw [← qBit_lt q7 z.isLt, ← qBit_lt (padTo W (D.outCode (mackeyReindexFun D m))) z.isLt]
  rcases lt_or_ge z.val (3 * L) with hz3 | hz3
  · have hq6_z : qBit q6 z.val = qBit q5 z.val := by
      rw [qBit_lt _ z.isLt, h6.1 z (fun j hj => by constructor <;> omega), ← qBit_lt q5 z.isLt]
    rw [qBit_lt _ z.isLt, h7.1 z (fun j hj => by constructor <;> omega), ← qBit_lt q6 z.isLt, hq6_z]
    have hq5_z := (h5.2 z.val hz3).1
    simp only [Nat.zero_add] at hq5_z
    rw [hq5_z, qBit_lt _ (by omega : 5 * L + z.val < W),
      hs34.1 ⟨5 * L + z.val, by omega⟩ (Or.inl (by dsimp only; omega)),
      hs12.1 ⟨5 * L + z.val, by omega⟩ (Or.inl (by dsimp only; omega)),
      ← qBit_lt q0 (by omega)]
    dsimp only [q0]
    have hzL : z.val / L < 3 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hz3)
    have hmodL : z.val % L < L := Nat.mod_lt _ (by omega)
    set rz := z.val % L
    have hdiv_eq : z.val = (z.val / L) * L + rz := by
      rw [Nat.mul_comm]; exact (Nat.div_add_mod z.val L).symm
    match hq : z.val / L with
    | 0 =>
      have h11_add : 5 * L + z.val = 5 * L + rz := by nth_rw 1 [hdiv_eq]; rw [hq]; simp
      have h5_add : z.val = rz := by nth_rw 1 [hdiv_eq]; rw [hq]; simp
      have t1 : qBit (padTo W (mackeyOutCode D m)) (5 * L + rz) = (D.irrFields m.1.1.2.1 0).testBit rz := by
        simpa [mackeyFields] using qBit_mackeyOutCode D h11_le m ⟨5, by decide⟩ hmodL
      have t2 : qBit (padTo W (D.outCode (mackeyReindexFun D m))) rz = (D.irrFields m.1.1.2.1 0).testBit rz := by
        simpa [outFields, mackeyReindexFun] using qBit_outCode D h5_le (mackeyReindexFun D m) ⟨0, by decide⟩ hmodL
      rw [h11_add, t1]; conv_rhs => rw [h5_add, t2]
    | 1 =>
      have h11_add : 5 * L + z.val = 6 * L + rz := by nth_rw 1 [hdiv_eq]; rw [hq]; ring
      have h5_add : z.val = L + rz := by nth_rw 1 [hdiv_eq]; rw [hq]; simp
      have t1 : qBit (padTo W (mackeyOutCode D m)) (6 * L + rz) = (D.irrFields m.1.1.2.1 1).testBit rz := by
        simpa [mackeyFields] using qBit_mackeyOutCode D h11_le m ⟨6, by decide⟩ hmodL
      have t2 : qBit (padTo W (D.outCode (mackeyReindexFun D m))) (L + rz) = (D.irrFields m.1.1.2.1 1).testBit rz := by
        simpa [Nat.one_mul, outFields, mackeyReindexFun] using qBit_outCode D h5_le (mackeyReindexFun D m) ⟨1, by decide⟩ hmodL
      rw [h11_add, t1]; conv_rhs => rw [h5_add, t2]
    | 2 =>
      have h11_add : 5 * L + z.val = 7 * L + rz := by nth_rw 1 [hdiv_eq]; rw [hq]; ring
      have h5_add : z.val = 2 * L + rz := by nth_rw 1 [hdiv_eq]; rw [hq]
      have t1 : qBit (padTo W (mackeyOutCode D m)) (7 * L + rz) = (D.irrFields m.1.1.2.1 2).testBit rz := by
        simpa [mackeyFields] using qBit_mackeyOutCode D h11_le m ⟨7, by decide⟩ hmodL
      have t2 : qBit (padTo W (D.outCode (mackeyReindexFun D m))) (2 * L + rz) = (D.irrFields m.1.1.2.1 2).testBit rz := by
        simpa [outFields, mackeyReindexFun] using qBit_outCode D h5_le (mackeyReindexFun D m) ⟨2, by decide⟩ hmodL
      rw [h11_add, t1]; conv_rhs => rw [h5_add, t2]
    | n + 3 => exfalso; rw [hq] at hzL; omega
  · rcases lt_or_ge z.val (4 * L) with hz4 | hz4
    · set j := z.val - 3 * L
      have hj : j < L := by omega
      have hz_eq : z.val = 3 * L + j := by omega
      have t2 : qBit (padTo W (D.outCode (mackeyReindexFun D m))) (3 * L + j) = (D.basIdx m.1.1.2.1 (Option.get _ m.2.1)).testBit j := by
        simpa [outFields, mackeyReindexFun] using qBit_outCode D h5_le (mackeyReindexFun D m) ⟨3, by decide⟩ hj
      rw [qBit_lt _ z.isLt, h7.1 z (fun i hi => by constructor <;> omega), ← qBit_lt q6 z.isLt, hz_eq,
        (h6.2 j hj).1, qBit_lt _ (by omega : 11 * L + j < W),
        h5.1 ⟨11 * L + j, by omega⟩ (fun i hi => by dsimp only; constructor <;> omega),
        hs34.1 ⟨11 * L + j, by omega⟩ (Or.inr (by dsimp only; omega)), ← qBit_lt q2 (by omega), hs12.2.1 j hj, t2]
    · rcases lt_or_ge z.val (5 * L) with hz5 | hz5
      · set j := z.val - 4 * L
        have hj : j < L := by omega
        have hz_eq : z.val = 4 * L + j := by omega
        have t2 : qBit (padTo W (D.outCode (mackeyReindexFun D m))) (4 * L + j) = (D.basIdx m.1.1.2.1 (Option.get _ m.2.2)).testBit j := by
          simpa [outFields, mackeyReindexFun] using qBit_outCode D h5_le (mackeyReindexFun D m) ⟨4, by decide⟩ hj
        rw [hz_eq, (h7.2 j hj).1, qBit_lt _ (by omega : 12 * L + j < W),
          h6.1 ⟨12 * L + j, by omega⟩ (fun i hi => by dsimp only; constructor <;> omega),
          h5.1 ⟨12 * L + j, by omega⟩ (fun i hi => by dsimp only; constructor <;> omega),
          hs34.1 ⟨12 * L + j, by omega⟩ (Or.inr (by dsimp only; omega)), ← qBit_lt q2 (by omega), hs12.2.2 j hj, t2]
      · rw [qBit_padTo_ge _ hz5 z.isLt]
        rcases lt_or_ge z.val (8 * L) with hz8 | hz8
        · set j := z.val - 5 * L
          have hj : j < 3 * L := by omega
          have hz_eq : z.val = 5 * L + j := by omega
          rw [qBit_lt _ z.isLt, h7.1 z (fun i hi => by constructor <;> omega),
            h6.1 z (fun i hi => by constructor <;> omega), ← qBit_lt q5 z.isLt, hz_eq,
            (h5.2 j hj).2, Nat.zero_add]
          exact hs34.2.1 j (by omega)
        · rcases lt_or_ge z.val (11 * L) with hz11 | hz11
          · rw [qBit_lt _ z.isLt, h7.1 z (fun i hi => by constructor <;> omega),
              h6.1 z (fun i hi => by constructor <;> omega),
              h5.1 z (fun i hi => by constructor <;> omega), ← qBit_lt q4 z.isLt]
            exact hs34.2.2 z.val hz8 hz11
          · rcases lt_or_ge z.val (12 * L) with hz12 | hz12
            · set j := z.val - 11 * L
              have hj : j < L := by omega
              have hz_eq : z.val = 11 * L + j := by omega
              rw [qBit_lt _ z.isLt, h7.1 z (fun i hi => by constructor <;> omega),
                ← qBit_lt q6 z.isLt, hz_eq, (h6.2 j hj).2, qBit_lt _ (by omega : 3 * L + j < W),
                h5.1 ⟨3 * L + j, by omega⟩ (fun i hi => by dsimp only; constructor <;> omega), ← qBit_lt q4 (by omega)]
              exact hs34.2.1 (3 * L + j) (by omega)
            · rcases lt_or_ge z.val (13 * L) with hz13 | hz13
              · set j := z.val - 12 * L
                have hj : j < L := by omega
                have hz_eq : z.val = 12 * L + j := by omega
                rw [hz_eq, (h7.2 j hj).2, qBit_lt _ (by omega : 4 * L + j < W),
                  h6.1 ⟨4 * L + j, by omega⟩ (fun i hi => by dsimp only; constructor <;> omega),
                  h5.1 ⟨4 * L + j, by omega⟩ (fun i hi => by dsimp only; constructor <;> omega), ← qBit_lt q4 (by omega)]
                exact hs34.2.1 (4 * L + j) (by omega)
              · rw [qBit_lt _ z.isLt, h7.1 z (fun i hi => by constructor <;> omega),
                  h6.1 z (fun i hi => by constructor <;> omega),
                  h5.1 z (fun i hi => by constructor <;> omega),
                  hs34.1 z (Or.inr (by omega)), hs12.1 z (Or.inr (by omega)),
                  ← qBit_lt q0 z.isLt]
                dsimp only [q0]
                exact qBit_padTo_ge _ (by have h29 : 2 * D.labW + 9 * D.labW = 11 * D.labW := by { ring }; omega) z.isLt

/-! ### Part 5: Polynomial-time uniform circuit builder and `solution` -/

section PolyTimeSection

lemma natBits_length_le_iff {n k : ℕ} : n.bits.length ≤ k ↔ n < 2 ^ k := by
  induction n using Nat.binaryRec generalizing k with
  | zero => simp
  | bit b n ih =>
    by_cases h0 : n = 0 ∧ b = false
    · rcases h0 with ⟨rfl, rfl⟩
      simp [Nat.bit]
    · have hne : n = 0 → b = true := fun hn => by cases hb : b <;> simp_all
      rw [Nat.bits_append_bit n b hne, List.length_cons]
      have hbv := Nat.bit_val b n
      cases k with
      | zero =>
        simp only [Nat.pow_zero]
        constructor <;> intro h <;> cases b <;> simp_all
      | succ k =>
        rw [Nat.pow_succ']
        have ihk := @ih k
        cases b <;> simp only [Bool.toNat_true, Bool.toNat_false] at hbv <;> omega

lemma bits_length_sub_one_eq_clog2 {m : ℕ} (hm : 1 ≤ m) :
    (m - 1).bits.length = Nat.clog 2 m := by
  apply Nat.le_antisymm
  · rw [natBits_length_le_iff]
    have h := (Nat.clog_le_iff_le_pow (by decide) (x := m) (y := Nat.clog 2 m)).mp le_rfl
    omega
  · rw [Nat.clog_le_iff_le_pow (by decide)]
    have h := natBits_length_le_iff.mp (le_refl (m - 1).bits.length)
    omega

lemma testBit_eq_bits_getD (n j : ℕ) : n.testBit j = n.bits[j]?.getD false := by
  induction n using Nat.binaryRec generalizing j with
  | zero => cases j <;> simp [Nat.zero_testBit]
  | bit b n ih =>
    by_cases h0 : n = 0 ∧ b = false
    · rcases h0 with ⟨rfl, rfl⟩
      cases j <;> simp [Nat.bit, Nat.zero_testBit]
    · have hne : n = 0 → b = true := fun hn => by cases hb : b <;> simp_all
      rw [Nat.bits_append_bit n b hne]
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.getD_some, Nat.testBit_zero]
        have hbv := Nat.bit_val b n
        cases b <;> simp [hbv]
      | succ k =>
        simp only [List.getElem?_cons_succ, ← ih k, Nat.testBit_succ]
        have hbv := Nat.bit_val b n
        congr 1
        cases b <;> simp only [Bool.toNat_true, Bool.toNat_false] at hbv <;> omega

lemma testBit_two_pow_sub_one {L j : ℕ} (hj : j < L) : (2 ^ L - 1).testBit j = true := by
  induction L generalizing j with
  | zero => omega
  | succ L ih =>
    have hpow : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
    have hsplit : 2 ^ (L + 1) - 1 = 2 * (2 ^ L - 1) + 1 := by
      rw [Nat.pow_succ']; omega
    cases j with
    | zero =>
      rw [hsplit, Nat.testBit_zero]
      simp [Nat.add_mod]
    | succ k =>
      rw [hsplit, Nat.testBit_succ, show (2 * (2 ^ L - 1) + 1) / 2 = 2 ^ L - 1 by omega]
      exact ih (by omega)

lemma testBit_two_pow_sub_two {L j : ℕ} (hL : 1 ≤ L) (hj : j < L) :
    (2 ^ L - 2).testBit j = !(decide (j = 0)) := by
  have hpow : 1 ≤ 2 ^ (L - 1) := Nat.one_le_pow (L - 1) 2 (by decide)
  have hsplit : 2 ^ L - 2 = 2 * (2 ^ (L - 1) - 1) := by
    conv_lhs => rw [show L = (L - 1) + 1 by omega, Nat.pow_succ']
    omega
  cases j with
  | zero =>
    rw [hsplit, Nat.testBit_zero]
    simp [Nat.mul_mod_right]
  | succ k =>
    rw [hsplit, Nat.testBit_succ, Nat.mul_div_right _ (by decide)]
    simpa using testBit_two_pow_sub_one (by omega : k < L - 1)

lemma testBit_two_pow_sub_one_sub {L M j : ℕ} (hM : M < 2 ^ L) (hj : j < L) :
    (2 ^ L - 1 - M).testBit j = !(M.testBit j) := by
  induction L generalizing M j with
  | zero => omega
  | succ L ih =>
    have hM2 : M / 2 < 2 ^ L := by rw [Nat.pow_succ'] at hM; omega
    have hpow : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
    have hsplit : 2 ^ (L + 1) - 1 - M = 2 * (2 ^ L - 1 - M / 2) + (1 - M % 2) := by
      rw [Nat.pow_succ'] at hM ⊢; omega
    cases j with
    | zero =>
      rw [hsplit, Nat.testBit_zero, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one M with hm | hm <;>
        simp [hm]
    | succ k =>
      have hdiv : (2 * (2 ^ L - 1 - M / 2) + (1 - M % 2)) / 2 = 2 ^ L - 1 - M / 2 := by omega
      rw [hsplit, Nat.testBit_succ, hdiv, Nat.testBit_succ]
      exact ih hM2 (by omega)

@[fun_prop]
lemma poly_natBits : Automatic.Poly Nat.bits :=
  ⟨BooleanLists.packProgram.recode Nat.bits (fun _ => rfl) (fun _ => rfl)⟩

@[fun_prop]
lemma poly_natBits_comp {α : Type} [Automatic.Coding α] {f : α → ℕ} (hf : Automatic.Poly f) :
    Automatic.Poly (fun x => (f x).bits) := by
  rcases hf with ⟨Pf⟩
  rcases poly_natBits with ⟨Pb⟩
  exact ⟨(Pf.comp Pb).congr _ (fun _ => rfl)⟩

@[fun_prop]
lemma poly_natBodd : Automatic.Poly Nat.bodd :=
  ⟨PolyProgram.natOdd⟩

@[fun_prop]
lemma poly_natBodd_comp {α : Type} [Automatic.Coding α] {f : α → ℕ} (hf : Automatic.Poly f) :
    Automatic.Poly (fun x => (f x).bodd) := by
  rcases hf with ⟨Pf⟩
  exact ⟨(Pf.comp PolyProgram.natOdd).congr _ (fun _ => rfl)⟩

@[fun_prop]
lemma poly_listReverse {α : Type} [Automatic.Coding α] [Inhabited α] :
    Automatic.Poly (List.reverse : List α → List α) :=
  ⟨PolyProgram.listReverse Automatic.enc default⟩

@[fun_prop]
lemma poly_listReverse_comp {α β : Type} [Automatic.Coding α] [Automatic.Coding β] [Inhabited β]
    {l : α → List β} (hl : Automatic.Poly l) :
    Automatic.Poly (fun x => (l x).reverse) := by
  rcases hl with ⟨Pl⟩
  exact ⟨(Pl.comp (PolyProgram.listReverse Automatic.enc default)).congr _ (fun _ => rfl)⟩

@[fun_prop]
lemma poly_list_indices_comp {α β : Type} [Automatic.Coding α] [Automatic.Coding β] [Inhabited β]
    {l : α → List β} (hl : Automatic.Poly l) :
    Automatic.Poly (fun x => List.range (l x).length) := by
  rcases hl with ⟨Pl⟩
  rcases (Automatic.Poly.list_indices : Automatic.Poly fun xs : List β => List.range xs.length) with ⟨Pi⟩
  exact ⟨(Pl.comp Pi).congr _ (fun _ => rfl)⟩

def decodeBits (bs : List Bool) : ℕ :=
  bs.reverse.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0

lemma decodeBits_bits (n : ℕ) : decodeBits n.bits = n := by
  induction n using Nat.binaryRec with
  | zero => rfl
  | bit b n ih =>
    by_cases h0 : n = 0 ∧ b = false
    · rcases h0 with ⟨rfl, rfl⟩; simp [Nat.bit, decodeBits]
    · have hne : n = 0 → b = true := fun hn => by cases hb : b <;> simp_all
      simp only [decodeBits, Nat.bits_append_bit n b hne, List.reverse_cons, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
      change 2 * decodeBits n.bits + (if b then 1 else 0) = Nat.bit b n
      rw [ih, Nat.bit_val]
      cases b <;> simp

lemma natBits_mul_length_le (x y : ℕ) :
    (x * y).bits.length ≤ x.bits.length + y.bits.length := by
  rw [natBits_length_le_iff, Nat.pow_add]
  have hx := natBits_length_le_iff.mp (le_refl x.bits.length)
  have hy := natBits_length_le_iff.mp (le_refl y.bits.length)
  exact Nat.mul_lt_mul_of_lt_of_lt hx hy

lemma encodeList_bits_sum_le (ps : List ℕ) :
    (ps.map (fun x => x.bits.length)).sum ≤ (encodeList Nat.bits ps).length := by
  induction ps with
  | nil => simp [EncodedList.nil]
  | cons a ps ih =>
    simp only [List.map_cons, List.sum_cons, EncodedList.cons_length]
    omega

lemma encodePair_length_eq {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (x : α) (y : β) :
    (encodePair ea eb (x, y)).length = 2 * (ea x).length + 1 + (eb y).length := by
  simp [encodePair, quote_length]

@[fun_prop]
lemma poly_decodeBits : Automatic.Poly decodeBits := by
  have hop : Automatic.Poly (fun p : ℕ × Bool => 2 * p.1 + if p.2 then 1 else 0) := by fun_prop
  rcases hop with ⟨Pop⟩
  have Pop' : PolyProgram (encodePair Nat.bits encodeBool) Nat.bits
      (fun p : ℕ × Bool => 2 * p.1 + if p.2 then 1 else 0) := Pop
  have hfold : PolyProgram (encodePair (encodeList encodeBool) Nat.bits) Nat.bits
      (fun x : List Bool × ℕ => List.foldl (fun acc b => 2 * acc + if b then 1 else 0) x.2 x.1) := by
    refine PolyProgram.listFold Pop' false Polynomial.X ?_
    intro as b pre suf hsplit
    have hpre_bound : ∀ (pre : List Bool) (b : ℕ),
        (List.foldl (fun acc (a : Bool) => 2 * acc + if a then 1 else 0) b pre).bits.length ≤
          b.bits.length + pre.length := by
      intro p0 b0
      induction p0 generalizing b0 with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.foldl_cons, List.length_cons]
        have hstep : (2 * b0 + if hd then 1 else 0).bits.length ≤ b0.bits.length + 1 := by
          rw [natBits_length_le_iff, Nat.pow_succ']
          have hb0 := natBits_length_le_iff.mp (le_refl b0.bits.length)
          cases hd <;> simp <;> omega
        exact (ih _).trans (by omega)
    have h1 := hpre_bound pre b
    have hlen_pre : pre.length ≤ as.length := by rw [hsplit]; simp
    have hlen_as : as.length ≤ (encodeList encodeBool as).length := EncodedList.length_le encodeBool as
    have hp := encodePair_length_eq (encodeList encodeBool) Nat.bits as b
    simp only [Polynomial.eval_X]
    omega
  have hprepA : Automatic.Poly (fun bs : List Bool => (bs.reverse, (0 : ℕ))) := by fun_prop
  rcases hprepA with ⟨Pprep⟩
  exact ⟨(Pprep.comp hfold).congr _ (fun _ => rfl)⟩

@[fun_prop]
lemma poly_decodeBits_comp {α : Type} [Automatic.Coding α] {bs : α → List Bool} (hbs : Automatic.Poly bs) :
    Automatic.Poly (fun x => decodeBits (bs x)) := by
  rcases hbs with ⟨Pbs⟩
  rcases poly_decodeBits with ⟨Pd⟩
  exact ⟨(Pbs.comp Pd).congr _ (fun _ => rfl)⟩

def prodList (as : List ℕ) : ℕ := as.foldl (· * ·) 1

@[fun_prop]
lemma poly_prodList : Automatic.Poly prodList := by
  have hop : Automatic.Poly (fun p : ℕ × ℕ => p.1 * p.2) := by fun_prop
  rcases hop with ⟨Pop⟩
  have Pop' : PolyProgram (encodePair Nat.bits Nat.bits) Nat.bits (fun p : ℕ × ℕ => p.1 * p.2) := Pop
  have hfold : PolyProgram (encodePair (encodeList Nat.bits) Nat.bits) Nat.bits
      (fun x : List ℕ × ℕ => List.foldl (· * ·) x.2 x.1) := by
    refine PolyProgram.listFold Pop' 0 Polynomial.X ?_
    intro as b pre suf hsplit
    have hpre_bound : ∀ (pre : List ℕ) (b : ℕ),
        (List.foldl (· * ·) b pre).bits.length ≤
          b.bits.length + (pre.map (fun x => x.bits.length)).sum := by
      intro p0 b0
      induction p0 generalizing b0 with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        exact (ih (b0 * hd)).trans (by have := natBits_mul_length_le b0 hd; omega)
    have h1 := hpre_bound pre b
    have hsum : (pre.map (fun x => x.bits.length)).sum ≤ (encodeList Nat.bits as).length := by
      have ha : encodeList Nat.bits as = encodeList Nat.bits pre ++ encodeList Nat.bits suf := by
        rw [hsplit, EncodedList.append]
      have hle : (encodeList Nat.bits pre).length ≤ (encodeList Nat.bits as).length := by
        rw [ha, List.length_append]; omega
      exact (encodeList_bits_sum_le pre).trans hle
    have hp := encodePair_length_eq (encodeList Nat.bits) Nat.bits as b
    simp only [Polynomial.eval_X]
    omega
  have hprepA : Automatic.Poly (fun as : List ℕ => (as, (1 : ℕ))) := by fun_prop
  rcases hprepA with ⟨Pprep⟩
  exact ⟨(Pprep.comp hfold).congr _ (fun _ => rfl)⟩

@[fun_prop]
lemma poly_prodList_comp {α : Type} [Automatic.Coding α] {as : α → List ℕ} (has : Automatic.Poly as) :
    Automatic.Poly (fun x => prodList (as x)) := by
  rcases has with ⟨Pas⟩
  rcases poly_prodList with ⟨Pp⟩
  exact ⟨(Pas.comp Pp).congr _ (fun _ => rfl)⟩

lemma prodList_replicate (n p : ℕ) : prodList (List.replicate n p) = p ^ n := by
  unfold prodList
  have h : ∀ (acc : ℕ), (List.replicate n p).foldl (· * ·) acc = acc * p ^ n := by
    intro acc
    induction n generalizing acc with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ, List.foldl_cons, ih, pow_succ', mul_assoc]
  simpa using h 1

lemma encBin_length (m : ℕ) : (encBin m).length = 2 * m.bits.length + 2 := by
  simp only [encBin, List.length_append, List.length_cons, List.length_nil, List.length_flatMap]
  induction m.bits with
  | nil => simp
  | cons b tl ih => simp; omega

lemma bodd_two_mul (k : ℕ) : Nat.bodd (2 * k) = false := by
  simp [Nat.bodd_mul]

lemma bodd_two_mul_add_one (k : ℕ) : Nat.bodd (2 * k + 1) = true := by
  rw [Nat.bodd_add, bodd_two_mul]; rfl

lemma flatMap_pair_length (bs : List Bool) :
    (bs.flatMap (fun β => [true, β])).length = 2 * bs.length := by
  induction bs with
  | nil => simp
  | cons b tl ih => simp [List.flatMap_cons, ih]; omega

lemma flatMap_pair_getElem?_even (bs : List Bool) (j : ℕ) (hj : j < bs.length) :
    (bs.flatMap (fun β => [true, β]))[2 * j]? = some true := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons b tl ih =>
    cases j with
    | zero => simp [List.flatMap_cons]
    | succ j =>
      have hj' : j < tl.length := Nat.lt_of_succ_lt_succ hj
      simp only [List.flatMap_cons, List.cons_append, Nat.mul_succ, List.getElem?_cons_succ]
      exact ih j hj'

lemma flatMap_pair_getElem?_odd (bs : List Bool) (j : ℕ) (hj : j < bs.length) :
    (bs.flatMap (fun β => [true, β]))[2 * j + 1]? = some bs[j] := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons b tl ih =>
    cases j with
    | zero => simp [List.flatMap_cons]
    | succ j =>
      have hj' : j < tl.length := Nat.lt_of_succ_lt_succ hj
      simp only [List.flatMap_cons, List.cons_append, Nat.mul_succ, List.getElem?_cons_succ]
      exact ih j hj'

def binEndAfter (xs : List Bool) (start : ℕ) : ℕ :=
  ((List.range xs.length).filter (fun i => decide (start ≤ i) && !Nat.bodd i && !xs[i]?.getD false)).head?.getD 0

@[fun_prop]
lemma poly_binEndAfter_pair : Automatic.Poly (fun p : List Bool × ℕ => binEndAfter p.1 p.2) := by
  unfold binEndAfter
  fun_prop

@[fun_prop]
lemma poly_binEndAfter_comp {α : Type} [Automatic.Coding α] {xs : α → List Bool} {s : α → ℕ}
    (hxs : Automatic.Poly xs) (hs : Automatic.Poly s) :
    Automatic.Poly (fun x => binEndAfter (xs x) (s x)) := by
  rcases hxs with ⟨Pxs⟩; rcases hs with ⟨Ps⟩
  rcases poly_binEndAfter_pair with ⟨Pb⟩
  exact ⟨((Pxs.fanout Ps).comp Pb).congr _ (fun _ => rfl)⟩

def parseBinFrom (xs : List Bool) (start : ℕ) : ℕ :=
  decodeBits
    (((List.range xs.length).filter
      (fun i => decide (start ≤ i) && decide (i < binEndAfter xs start) && Nat.bodd i)).map
      (fun i => xs[i]?.getD false))

@[fun_prop]
lemma poly_parseBinFrom_pair : Automatic.Poly (fun p : List Bool × ℕ => parseBinFrom p.1 p.2) := by
  unfold parseBinFrom
  fun_prop

@[fun_prop]
lemma poly_parseBinFrom_comp {α : Type} [Automatic.Coding α] {xs : α → List Bool} {s : α → ℕ}
    (hxs : Automatic.Poly xs) (hs : Automatic.Poly s) :
    Automatic.Poly (fun x => parseBinFrom (xs x) (s x)) := by
  rcases hxs with ⟨Pxs⟩; rcases hs with ⟨Ps⟩
  rcases poly_parseBinFrom_pair with ⟨Pp⟩
  exact ⟨((Pxs.fanout Ps).comp Pp).congr _ (fun _ => rfl)⟩

lemma head_eq_of_pairwise_le {l : List ℕ} (hp : l.Pairwise (· ≤ ·)) {e : ℕ} (he : e ∈ l)
    (hmin : ∀ x ∈ l, e ≤ x) : l.head?.getD 0 = e := by
  cases l with
  | nil => simp at he
  | cons a tl =>
    simp only [Option.getD_some, List.head?_cons]
    simp only [List.mem_cons] at he
    rcases he with rfl | hetl
    · rfl
    · have ha_le_e : a ≤ e := (List.pairwise_cons.mp hp).1 e hetl
      have he_le_a : e ≤ a := hmin a List.mem_cons_self
      omega

lemma range_pairwise_lt (n : ℕ) : (List.range n).Pairwise (· < ·) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.pairwise_append]
    exact ⟨ih, List.pairwise_singleton _ _, fun a ha b hb => by
      simp only [List.mem_range, List.mem_singleton] at ha hb; omega⟩

lemma binEndAfter_eq (pre : List Bool) (m : ℕ) (suf : List Bool)
    (heven : ∃ s, pre.length = 2 * s) :
    binEndAfter (pre ++ encBin m ++ suf) pre.length = pre.length + 2 * m.bits.length := by
  rcases heven with ⟨s, hs⟩
  set xs := pre ++ encBin m ++ suf
  set start := pre.length
  set e := start + 2 * m.bits.length
  set l := (List.range xs.length).filter (fun i => decide (start ≤ i) && !Nat.bodd i && !xs[i]?.getD false)
  have hxs_len : e + 1 < xs.length := by
    simp [xs, e, start, List.length_append, encBin_length]; omega
  have hxs_e : xs[e]? = some false := by
    have h1 : xs = pre ++ (encBin m ++ suf) := by simp [xs, List.append_assoc]
    rw [h1, List.getElem?_append_right (by omega : pre.length ≤ e)]
    simp only [e, start, Nat.add_sub_cancel_left, encBin, List.append_assoc]
    rw [List.getElem?_append_right (by rw [flatMap_pair_length]), flatMap_pair_length]
    simp
  have he_even : Nat.bodd e = false := by
    rw [show e = 2 * (s + m.bits.length) by omega, bodd_two_mul]
  have he_mem : e ∈ l := by
    simp only [l, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
    exact ⟨by omega, ⟨⟨by omega, he_even⟩, by simp [hxs_e]⟩⟩
  have hmin : ∀ i ∈ l, e ≤ i := by
    intro i hi
    simp only [l, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hi
    rcases hi with ⟨hilt, ⟨⟨hsi, hbodd⟩, hxfalse⟩⟩
    by_contra hlt
    have hie : i < e := by omega
    have hidx_even : ∃ j, i = start + 2 * j ∧ j < m.bits.length := by
      have hmod : i % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one i with h | h
        · exact h
        · exfalso
          have hi_eq : i = 2 * (i / 2) + 1 := by omega
          rw [hi_eq, bodd_two_mul_add_one] at hbodd
          cases hbodd
      refine ⟨(i - start) / 2, by omega, by omega⟩
    rcases hidx_even with ⟨j, rfl, hj⟩
    have h1 : xs = pre ++ (encBin m ++ suf) := by simp [xs, List.append_assoc]
    have hxs_i : xs[start + 2 * j]? = some true := by
      rw [h1, List.getElem?_append_right (by omega : pre.length ≤ start + 2 * j)]
      simp only [start, Nat.add_sub_cancel_left, encBin, List.append_assoc]
      rw [List.getElem?_append_left (by rw [flatMap_pair_length]; omega)]
      exact flatMap_pair_getElem?_even m.bits j hj
    simp [hxs_i] at hxfalse
  have hpw : l.Pairwise (· ≤ ·) :=
    ((range_pairwise_lt xs.length).filter _).imp (fun h => le_of_lt h)
  exact head_eq_of_pairwise_le hpw he_mem hmin

lemma filter_range_odd_between_exact (s L : ℕ) :
    ((List.range (2 * s + 2 * L)).filter (fun i => decide (2 * s ≤ i) && Nat.bodd i)) =
      (List.range L).map (fun j => 2 * s + 2 * j + 1) := by
  induction L with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, List.range_zero, List.map_nil, List.filter_eq_nil_iff]
    intro i hi
    rw [List.mem_range] at hi
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨h1, _⟩
    omega
  | succ L ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, Nat.add_succ, Nat.add_succ, List.range_succ, List.range_succ]
    simp only [List.filter_append, List.filter_cons, List.filter_nil, List.range_succ, List.map_append,
      List.map_singleton]
    have h1 : (decide (2 * s ≤ 2 * s + 2 * L) && Nat.bodd (2 * s + 2 * L)) = false := by
      rw [show 2 * s + 2 * L = 2 * (s + L) by omega, bodd_two_mul]; simp
    have h2 : (decide (2 * s ≤ 2 * s + 2 * L + 1) && Nat.bodd (2 * s + 2 * L + 1)) = true := by
      have hge : decide (2 * s ≤ 2 * s + 2 * L + 1) = true := decide_eq_true (by omega)
      rw [hge, show 2 * s + 2 * L + 1 = 2 * (s + L) + 1 by omega, bodd_two_mul_add_one]; rfl
    rw [h1, h2, ih]
    simp

lemma filter_range_odd_between (N s L : ℕ) (hN : 2 * s + 2 * L ≤ N) :
    ((List.range N).filter (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * L) && Nat.bodd i)) =
      (List.range L).map (fun j => 2 * s + 2 * j + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
  induction d with
  | zero =>
    simp only [Nat.add_zero]
    rw [← filter_range_odd_between_exact s L]
    apply List.filter_congr
    intro i hi
    rw [List.mem_range] at hi
    simp [hi]
  | succ d ih =>
    rw [← Nat.add_assoc, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
    have hnot : ¬ (2 * s + 2 * L + d < 2 * s + 2 * L) := by omega
    simp only [decide_eq_false hnot, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      List.append_nil]
    exact ih (by omega)

lemma parseBinFrom_eq (pre : List Bool) (m : ℕ) (suf : List Bool)
    (heven : ∃ s, pre.length = 2 * s) :
    parseBinFrom (pre ++ encBin m ++ suf) pre.length = m := by
  rcases heven with ⟨s, hs⟩
  rw [parseBinFrom, binEndAfter_eq pre m suf ⟨s, hs⟩, hs]
  have hN : 2 * s + 2 * m.bits.length ≤ (pre ++ encBin m ++ suf).length := by
    simp only [List.length_append, hs, encBin_length]; omega
  rw [filter_range_odd_between _ s m.bits.length hN]
  have hmap : ((List.range m.bits.length).map (fun j => 2 * s + 2 * j + 1)).map
      (fun i => (pre ++ encBin m ++ suf)[i]?.getD false) = m.bits := by
    rw [List.map_map]
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.getElem_map, List.getElem_range, Function.comp_def]
      have h1 : pre ++ encBin m ++ suf = pre ++ (encBin m ++ suf) := by simp [List.append_assoc]
      rw [h1, List.getElem?_append_right (by omega : pre.length ≤ 2 * s + 2 * j + 1), hs]
      rw [show 2 * s + 2 * j + 1 - 2 * s = 2 * j + 1 by omega]
      simp only [encBin, List.append_assoc]
      rw [List.getElem?_append_left (by rw [flatMap_pair_length]; omega)]
      rw [flatMap_pair_getElem?_odd m.bits j hj2]
      rfl
  rw [hmap, decodeBits_bits]

lemma filter_range_lt_eq {N n : ℕ} (hn : n ≤ N) :
    (List.range N).filter (fun i => decide (i < n)) = List.range n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero =>
    simp only [Nat.add_zero]
    have h : (List.range n).filter (fun i => decide (i < n)) = (List.range n).filter (fun _ => true) :=
      List.filter_congr (fun i hi => by rw [List.mem_range] at hi; simp [hi])
    rw [h, List.filter_true]
  | succ d ih =>
    rw [← Nat.add_assoc, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
    have hnot : ¬ (n + d < n) := by omega
    simp only [decide_eq_false hnot, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    exact ih (by omega)

def pRaw (xs : List Bool) : ℕ := parseBinFrom xs 0
def pEndRaw (xs : List Bool) : ℕ := binEndAfter xs 0
def rRaw (xs : List Bool) : ℕ := parseBinFrom xs (pEndRaw xs + 2)
def qRaw (xs : List Bool) : ℕ :=
  prodList (((List.range xs.length).filter (fun i => decide (i < rRaw xs))).map (fun _ => pRaw xs))
def labWRaw (xs : List Bool) : ℕ := (qRaw xs * qRaw xs - 1).bits.length
def mRaw (xs : List Bool) : ℕ := qRaw xs - 1
def mackeyWRaw (xs : List Bool) : ℕ :=
  labWRaw xs * labWRaw xs + 30 * labWRaw xs + 18

@[fun_prop] lemma poly_pRaw : Automatic.Poly pRaw := by unfold pRaw; fun_prop
@[fun_prop] lemma poly_pEndRaw : Automatic.Poly pEndRaw := by unfold pEndRaw; fun_prop
@[fun_prop] lemma poly_rRaw : Automatic.Poly rRaw := by unfold rRaw; fun_prop
@[fun_prop] lemma poly_qRaw : Automatic.Poly qRaw := by unfold qRaw; fun_prop
@[fun_prop] lemma poly_labWRaw : Automatic.Poly labWRaw := by unfold labWRaw; fun_prop
@[fun_prop] lemma poly_mRaw : Automatic.Poly mRaw := by unfold mRaw; fun_prop
@[fun_prop] lemma poly_mackeyWRaw : Automatic.Poly mackeyWRaw := by unfold mackeyWRaw; fun_prop

lemma flatMap_encBin_length_ge (l : List ℕ) (f : ℕ → ℕ) :
    2 * l.length ≤ (l.flatMap (fun j => encBin (f j))).length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, encBin_length]
    omega

lemma encData_eq_encBin_p_r (D : FieldData) :
    ∃ suf : List Bool, D.encData = encBin D.p ++ encBin D.r ++ suf := by
  unfold FieldData.encData
  simp only [List.append_assoc]
  exact ⟨_, rfl⟩

lemma encData_length_ge_r (D : FieldData) : D.r ≤ D.encData.length := by
  unfold FieldData.encData
  have h1 := flatMap_encBin_length_ge (List.range (D.r + 1)) (fun j => (D.f.coeff j).val)
  simp only [List.length_range] at h1
  simp only [List.length_append]
  omega

lemma encData_length_ge_p_bits (D : FieldData) : D.p.bits.length ≤ D.encData.length := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  rw [hsuf, List.length_append, List.length_append, encBin_length]
  omega

lemma pRaw_encData (D : FieldData) (k : ℕ) : pRaw (D.encData ++ encNat k) = D.p := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  unfold pRaw
  have h : D.encData ++ encNat k = [] ++ encBin D.p ++ (encBin D.r ++ suf ++ encNat k) := by
    rw [hsuf]; simp [List.append_assoc]
  rw [h]
  exact parseBinFrom_eq [] D.p (encBin D.r ++ suf ++ encNat k) ⟨0, rfl⟩

lemma pEndRaw_encData (D : FieldData) (k : ℕ) :
    pEndRaw (D.encData ++ encNat k) = 2 * D.p.bits.length := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  unfold pEndRaw
  have h : D.encData ++ encNat k = [] ++ encBin D.p ++ (encBin D.r ++ suf ++ encNat k) := by
    rw [hsuf]; simp [List.append_assoc]
  rw [h]
  simpa using binEndAfter_eq [] D.p (encBin D.r ++ suf ++ encNat k) ⟨0, rfl⟩

lemma rRaw_encData (D : FieldData) (k : ℕ) : rRaw (D.encData ++ encNat k) = D.r := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  unfold rRaw
  rw [pEndRaw_encData D k]
  have hpre : (encBin D.p).length = 2 * D.p.bits.length + 2 := encBin_length D.p
  have h : D.encData ++ encNat k = encBin D.p ++ encBin D.r ++ (suf ++ encNat k) := by
    rw [hsuf]; simp [List.append_assoc]
  rw [h, ← hpre]
  exact parseBinFrom_eq (encBin D.p) D.r (suf ++ encNat k) ⟨D.p.bits.length + 1, by rw [hpre]; omega⟩

lemma qRaw_encData (D : FieldData) (k : ℕ) : qRaw (D.encData ++ encNat k) = D.q := by
  unfold qRaw
  rw [rRaw_encData, pRaw_encData]
  have hr : D.r ≤ (D.encData ++ encNat k).length := (encData_length_ge_r D).trans (by simp)
  rw [filter_range_lt_eq hr]
  have hrep : (List.range D.r).map (fun _ => D.p) = List.replicate D.r D.p := by
    apply List.ext_getElem <;> simp
  rw [hrep, prodList_replicate]
  rfl

lemma labWRaw_encData (D : FieldData) (k : ℕ) : labWRaw (D.encData ++ encNat k) = D.labW := by
  unfold labWRaw FieldData.labW
  rw [qRaw_encData, ← sq]
  have hq : 1 ≤ D.q ^ 2 := Nat.one_le_pow 2 D.q (by have := D.one_lt_q; omega)
  exact bits_length_sub_one_eq_clog2 hq

lemma mRaw_encData (D : FieldData) (k : ℕ) : mRaw (D.encData ++ encNat k) = D.q - 1 := by
  unfold mRaw; rw [qRaw_encData]

lemma mackeyWRaw_encData (D : FieldData) (k : ℕ) :
    mackeyWRaw (D.encData ++ encNat k) = mackeyReindexW D := by
  unfold mackeyWRaw mackeyReindexW; rw [labWRaw_encData]

def toRawInstr {m : ℕ} : Instr m → ℕ × ℕ × ℕ
  | .h i => (0, i.val, 0)
  | .s i => (1, i.val, 0)
  | .t i => (2, i.val, 0)
  | .x i => (3, i.val, 0)
  | .cnot i j _ => (4, i.val, j.val)

def rawCcx3 : List (ℕ × ℕ × ℕ) := ccx3.map toRawInstr

def rawCcx (a b c : ℕ) : List (ℕ × ℕ × ℕ) :=
  rawCcx3.map (fun g =>
    (g.1,
     if g.2.1 = 0 then a else if g.2.1 = 1 then b else c,
     if g.1 = 4 then (if g.2.2 = 0 then a else if g.2.2 = 1 then b else c) else 0))

@[fun_prop]
lemma poly_rawCcx_pair : Automatic.Poly (fun p : ℕ × ℕ × ℕ => rawCcx p.1 p.2.1 p.2.2) := by
  unfold rawCcx; fun_prop

@[fun_prop]
lemma poly_rawCcx_comp {α : Type} [Automatic.Coding α] {a b c : α → ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) (hc : Automatic.Poly c) :
    Automatic.Poly (fun x => rawCcx (a x) (b x) (c x)) := by
  rcases ha with ⟨Pa⟩; rcases hb with ⟨Pb⟩; rcases hc with ⟨Pc⟩
  rcases poly_rawCcx_pair with ⟨Pr⟩
  exact ⟨((Pa.fanout (Pb.fanout Pc)).comp Pr).congr _ (fun _ => rfl)⟩

def toRawRev {n : ℕ} : RevGate n → ℕ × ℕ × ℕ × ℕ
  | .x i => (0, i.val, 0, 0)
  | .cnot i j _ => (1, i.val, j.val, 0)
  | .ccx i j k _ _ _ => (2, i.val, j.val, k.val)

def compileRawRevGate (g : ℕ × ℕ × ℕ × ℕ) : List (ℕ × ℕ × ℕ) :=
  if g.1 = 0 then [(3, g.2.1, 0)]
  else if g.1 = 1 then [(4, g.2.1, g.2.2.1)]
  else rawCcx g.2.1 g.2.2.1 g.2.2.2

@[fun_prop]
lemma poly_compileRawRevGate : Automatic.Poly compileRawRevGate := by
  unfold compileRawRevGate; fun_prop

def compileRawRev (gs : List (ℕ × ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  gs.flatMap compileRawRevGate

@[fun_prop]
lemma poly_compileRawRev : Automatic.Poly compileRawRev := by
  unfold compileRawRev; fun_prop

@[fun_prop]
lemma poly_compileRawRev_comp {α : Type} [Automatic.Coding α] {gs : α → List (ℕ × ℕ × ℕ × ℕ)}
    (hgs : Automatic.Poly gs) : Automatic.Poly (fun x => compileRawRev (gs x)) := by
  rcases hgs with ⟨Pgs⟩; rcases poly_compileRawRev with ⟨Pc⟩
  exact ⟨(Pgs.comp Pc).congr _ (fun _ => rfl)⟩

lemma mapCirc_toRawInstr {n : ℕ} (e : Fin 3 ↪ Fin n) (c : List (Instr 3)) :
    (mapCirc e c).map toRawInstr =
      (c.map toRawInstr).map (fun g =>
        (g.1,
         if g.2.1 = 0 then (e 0).val else if g.2.1 = 1 then (e 1).val else (e 2).val,
         if g.1 = 4 then (if g.2.2 = 0 then (e 0).val else if g.2.2 = 1 then (e 1).val else (e 2).val) else 0)) := by
  induction c with
  | nil => rfl
  | cons g gs ih =>
    change toRawInstr (mapInstr e g) :: (mapCirc e gs).map toRawInstr = _ :: _
    rw [ih]
    congr 1
    cases g with
    | h i => fin_cases i <;> rfl
    | s i => fin_cases i <;> rfl
    | t i => fin_cases i <;> rfl
    | x i => fin_cases i <;> rfl
    | cnot i j _ => fin_cases i <;> fin_cases j <;> rfl

lemma compileRev_toRawInstr {n : ℕ} (gs : List (RevGate n)) :
    (compileRev gs).map toRawInstr = compileRawRev (gs.map toRawRev) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.map_cons]
    change (g.compile ++ compileRev gs).map toRawInstr = compileRawRevGate (toRawRev g) ++ compileRawRev (gs.map toRawRev)
    rw [List.map_append, ← ih]
    congr 1
    cases g with
    | x i => rfl
    | cnot i j hij => rfl
    | ccx i j k hij hik hjk =>
      simp only [RevGate.compile, toRawRev, compileRawRevGate, mapCirc_toRawInstr, rawCcx, rawCcx3,
        wire3_0, wire3_1, wire3_2, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]

def fuelVec (xs : List Bool) : List ℕ :=
  let b := true :: true :: xs
  let s512 := (List.range 32).flatMap (fun _ => List.range 16)
  b.flatMap (fun _ => b.flatMap (fun _ => b.flatMap (fun _ => b.flatMap (fun _ =>
    s512.flatMap (fun _ => s512)))))

def fuelIdx (xs : List Bool) : List ℕ := List.range (fuelVec xs).length
def rangeFuel (fuel : List ℕ) (n : ℕ) : List ℕ := fuel.filter (fun i => decide (i < n))
def encNatFuel (fuel : List ℕ) (n : ℕ) : List Bool := ((rangeFuel fuel n).map (fun _ => true)) ++ [false]

def encRawInstrFuel (fuel : List ℕ) (g : ℕ × ℕ × ℕ) : List Bool :=
  if g.1 = 4 then encNatFuel fuel g.1 ++ encNatFuel fuel g.2.1 ++ encNatFuel fuel g.2.2
  else encNatFuel fuel g.1 ++ encNatFuel fuel g.2.1

def encRawLayerFuel (fuel : List ℕ) (gs : List (ℕ × ℕ × ℕ)) : List Bool :=
  encNatFuel fuel gs.length ++ gs.flatMap (encRawInstrFuel fuel)

@[fun_prop] lemma poly_fuelIdx : Automatic.Poly fuelIdx := by unfold fuelIdx fuelVec; fun_prop
@[fun_prop] lemma poly_rangeFuel : Automatic.Poly (fun p : List ℕ × ℕ => rangeFuel p.1 p.2) := by
  unfold rangeFuel; fun_prop
@[fun_prop] lemma poly_rangeFuel_comp {α : Type} [Automatic.Coding α] {fuel : α → List ℕ} {n : α → ℕ}
    (hf : Automatic.Poly fuel) (hn : Automatic.Poly n) :
    Automatic.Poly (fun x => rangeFuel (fuel x) (n x)) := by
  rcases hf with ⟨Pf⟩; rcases hn with ⟨Pn⟩; rcases poly_rangeFuel with ⟨Pr⟩
  exact ⟨((Pf.fanout Pn).comp Pr).congr _ (fun _ => rfl)⟩
@[fun_prop] lemma poly_encNatFuel : Automatic.Poly (fun p : List ℕ × ℕ => encNatFuel p.1 p.2) := by
  unfold encNatFuel; fun_prop
@[fun_prop] lemma poly_encNatFuel_comp {α : Type} [Automatic.Coding α] {fuel : α → List ℕ} {n : α → ℕ}
    (hf : Automatic.Poly fuel) (hn : Automatic.Poly n) :
    Automatic.Poly (fun x => encNatFuel (fuel x) (n x)) := by
  rcases hf with ⟨Pf⟩; rcases hn with ⟨Pn⟩; rcases poly_encNatFuel with ⟨Pe⟩
  exact ⟨((Pf.fanout Pn).comp Pe).congr _ (fun _ => rfl)⟩
@[fun_prop] lemma poly_encRawInstrFuel :
    Automatic.Poly (fun p : List ℕ × (ℕ × ℕ × ℕ) => encRawInstrFuel p.1 p.2) := by
  unfold encRawInstrFuel; fun_prop
@[fun_prop] lemma poly_encRawLayerFuel :
    Automatic.Poly (fun p : List ℕ × List (ℕ × ℕ × ℕ) => encRawLayerFuel p.1 p.2) := by
  unfold encRawLayerFuel; fun_prop
@[fun_prop] lemma poly_encRawLayerFuel_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {gs : α → List (ℕ × ℕ × ℕ)}
    (hf : Automatic.Poly fuel) (hg : Automatic.Poly gs) :
    Automatic.Poly (fun x => encRawLayerFuel (fuel x) (gs x)) := by
  rcases hf with ⟨Pf⟩; rcases hg with ⟨Pg⟩; rcases poly_encRawLayerFuel with ⟨Pe⟩
  exact ⟨((Pf.fanout Pg).comp Pe).congr _ (fun _ => rfl)⟩

lemma fuelVec_length (xs : List Bool) :
    (fuelVec xs).length = 262144 * (xs.length + 2) ^ 4 := by
  unfold fuelVec
  have hflat : ∀ {α β : Type} (l : List α) (f : α → List β) (k : ℕ),
      (∀ a ∈ l, (f a).length = k) → (l.flatMap f).length = l.length * k := by
    intro α β l f k hk
    induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        hk a List.mem_cons_self, ih (fun b hb => hk b (List.mem_cons_of_mem _ hb))]
      ring
  have hs512 : ((List.range 32).flatMap (fun _ => List.range 16)).length = 512 := by
    rw [hflat _ _ 16 (fun _ _ => by simp)]; simp
  have hs262 : (((List.range 32).flatMap (fun _ => List.range 16)).flatMap
      (fun _ => (List.range 32).flatMap (fun _ => List.range 16))).length = 262144 := by
    rw [hflat _ _ 512 (fun _ _ => hs512), hs512]
  rw [hflat _ _ (262144 * (xs.length + 2) ^ 3)]
  · simp; ring
  · intro _ _
    rw [hflat _ _ (262144 * (xs.length + 2) ^ 2)]
    · simp; ring
    · intro _ _
      rw [hflat _ _ (262144 * (xs.length + 2))]
      · simp; ring
      · intro _ _
        rw [hflat _ _ 262144 (fun _ _ => hs262)]
        simp; ring

lemma encNatFuel_eq {F n : ℕ} (hn : n ≤ F) :
    encNatFuel (List.range F) n = encNat n := by
  unfold encNatFuel rangeFuel encNat
  rw [filter_range_lt_eq hn]
  have hrep : (List.range n).map (fun _ => true) = List.replicate n true := by
    apply List.ext_getElem <;> simp
  rw [hrep]

lemma encRawInstrFuel_eq {F m : ℕ} (h4 : 4 ≤ F) (hm : m ≤ F) (g : Instr m) :
    encRawInstrFuel (List.range F) (toRawInstr g) = encInstr g := by
  cases g with
  | h i =>
    simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq (by omega : 0 ≤ F),
      encNatFuel_eq (by omega : i.val ≤ F)]
  | s i =>
    simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq (by omega : 1 ≤ F),
      encNatFuel_eq (by omega : i.val ≤ F)]
  | t i =>
    simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq (by omega : 2 ≤ F),
      encNatFuel_eq (by omega : i.val ≤ F)]
  | x i =>
    simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq (by omega : 3 ≤ F),
      encNatFuel_eq (by omega : i.val ≤ F)]
  | cnot i j _ =>
    simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq h4,
      encNatFuel_eq (by omega : i.val ≤ F), encNatFuel_eq (by omega : j.val ≤ F)]

lemma encRawLayerFuel_eq {F m : ℕ} (h4 : 4 ≤ F) (hm : m ≤ F) (c : List (Instr m)) (hc : c.length ≤ F) :
    encRawLayerFuel (List.range F) (c.map toRawInstr) = encLayer c := by
  unfold encRawLayerFuel encLayer encStr
  simp only [List.length_map]
  rw [encNatFuel_eq hc, List.flatMap_map]
  congr 1
  induction c with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.flatMap_cons, List.map_cons, List.flatten_cons, encRawInstrFuel_eq h4 hm g,
      ih (by simp at hc; omega)]

-- Raw reversible gate combinators
def rawSafeX (W a : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  if a < W then [(0, a, 0, 0)] else []

@[fun_prop] lemma poly_rawSafeX_pair : Automatic.Poly (fun p : ℕ × ℕ => rawSafeX p.1 p.2) := by
  unfold rawSafeX; fun_prop

@[fun_prop] lemma poly_rawSafeX_comp {α : Type} [Automatic.Coding α] {W a : α → ℕ}
    (hW : Automatic.Poly W) (ha : Automatic.Poly a) : Automatic.Poly (fun x => rawSafeX (W x) (a x)) := by
  rcases hW with ⟨PW⟩; rcases ha with ⟨Pa⟩; rcases poly_rawSafeX_pair with ⟨Pr⟩
  exact ⟨((PW.fanout Pa).comp Pr).congr _ (fun _ => rfl)⟩

lemma safeX_toRawRev (W a : ℕ) : (safeX W a).map toRawRev = rawSafeX W a := by
  unfold safeX rawSafeX; split_ifs <;> simp [toRawRev]

def rawSafeCnot (W a b : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  if a < W then (if b < W then (if a = b then [] else [(1, a, b, 0)]) else []) else []

@[fun_prop] lemma poly_rawSafeCnot_pair : Automatic.Poly (fun p : ℕ × ℕ × ℕ => rawSafeCnot p.1 p.2.1 p.2.2) := by
  unfold rawSafeCnot; fun_prop

@[fun_prop] lemma poly_rawSafeCnot_comp {α : Type} [Automatic.Coding α] {W a b : α → ℕ}
    (hW : Automatic.Poly W) (ha : Automatic.Poly a) (hb : Automatic.Poly b) :
    Automatic.Poly (fun x => rawSafeCnot (W x) (a x) (b x)) := by
  rcases hW with ⟨PW⟩; rcases ha with ⟨Pa⟩; rcases hb with ⟨Pb⟩; rcases poly_rawSafeCnot_pair with ⟨Pr⟩
  exact ⟨((PW.fanout (Pa.fanout Pb)).comp Pr).congr _ (fun _ => rfl)⟩

lemma safeCnot_toRawRev (W a b : ℕ) : (safeCnot W a b).map toRawRev = rawSafeCnot W a b := by
  unfold safeCnot rawSafeCnot
  by_cases ha : a < W
  · by_cases hb : b < W
    · by_cases hab : a = b <;> simp [ha, hb, hab, toRawRev]
    · simp [ha, hb]
  · simp [ha]

def rawSafeCcx (W a b c : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  if a < W then if b < W then if c < W then
    if a = b then [] else if a = c then [] else if b = c then [] else [(2, a, b, c)]
  else [] else [] else []

@[fun_prop] lemma poly_rawSafeCcx_pair : Automatic.Poly (fun p : (ℕ × ℕ) × (ℕ × ℕ) => rawSafeCcx p.1.1 p.1.2 p.2.1 p.2.2) := by
  unfold rawSafeCcx; fun_prop

@[fun_prop] lemma poly_rawSafeCcx_comp {α : Type} [Automatic.Coding α] {W a b c : α → ℕ}
    (hW : Automatic.Poly W) (ha : Automatic.Poly a) (hb : Automatic.Poly b) (hc : Automatic.Poly c) :
    Automatic.Poly (fun x => rawSafeCcx (W x) (a x) (b x) (c x)) := by
  rcases hW with ⟨PW⟩; rcases ha with ⟨Pa⟩; rcases hb with ⟨Pb⟩; rcases hc with ⟨Pc⟩
  rcases poly_rawSafeCcx_pair with ⟨Pr⟩
  exact ⟨(((PW.fanout Pa).fanout (Pb.fanout Pc)).comp Pr).congr _ (fun _ => rfl)⟩

lemma safeCcx_toRawRev (W a b c : ℕ) : (safeCcx W a b c).map toRawRev = rawSafeCcx W a b c := by
  unfold safeCcx rawSafeCcx
  by_cases ha : a < W
  · by_cases hb : b < W
    · by_cases hc : c < W
      · by_cases hab : a = b
        · simp [hb, hc, hab]
        · by_cases hac : a = c
          · simp [hb, hc, hac]
          · by_cases hbc : b = c <;> simp [ha, hb, hc, hab, hac, hbc, toRawRev]
      · simp [ha, hb, hc]
    · simp [ha, hb]
  · simp [ha]

lemma revLoop_map_toRawRev {W : ℕ} (k : ℕ) (f : ℕ → List (RevGate W)) (rf : ℕ → List (ℕ × ℕ × ℕ × ℕ))
    (h : ∀ j < k, (f j).map toRawRev = rf j) :
    (revLoop k f).map toRawRev = (List.range k).flatMap rf := by
  unfold revLoop
  rw [List.map_flatMap]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_append,
      ih (fun j hj => h j (by omega))]
    simp [h k (Nat.lt_succ_self k)]

def rawBit (tag c j : ℕ) : Bool :=
  if tag = 0 then c.bits[j]?.getD false
  else if tag = 1 then true
  else if tag = 2 then !(decide (j = 0))
  else !(c.bits[j]?.getD false)

@[fun_prop] lemma poly_rawBit_pair : Automatic.Poly (fun p : ℕ × ℕ × ℕ => rawBit p.1 p.2.1 p.2.2) := by
  unfold rawBit; fun_prop

@[fun_prop] lemma poly_rawBit_comp {α : Type} [Automatic.Coding α] {tag c j : α → ℕ}
    (ht : Automatic.Poly tag) (hc : Automatic.Poly c) (hj : Automatic.Poly j) :
    Automatic.Poly (fun x => rawBit (tag x) (c x) (j x)) := by
  rcases ht with ⟨Pt⟩; rcases hc with ⟨Pc⟩; rcases hj with ⟨Pj⟩; rcases poly_rawBit_pair with ⟨Pr⟩
  exact ⟨((Pt.fanout (Pc.fanout Pj)).comp Pr).congr _ (fun _ => rfl)⟩

def rawBennett (rbody rcopy : List (ℕ × ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ × ℕ) :=
  rbody ++ rcopy ++ rbody.reverse

lemma bennett_toRawRev {W : ℕ} (body : List (RevGate W)) (src dst : ℕ → ℕ) (k : ℕ)
    {rcopy rbody : List (ℕ × ℕ × ℕ × ℕ)}
    (hcopy : (cnotCopy W src dst k).map toRawRev = rcopy)
    (hbody : body.map toRawRev = rbody) :
    (bennett W body src dst k).map toRawRev = rawBennett rbody rcopy := by
  simp [bennett, rawBennett, List.map_append, List.map_reverse, hcopy, hbody]

def rawInitNat (fuel : List ℕ) (W tag c k base : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (rangeFuel fuel k).flatMap (fun j => if rawBit tag c j then rawSafeX W (base + j) else [])

@[fun_prop] lemma poly_rawInitNat_pair :
    Automatic.Poly (fun p : (List ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => rawInitNat p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold rawInitNat; fun_prop

@[fun_prop] lemma poly_rawInitNat_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {W tag c k base : α → ℕ}
    (hf : Automatic.Poly fuel) (hW : Automatic.Poly W) (ht : Automatic.Poly tag)
    (hc : Automatic.Poly c) (hk : Automatic.Poly k) (hb : Automatic.Poly base) :
    Automatic.Poly (fun x => rawInitNat (fuel x) (W x) (tag x) (c x) (k x) (base x)) := by
  rcases hf with ⟨Pf⟩; rcases hW with ⟨PW⟩; rcases ht with ⟨Pt⟩
  rcases hc with ⟨Pc⟩; rcases hk with ⟨Pk⟩; rcases hb with ⟨Pb⟩
  rcases poly_rawInitNat_pair with ⟨Pr⟩
  exact ⟨(((Pf.fanout (PW.fanout Pt)).fanout (Pc.fanout (Pk.fanout Pb))).comp Pr).congr _ (fun _ => rfl)⟩

lemma initNatRev_toRawRev_gen (F W M tag c k base : ℕ) (hk : k ≤ F)
    (hmask : ∀ j < k, rawBit tag c j = M.testBit j) :
    (initNatRev W M k base).map toRawRev = rawInitNat (List.range F) W tag c k base := by
  unfold initNatRev rawInitNat rangeFuel
  rw [filter_range_lt_eq hk]
  exact revLoop_map_toRawRev k _ _ fun j hj => by
    rw [hmask j hj]; split_ifs <;> [exact safeX_toRawRev W (base + j); rfl]

def rawCnotCopy (fuel : List ℕ) (W src dst k : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (rangeFuel fuel k).flatMap (fun j => rawSafeCnot W (src + j) (dst + j))

@[fun_prop] lemma poly_rawCnotCopy_pair :
    Automatic.Poly (fun p : (List ℕ × ℕ) × (ℕ × ℕ × ℕ) => rawCnotCopy p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold rawCnotCopy; fun_prop

@[fun_prop] lemma poly_rawCnotCopy_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {W src dst k : α → ℕ}
    (hf : Automatic.Poly fuel) (hW : Automatic.Poly W) (hs : Automatic.Poly src)
    (hd : Automatic.Poly dst) (hk : Automatic.Poly k) :
    Automatic.Poly (fun x => rawCnotCopy (fuel x) (W x) (src x) (dst x) (k x)) := by
  rcases hf with ⟨Pf⟩; rcases hW with ⟨PW⟩; rcases hs with ⟨Ps⟩; rcases hd with ⟨Pd⟩; rcases hk with ⟨Pk⟩
  rcases poly_rawCnotCopy_pair with ⟨Pr⟩
  exact ⟨(((Pf.fanout PW).fanout (Ps.fanout (Pd.fanout Pk))).comp Pr).congr _ (fun _ => rfl)⟩

lemma cnotCopy_offset_toRawRev (F W src dst k : ℕ) (hk : k ≤ F) :
    (cnotCopy W (fun j => src + j) (fun j => dst + j) k).map toRawRev =
      rawCnotCopy (List.range F) W src dst k := by
  unfold cnotCopy rawCnotCopy rangeFuel
  rw [filter_range_lt_eq hk]
  exact revLoop_map_toRawRev k _ _ fun j _ => safeCnot_toRawRev W (src + j) (dst + j)

def rawCtrlCopyN (fuel : List ℕ) (W ctrl src dst k : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (rangeFuel fuel k).flatMap (fun j => rawSafeCcx W ctrl (src + j) (dst + j))

@[fun_prop] lemma poly_rawCtrlCopyN_pair :
    Automatic.Poly (fun p : (List ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => rawCtrlCopyN p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold rawCtrlCopyN; fun_prop

@[fun_prop] lemma poly_rawCtrlCopyN_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {W ctrl src dst k : α → ℕ}
    (hf : Automatic.Poly fuel) (hW : Automatic.Poly W) (hc : Automatic.Poly ctrl)
    (hs : Automatic.Poly src) (hd : Automatic.Poly dst) (hk : Automatic.Poly k) :
    Automatic.Poly (fun x => rawCtrlCopyN (fuel x) (W x) (ctrl x) (src x) (dst x) (k x)) := by
  rcases hf with ⟨Pf⟩; rcases hW with ⟨PW⟩; rcases hc with ⟨Pc⟩
  rcases hs with ⟨Ps⟩; rcases hd with ⟨Pd⟩; rcases hk with ⟨Pk⟩
  rcases poly_rawCtrlCopyN_pair with ⟨Pr⟩
  exact ⟨(((Pf.fanout (PW.fanout Pc)).fanout (Ps.fanout (Pd.fanout Pk))).comp Pr).congr _ (fun _ => rfl)⟩

lemma ctrlCopyN_offset_toRawRev (F W ctrl src dst k : ℕ) (hk : k ≤ F) :
    (ctrlCopyN W ctrl (fun j => src + j) (fun j => dst + j) k).map toRawRev =
      rawCtrlCopyN (List.range F) W ctrl src dst k := by
  unfold ctrlCopyN rawCtrlCopyN rangeFuel
  rw [filter_range_lt_eq hk]
  exact revLoop_map_toRawRev k _ _ fun j _ => safeCcx_toRawRev W ctrl (src + j) (dst + j)

def rawSwapRange (fuel : List ℕ) (W a b k : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (rangeFuel fuel k).flatMap (fun j => rawSafeCnot W (a + j) (b + j) ++ rawSafeCnot W (b + j) (a + j) ++ rawSafeCnot W (a + j) (b + j))

@[fun_prop] lemma poly_rawSwapRange_pair :
    Automatic.Poly (fun p : (List ℕ × ℕ) × (ℕ × ℕ × ℕ) => rawSwapRange p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold rawSwapRange; fun_prop

@[fun_prop] lemma poly_rawSwapRange_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {W a b k : α → ℕ}
    (hf : Automatic.Poly fuel) (hW : Automatic.Poly W) (ha : Automatic.Poly a)
    (hb : Automatic.Poly b) (hk : Automatic.Poly k) :
    Automatic.Poly (fun x => rawSwapRange (fuel x) (W x) (a x) (b x) (k x)) := by
  rcases hf with ⟨Pf⟩; rcases hW with ⟨PW⟩; rcases ha with ⟨Pa⟩; rcases hb with ⟨Pb⟩; rcases hk with ⟨Pk⟩
  rcases poly_rawSwapRange_pair with ⟨Pr⟩
  exact ⟨(((Pf.fanout PW).fanout (Pa.fanout (Pb.fanout Pk))).comp Pr).congr _ (fun _ => rfl)⟩

lemma swapRangeRev_toRawRev (F W a b k : ℕ) (hk : k ≤ F) :
    (swapRangeRev W a b k).map toRawRev = rawSwapRange (List.range F) W a b k := by
  unfold swapRangeRev rawSwapRange rangeFuel
  rw [filter_range_lt_eq hk]
  exact revLoop_map_toRawRev k _ _ fun j _ => by
    simp only [swapGate, List.map_append, safeCnot_toRawRev]

def rawMcxCascade (fuel : List ℕ) (W reg anc k : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  if k < 2 then []
  else rawSafeCcx W reg (reg + 1) anc ++
    (rangeFuel fuel (k - 2)).flatMap (fun j => rawSafeCcx W (anc + j) (reg + (j + 2)) (anc + (j + 1)))

@[fun_prop] lemma poly_rawMcxCascade_pair :
    Automatic.Poly (fun p : (List ℕ × ℕ) × (ℕ × ℕ × ℕ) => rawMcxCascade p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold rawMcxCascade; fun_prop

@[fun_prop] lemma poly_rawMcxCascade_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {W reg anc k : α → ℕ}
    (hf : Automatic.Poly fuel) (hW : Automatic.Poly W) (hr : Automatic.Poly reg)
    (ha : Automatic.Poly anc) (hk : Automatic.Poly k) :
    Automatic.Poly (fun x => rawMcxCascade (fuel x) (W x) (reg x) (anc x) (k x)) := by
  rcases hf with ⟨Pf⟩; rcases hW with ⟨PW⟩; rcases hr with ⟨Prr⟩; rcases ha with ⟨Pa⟩; rcases hk with ⟨Pk⟩
  rcases poly_rawMcxCascade_pair with ⟨Pr⟩
  exact ⟨(((Pf.fanout PW).fanout (Prr.fanout (Pa.fanout Pk))).comp Pr).congr _ (fun _ => rfl)⟩

lemma mcxCascade_offset_toRawRev (F W reg anc k : ℕ) (hk : k ≤ F) :
    (mcxCascade W (fun j => reg + j) anc k).map toRawRev =
      rawMcxCascade (List.range F) W reg anc k := by
  unfold mcxCascade rawMcxCascade rangeFuel
  split_ifs with h
  · rfl
  · rw [List.map_append, safeCcx_toRawRev, filter_range_lt_eq (by omega)]
    congr 1
    exact revLoop_map_toRawRev (k - 2) _ _ fun j _ => safeCcx_toRawRev W (anc + j) (reg + (j + 2)) (anc + (j + 1))

def rawMcxEqConst (fuel : List ℕ) (W reg anc tgt c k : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  if k < 2 then []
  else
    let rbody := (rangeFuel fuel k).flatMap (fun j => if !(c.bits[j]?.getD false) then rawSafeX W (reg + j) else []) ++
      rawMcxCascade fuel W reg anc k
    rawBennett rbody (rawSafeCnot W (anc + (k - 2)) tgt)

@[fun_prop] lemma poly_rawMcxEqConst_pair :
    Automatic.Poly (fun p : (List ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
      rawMcxEqConst p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold rawMcxEqConst rawBennett; fun_prop

@[fun_prop] lemma poly_rawMcxEqConst_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {W reg anc tgt c k : α → ℕ}
    (hf : Automatic.Poly fuel) (hW : Automatic.Poly W) (hr : Automatic.Poly reg)
    (ha : Automatic.Poly anc) (ht : Automatic.Poly tgt) (hc : Automatic.Poly c) (hk : Automatic.Poly k) :
    Automatic.Poly (fun x => rawMcxEqConst (fuel x) (W x) (reg x) (anc x) (tgt x) (c x) (k x)) := by
  rcases hf with ⟨Pf⟩; rcases hW with ⟨PW⟩; rcases hr with ⟨Prr⟩
  rcases ha with ⟨Pa⟩; rcases ht with ⟨Pt⟩; rcases hc with ⟨Pc⟩; rcases hk with ⟨Pk⟩
  rcases poly_rawMcxEqConst_pair with ⟨Pr⟩
  exact ⟨(((Pf.fanout (PW.fanout (Prr.fanout Pa))).fanout (Pt.fanout (Pc.fanout Pk))).comp Pr).congr _ (fun _ => rfl)⟩

lemma mcxEqConstRev_toRawRev (F W reg anc tgt c k : ℕ) (hk : k ≤ F) (_hF1 : 1 ≤ F) :
    (mcxEqConstRev W reg anc tgt c k).map toRawRev =
      rawMcxEqConst (List.range F) W reg anc tgt c k := by
  unfold mcxEqConstRev rawMcxEqConst
  split_ifs with h
  · rfl
  · apply bennett_toRawRev
    · unfold cnotCopy; rw [revLoop_map_toRawRev 1 _ _ (fun _ _ => safeCnot_toRawRev W _ _)]
      simp [List.range_one]
    · rw [List.map_append, mcxCascade_offset_toRawRev F W reg anc k hk]
      congr 1
      unfold rangeFuel
      rw [filter_range_lt_eq hk]
      exact revLoop_map_toRawRev k _ _ fun j _ => by
        rw [testBit_eq_bits_getD]
        split_ifs <;> [exact safeX_toRawRev W (reg + j); rfl]

def rawMcxEqReg (fuel : List ℕ) (W regA regB anc tgt k : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  if k < 2 then []
  else
    let rbody := (rangeFuel fuel k).flatMap (fun j =>
      rawSafeX W (anc + j) ++ rawSafeCnot W (regA + j) (anc + j) ++ rawSafeCnot W (regB + j) (anc + j)) ++
      rawMcxCascade fuel W anc (anc + k) k
    rawBennett rbody (rawSafeCnot W (anc + k + (k - 2)) tgt)

@[fun_prop] lemma poly_rawMcxEqReg_pair :
    Automatic.Poly (fun p : (List ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
      rawMcxEqReg p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold rawMcxEqReg rawBennett; fun_prop

@[fun_prop] lemma poly_rawMcxEqReg_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {W regA regB anc tgt k : α → ℕ}
    (hf : Automatic.Poly fuel) (hW : Automatic.Poly W) (ha : Automatic.Poly regA)
    (hb : Automatic.Poly regB) (hanc : Automatic.Poly anc) (ht : Automatic.Poly tgt) (hk : Automatic.Poly k) :
    Automatic.Poly (fun x => rawMcxEqReg (fuel x) (W x) (regA x) (regB x) (anc x) (tgt x) (k x)) := by
  rcases hf with ⟨Pf⟩; rcases hW with ⟨PW⟩; rcases ha with ⟨Pa⟩
  rcases hb with ⟨Pb⟩; rcases hanc with ⟨Panc⟩; rcases ht with ⟨Pt⟩; rcases hk with ⟨Pk⟩
  rcases poly_rawMcxEqReg_pair with ⟨Pr⟩
  exact ⟨(((Pf.fanout (PW.fanout (Pa.fanout Pb))).fanout (Panc.fanout (Pt.fanout Pk))).comp Pr).congr _ (fun _ => rfl)⟩

lemma mcxEqRegRev_toRawRev (F W regA regB anc tgt k : ℕ) (hk : k ≤ F) :
    (mcxEqRegRev W regA regB anc tgt k).map toRawRev =
      rawMcxEqReg (List.range F) W regA regB anc tgt k := by
  unfold mcxEqRegRev rawMcxEqReg
  split_ifs with h
  · rfl
  · apply bennett_toRawRev
    · unfold cnotCopy; rw [revLoop_map_toRawRev 1 _ _ (fun _ _ => safeCnot_toRawRev W _ _)]
      simp [List.range_one]
    · rw [List.map_append, mcxCascade_offset_toRawRev F W anc (anc + k) k hk]
      congr 1
      unfold rangeFuel
      rw [filter_range_lt_eq hk]
      exact revLoop_map_toRawRev k _ _ fun j _ => by
        simp only [List.map_append, safeX_toRawRev, safeCnot_toRawRev]

def rawRippleAddOffset (fuel : List ℕ) (W k a b s c : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (rangeFuel fuel k).flatMap (fun j =>
    rawSafeCnot W (a + j) (s + j) ++ rawSafeCnot W (b + j) (s + j) ++
    rawSafeCcx W (a + j) (b + j) (c + (j + 1)) ++ rawSafeCcx W (c + j) (s + j) (c + (j + 1)) ++
    rawSafeCnot W (c + j) (s + j))

@[fun_prop] lemma poly_rawRippleAddOffset_pair :
    Automatic.Poly (fun p : (List ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) =>
      rawRippleAddOffset p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  unfold rawRippleAddOffset; fun_prop

@[fun_prop] lemma poly_rawRippleAddOffset_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {W k a b s c : α → ℕ}
    (hf : Automatic.Poly fuel) (hW : Automatic.Poly W) (hk : Automatic.Poly k)
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) (hs : Automatic.Poly s) (hc : Automatic.Poly c) :
    Automatic.Poly (fun x => rawRippleAddOffset (fuel x) (W x) (k x) (a x) (b x) (s x) (c x)) := by
  rcases hf with ⟨Pf⟩; rcases hW with ⟨PW⟩; rcases hk with ⟨Pk⟩
  rcases ha with ⟨Pa⟩; rcases hb with ⟨Pb⟩; rcases hs with ⟨Ps⟩; rcases hc with ⟨Pc⟩
  rcases poly_rawRippleAddOffset_pair with ⟨Pr⟩
  exact ⟨(((Pf.fanout (PW.fanout Pk)).fanout (Pa.fanout (Pb.fanout (Ps.fanout Pc)))).comp Pr).congr _ (fun _ => rfl)⟩

lemma rippleAddRev_offset_toRawRev (F W k a b s c : ℕ) (hk : k ≤ F) :
    (rippleAddRev W k (fun j => a + j) (fun j => b + j) (fun j => s + j) (fun j => c + j)).map toRawRev =
      rawRippleAddOffset (List.range F) W k a b s c := by
  unfold rippleAddRev rawRippleAddOffset rangeFuel
  rw [filter_range_lt_eq hk]
  exact revLoop_map_toRawRev k _ _ fun j _ => by
    simp only [rippleAddStep, List.map_append, safeCnot_toRawRev, safeCcx_toRawRev]

def rawAddConstWithCarry (fuel : List ℕ) (W reg tag c c0 scr dst k : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  let rbody := rawInitNat fuel W tag c k scr ++
    (if c0 = 1 then rawSafeX W (scr + 2 * k) else []) ++
    rawRippleAddOffset fuel W k reg scr (scr + k) (scr + 2 * k)
  rawBennett rbody (rawCnotCopy fuel W (scr + k) dst k)

@[fun_prop] lemma poly_rawAddConstWithCarry_pair :
    Automatic.Poly (fun p : (List ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) =>
      rawAddConstWithCarry p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  unfold rawAddConstWithCarry rawBennett; fun_prop

@[fun_prop] lemma poly_rawAddConstWithCarry_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {W reg tag c c0 scr dst k : α → ℕ}
    (hf : Automatic.Poly fuel) (hW : Automatic.Poly W) (hr : Automatic.Poly reg)
    (ht : Automatic.Poly tag) (hc : Automatic.Poly c) (hc0 : Automatic.Poly c0)
    (hs : Automatic.Poly scr) (hd : Automatic.Poly dst) (hk : Automatic.Poly k) :
    Automatic.Poly (fun x => rawAddConstWithCarry (fuel x) (W x) (reg x) (tag x) (c x) (c0 x) (scr x) (dst x) (k x)) := by
  rcases hf with ⟨Pf⟩; rcases hW with ⟨PW⟩; rcases hr with ⟨Prr⟩; rcases ht with ⟨Pt⟩
  rcases hc with ⟨Pc⟩; rcases hc0 with ⟨Pc0⟩; rcases hs with ⟨Ps⟩; rcases hd with ⟨Pd⟩; rcases hk with ⟨Pk⟩
  rcases poly_rawAddConstWithCarry_pair with ⟨Pr⟩
  exact ⟨(((Pf.fanout (PW.fanout (Prr.fanout Pt))).fanout (Pc.fanout (Pc0.fanout (Ps.fanout (Pd.fanout Pk))))).comp Pr).congr _ (fun _ => rfl)⟩

lemma addConstWithCarryRev_toRawRev_gen (F W reg bval tag c scr dst k : ℕ) (hk : k ≤ F)
    (hmask : ∀ j < k, rawBit tag c j = bval.testBit j) :
    (addConstWithCarryRev W (fun j => reg + j) bval false scr dst k).map toRawRev =
      rawAddConstWithCarry (List.range F) W reg tag c 0 scr dst k := by
  unfold addConstWithCarryRev rawAddConstWithCarry
  apply bennett_toRawRev
  · exact cnotCopy_offset_toRawRev F W (scr + k) dst k hk
  · simp [initNatRev_toRawRev_gen F W bval tag c k scr hk hmask,
      rippleAddRev_offset_toRawRev F W k reg scr (scr + k) (scr + 2 * k) hk]

def rawAddReg (fuel : List ℕ) (W regA regB scr dst k : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  let rbody := rawRippleAddOffset fuel W k regA regB scr (scr + k)
  rawBennett rbody (rawCnotCopy fuel W scr dst k)

@[fun_prop] lemma poly_rawAddReg_pair :
    Automatic.Poly (fun p : (List ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) =>
      rawAddReg p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  unfold rawAddReg rawBennett; fun_prop

@[fun_prop] lemma poly_rawAddReg_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {W regA regB scr dst k : α → ℕ}
    (hf : Automatic.Poly fuel) (hW : Automatic.Poly W) (ha : Automatic.Poly regA)
    (hb : Automatic.Poly regB) (hs : Automatic.Poly scr) (hd : Automatic.Poly dst) (hk : Automatic.Poly k) :
    Automatic.Poly (fun x => rawAddReg (fuel x) (W x) (regA x) (regB x) (scr x) (dst x) (k x)) := by
  rcases hf with ⟨Pf⟩; rcases hW with ⟨PW⟩; rcases ha with ⟨Pa⟩; rcases hb with ⟨Pb⟩
  rcases hs with ⟨Ps⟩; rcases hd with ⟨Pd⟩; rcases hk with ⟨Pk⟩
  rcases poly_rawAddReg_pair with ⟨Pr⟩
  exact ⟨(((Pf.fanout (PW.fanout Pa)).fanout (Pb.fanout (Ps.fanout (Pd.fanout Pk)))).comp Pr).congr _ (fun _ => rfl)⟩

lemma addRegRev_toRawRev (F W regA regB scr dst k : ℕ) (hk : k ≤ F) :
    (addRegRev W (fun j => regA + j) (fun j => regB + j) scr dst k).map toRawRev =
      rawAddReg (List.range F) W regA regB scr dst k := by
  unfold addRegRev rawAddReg
  apply bennett_toRawRev
  · exact cnotCopy_offset_toRawRev F W scr dst k hk
  · exact rippleAddRev_offset_toRawRev F W k regA regB scr (scr + k) hk

def rawModReduceStage (fuel : List ℕ) (W reg M scr k i : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  let rPrev := scr + i * k
  let rNext := scr + (i + 1) * k
  let stepScr := scr + (k + 1) * k
  let b := stepScr
  let s := stepScr + k
  let c := stepScr + 2 * k
  let d := stepScr + 3 * k + 1
  let rripple := (rangeFuel fuel k).flatMap (fun j =>
    let inW := if j = 0 then reg + (k - 1 - i) else rPrev + (j - 1)
    rawSafeCnot W inW (s + j) ++ rawSafeCnot W (b + j) (s + j) ++
    rawSafeCcx W inW (b + j) (c + (j + 1)) ++ rawSafeCcx W (c + j) (s + j) (c + (j + 1)) ++
    rawSafeCnot W (c + j) (s + j))
  let rctrl2 := (rangeFuel fuel k).flatMap (fun j =>
    let inW := if j = 0 then reg + (k - 1 - i) else rPrev + (j - 1)
    rawSafeCcx W (c + k) inW (d + j))
  let rbody := rawInitNat fuel W 3 M k b ++ rawSafeX W c ++ rripple ++
    rawCtrlCopyN fuel W (c + k) s d k ++ rawSafeX W (c + k) ++ rctrl2
  rawBennett rbody (rawCnotCopy fuel W d rNext k)

@[fun_prop] lemma poly_rawModReduceStage_pair :
    Automatic.Poly (fun p : (List ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) =>
      rawModReduceStage p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  unfold rawModReduceStage rawBennett; fun_prop

@[fun_prop] lemma poly_rawModReduceStage_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {W reg M scr k i : α → ℕ}
    (hf : Automatic.Poly fuel) (hW : Automatic.Poly W) (hr : Automatic.Poly reg)
    (hM : Automatic.Poly M) (hs : Automatic.Poly scr) (hk : Automatic.Poly k) (hi : Automatic.Poly i) :
    Automatic.Poly (fun x => rawModReduceStage (fuel x) (W x) (reg x) (M x) (scr x) (k x) (i x)) := by
  rcases hf with ⟨Pf⟩; rcases hW with ⟨PW⟩; rcases hr with ⟨Prr⟩; rcases hM with ⟨PM⟩
  rcases hs with ⟨Ps⟩; rcases hk with ⟨Pk⟩; rcases hi with ⟨Pi⟩
  rcases poly_rawModReduceStage_pair with ⟨Pr⟩
  exact ⟨(((Pf.fanout (PW.fanout Prr)).fanout (PM.fanout (Ps.fanout (Pk.fanout Pi)))).comp Pr).congr _ (fun _ => rfl)⟩

lemma modReduceStage_toRawRev (F W reg M scr k i : ℕ) (hk : k ≤ F) (hM : M < 2 ^ k) :
    (modReduceStage W reg M scr k i).map toRawRev =
      rawModReduceStage (List.range F) W reg M scr k i := by
  unfold modReduceStage subIfGeConstRev rawModReduceStage
  dsimp only
  apply bennett_toRawRev
  · exact cnotCopy_offset_toRawRev F W _ _ k hk
  · simp only [List.map_append, safeX_toRawRev, ctrlCopyN_offset_toRawRev F W _ _ _ k hk]
    rw [initNatRev_toRawRev_gen F W (2 ^ k - 1 - M) 3 M k (scr + (k + 1) * k) hk fun j hj => by
      rw [rawBit]; simp [testBit_two_pow_sub_one_sub hM hj, testBit_eq_bits_getD]]
    have hr1 : (rippleAddRev W k (fun j => if j = 0 then reg + (k - 1 - i) else scr + i * k + (j - 1))
        (fun j => scr + (k + 1) * k + j) (fun j => scr + (k + 1) * k + k + j)
        (fun j => scr + (k + 1) * k + 2 * k + j)).map toRawRev =
        (rangeFuel (List.range F) k).flatMap (fun j =>
          let inW := if j = 0 then reg + (k - 1 - i) else scr + i * k + (j - 1)
          rawSafeCnot W inW (scr + (k + 1) * k + k + j) ++
          rawSafeCnot W (scr + (k + 1) * k + j) (scr + (k + 1) * k + k + j) ++
          rawSafeCcx W inW (scr + (k + 1) * k + j) (scr + (k + 1) * k + 2 * k + (j + 1)) ++
          rawSafeCcx W (scr + (k + 1) * k + 2 * k + j) (scr + (k + 1) * k + k + j)
            (scr + (k + 1) * k + 2 * k + (j + 1)) ++
          rawSafeCnot W (scr + (k + 1) * k + 2 * k + j) (scr + (k + 1) * k + k + j)) := by
      unfold rippleAddRev rangeFuel; rw [filter_range_lt_eq hk]
      exact revLoop_map_toRawRev k _ _ fun j _ => by
        simp only [rippleAddStep, List.map_append, safeCnot_toRawRev, safeCcx_toRawRev]
    have hr2 : (ctrlCopyN W (scr + (k + 1) * k + 2 * k + k)
        (fun j => if j = 0 then reg + (k - 1 - i) else scr + i * k + (j - 1))
        (fun j => scr + (k + 1) * k + 3 * k + 1 + j) k).map toRawRev =
        (rangeFuel (List.range F) k).flatMap (fun j =>
          rawSafeCcx W (scr + (k + 1) * k + 2 * k + k)
            (if j = 0 then reg + (k - 1 - i) else scr + i * k + (j - 1))
            (scr + (k + 1) * k + 3 * k + 1 + j)) := by
      unfold ctrlCopyN rangeFuel; rw [filter_range_lt_eq hk]
      exact revLoop_map_toRawRev k _ _ fun j _ => safeCcx_toRawRev W _ _ _
    rw [hr1, hr2]

def rawModReduceConst (fuel : List ℕ) (W reg M scr dst k : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  let rbody := (rangeFuel fuel k).flatMap (fun i => rawModReduceStage fuel W reg M scr k i)
  rawBennett rbody (rawCnotCopy fuel W (scr + k * k) dst k)

@[fun_prop] lemma poly_rawModReduceConst_pair :
    Automatic.Poly (fun p : (List ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) =>
      rawModReduceConst p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  unfold rawModReduceConst rawBennett; fun_prop

@[fun_prop] lemma poly_rawModReduceConst_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {W reg M scr dst k : α → ℕ}
    (hf : Automatic.Poly fuel) (hW : Automatic.Poly W) (hr : Automatic.Poly reg)
    (hM : Automatic.Poly M) (hs : Automatic.Poly scr) (hd : Automatic.Poly dst) (hk : Automatic.Poly k) :
    Automatic.Poly (fun x => rawModReduceConst (fuel x) (W x) (reg x) (M x) (scr x) (dst x) (k x)) := by
  rcases hf with ⟨Pf⟩; rcases hW with ⟨PW⟩; rcases hr with ⟨Prr⟩; rcases hM with ⟨PM⟩
  rcases hs with ⟨Ps⟩; rcases hd with ⟨Pd⟩; rcases hk with ⟨Pk⟩
  rcases poly_rawModReduceConst_pair with ⟨Pr⟩
  exact ⟨(((Pf.fanout (PW.fanout Prr)).fanout (PM.fanout (Ps.fanout (Pd.fanout Pk)))).comp Pr).congr _ (fun _ => rfl)⟩

lemma modReduceConstRev_toRawRev (F W reg M scr dst k : ℕ) (hk : k ≤ F) (hM : M < 2 ^ k) :
    (modReduceConstRev W reg M scr dst k).map toRawRev =
      rawModReduceConst (List.range F) W reg M scr dst k := by
  unfold modReduceConstRev rawModReduceConst
  apply bennett_toRawRev
  · exact cnotCopy_offset_toRawRev F W (scr + k * k) dst k hk
  · unfold rangeFuel; rw [filter_range_lt_eq hk]
    exact revLoop_map_toRawRev k _ _ fun i _ => modReduceStage_toRawRev F W reg M scr k i hk hM

def rawCopyRange (fuel : List ℕ) (W src dst k : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (rangeFuel fuel k).flatMap (fun j => rawSafeCnot W (src + j) (dst + j))

@[fun_prop] lemma poly_rawCopyRange_pair :
    Automatic.Poly (fun p : (List ℕ × ℕ) × (ℕ × ℕ × ℕ) => rawCopyRange p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold rawCopyRange; fun_prop

@[fun_prop] lemma poly_rawCopyRange_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {W src dst k : α → ℕ}
    (hf : Automatic.Poly fuel) (hW : Automatic.Poly W) (hs : Automatic.Poly src)
    (hd : Automatic.Poly dst) (hk : Automatic.Poly k) :
    Automatic.Poly (fun x => rawCopyRange (fuel x) (W x) (src x) (dst x) (k x)) := by
  rcases hf with ⟨Pf⟩; rcases hW with ⟨PW⟩; rcases hs with ⟨Ps⟩; rcases hd with ⟨Pd⟩; rcases hk with ⟨Pk⟩
  rcases poly_rawCopyRange_pair with ⟨Pr⟩
  exact ⟨(((Pf.fanout PW).fanout (Ps.fanout (Pd.fanout Pk))).comp Pr).congr _ (fun _ => rfl)⟩

lemma copyRange_toRawRev (F W src dst k : ℕ) (hk : k ≤ F) :
    (copyRange W src dst k).map toRawRev = rawCopyRange (List.range F) W src dst k := by
  unfold copyRange rawCopyRange rangeFuel
  rw [filter_range_lt_eq hk]
  exact revLoop_map_toRawRev k _ _ fun j _ => safeCnot_toRawRev W (src + j) (dst + j)

def rawCompBasIdx (fuel : List ℕ) (W mu0 mu1 nu0 nu1 bbas scr dst L : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  let f_mu1 := scr + L
  let f_mu2 := scr + L + 1
  let f_mu3 := scr + L + 2
  let f_nu0 := scr + L + 3
  let f_nu1 := scr + L + 4
  let f_eq  := scr + L + 5
  let g_11  := scr + L + 6
  let g_20  := scr + L + 7
  let g_20n := scr + L + 8
  let g_21  := scr + L + 9
  let bp1   := scr + L + 10
  let bp2   := scr + 2 * L + 10
  let work  := scr + 3 * L + 10
  let rflags :=
    rawMcxEqConst fuel W mu0 work f_mu1 1 L ++
    rawMcxEqConst fuel W mu0 work f_mu2 2 L ++
    rawMcxEqConst fuel W mu0 work f_mu3 3 L ++
    rawMcxEqConst fuel W nu0 work f_nu0 0 L ++
    rawMcxEqConst fuel W nu0 work f_nu1 1 L ++
    rawMcxEqReg fuel W nu1 mu1 work f_eq L ++
    rawSafeCcx W f_mu1 f_nu1 g_11 ++
    rawSafeCcx W f_mu2 f_nu0 g_20 ++
    rawSafeX W f_eq ++
    rawSafeCcx W g_20 f_eq g_20n ++
    rawSafeCcx W f_mu2 f_nu1 g_21
  let rbody := rflags ++
    rawAddConstWithCarry fuel W bbas 0 1 0 work bp1 L ++
    rawAddConstWithCarry fuel W bbas 0 2 0 work bp2 L ++
    rawCtrlCopyN fuel W g_11 bp1 scr L ++
    rawSafeCnot W g_20n scr ++
    rawCtrlCopyN fuel W g_21 bp2 scr L ++
    rawCtrlCopyN fuel W f_mu3 bbas scr L
  rawBennett rbody (rawCnotCopy fuel W scr dst L)

@[fun_prop] lemma poly_rawCompBasIdx_pair :
    Automatic.Poly (fun p : (List ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) =>
      rawCompBasIdx p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2
        p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  unfold rawCompBasIdx rawBennett; fun_prop

@[fun_prop] lemma poly_rawCompBasIdx_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {W mu0 mu1 nu0 nu1 bbas scr dst L : α → ℕ}
    (hf : Automatic.Poly fuel) (hW : Automatic.Poly W) (hm0 : Automatic.Poly mu0)
    (hm1 : Automatic.Poly mu1) (hn0 : Automatic.Poly nu0) (hn1 : Automatic.Poly nu1)
    (hbb : Automatic.Poly bbas) (hscr : Automatic.Poly scr) (hd : Automatic.Poly dst) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => rawCompBasIdx (fuel x) (W x) (mu0 x) (mu1 x) (nu0 x) (nu1 x)
      (bbas x) (scr x) (dst x) (L x)) := by
  rcases hf with ⟨Pf⟩; rcases hW with ⟨PW⟩; rcases hm0 with ⟨Pm0⟩; rcases hm1 with ⟨Pm1⟩
  rcases hn0 with ⟨Pn0⟩; rcases hn1 with ⟨Pn1⟩; rcases hbb with ⟨Pbb⟩; rcases hscr with ⟨Pscr⟩
  rcases hd with ⟨Pd⟩; rcases hL with ⟨PL⟩
  rcases poly_rawCompBasIdx_pair with ⟨Pr⟩
  exact ⟨(((Pf.fanout (PW.fanout (Pm0.fanout (Pm1.fanout Pn0)))).fanout
    (Pn1.fanout (Pbb.fanout (Pscr.fanout (Pd.fanout PL))))).comp Pr).congr _ (fun _ => rfl)⟩

lemma compBasIdxRev_toRawRev (F W mu0 mu1 nu0 nu1 bbas scr dst L : ℕ) (hL : L ≤ F) (hF1 : 1 ≤ F) :
    (compBasIdxRev W mu0 mu1 nu0 nu1 bbas scr dst L).map toRawRev =
      rawCompBasIdx (List.range F) W mu0 mu1 nu0 nu1 bbas scr dst L := by
  unfold compBasIdxRev compBasIdxBody compBasIdxFlags rawCompBasIdx
  apply bennett_toRawRev
  · exact cnotCopy_offset_toRawRev F W scr dst L hL
  · simp only [List.map_append, safeCcx_toRawRev, safeX_toRawRev, safeCnot_toRawRev]
    rw [mcxEqConstRev_toRawRev F W _ _ _ 1 L hL hF1, mcxEqConstRev_toRawRev F W _ _ _ 2 L hL hF1,
      mcxEqConstRev_toRawRev F W _ _ _ 3 L hL hF1, mcxEqConstRev_toRawRev F W _ _ _ 0 L hL hF1,
      mcxEqConstRev_toRawRev F W _ _ _ 1 L hL hF1, mcxEqRegRev_toRawRev F W _ _ _ _ L hL,
      ctrlCopyN_offset_toRawRev F W _ _ _ L hL, ctrlCopyN_offset_toRawRev F W _ _ _ L hL,
      ctrlCopyN_offset_toRawRev F W _ _ _ L hL,
      addConstWithCarryRev_toRawRev_gen F W _ 1 0 1 _ _ L hL (fun j _ => by simp [rawBit, testBit_eq_bits_getD]),
      addConstWithCarryRev_toRawRev_gen F W _ 2 0 2 _ _ L hL (fun j _ => by simp [rawBit, testBit_eq_bits_getD])]

def rawUncompNuMcx (fuel : List ℕ) (W mu0 qIdx scr L : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  let work := scr + 12 * L + 17
  rawMcxEqConst fuel W mu0 work (scr + 4 * L) 0 L ++
  rawMcxEqConst fuel W mu0 work (scr + 4 * L + 1) 1 L ++
  rawMcxEqConst fuel W mu0 work (scr + 4 * L + 2) 2 L ++
  rawMcxEqConst fuel W mu0 work (scr + 4 * L + 3) 3 L ++
  rawMcxEqConst fuel W qIdx work (scr + 4 * L + 4) 0 L ++
  rawMcxEqConst fuel W qIdx work (scr + 4 * L + 5) 1 L

@[fun_prop] lemma poly_rawUncompNuMcx_pair :
    Automatic.Poly (fun p : (List ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
      rawUncompNuMcx p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold rawUncompNuMcx; fun_prop

@[fun_prop] lemma poly_rawUncompNuMcx_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {W mu0 qIdx scr L : α → ℕ}
    (hf : Automatic.Poly fuel) (hW : Automatic.Poly W) (hm0 : Automatic.Poly mu0)
    (hq : Automatic.Poly qIdx) (hscr : Automatic.Poly scr) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => rawUncompNuMcx (fuel x) (W x) (mu0 x) (qIdx x) (scr x) (L x)) := by
  rcases hf with ⟨Pf⟩; rcases hW with ⟨PW⟩; rcases hm0 with ⟨Pm0⟩
  rcases hq with ⟨Pq⟩; rcases hscr with ⟨Pscr⟩; rcases hL with ⟨PL⟩
  rcases poly_rawUncompNuMcx_pair with ⟨Pr⟩
  exact ⟨(((Pf.fanout (PW.fanout Pm0)).fanout (Pq.fanout (Pscr.fanout PL))).comp Pr).congr _ (fun _ => rfl)⟩

lemma uncompNuMcx_toRawRev (F W mu0 qIdx scr L : ℕ) (hL : L ≤ F) (hF1 : 1 ≤ F) :
    (uncompNuMcx W mu0 qIdx scr L).map toRawRev =
      rawUncompNuMcx (List.range F) W mu0 qIdx scr L := by
  unfold uncompNuMcx rawUncompNuMcx
  simp only [List.map_append]
  rw [mcxEqConstRev_toRawRev F W _ _ _ 0 L hL hF1, mcxEqConstRev_toRawRev F W _ _ _ 1 L hL hF1,
    mcxEqConstRev_toRawRev F W _ _ _ 2 L hL hF1, mcxEqConstRev_toRawRev F W _ _ _ 3 L hL hF1,
    mcxEqConstRev_toRawRev F W _ _ _ 0 L hL hF1, mcxEqConstRev_toRawRev F W _ _ _ 1 L hL hF1]

def rawUncompNuComb (W scr L : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  rawSafeX W (scr + 4 * L + 6) ++ rawSafeCnot W (scr + 4 * L + 4) (scr + 4 * L + 6) ++
  rawSafeX W (scr + 4 * L + 7) ++ rawSafeCnot W (scr + 4 * L + 5) (scr + 4 * L + 7) ++
  rawSafeCcx W (scr + 4 * L + 6) (scr + 4 * L + 7) (scr + 4 * L + 8) ++
  rawSafeCcx W (scr + 4 * L + 1) (scr + 4 * L + 4) (scr + 4 * L + 9) ++
  rawSafeCcx W (scr + 4 * L + 1) (scr + 4 * L + 6) (scr + 4 * L + 10) ++
  rawSafeCcx W (scr + 4 * L + 2) (scr + 4 * L + 4) (scr + 4 * L + 11) ++
  rawSafeCcx W (scr + 4 * L + 2) (scr + 4 * L + 5) (scr + 4 * L + 12) ++
  rawSafeCcx W (scr + 4 * L + 2) (scr + 4 * L + 8) (scr + 4 * L + 13) ++
  rawSafeCnot W (scr + 4 * L + 10) (scr + 4 * L + 14) ++
  rawSafeCnot W (scr + 4 * L + 13) (scr + 4 * L + 14) ++
  rawSafeCnot W (scr + 4 * L + 3) (scr + 4 * L + 14) ++
  rawSafeCnot W (scr + 4 * L) (scr + 4 * L + 15) ++
  rawSafeCnot W (scr + 4 * L + 9) (scr + 4 * L + 15) ++
  rawSafeCnot W (scr + 4 * L + 11) (scr + 4 * L + 15) ++
  rawSafeCnot W (scr + 4 * L) (scr + 4 * L + 16) ++
  rawSafeCnot W (scr + 4 * L + 9) (scr + 4 * L + 16) ++
  rawSafeCnot W (scr + 4 * L + 12) (scr + 4 * L + 16)

@[fun_prop] lemma poly_rawUncompNuComb_pair :
    Automatic.Poly (fun p : ℕ × ℕ × ℕ => rawUncompNuComb p.1 p.2.1 p.2.2) := by
  unfold rawUncompNuComb; fun_prop

@[fun_prop] lemma poly_rawUncompNuComb_comp {α : Type} [Automatic.Coding α]
    {W scr L : α → ℕ}
    (hW : Automatic.Poly W) (hscr : Automatic.Poly scr) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => rawUncompNuComb (W x) (scr x) (L x)) := by
  rcases hW with ⟨PW⟩; rcases hscr with ⟨Pscr⟩; rcases hL with ⟨PL⟩
  rcases poly_rawUncompNuComb_pair with ⟨Pr⟩
  exact ⟨((PW.fanout (Pscr.fanout PL)).comp Pr).congr _ (fun _ => rfl)⟩

lemma uncompNuComb_toRawRev (W scr L : ℕ) :
    (uncompNuComb W scr L).map toRawRev = rawUncompNuComb W scr L := by
  unfold uncompNuComb rawUncompNuComb
  simp only [List.map_append, safeX_toRawRev, safeCnot_toRawRev, safeCcx_toRawRev]

def rawUncompNuArith (fuel : List ℕ) (W M mu1 mu2 qIdx scr L : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  let work := scr + 12 * L + 17
  rawAddConstWithCarry fuel W qIdx 1 0 0 work (scr + 4 * L + 17) L ++
  rawAddConstWithCarry fuel W qIdx 2 0 0 work (scr + 5 * L + 17) L ++
  rawCopyRange fuel W mu1 (scr + 6 * L + 17) L ++
  rawAddReg fuel W mu1 (scr + 6 * L + 17) work (scr + 7 * L + 17) L ++
  rawModReduceConst fuel W (scr + 7 * L + 17) M work (scr + 8 * L + 17) L ++
  rawAddReg fuel W mu1 mu2 work (scr + 9 * L + 17) L ++
  rawModReduceConst fuel W (scr + 9 * L + 17) M work (scr + 10 * L + 17) L ++
  rawModReduceConst fuel W mu1 M work (scr + 11 * L + 17) L

@[fun_prop] lemma poly_rawUncompNuArith_pair :
    Automatic.Poly (fun p : (List ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) =>
      rawUncompNuArith p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  unfold rawUncompNuArith; fun_prop

@[fun_prop] lemma poly_rawUncompNuArith_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {W M mu1 mu2 qIdx scr L : α → ℕ}
    (hf : Automatic.Poly fuel) (hW : Automatic.Poly W) (hM : Automatic.Poly M)
    (hm1 : Automatic.Poly mu1) (hm2 : Automatic.Poly mu2) (hq : Automatic.Poly qIdx)
    (hscr : Automatic.Poly scr) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => rawUncompNuArith (fuel x) (W x) (M x) (mu1 x) (mu2 x) (qIdx x) (scr x) (L x)) := by
  rcases hf with ⟨Pf⟩; rcases hW with ⟨PW⟩; rcases hM with ⟨PM⟩; rcases hm1 with ⟨Pm1⟩
  rcases hm2 with ⟨Pm2⟩; rcases hq with ⟨Pq⟩; rcases hscr with ⟨Pscr⟩; rcases hL with ⟨PL⟩
  rcases poly_rawUncompNuArith_pair with ⟨Pr⟩
  exact ⟨(((Pf.fanout (PW.fanout (PM.fanout Pm1))).fanout (Pm2.fanout (Pq.fanout (Pscr.fanout PL)))).comp Pr).congr _ (fun _ => rfl)⟩

lemma uncompNuArith_toRawRev (F W M mu1 mu2 qIdx scr L : ℕ) (hL1 : 1 ≤ L) (hL : L ≤ F) (hM : M < 2 ^ L) :
    (uncompNuArith W M mu1 mu2 qIdx scr L).map toRawRev =
      rawUncompNuArith (List.range F) W M mu1 mu2 qIdx scr L := by
  unfold uncompNuArith rawUncompNuArith
  simp only [List.map_append]
  rw [addConstWithCarryRev_toRawRev_gen F W _ (2 ^ L - 1) 1 0 _ _ L hL
      (fun j hj => by simp [rawBit, testBit_two_pow_sub_one hj]),
    addConstWithCarryRev_toRawRev_gen F W _ (2 ^ L - 2) 2 0 _ _ L hL
      (fun j hj => by simp [rawBit, testBit_two_pow_sub_two hL1 hj]),
    copyRange_toRawRev F W _ _ L hL, addRegRev_toRawRev F W _ _ _ _ L hL,
    modReduceConstRev_toRawRev F W _ M _ _ L hL hM, addRegRev_toRawRev F W _ _ _ _ L hL,
    modReduceConstRev_toRawRev F W _ M _ _ L hL hM, modReduceConstRev_toRawRev F W _ M _ _ L hL hM]

def rawUncompNuCopy (fuel : List ℕ) (W mu1 mu2 qIdx scr L : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  rawCtrlCopyN fuel W (scr + 4 * L + 10) (scr + 4 * L + 17) scr L ++
  rawCtrlCopyN fuel W (scr + 4 * L + 13) (scr + 5 * L + 17) scr L ++
  rawCtrlCopyN fuel W (scr + 4 * L + 3) qIdx scr L ++
  rawSafeCnot W (scr + 4 * L + 14) (scr + L) ++
  rawCtrlCopyN fuel W (scr + 4 * L + 15) mu1 (scr + 2 * L) L ++
  rawCtrlCopyN fuel W (scr + 4 * L + 10) (scr + 8 * L + 17) (scr + 2 * L) L ++
  rawCtrlCopyN fuel W (scr + 4 * L + 12) mu2 (scr + 2 * L) L ++
  rawCtrlCopyN fuel W (scr + 4 * L + 13) (scr + 10 * L + 17) (scr + 2 * L) L ++
  rawCtrlCopyN fuel W (scr + 4 * L + 3) (scr + 11 * L + 17) (scr + 2 * L) L ++
  rawCtrlCopyN fuel W (scr + 4 * L + 16) mu1 (scr + 3 * L) L ++
  rawCtrlCopyN fuel W (scr + 4 * L + 11) mu2 (scr + 3 * L) L

@[fun_prop] lemma poly_rawUncompNuCopy_pair :
    Automatic.Poly (fun p : (List ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) =>
      rawUncompNuCopy p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  unfold rawUncompNuCopy; fun_prop

@[fun_prop] lemma poly_rawUncompNuCopy_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {W mu1 mu2 qIdx scr L : α → ℕ}
    (hf : Automatic.Poly fuel) (hW : Automatic.Poly W) (hm1 : Automatic.Poly mu1)
    (hm2 : Automatic.Poly mu2) (hq : Automatic.Poly qIdx) (hscr : Automatic.Poly scr) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => rawUncompNuCopy (fuel x) (W x) (mu1 x) (mu2 x) (qIdx x) (scr x) (L x)) := by
  rcases hf with ⟨Pf⟩; rcases hW with ⟨PW⟩; rcases hm1 with ⟨Pm1⟩
  rcases hm2 with ⟨Pm2⟩; rcases hq with ⟨Pq⟩; rcases hscr with ⟨Pscr⟩; rcases hL with ⟨PL⟩
  rcases poly_rawUncompNuCopy_pair with ⟨Pr⟩
  exact ⟨(((Pf.fanout (PW.fanout Pm1)).fanout (Pm2.fanout (Pq.fanout (Pscr.fanout PL)))).comp Pr).congr _ (fun _ => rfl)⟩

lemma uncompNuCopy_toRawRev (F W mu1 mu2 qIdx scr L : ℕ) (hL : L ≤ F) :
    (uncompNuCopy W mu1 mu2 qIdx scr L).map toRawRev =
      rawUncompNuCopy (List.range F) W mu1 mu2 qIdx scr L := by
  unfold uncompNuCopy rawUncompNuCopy
  simp only [List.map_append, ctrlCopyN_offset_toRawRev F W _ _ _ L hL, safeCnot_toRawRev]

def rawUncompNuAndBbas (fuel : List ℕ) (W M mu0 mu1 mu2 qIdx scr dstBbas dst0 dst1 dst2 L : ℕ) :
    List (ℕ × ℕ × ℕ × ℕ) :=
  let rbody :=
    rawUncompNuMcx fuel W mu0 qIdx scr L ++
    rawUncompNuComb W scr L ++
    rawUncompNuArith fuel W M mu1 mu2 qIdx scr L ++
    rawUncompNuCopy fuel W mu1 mu2 qIdx scr L
  let rcopy4 := (rangeFuel fuel (4 * L)).flatMap (fun j =>
    rawSafeCnot W (scr + j) (block4Fun dstBbas dst0 dst1 dst2 L j))
  rawBennett rbody rcopy4

@[fun_prop] lemma poly_block4Fun_pair :
    Automatic.Poly (fun p : (ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) => block4Fun p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  unfold block4Fun; fun_prop

@[fun_prop] lemma poly_block4Fun_comp {α : Type} [Automatic.Coding α]
    {d0 d1 d2 d3 L j : α → ℕ}
    (h0 : Automatic.Poly d0) (h1 : Automatic.Poly d1) (h2 : Automatic.Poly d2)
    (h3 : Automatic.Poly d3) (hL : Automatic.Poly L) (hj : Automatic.Poly j) :
    Automatic.Poly (fun x => block4Fun (d0 x) (d1 x) (d2 x) (d3 x) (L x) (j x)) := by
  rcases h0 with ⟨P0⟩; rcases h1 with ⟨P1⟩; rcases h2 with ⟨P2⟩
  rcases h3 with ⟨P3⟩; rcases hL with ⟨PL⟩; rcases hj with ⟨Pj⟩
  rcases poly_block4Fun_pair with ⟨Pr⟩
  exact ⟨(((P0.fanout P1).fanout (P2.fanout (P3.fanout (PL.fanout Pj)))).comp Pr).congr _ (fun _ => rfl)⟩

@[fun_prop] lemma poly_rawUncompNuAndBbas_pair :
    Automatic.Poly (fun p : (List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      rawUncompNuAndBbas p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2.1 p.1.2.2.2.2.2
        p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2) := by
  unfold rawUncompNuAndBbas rawBennett; fun_prop

@[fun_prop] lemma poly_rawUncompNuAndBbas_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {W M mu0 mu1 mu2 qIdx scr dstBbas dst0 dst1 dst2 L : α → ℕ}
    (hf : Automatic.Poly fuel) (hW : Automatic.Poly W) (hM : Automatic.Poly M)
    (hm0 : Automatic.Poly mu0) (hm1 : Automatic.Poly mu1) (hm2 : Automatic.Poly mu2)
    (hq : Automatic.Poly qIdx) (hscr : Automatic.Poly scr) (hdB : Automatic.Poly dstBbas)
    (hd0 : Automatic.Poly dst0) (hd1 : Automatic.Poly dst1) (hd2 : Automatic.Poly dst2) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => rawUncompNuAndBbas (fuel x) (W x) (M x) (mu0 x) (mu1 x) (mu2 x)
      (qIdx x) (scr x) (dstBbas x) (dst0 x) (dst1 x) (dst2 x) (L x)) := by
  rcases hf with ⟨Pf⟩; rcases hW with ⟨PW⟩; rcases hM with ⟨PM⟩; rcases hm0 with ⟨Pm0⟩
  rcases hm1 with ⟨Pm1⟩; rcases hm2 with ⟨Pm2⟩; rcases hq with ⟨Pq⟩; rcases hscr with ⟨Pscr⟩
  rcases hdB with ⟨PdB⟩; rcases hd0 with ⟨Pd0⟩; rcases hd1 with ⟨Pd1⟩; rcases hd2 with ⟨Pd2⟩; rcases hL with ⟨PL⟩
  rcases poly_rawUncompNuAndBbas_pair with ⟨Pr⟩
  exact ⟨(((Pf.fanout (PW.fanout (PM.fanout (Pm0.fanout (Pm1.fanout Pm2))))).fanout
    (Pq.fanout (Pscr.fanout (PdB.fanout (Pd0.fanout (Pd1.fanout (Pd2.fanout PL))))))).comp Pr).congr _ (fun _ => rfl)⟩

lemma uncompNuAndBbasRev_toRawRev (F W M mu0 mu1 mu2 qIdx scr dstBbas dst0 dst1 dst2 L : ℕ)
    (hL1 : 1 ≤ L) (h4L : 4 * L ≤ F) (hF1 : 1 ≤ F) (hM : M < 2 ^ L) :
    (uncompNuAndBbasRev W M mu0 mu1 mu2 qIdx scr dstBbas dst0 dst1 dst2 L).map toRawRev =
      rawUncompNuAndBbas (List.range F) W M mu0 mu1 mu2 qIdx scr dstBbas dst0 dst1 dst2 L := by
  have hL : L ≤ F := by omega
  unfold uncompNuAndBbasRev uncompNuBody rawUncompNuAndBbas
  apply bennett_toRawRev
  · unfold cnotCopy rangeFuel; rw [filter_range_lt_eq h4L]
    exact revLoop_map_toRawRev (4 * L) _ _ fun j _ => safeCnot_toRawRev W (scr + j) _
  · simp only [List.map_append]
    rw [uncompNuMcx_toRawRev F W mu0 qIdx scr L hL hF1,
      uncompNuComb_toRawRev W scr L,
      uncompNuArith_toRawRev F W M mu1 mu2 qIdx scr L hL1 hL hM,
      uncompNuCopy_toRawRev F W mu1 mu2 qIdx scr L hL]

def rawMackeyReindexRev (fuel : List ℕ) (W M L : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  let scr := 13 * L
  rawCompBasIdx fuel W (5 * L) (6 * L) (8 * L) (9 * L) 0 scr (11 * L) L ++
  rawCompBasIdx fuel W (5 * L) (6 * L) (2 * L) (3 * L) L scr (12 * L) L ++
  rawUncompNuAndBbas fuel W M (5 * L) (6 * L) (7 * L) (11 * L) scr 0 (8 * L) (9 * L) (10 * L) L ++
  rawUncompNuAndBbas fuel W M (5 * L) (6 * L) (7 * L) (12 * L) scr L (2 * L) (3 * L) (4 * L) L ++
  rawSwapRange fuel W 0 (5 * L) (3 * L) ++
  rawSwapRange fuel W (3 * L) (11 * L) L ++
  rawSwapRange fuel W (4 * L) (12 * L) L

@[fun_prop] lemma poly_rawMackeyReindexRev :
    Automatic.Poly (fun p : List ℕ × ℕ × ℕ × ℕ => rawMackeyReindexRev p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold rawMackeyReindexRev; fun_prop

@[fun_prop] lemma poly_rawMackeyReindexRev_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {W M L : α → ℕ}
    (hf : Automatic.Poly fuel) (hW : Automatic.Poly W) (hM : Automatic.Poly M) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => rawMackeyReindexRev (fuel x) (W x) (M x) (L x)) := by
  rcases hf with ⟨Pf⟩; rcases hW with ⟨PW⟩; rcases hM with ⟨PM⟩; rcases hL with ⟨PL⟩
  rcases poly_rawMackeyReindexRev with ⟨Pr⟩
  exact ⟨((Pf.fanout (PW.fanout (PM.fanout PL))).comp Pr).congr _ (fun _ => rfl)⟩

def mackeyReindexBuilder (xs : List Bool) : List Bool :=
  let fuel := fuelIdx xs
  encNatFuel fuel (mackeyWRaw xs) ++
    encRawLayerFuel fuel (compileRawRev (rawMackeyReindexRev fuel (mackeyWRaw xs) (mRaw xs) (labWRaw xs)))

lemma poly_list_append_comp {α β : Type} [Automatic.Coding α] [Automatic.Coding β] [Inhabited β]
    {f g : α → List β} (hf : Automatic.Poly f) (hg : Automatic.Poly g) :
    Automatic.Poly (fun x => f x ++ g x) := by
  rcases hf with ⟨Pf⟩; rcases hg with ⟨Pg⟩
  rcases (Automatic.Poly.list_append : Automatic.Poly fun p : List β × List β => p.1 ++ p.2) with ⟨Pap⟩
  exact ⟨((Pf.fanout Pg).comp Pap).congr _ (fun _ => rfl)⟩

lemma poly_mackeyReindexBuilder : Automatic.Poly mackeyReindexBuilder := by
  unfold mackeyReindexBuilder; dsimp only
  refine poly_list_append_comp (poly_encNatFuel_comp poly_fuelIdx poly_mackeyWRaw)
    (poly_encRawLayerFuel_comp poly_fuelIdx (poly_compileRawRev_comp
      (poly_rawMackeyReindexRev_comp poly_fuelIdx poly_mackeyWRaw poly_mRaw poly_labWRaw)))

lemma polyTime_of_automatic_str {f : Str → Str} (hf : Automatic.Poly f) :
    PolyTimeComputable f := by
  rcases hf with ⟨P⟩
  exact ⟨((BooleanLists.packProgram.comp P).comp BooleanLists.unpackProgram).stock⟩

lemma labW_le_two_encData_sq (D : FieldData) :
    D.labW ≤ 2 * D.encData.length ^ 2 := by
  have hp : D.p < 2 ^ D.p.bits.length := natBits_length_le_iff.mp le_rfl
  have hq : D.q < 2 ^ (D.p.bits.length * D.r) := by
    change D.p ^ D.r < 2 ^ (D.p.bits.length * D.r)
    rw [Nat.pow_mul]
    exact Nat.pow_lt_pow_left hp (by have := D.hr; omega)
  have hq2 : D.q ^ 2 < 2 ^ (2 * D.p.bits.length * D.r) := by
    calc D.q ^ 2 = D.q * D.q := sq D.q
      _ < 2 ^ (D.p.bits.length * D.r) * 2 ^ (D.p.bits.length * D.r) := Nat.mul_lt_mul_of_lt_of_lt hq hq
      _ = 2 ^ (2 * D.p.bits.length * D.r) := by rw [← Nat.pow_add]; ring_nf
  have hclog : D.labW ≤ 2 * D.p.bits.length * D.r := by
    unfold FieldData.labW
    rw [Nat.clog_le_iff_le_pow (by decide)]
    exact le_of_lt hq2
  have hp_len := encData_length_ge_p_bits D
  have hr_len := encData_length_ge_r D
  calc D.labW ≤ 2 * D.p.bits.length * D.r := hclog
    _ = 2 * (D.p.bits.length * D.r) := mul_assoc _ _ _
    _ ≤ 2 * (D.encData.length * D.encData.length) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hp_len hr_len)
    _ = 2 * D.encData.length ^ 2 := by rw [sq]

lemma mackeyReindex_fuel_sufficient (D : FieldData) (k : ℕ) :
    let F := (fuelVec (D.encData ++ encNat k)).length
    4 ≤ F ∧ 4 * D.labW ≤ F ∧ mackeyReindexW D ≤ F ∧ (compileRev (mackeyReindexRev D)).length ≤ F := by
  intro F
  have hF : F = 262144 * ((D.encData ++ encNat k).length + 2) ^ 4 := fuelVec_length _
  set N := (D.encData ++ encNat k).length
  have hL : D.labW ≤ 2 * (N + 2) ^ 2 := by
    have h1 := labW_le_two_encData_sq D
    have hN : D.encData.length ≤ N := by simp [N]
    have h2 : D.encData.length ^ 2 ≤ (N + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hL2 : D.labW * D.labW ≤ 4 * (N + 2) ^ 4 := by
    calc D.labW * D.labW ≤ (2 * (N + 2) ^ 2) * (2 * (N + 2) ^ 2) := Nat.mul_le_mul hL hL
      _ = 4 * (N + 2) ^ 4 := by ring
  have hN2 : 1 ≤ (N + 2) ^ 2 := Nat.one_le_pow 2 (N + 2) (by omega)
  have hN4 : 1 ≤ (N + 2) ^ 4 := Nat.one_le_pow 4 (N + 2) (by omega)
  have hL4 : D.labW ≤ 2 * (N + 2) ^ 4 := by
    calc D.labW ≤ 2 * (N + 2) ^ 2 := hL
      _ ≤ 2 * ((N + 2) ^ 2 * (N + 2) ^ 2) := by
          apply Nat.mul_le_mul_left 2
          exact Nat.le_mul_of_pos_right _ hN2
      _ = 2 * (N + 2) ^ 4 := by ring
  have hc : (compileRev (mackeyReindexRev D)).length ≤ 262144 * (N + 2) ^ 4 := by
    have h1 := compileRev_length_le (mackeyReindexRev D)
    have h2 := mackeyReindexRev_length_le D
    rw [Nat.mul_assoc 408 D.labW D.labW] at h2
    omega
  have hw : mackeyReindexW D ≤ 262144 * (N + 2) ^ 4 := by
    unfold mackeyReindexW
    omega
  have h4L : 4 * D.labW ≤ 262144 * (N + 2) ^ 4 := by omega
  have h4 : 4 ≤ 262144 * (N + 2) ^ 4 := by omega
  rw [hF]
  exact ⟨h4, h4L, hw, hc⟩

lemma mackeyReindexBuilder_eq (D : FieldData) (k : ℕ) :
    mackeyReindexBuilder (D.encData ++ encNat k) =
      encNat (mackeyReindexW D) ++ encLayer (compileRev (mackeyReindexRev D)) := by
  obtain ⟨h4, h4L, hW, hlen⟩ := mackeyReindex_fuel_sufficient D k
  set F := (fuelVec (D.encData ++ encNat k)).length
  have hL1 : 1 ≤ D.labW := by have := two_le_labW D; omega
  have hM : D.q - 1 < 2 ^ D.labW := by have := two_mul_q_sub_one_lt D; omega
  have hraw : (mackeyReindexRev D).map toRawRev =
      rawMackeyReindexRev (List.range F) (mackeyReindexW D) (D.q - 1) D.labW := by
    unfold mackeyReindexRev rawMackeyReindexRev
    simp only [Nat.zero_mul, Nat.one_mul, List.map_append]
    rw [compBasIdxRev_toRawRev F _ _ _ _ _ _ _ _ _ (by omega) (by omega),
      compBasIdxRev_toRawRev F _ _ _ _ _ _ _ _ _ (by omega) (by omega),
      uncompNuAndBbasRev_toRawRev F _ _ _ _ _ _ _ _ _ _ _ _ hL1 h4L (by omega) hM,
      uncompNuAndBbasRev_toRawRev F _ _ _ _ _ _ _ _ _ _ _ _ hL1 h4L (by omega) hM,
      swapRangeRev_toRawRev F _ _ _ _ (by omega),
      swapRangeRev_toRawRev F _ _ _ _ (by omega),
      swapRangeRev_toRawRev F _ _ _ _ (by omega)]
  unfold mackeyReindexBuilder
  dsimp only
  rw [mackeyWRaw_encData, mRaw_encData, labWRaw_encData]
  rw [show fuelIdx (D.encData ++ encNat k) = List.range F from rfl]
  rw [encNatFuel_eq hW, ← hraw, ← compileRev_toRawInstr, encRawLayerFuel_eq h4 hW _ hlen]

lemma r_le_log2_q (D : FieldData) : D.r ≤ Nat.log 2 D.q := by
  have hp2 : 2 ≤ D.p := D.hp.two_le
  have hpow : 2 ^ D.r ≤ D.q := by
    change 2 ^ D.r ≤ D.p ^ D.r
    exact Nat.pow_le_pow_left hp2 D.r
  have hq0 : D.q ≠ 0 := by have := D.one_lt_q; omega
  rw [← Nat.log2_eq_log_two, Nat.le_log2 hq0]
  exact hpow

lemma labW_le_two_log2_q_add_two (D : FieldData) : D.labW ≤ 2 * Nat.log 2 D.q + 2 := by
  unfold FieldData.labW
  rw [Nat.clog_le_iff_le_pow (by decide)]
  have hq : D.q < 2 ^ (Nat.log 2 D.q + 1) := Nat.lt_pow_succ_log_self (by decide) D.q
  have hq2 : D.q ^ 2 < 2 ^ (2 * Nat.log 2 D.q + 2) := by
    calc D.q ^ 2 = D.q * D.q := sq D.q
      _ < 2 ^ (Nat.log 2 D.q + 1) * 2 ^ (Nat.log 2 D.q + 1) := Nat.mul_lt_mul_of_lt_of_lt hq hq
      _ = 2 ^ (2 * Nat.log 2 D.q + 2) := by rw [← Nat.pow_add]; ring_nf
  exact le_of_lt hq2

lemma mackeyReindexCirc_length_bound (D : FieldData) (k : ℕ) :
    (compileRev (mackeyReindexRev D)).length ≤ 20 * (Nat.log 2 D.q + k + 2) ^ 20 := by
  set B := Nat.log 2 D.q + k + 2
  have hB : 2 ≤ B := by omega
  have hL : D.labW ≤ 2 * B := by have := labW_le_two_log2_q_add_two D; omega
  have hL2 : D.labW * D.labW ≤ 4 * B ^ 2 := by
    calc D.labW * D.labW ≤ (2 * B) * (2 * B) := Nat.mul_le_mul hL hL
      _ = 4 * B ^ 2 := by ring
  have hB2 : 1 ≤ B ^ 2 := Nat.one_le_pow 2 B (by omega)
  have hB1 : B ≤ B ^ 2 := by
    calc B = B * 1 := (Nat.mul_one B).symm
      _ ≤ B * B := Nat.mul_le_mul_left B (by omega)
      _ = B ^ 2 := (sq B).symm
  have hlen : (compileRev (mackeyReindexRev D)).length ≤ 80000 * B ^ 2 := by
    have h1 := compileRev_length_le (mackeyReindexRev D)
    have h2 := mackeyReindexRev_length_le D
    rw [Nat.mul_assoc 408 D.labW D.labW] at h2
    omega
  have hpow18 : 80000 ≤ 20 * B ^ 18 := by
    have h2_18 : 2 ^ 18 ≤ B ^ 18 := Nat.pow_le_pow_left hB 18
    have h80000 : (80000 : ℕ) ≤ 20 * 2 ^ 18 := by decide
    exact le_trans h80000 (Nat.mul_le_mul_left 20 h2_18)
  calc (compileRev (mackeyReindexRev D)).length ≤ 80000 * B ^ 2 := hlen
    _ ≤ (20 * B ^ 18) * B ^ 2 := Nat.mul_le_mul_right (B ^ 2) hpow18
    _ = 20 * B ^ 20 := by rw [mul_assoc, ← pow_add]

end PolyTimeSection

end GL2QFT_MackeyReindex_Aux

open GL2QFT GL2QFT.Circuits in
theorem solution :
    UniformlyImplementsOn (fun _ => True) (fun D => mackeyOutCode D) (fun D => D.outCode)
      (fun D => mackeyReindexMat D) := by
  refine ⟨fun D _ => GL2QFT_MackeyReindex_Aux.mackeyReindexW D,
    fun D _ => GL2QFT_MackeyReindex_Aux.compileRev (GL2QFT_MackeyReindex_Aux.mackeyReindexRev D),
    GL2QFT_MackeyReindex_Aux.mackeyReindexBuilder, 20, ?_, ?_, ?_, ?_⟩
  · exact GL2QFT_MackeyReindex_Aux.polyTime_of_automatic_str
      GL2QFT_MackeyReindex_Aux.poly_mackeyReindexBuilder
  · intro D _ k
    exact GL2QFT_MackeyReindex_Aux.mackeyReindexBuilder_eq D k
  · intro D _ k
    exact GL2QFT_MackeyReindex_Aux.mackeyReindexCirc_length_bound D k
  · intro D _ k
    refine ⟨?_, ?_, ?_⟩
    · dsimp only; unfold GL2QFT_MackeyReindex_Aux.mackeyReindexW; omega
    · dsimp only; unfold GL2QFT_MackeyReindex_Aux.mackeyReindexW; omega
    · exact GL2QFT_MackeyReindex_Aux.mackeyReindex_implements D ((1 / 2 : ℝ) ^ k) (by positivity)


