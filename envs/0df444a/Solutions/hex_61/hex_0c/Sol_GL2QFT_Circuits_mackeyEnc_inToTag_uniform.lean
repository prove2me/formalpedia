-- Prove2me | solution 1 for GL2QFT.Circuits.mackeyEnc_inToTag_uniform
-- status  : ACCEPTED   (prove)
-- author  : @dmitry
-- created : 2026-11-29T22:44:08.161798+00:00
-- url     : https://prove2.me/submissions/9cee7b14-9b75-463f-b0ca-51a006d3308b

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime

set_option autoImplicit false

noncomputable section

open Classical

namespace GL2QFT_InToTag_Aux

open GL2QFT GL2QFT.Circuits GL2QFT.Supplement GL2QFT.Supplement.TotalA
  GL2QFT.Supplement.AGammaGates QAlgorithms QAlgorithms.Complexity

lemma inCode_bit (D : FieldData) (g : D.G) (e : Fin 4) (j : ℕ) (hj : j < D.r)
    (d : ℕ) (hd : d < D.digitW) :
    D.inCode g ⟨(e.val * D.r + j) * D.digitW + d, by
      have h1 : e.val * D.r + j < 4 * D.r := by
        calc e.val * D.r + j < e.val * D.r + D.r := Nat.add_lt_add_left hj _
          _ = (e.val + 1) * D.r := by ring
          _ ≤ 4 * D.r := Nat.mul_le_mul_right _ e.isLt
      calc (e.val * D.r + j) * D.digitW + d
          < (e.val * D.r + j) * D.digitW + D.digitW := Nat.add_lt_add_left hd _
        _ = (e.val * D.r + j + 1) * D.digitW := by ring
        _ ≤ (4 * D.r) * D.digitW := Nat.mul_le_mul_right _ h1⟩ =
      (D.digit ((g : Matrix (Fin 2) (Fin 2) D.Fq)
        ⟨e.val / 2, Nat.div_lt_of_lt_mul e.isLt⟩ ⟨e.val % 2, Nat.mod_lt _ (by decide)⟩) j).testBit d := by
  have hL : 0 < D.digitW := by
    have hp : 2 ≤ D.p := D.hp.two_le
    exact Nat.clog_pos (by decide) hp
  have hr : 0 < D.r := D.hr
  dsimp only [FieldData.inCode, packNat]
  have hdivW : ((e.val * D.r + j) * D.digitW + d) / D.digitW = e.val * D.r + j := by
    rw [Nat.add_comm _ d, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hd, Nat.zero_add]
  have hmodW : ((e.val * D.r + j) * D.digitW + d) % D.digitW = d := by
    rw [Nat.add_comm _ d, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd]
  have hdivr : (e.val * D.r + j) / D.r = e.val := by
    rw [Nat.add_comm _ j, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt hj, Nat.zero_add]
  have hmodr : (e.val * D.r + j) % D.r = j := by
    rw [Nat.add_comm _ j, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  have hdiv2 : e.val / 2 % 2 = e.val / 2 := Nat.mod_eq_of_lt (by omega)
  simp only [hdivW, hmodW, hdivr, hmodr, hdiv2]

lemma tagCode_inl_bit (D : FieldData) (x : D.Fq) (k : ℕ) (hk : k < (D.r + 1) * D.labW) :
    D.tagCode (.inl x) ⟨k, hk⟩ =
      (if k < D.labW then false else (D.digit x (k / D.labW - 1)).testBit (k % D.labW)) := by
  have hq : 2 ≤ D.q := D.one_lt_q
  have hL : 0 < D.labW := by
    have : 4 ≤ D.q ^ 2 := by rw [sq]; exact Nat.mul_le_mul hq hq
    exact Nat.clog_pos (by decide) (by omega)
  dsimp only [FieldData.tagCode, packNat]
  by_cases h1 : k < D.labW
  · have hdiv0 : k / D.labW = 0 := Nat.div_eq_of_lt h1
    simp [h1, hdiv0]
  · have hdiv_pos : 1 ≤ k / D.labW := Nat.div_pos (not_lt.mp h1) hL
    have hdiv_ne : k / D.labW ≠ 0 := by omega
    simp [h1, hdiv_pos, hdiv_ne]


lemma circUnitary_nil (n : ℕ) : circUnitary ([] : List (Instr n)) = 1 := by
  simp [circUnitary, Circuit.unitary]

lemma circUnitary_append {n : ℕ} (c₁ c₂ : List (Instr n)) :
    circUnitary (c₁ ++ c₂) = circUnitary c₂ * circUnitary c₁ := by
  simp [circUnitary, Circuit.unitary]

@[simp]
lemma ket_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    (ket i : EuclideanSpace ℂ ι) j = if i = j then 1 else 0 := by
  simp [ket, eq_comm]

lemma act_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ)
    (ψ : EuclideanSpace ℂ ι) :
    act (A * B) ψ = act A (act B ψ) := by
  apply WithLp.ofLp_injective; simp [act, Matrix.mulVec_mulVec]

lemma act_add {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (ψ φ : EuclideanSpace ℂ ι) :
    act A (ψ + φ) = act A ψ + act A φ := by
  apply WithLp.ofLp_injective; simp [act, Matrix.mulVec_add]

lemma act_smul {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (c : ℂ) (ψ : EuclideanSpace ℂ ι) :
    act A (c • ψ) = c • act A ψ := by
  apply WithLp.ofLp_injective; simp [act, Matrix.mulVec_smul]

lemma ofLp_sum {ι κ : Type*} (s : Finset κ) (f : κ → EuclideanSpace ℂ ι) :
    WithLp.ofLp (∑ x ∈ s, f x) = ∑ x ∈ s, WithLp.ofLp (f x) := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih =>
      simp only [Finset.sum_cons]
      change WithLp.ofLp (f a) + WithLp.ofLp (∑ x ∈ s, f x) = _
      rw [ih]

lemma act_sum {ι κ : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (s : Finset κ)
    (f : κ → EuclideanSpace ℂ ι) :
    act A (∑ x ∈ s, f x) = ∑ x ∈ s, act A (f x) := by
  induction s using Finset.cons_induction with
  | empty => apply WithLp.ofLp_injective; simp [act]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, act_add, ih]

lemma act_ket {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (i : ι) :
    (act A (ket i) : EuclideanSpace ℂ ι) = WithLp.toLp 2 (fun j => A j i) := by
  apply WithLp.ofLp_injective
  funext j
  simp only [act, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, ket_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro hm; exact absurd (Finset.mem_univ i) hm

lemma matrix_eq_of_act_ket {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (h : ∀ i : ι, act A (ket i) = act B (ket i)) : A = B := by
  ext j i
  have hj := congrFun (congrArg WithLp.ofLp (h i)) j
  simpa [act_ket] using hj

lemma act_permMat {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ι) (i : ι) :
    act (permMat f) (ket i) = ket (f i) := by
  apply WithLp.ofLp_injective; funext j; simp [act_ket, permMat, ket_apply, eq_comm]

lemma permMat_mul {ι : Type} [Fintype ι] [DecidableEq ι] (g f : ι → ι) :
    permMat g * permMat f = permMat (g ∘ f) := by
  apply matrix_eq_of_act_ket; intro i; rw [act_mul, act_permMat, act_permMat, act_permMat]; rfl

lemma embedOp_one {k n : ℕ} (e : Fin k ↪ Fin n) :
    embedOp (1 : Matrix (Qubits k) (Qubits k) ℂ) e = 1 := by
  ext y z
  simp only [embedOp, Matrix.of_apply, Matrix.one_apply]
  by_cases h1 : ∀ a : Fin n, a ∉ Set.range e → y a = z a
  · rw [if_pos h1]
    by_cases hcomp : y ∘ e = z ∘ e
    · have hyz : y = z := by
        funext a
        by_cases ha : a ∈ Set.range e
        · rcases ha with ⟨i, rfl⟩; exact congrFun hcomp i
        · exact h1 a ha
      subst hyz; simp
    · have hyz : y ≠ z := fun h => hcomp (by subst h; rfl)
      simp [hcomp, hyz]
  · have hyz : y ≠ z := fun h => h1 fun a _ => by subst h; rfl
    rw [if_neg h1, if_neg hyz]

lemma wire1_apply {n : ℕ} (i : Fin n) (x : Fin 1) : wire1 i x = i := rfl
lemma wire2_0 {n : ℕ} (i j : Fin n) (hij : i ≠ j) : wire2 i j hij 0 = i := rfl
lemma wire2_1 {n : ℕ} (i j : Fin n) (hij : i ≠ j) : wire2 i j hij 1 = j := rfl

lemma embedOp_wire1 {n : ℕ} (M : Matrix Bool Bool ℂ) (i : Fin n) (y z : Qubits n) :
    embedOp (M.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) (wire1 i) y z =
      if ∀ a : Fin n, a ≠ i → y a = z a then M (y i) (z i) else 0 := by
  have hrange : ∀ a : Fin n, a ∉ Set.range (wire1 i) ↔ a ≠ i := by
    intro a
    constructor
    · intro h heq; apply h; exact ⟨0, by rw [wire1_apply, heq]⟩
    · intro h ⟨b, hb⟩; rw [wire1_apply] at hb; exact h hb.symm
  simp only [embedOp, Matrix.of_apply, Matrix.submatrix_apply, Function.comp_apply, wire1_apply]
  change (if ∀ a : Fin n, a ∉ Set.range (wire1 i) → y a = z a then M (y i) (z i) else 0) = _
  by_cases h1 : ∀ a : Fin n, a ≠ i → y a = z a
  · rw [if_pos (fun a ha => h1 a ((hrange a).mp ha)), if_pos h1]
  · rw [if_neg (fun h => h1 fun a ha => h a ((hrange a).mpr ha)), if_neg h1]

lemma embedOp_wire2 {n : ℕ} (M : Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (i j : Fin n) (hij : i ≠ j) (y z : Qubits n) :
    embedOp (M.submatrix (fun b : Qubits 2 => (b 0, b 1)) (fun b : Qubits 2 => (b 0, b 1)))
        (wire2 i j hij) y z =
      if ∀ a : Fin n, a ≠ i → a ≠ j → y a = z a then M (y i, y j) (z i, z j) else 0 := by
  have hrange : ∀ a : Fin n, a ∉ Set.range (wire2 i j hij) ↔ (a ≠ i ∧ a ≠ j) := by
    intro a
    constructor
    · intro h; exact ⟨fun heq => h ⟨0, by rw [wire2_0, heq]⟩, fun heq => h ⟨1, by rw [wire2_1, heq]⟩⟩
    · rintro ⟨hi, hj⟩ ⟨b, hb⟩
      fin_cases b
      · change wire2 i j hij 0 = a at hb; rw [wire2_0] at hb; exact hi hb.symm
      · change wire2 i j hij 1 = a at hb; rw [wire2_1] at hb; exact hj hb.symm
  simp only [embedOp, Matrix.of_apply, Matrix.submatrix_apply, Function.comp_apply, wire2_0, wire2_1]
  change (if ∀ a : Fin n, a ∉ Set.range (wire2 i j hij) → y a = z a then
      M (y i, y j) (z i, z j) else 0) = _
  by_cases h1 : ∀ a : Fin n, a ≠ i → a ≠ j → y a = z a
  · rw [if_pos (fun a ha => let h := (hrange a).mp ha; h1 a h.1 h.2), if_pos h1]
  · rw [if_neg (fun h => h1 fun a hi hj => h a ((hrange a).mpr ⟨hi, hj⟩)), if_neg h1]

lemma instr_x_unitary {n : ℕ} (i : Fin n) :
    circUnitary [.x i] = permMat (fun q : Qubits n => Function.update q i (!q i)) := by
  ext y z
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  change embedOp (pauliX.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) (wire1 i) y z = _
  rw [embedOp_wire1]
  simp only [pauliX, permMat, Matrix.of_apply]
  by_cases hother : ∀ a : Fin n, a ≠ i → y a = z a
  · rw [if_pos hother]
    by_cases hy : y = Function.update z i (!z i)
    · subst hy; simp
    · rw [if_neg hy]
      have hne : y i = z i := by
        by_contra h; apply hy; funext a
        by_cases ha : a = i
        · subst ha; cases hyi : y a <;> cases hzi : z a <;> simp_all
        · simp [ha, hother a ha]
      simp [hne]
  · rw [if_neg hother]
    have hy : y ≠ Function.update z i (!z i) := fun h => hother fun a ha => by simp [h, ha]
    rw [if_neg hy]

lemma instr_cnot_unitary {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    circUnitary [.cnot i j hij] =
      permMat (fun q : Qubits n => Function.update q j (xor (q j) (q i))) := by
  ext y z
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  change embedOp (cnot.submatrix (fun b : Qubits 2 => (b 0, b 1)) (fun b : Qubits 2 => (b 0, b 1)))
    (wire2 i j hij) y z = _
  rw [embedOp_wire2]
  simp only [cnot, permMat, Matrix.of_apply]
  by_cases hother : ∀ a : Fin n, a ≠ i → a ≠ j → y a = z a
  · rw [if_pos hother]
    by_cases hy : y = Function.update z j (xor (z j) (z i))
    · subst hy; rw [if_pos rfl, if_pos ⟨by simp [hij], by simp⟩]
    · rw [if_neg hy]
      have hnot : ¬ (y i = z i ∧ y j = xor (z j) (z i)) := by
        rintro ⟨hi, hj⟩; apply hy; funext a
        by_cases haj : a = j
        · subst haj; simp [hj]
        · by_cases hai : a = i
          · subst hai; simp [hi, haj]
          · simp [haj, hother a hai haj]
      rw [if_neg hnot]
  · rw [if_neg hother]
    have hy : y ≠ Function.update z j (xor (z j) (z i)) := fun h => hother fun a _ haj => by simp [h, haj]
    rw [if_neg hy]

lemma act_x_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary [.x i]) (ket q) = ket (Function.update q i (!q i)) := by
  rw [instr_x_unitary, act_permMat]

lemma act_cnot_ket {n : ℕ} (i j : Fin n) (hij : i ≠ j) (q : Qubits n) :
    act (circUnitary [.cnot i j hij]) (ket q) =
      ket (Function.update q j (xor (q j) (q i))) := by
  rw [instr_cnot_unitary, act_permMat]

lemma act_s_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary [.s i]) (ket q) = (if q i then Complex.I else 1) • ket q := by
  apply WithLp.ofLp_injective; funext y
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  rw [act_ket]
  simp only [PiLp.smul_apply, smul_eq_mul, ket_apply]
  change embedOp (phaseS.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) (wire1 i) y q = _
  rw [embedOp_wire1]
  by_cases hyq : q = y
  · subst hyq; simp [phaseS]
  · rw [if_neg hyq, mul_zero]
    split_ifs with hother
    · have hne : y i ≠ q i := fun heq => hyq (by funext a; by_cases ha : a = i <;> simp [ha, heq, hother])
      simp [phaseS, Matrix.diagonal, hne]
    · rfl

lemma act_t_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary [.t i]) (ket q) =
      (if q i then Complex.exp (Complex.I * Real.pi / 4) else 1) • ket q := by
  apply WithLp.ofLp_injective; funext y
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  rw [act_ket]
  simp only [PiLp.smul_apply, smul_eq_mul, ket_apply]
  change embedOp (gateT.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) (wire1 i) y q = _
  rw [embedOp_wire1]
  by_cases hyq : q = y
  · subst hyq; simp [gateT]
  · rw [if_neg hyq, mul_zero]
    split_ifs with hother
    · have hne : y i ≠ q i := fun heq => hyq (by funext a; by_cases ha : a = i <;> simp [ha, heq, hother])
      simp [gateT, Matrix.diagonal, hne]
    · rfl

lemma act_h_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary [.h i]) (ket q) =
      ((Real.sqrt 2)⁻¹ : ℂ) •
        (ket (Function.update q i false) +
          (if q i then (-1 : ℂ) else 1) • ket (Function.update q i true)) := by
  apply WithLp.ofLp_injective; funext y
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  rw [act_ket]
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, ket_apply]
  change embedOp (hadamard.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) (wire1 i) y q = _
  rw [embedOp_wire1]
  simp only [hadamard, Matrix.of_apply]
  by_cases hother : ∀ a : Fin n, a ≠ i → y a = q a
  · rw [if_pos hother]
    have hy_f : Function.update q i false = y ↔ y i = false := by
      constructor
      · intro h; simp [← h]
      · intro h; funext a; by_cases ha : a = i <;> simp [ha, h, fun h' => (hother a h').symm]
    have hy_t : Function.update q i true = y ↔ y i = true := by
      constructor
      · intro h; simp [← h]
      · intro h; funext a; by_cases ha : a = i <;> simp [ha, h, fun h' => (hother a h').symm]
    cases hyi : y i
    · have hf : Function.update q i false = y := hy_f.mpr hyi
      have ht : Function.update q i true ≠ y := fun h => by have := hy_t.mp h; simp_all
      rw [if_pos hf, if_neg ht]; cases hqi : q i <;> simp
    · have hf : Function.update q i false ≠ y := fun h => by have := hy_f.mp h; simp_all
      have ht : Function.update q i true = y := hy_t.mpr hyi
      rw [if_neg hf, if_pos ht]; cases hqi : q i <;> simp
  · rw [if_neg hother]
    have hf : Function.update q i false ≠ y := fun h => hother fun a ha => by simp [← h, ha]
    have ht : Function.update q i true ≠ y := fun h => hother fun a ha => by simp [← h, ha]
    rw [if_neg hf, if_neg ht]; simp

def tdg {n : ℕ} (i : Fin n) : List (Instr n) := [.s i, .s i, .s i, .t i]

lemma act_tdg_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary (tdg i)) (ket q) =
      (if q i then (-Complex.I) * Complex.exp (Complex.I * Real.pi / 4) else 1) • ket q := by
  have h : tdg i = ([.s i] ++ [.s i]) ++ ([.s i] ++ [.t i]) := rfl
  rw [h, circUnitary_append, circUnitary_append, circUnitary_append, act_mul, act_mul, act_mul]
  simp only [act_s_ket, act_t_ket, act_smul, smul_smul]
  cases q i
  · simp
  · simp only [↓reduceIte]
    congr 1
    rw [Complex.I_mul_I]
    ring

lemma omega_sq :
    Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4) = Complex.I := by
  rw [← Complex.exp_add]
  have harg : Complex.I * Real.pi / 4 + Complex.I * Real.pi / 4 = (Real.pi / 2 : ℂ) * Complex.I := by ring
  rw [harg, Complex.exp_pi_div_two_mul_I]

lemma sqrt2_inv_sq : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
  have hr : ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  simpa using (congrArg (fun r : ℝ => (r : ℂ)) hr)

def q3 (a b c : Bool) : Qubits 3
  | 0 => a
  | 1 => b
  | 2 => c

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
  simp only [ket3, act_add, act_smul, act_h_ket, q3_2, update_q3_2]
  simp only [Bool.false_eq_true, ↓reduceIte, one_smul, smul_add, smul_smul]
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
  [.h 2, .cnot 1 2 (by decide)] ++ tdg 2 ++
  [.cnot 0 2 (by decide), .t 2, .cnot 1 2 (by decide)] ++ tdg 2 ++
  [.cnot 0 2 (by decide), .t 2, .h 2]

def ccx3 : List (Instr 3) :=
  ccx3Mid ++ [.t 1, .cnot 0 1 (by decide), .t 0] ++ tdg 1 ++ [.cnot 0 1 (by decide)]

lemma ccx3_length_eq : ccx3.length = 24 := rfl

lemma act_ccx3Mid_ket (a b c : Bool) :
    act (circUnitary ccx3Mid) (ket (q3 a b c)) =
      (if a && b then -Complex.I else 1) • ket (q3 a b (xor c (a && b))) := by
  set s : ℂ := ((Real.sqrt 2)⁻¹ : ℂ)
  have hs2 : s * s = (2 : ℂ)⁻¹ := sqrt2_inv_sq
  have hω2 : ∀ z : ℂ, Complex.exp (Complex.I * Real.pi / 4) * (Complex.exp (Complex.I * Real.pi / 4) * z) = Complex.I * z := by
    intro z; rw [← mul_assoc, omega_sq]
  have hωω' : ∀ z : ℂ, Complex.exp (Complex.I * Real.pi / 4) * ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * z) = z := by
    intro z
    calc Complex.exp (Complex.I * Real.pi / 4) * ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * z)
        = (-Complex.I * (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4))) * z := by ring
      _ = (-Complex.I * Complex.I) * z := by rw [omega_sq]
      _ = z := by simp [Complex.I_mul_I]
  have hω'ω : ∀ z : ℂ, (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * (Complex.exp (Complex.I * Real.pi / 4) * z) = z := by
    intro z
    calc (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * (Complex.exp (Complex.I * Real.pi / 4) * z)
        = (-Complex.I * (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4))) * z := by ring
      _ = (-Complex.I * Complex.I) * z := by rw [omega_sq]
      _ = z := by simp [Complex.I_mul_I]
  have hω'2 : ∀ z : ℂ, (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * z) = -Complex.I * z := by
    intro z
    calc (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * z)
        = ((Complex.I * Complex.I) * (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4))) * z := by ring
      _ = ((-1) * Complex.I) * z := by rw [Complex.I_mul_I, omega_sq]
      _ = -Complex.I * z := by ring
  have hsplit : ccx3Mid =
      [.h 2] ++ [.cnot 1 2 (by decide)] ++ tdg 2 ++ [.cnot 0 2 (by decide)] ++
      [.t 2] ++ [.cnot 1 2 (by decide)] ++ tdg 2 ++ [.cnot 0 2 (by decide)] ++
      [.t 2] ++ [.h 2] := by simp [ccx3Mid, List.append_assoc]
  set α₀ : ℂ := if c then 0 else 1
  set β₀ : ℂ := if c then 1 else 0
  have hket : ket (q3 a b c) = ket3 a b α₀ β₀ := by cases c <;> simp [ket3, α₀, β₀]
  rw [hsplit, hket]
  simp only [circUnitary_append, act_mul]
  change act (circUnitary [.h 2]) (act (circUnitary [.t 2]) (act (circUnitary [.cnot 0 2 (by decide)])
    (act (circUnitary (tdg 2)) (act (circUnitary [.cnot 1 2 (by decide)]) (act (circUnitary [.t 2])
      (act (circUnitary [.cnot 0 2 (by decide)]) (act (circUnitary (tdg 2))
        (act (circUnitary [.cnot 1 2 (by decide)]) (act (circUnitary [.h 2])
          (ket3 a b α₀ β₀)))))))))) = _
  rw [ket3_h2, ket3_cnot12]
  cases b
  · rw [if_neg Bool.false_ne_true, ket3_tdg2, ket3_cnot02]
    cases a
    · rw [if_neg Bool.false_ne_true, ket3_t2, hωω',
        ket3_cnot12, if_neg Bool.false_ne_true, ket3_tdg2, ket3_cnot02,
        if_neg Bool.false_ne_true, ket3_t2, hωω', ket3_h2]
      have h1 : s * (s * (α₀ + β₀) + s * (α₀ - β₀)) = α₀ := by
        calc s * (s * (α₀ + β₀) + s * (α₀ - β₀)) = (s * s) * (2 * α₀) := by ring
          _ = (2 : ℂ)⁻¹ * (2 * α₀) := by rw [hs2]
          _ = α₀ := by ring
      have h2 : s * (s * (α₀ + β₀) - s * (α₀ - β₀)) = β₀ := by
        calc s * (s * (α₀ + β₀) - s * (α₀ - β₀)) = (s * s) * (2 * β₀) := by ring
          _ = (2 : ℂ)⁻¹ * (2 * β₀) := by rw [hs2]
          _ = β₀ := by ring
      change ket3 false false (s * (s * (α₀ + β₀) + s * (α₀ - β₀))) (s * (s * (α₀ + β₀) - s * (α₀ - β₀))) = _
      rw [h1, h2, ← hket]; simp
    · rw [if_pos rfl, ket3_t2, ket3_cnot12, if_neg Bool.false_ne_true,
        ket3_tdg2, hω'ω, ket3_cnot02, if_pos rfl, ket3_t2, hωω', ket3_h2]
      have h1 : s * (s * (α₀ + β₀) + s * (α₀ - β₀)) = α₀ := by
        calc s * (s * (α₀ + β₀) + s * (α₀ - β₀)) = (s * s) * (2 * α₀) := by ring
          _ = (2 : ℂ)⁻¹ * (2 * α₀) := by rw [hs2]
          _ = α₀ := by ring
      have h2 : s * (s * (α₀ + β₀) - s * (α₀ - β₀)) = β₀ := by
        calc s * (s * (α₀ + β₀) - s * (α₀ - β₀)) = (s * s) * (2 * β₀) := by ring
          _ = (2 : ℂ)⁻¹ * (2 * β₀) := by rw [hs2]
          _ = β₀ := by ring
      change ket3 true false (s * (s * (α₀ + β₀) + s * (α₀ - β₀))) (s * (s * (α₀ + β₀) - s * (α₀ - β₀))) = _
      rw [h1, h2, ← hket]; simp
  · rw [if_pos rfl, ket3_tdg2, ket3_cnot02]
    cases a
    · rw [if_neg Bool.false_ne_true, ket3_t2, hωω',
        ket3_cnot12, if_pos rfl, ket3_tdg2, ket3_cnot02, if_neg Bool.false_ne_true,
        ket3_t2, hωω', ket3_h2]
      have h1 : s * (s * (α₀ + β₀) + s * (α₀ - β₀)) = α₀ := by
        calc s * (s * (α₀ + β₀) + s * (α₀ - β₀)) = (s * s) * (2 * α₀) := by ring
          _ = (2 : ℂ)⁻¹ * (2 * α₀) := by rw [hs2]
          _ = α₀ := by ring
      have h2 : s * (s * (α₀ + β₀) - s * (α₀ - β₀)) = β₀ := by
        calc s * (s * (α₀ + β₀) - s * (α₀ - β₀)) = (s * s) * (2 * β₀) := by ring
          _ = (2 : ℂ)⁻¹ * (2 * β₀) := by rw [hs2]
          _ = β₀ := by ring
      change ket3 false true (s * (s * (α₀ + β₀) + s * (α₀ - β₀))) (s * (s * (α₀ + β₀) - s * (α₀ - β₀))) = _
      rw [h1, h2, ← hket]; simp
    · rw [if_pos rfl, ket3_t2, ket3_cnot12, if_pos rfl,
        ket3_tdg2, hω'2, ket3_cnot02, if_pos rfl, ket3_t2, hω2, ket3_h2]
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
      ccx3Mid ++ [.t 1] ++ [.cnot 0 1 (by decide)] ++ [.t 0] ++ tdg 1 ++ [.cnot 0 1 (by decide)] := by
    simp [ccx3, List.append_assoc]
  rw [hsplit]
  simp only [circUnitary_append, act_mul, act_ccx3Mid_ket]
  change act (circUnitary [.cnot 0 1 (by decide)]) (act (circUnitary (tdg 1))
    (act (circUnitary [.t 0]) (act (circUnitary [.cnot 0 1 (by decide)])
      (act (circUnitary [.t 1]) ((if q 0 && q 1 then -Complex.I else 1) •
        ket (q3 (q 0) (q 1) (xor (q 2) (q 0 && q 1)))))))) = _
  have hω1 : Complex.exp (Complex.I * Real.pi / 4) * (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) = 1 := by
    calc Complex.exp (Complex.I * Real.pi / 4) * (-Complex.I * Complex.exp (Complex.I * Real.pi / 4))
        = -Complex.I * (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4)) := by ring
      _ = -Complex.I * Complex.I := by rw [omega_sq]
      _ = 1 := by simp [Complex.I_mul_I]
  have hω2 : (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * Complex.exp (Complex.I * Real.pi / 4) = 1 := by
    calc (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * Complex.exp (Complex.I * Real.pi / 4)
        = -Complex.I * (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4)) := by ring
      _ = -Complex.I * Complex.I := by rw [omega_sq]
      _ = 1 := by simp [Complex.I_mul_I]
  cases h0 : q 0 <;> cases h1 : q 1
  · simp only [act_t_ket, act_cnot_ket, act_tdg_ket, q3_0, q3_1,
      update_q3_1, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.xor_false, one_smul]
  · simp only [act_smul, act_t_ket, act_cnot_ket, act_tdg_ket, q3_0, q3_1,
      update_q3_1, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.xor_false, one_smul, smul_smul, hω1]
  · simp only [act_smul, act_t_ket, act_cnot_ket, act_tdg_ket, q3_0, q3_1,
      update_q3_1, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
      Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, one_smul, smul_smul, hω1]
  · simp only [act_smul, act_t_ket, act_cnot_ket, act_tdg_ket, q3_0, q3_1,
      update_q3_1, Bool.true_and, ↓reduceIte, Bool.xor_true, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, smul_smul, hω2, one_smul]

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
  ext y z
  simp only [embedOp, Matrix.of_apply]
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
    · have h3 : ∀ a : Fin n, a ∉ Set.range (w.trans e) → y a = z a := hiff.mp ⟨h1, h2⟩
      rw [if_pos h1, if_pos h2, if_pos h3, hc1, hc2]
    · have h3 : ¬ (∀ a : Fin n, a ∉ Set.range (w.trans e) → y a = z a) :=
        fun h => h2 (hiff.mpr h).2
      rw [if_pos h1, if_neg h2, if_neg h3]
  · have h3 : ¬ (∀ a : Fin n, a ∉ Set.range (w.trans e) → y a = z a) :=
      fun h => h1 (hiff.mpr h).1
    rw [if_neg h1, if_neg h3]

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
  ext y z
  simp only [embedOp, permMat, Matrix.of_apply]
  by_cases hy : y = Function.update z k (xor (z k) (z i && z j))
  · subst hy; rw [if_pos rfl, if_pos]
    · rw [if_pos]; funext a
      match a with
      | ⟨0, _⟩ => change Function.update z k (xor (z k) (z i && z j)) i = z i; exact Function.update_of_ne hik _ _
      | ⟨1, _⟩ => change Function.update z k (xor (z k) (z i && z j)) j = z j; exact Function.update_of_ne hjk _ _
      | ⟨2, _⟩ => change Function.update z k (xor (z k) (z i && z j)) k = xor (z k) (z i && z j); exact Function.update_self _ _ _
    · intro a ha; have hak : a ≠ k := fun heq => ha ⟨2, by rw [wire3_2, heq]⟩; simp [hak]
  · rw [if_neg hy]
    by_cases h1 : ∀ a : Fin n, a ∉ Set.range e → y a = z a
    · rw [if_pos h1]
      by_cases h2 : y ∘ e = Function.update (z ∘ e) 2 (xor ((z ∘ e) 2) ((z ∘ e) 0 && (z ∘ e) 1))
      · exfalso; apply hy; funext a
        by_cases hak : a = k
        · rw [hak]; simpa [e] using congrFun h2 2
        · by_cases hai : a = i
          · rw [hai, Function.update_of_ne hik]; simpa [e] using congrFun h2 0
          · by_cases haj : a = j
            · rw [haj, Function.update_of_ne hjk]; simpa [e] using congrFun h2 1
            · have ha_range : a ∉ Set.range e := by
                rintro ⟨⟨b, hb_lt⟩, hb⟩
                rcases b with _ | _ | _ | _
                · change wire3 i j k hij hik hjk 0 = a at hb; rw [wire3_0] at hb; exact hai hb.symm
                · change wire3 i j k hij hik hjk 1 = a at hb; rw [wire3_1] at hb; exact haj hb.symm
                · change wire3 i j k hij hik hjk 2 = a at hb; rw [wire3_2] at hb; exact hak hb.symm
                · omega
              simpa [hak] using h1 a ha_range
      · rw [if_neg h2]
    · rw [if_neg h1]

lemma implements_of_act_ket_perm {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] {n : ℕ}
    (U : Matrix (Qubits n) (Qubits n) ℂ) (cin : X → Qubits n) (cout : Y → Qubits n)
    (f : X → Y) (ε : ℝ) (hε : 0 ≤ ε) (h : ∀ x, act U (ket (cin x)) = ket (cout (f x))) :
    Implements U cin cout (permMat f) ε := by
  intro ψ
  have hembed_in : embedVec cin ψ = ∑ x : X, ψ x • ket (cin x) := by
    apply WithLp.ofLp_injective; funext q; rw [ofLp_sum, Finset.sum_apply]; simp [embedVec, ket_apply, eq_comm]
  have hembed_out : embedVec cout (WithLp.toLp 2 ((permMat f).mulVec (WithLp.ofLp ψ))) =
      ∑ x : X, ψ x • ket (cout (f x)) := by
    apply WithLp.ofLp_injective; funext q; rw [ofLp_sum, Finset.sum_apply]
    simp only [embedVec, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul, ket_apply,
      Matrix.mulVec, dotProduct, permMat, Matrix.of_apply]
    calc (∑ y : Y, if cout y = q then ∑ x : X, (if y = f x then (1 : ℂ) else 0) * ψ x else 0)
        = ∑ y : Y, ∑ x : X, (if cout y = q then if y = f x then ψ x else 0 else 0) := by
            refine Finset.sum_congr rfl fun y _ => ?_; split_ifs
            · refine Finset.sum_congr rfl fun x _ => ?_; split_ifs <;> simp
            · simp
      _ = ∑ x : X, ∑ y : Y, (if y = f x then if cout y = q then ψ x else 0 else 0) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            by_cases h1 : cout y = q <;> by_cases h2 : y = f x <;> simp [h1, h2]
      _ = ∑ x : X, if cout (f x) = q then ψ x else 0 := by
            refine Finset.sum_congr rfl fun x _ => ?_; rw [Finset.sum_eq_single (f x)]
            · simp
            · intro y _ hy; simp [hy]
            · intro hm; exact absurd (Finset.mem_univ _) hm
      _ = ∑ x : X, ψ x * (if cout (f x) = q then 1 else 0) := by
            refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  have hact : act U (embedVec cin ψ) =
      embedVec cout (WithLp.toLp 2 ((permMat f).mulVec (WithLp.ofLp ψ))) := by
    rw [hembed_in, hembed_out, act_sum]; refine Finset.sum_congr rfl fun x _ => ?_; rw [act_smul, h x]
  rw [hact, sub_self, norm_zero]; exact mul_nonneg hε (norm_nonneg ψ)

/-! ### Reversible `Op` engine on `ℕ → Bool` -/

abbrev Op := ℕ × ℕ × ℕ × ℕ
@[reducible] def opX (i : ℕ) : Op := (0, i, 0, 0)
@[reducible] def opCnot (c t : ℕ) : Op := (1, c, t, 0)
@[reducible] def opCcx (a b c : ℕ) : Op := (2, a, b, c)

def evalOp (op : Op) (s : ℕ → Bool) : ℕ → Bool :=
  if op.1 = 0 then Function.update s op.2.1 (!s op.2.1)
  else if op.1 = 1 then Function.update s op.2.2.1 (xor (s op.2.2.1) (s op.2.1))
  else if op.1 = 2 then Function.update s op.2.2.2 (xor (s op.2.2.2) (s op.2.1 && s op.2.2.1))
  else s

def evalOps (ops : List Op) (s : ℕ → Bool) : ℕ → Bool :=
  ops.foldl (fun st op => evalOp op st) s

def ValidOp (W : ℕ) (op : Op) : Prop :=
  (op.1 = 0 ∧ op.2.1 < W) ∨
  (op.1 = 1 ∧ op.2.1 < W ∧ op.2.2.1 < W ∧ op.2.1 ≠ op.2.2.1) ∨
  (op.1 = 2 ∧ op.2.1 < W ∧ op.2.2.1 < W ∧ op.2.2.2 < W ∧
    op.2.1 ≠ op.2.2.1 ∧ op.2.1 ≠ op.2.2.2 ∧ op.2.2.1 ≠ op.2.2.2)

def opTarget (op : Op) : ℕ :=
  if op.1 = 0 then op.2.1 else if op.1 = 1 then op.2.2.1 else op.2.2.2

def opAllWires (P : ℕ → Prop) (op : Op) : Prop :=
  (op.1 = 0 ∧ P op.2.1) ∨
  (op.1 = 1 ∧ P op.2.1 ∧ P op.2.2.1) ∨
  (op.1 = 2 ∧ P op.2.1 ∧ P op.2.2.1 ∧ P op.2.2.2)

@[simp] lemma evalOps_nil (s : ℕ → Bool) : evalOps [] s = s := rfl
@[simp] lemma evalOps_cons (op : Op) (ops : List Op) (s : ℕ → Bool) :
    evalOps (op :: ops) s = evalOps ops (evalOp op s) := rfl
@[simp] lemma evalOps_append (l₁ l₂ : List Op) (s : ℕ → Bool) :
    evalOps (l₁ ++ l₂) s = evalOps l₂ (evalOps l₁ s) := List.foldl_append

lemma evalOp_involutive {W : ℕ} {op : Op} (hv : ValidOp W op) (s : ℕ → Bool) :
    evalOp op (evalOp op s) = s := by
  funext k
  rcases hv with ⟨h0, _⟩ | ⟨h1, _, _, hne⟩ | ⟨h2, _, _, _, _, h13, h23⟩
  · simp only [evalOp, h0, ↓reduceIte]; by_cases hk : k = op.2.1 <;> simp [hk]
  · simp only [evalOp, h1, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
    by_cases hk : k = op.2.2.1
    · subst hk; simp only [Function.update_self, Function.update_of_ne hne]
      cases s op.2.1 <;> cases s op.2.2.1 <;> rfl
    · simp [hk]
  · simp only [evalOp, h2, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
    by_cases hk : k = op.2.2.2
    · subst hk; simp only [Function.update_self, Function.update_of_ne h13, Function.update_of_ne h23]
      cases s op.2.1 <;> cases s op.2.2.1 <;> cases s op.2.2.2 <;> rfl
    · simp [hk]

lemma evalOps_reverse {W : ℕ} (ops : List Op) (hv : ∀ op ∈ ops, ValidOp W op) (s : ℕ → Bool) :
    evalOps ops.reverse (evalOps ops s) = s := by
  induction ops generalizing s with
  | nil => simp
  | cons op ops ih =>
    rw [List.reverse_cons, evalOps_append]
    have hs1 : evalOps (op :: ops) s = evalOps ops (evalOp op s) := rfl
    rw [hs1, ih (fun g hg => hv g (List.mem_cons_of_mem op hg)) (evalOp op s), evalOps_cons, evalOps_nil]
    exact evalOp_involutive (hv op List.mem_cons_self) s

lemma evalOp_outside (op : Op) (s : ℕ → Bool) {k : ℕ} (hk : opTarget op ≠ k) :
    evalOp op s k = s k := by
  unfold evalOp
  split_ifs with h0 h1 h2
  · have hne : k ≠ op.2.1 := fun h => hk (by simp [opTarget, h0, h]); simp [hne]
  · have hne : k ≠ op.2.2.1 := fun h => hk (by simp [opTarget, h1, h]); simp [hne]
  · have hne : k ≠ op.2.2.2 := fun h => hk (by simp [opTarget, h2, h]); simp [hne]
  · rfl

lemma evalOps_unchanged (ops : List Op) (s : ℕ → Bool) {k : ℕ} (hk : ∀ op ∈ ops, opTarget op ≠ k) :
    evalOps ops s k = s k := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    rw [evalOps_cons, ih (evalOp op s) (fun g hg => hk g (List.mem_cons_of_mem op hg))]
    exact evalOp_outside op s (hk op List.mem_cons_self)

lemma opAllWires_target {P : ℕ → Prop} {op : Op} (h : opAllWires P op) : P (opTarget op) := by
  rcases h with ⟨h0, h1⟩ | ⟨h1, _, h2⟩ | ⟨h2, _, _, h3⟩
  · simpa [opTarget, h0] using h1
  · simpa [opTarget, h1] using h2
  · simpa [opTarget, h2] using h3

lemma evalOp_congr_on (P : ℕ → Prop) {op : Op} (hp : opAllWires P op)
    {s₁ s₂ : ℕ → Bool} (hs : ∀ k, P k → s₁ k = s₂ k) :
    ∀ k, P k → evalOp op s₁ k = evalOp op s₂ k := by
  intro k hk
  rcases hp with ⟨h0, h1⟩ | ⟨h1, ha, hb⟩ | ⟨h2, ha, hb, hc⟩
  · simp only [evalOp, h0, ↓reduceIte]
    by_cases heq : k = op.2.1
    · subst heq; simp [hs _ hk]
    · simp [heq, hs k hk]
  · simp only [evalOp, h1, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
    by_cases heq : k = op.2.2.1
    · subst heq; simp [hs _ ha, hs _ hb]
    · simp [heq, hs k hk]
  · simp only [evalOp, h2, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
    by_cases heq : k = op.2.2.2
    · subst heq; simp [hs _ ha, hs _ hb, hs _ hc]
    · simp [heq, hs k hk]

lemma evalOps_congr_on (P : ℕ → Prop) (ops : List Op) (hp : ∀ op ∈ ops, opAllWires P op)
    {s₁ s₂ : ℕ → Bool} (hs : ∀ k, P k → s₁ k = s₂ k) :
    ∀ k, P k → evalOps ops s₁ k = evalOps ops s₂ k := by
  induction ops generalizing s₁ s₂ with
  | nil => exact hs
  | cons op ops ih =>
    intro k hk; rw [evalOps_cons, evalOps_cons]
    exact ih (fun g hg => hp g (List.mem_cons_of_mem op hg))
      (evalOp_congr_on P (hp op List.mem_cons_self) hs) k hk

lemma evalOps_preserves_not (P : ℕ → Prop) (ops : List Op) (hp : ∀ op ∈ ops, opAllWires P op)
    (s : ℕ → Bool) : ∀ k, ¬ P k → evalOps ops s k = s k := by
  intro k hnk
  exact evalOps_unchanged ops s fun op hop heq => hnk (heq ▸ opAllWires_target (hp op hop))

lemma evalOps_bennett_at {W : ℕ} (outP : ℕ → Prop) (compOps copyOps : List Op) (s : ℕ → Bool)
    (hcompV : ∀ op ∈ compOps, ValidOp W op)
    (hcompW : ∀ op ∈ compOps, opAllWires (fun k => ¬ outP k) op)
    (hcopy_out : ∀ k, ¬ outP k → evalOps copyOps (evalOps compOps s) k = evalOps compOps s k) :
    (∀ k, ¬ outP k → evalOps (compOps ++ copyOps ++ compOps.reverse) s k = s k) ∧
    (∀ k, outP k → evalOps (compOps ++ copyOps ++ compOps.reverse) s k =
      evalOps copyOps (evalOps compOps s) k) := by
  have hrevW : ∀ op ∈ compOps.reverse, opAllWires (fun k => ¬ outP k) op := fun op hop =>
    hcompW op (List.mem_reverse.mp hop)
  rw [evalOps_append, evalOps_append]
  constructor
  · intro k hk
    have hcongr := evalOps_congr_on (fun j => ¬ outP j) compOps.reverse hrevW hcopy_out k hk
    rw [hcongr, evalOps_reverse compOps hcompV s]
  · intro k hk
    exact evalOps_preserves_not (fun j => ¬ outP j) compOps.reverse hrevW _ k (not_not.mpr hk)

def expandOp (W : ℕ) (op : Op) : List (Instr W) :=
  if op.1 = 0 then
    if hi : op.2.1 < W then [.x ⟨op.2.1, hi⟩] else []
  else if op.1 = 1 then
    if hct : op.2.1 < W ∧ op.2.2.1 < W ∧ op.2.1 ≠ op.2.2.1 then
      [.cnot ⟨op.2.1, hct.1⟩ ⟨op.2.2.1, hct.2.1⟩ (fun h => hct.2.2 (congrArg Fin.val h))]
    else []
  else if op.1 = 2 then
    if habc : op.2.1 < W ∧ op.2.2.1 < W ∧ op.2.2.2 < W ∧
        op.2.1 ≠ op.2.2.1 ∧ op.2.1 ≠ op.2.2.2 ∧ op.2.2.1 ≠ op.2.2.2 then
      mapCirc (wire3 ⟨op.2.1, habc.1⟩ ⟨op.2.2.1, habc.2.1⟩ ⟨op.2.2.2, habc.2.2.1⟩
        (fun h => habc.2.2.2.1 (congrArg Fin.val h))
        (fun h => habc.2.2.2.2.1 (congrArg Fin.val h))
        (fun h => habc.2.2.2.2.2 (congrArg Fin.val h))) ccx3
    else []
  else []

def compileOps (W : ℕ) (ops : List Op) : List (Instr W) :=
  ops.flatMap (expandOp W)

lemma expandOp_length_le (W : ℕ) (op : Op) : (expandOp W op).length ≤ 24 := by
  unfold expandOp; split_ifs; all_goals simp [mapCirc, ccx3_length_eq]

lemma compileOps_length_le (W : ℕ) (ops : List Op) :
    (compileOps W ops).length ≤ 24 * ops.length := by
  induction ops with
  | nil => simp [compileOps]
  | cons op ops ih =>
    simp only [compileOps, List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := expandOp_length_le W op
    have h2 : (ops.flatMap (expandOp W)).length ≤ 24 * ops.length := ih
    omega

def toInf {W : ℕ} (q : Qubits W) : ℕ → Bool := fun k => if hk : k < W then q ⟨k, hk⟩ else false
def ofInf {W : ℕ} (s : ℕ → Bool) : Qubits W := fun i => s i.val

@[simp] lemma ofInf_toInf {W : ℕ} (q : Qubits W) : ofInf (toInf q) = q := by
  funext i; simp [ofInf, toInf, i.isLt]

lemma toInf_ofInf_agree {W : ℕ} (s : ℕ → Bool) : ∀ k < W, toInf (ofInf s : Qubits W) k = s k := by
  intro k hk; simp [toInf, ofInf, hk]

lemma evalOp_agree {W : ℕ} {op : Op} (hv : ValidOp W op) {s₁ s₂ : ℕ → Bool}
    (hs : ∀ k < W, s₁ k = s₂ k) : ∀ k < W, evalOp op s₁ k = evalOp op s₂ k := by
  have hop : opAllWires (fun k => k < W) op := by
    rcases hv with ⟨h0, h1⟩ | ⟨h1, ha, hb, _⟩ | ⟨h2, ha, hb, hc, _, _, _⟩
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inr (Or.inl ⟨h1, ha, hb⟩)
    · exact Or.inr (Or.inr ⟨h2, ha, hb, hc⟩)
  exact evalOp_congr_on (fun k => k < W) hop hs

lemma evalOps_agree {W : ℕ} (ops : List Op) (hv : ∀ op ∈ ops, ValidOp W op)
    {s₁ s₂ : ℕ → Bool} (hs : ∀ k < W, s₁ k = s₂ k) :
    ∀ k < W, evalOps ops s₁ k = evalOps ops s₂ k := by
  induction ops generalizing s₁ s₂ with
  | nil => exact hs
  | cons op ops ih =>
    intro k hk; rw [evalOps_cons, evalOps_cons]
    exact ih (fun g hg => hv g (List.mem_cons_of_mem op hg))
      (evalOp_agree (hv op List.mem_cons_self) hs) k hk

lemma circUnitary_expandOp {W : ℕ} {op : Op} (hv : ValidOp W op) :
    circUnitary (expandOp W op) = permMat (fun q : Qubits W => ofInf (evalOp op (toInf q))) := by
  rcases hv with ⟨h0, h1⟩ | ⟨h1, ha, hb, hne⟩ | ⟨h2, ha, hb, hc, h12, h13, h23⟩
  · simp only [expandOp, h0, ↓reduceIte, ↓reduceDIte, h1, instr_x_unitary]
    refine congrArg (permMat : (Qubits W → Qubits W) → Matrix (Qubits W) (Qubits W) ℂ) ?_
    funext q a; simp only [ofInf, toInf, evalOp, h0, ↓reduceIte, Function.update_apply]
    by_cases ha' : a.val = op.2.1
    · have : a = ⟨op.2.1, h1⟩ := Fin.ext ha'; subst this; simp [h1]
    · have : a ≠ ⟨op.2.1, h1⟩ := fun h => ha' (congrArg Fin.val h); simp [ha', this, a.isLt]
  · rw [expandOp, if_neg (by omega), if_pos h1, dif_pos ⟨ha, hb, hne⟩, instr_cnot_unitary]
    refine congrArg (permMat : (Qubits W → Qubits W) → Matrix (Qubits W) (Qubits W) ℂ) ?_
    funext q a; simp only [ofInf, toInf, evalOp, h1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Function.update_apply]
    by_cases h : a.val = op.2.2.1
    · have : a = ⟨op.2.2.1, hb⟩ := Fin.ext h; subst this; simp [ha, hb]
    · have : a ≠ ⟨op.2.2.1, hb⟩ := fun h' => h (congrArg Fin.val h'); simp [h, this, a.isLt]
  · rw [expandOp, if_neg (by omega), if_neg (by omega), if_pos h2,
      dif_pos ⟨ha, hb, hc, h12, h13, h23⟩, circUnitary_mapCirc, circUnitary_ccx3, embedOp_wire3_ccx]
    refine congrArg (permMat : (Qubits W → Qubits W) → Matrix (Qubits W) (Qubits W) ℂ) ?_
    funext q a; simp only [ofInf, toInf, evalOp, h2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
      ↓reduceIte, Function.update_apply]
    by_cases h : a.val = op.2.2.2
    · have : a = ⟨op.2.2.2, hc⟩ := Fin.ext h; subst this; simp [ha, hb, hc]
    · have : a ≠ ⟨op.2.2.2, hc⟩ := fun h' => h (congrArg Fin.val h'); simp [h, this, a.isLt]

lemma circUnitary_compileOps {W : ℕ} (ops : List Op) (hv : ∀ op ∈ ops, ValidOp W op) :
    circUnitary (compileOps W ops) = permMat (fun q : Qubits W => ofInf (evalOps ops (toInf q))) := by
  induction ops with
  | nil =>
    simp only [compileOps, List.flatMap_nil, circUnitary_nil, evalOps_nil, ofInf_toInf]
    ext y z; simp [permMat, Matrix.one_apply]
  | cons op ops ih =>
    have hc : compileOps W (op :: ops) = expandOp W op ++ compileOps W ops := rfl
    rw [hc, circUnitary_append, ih (fun g hg => hv g (List.mem_cons_of_mem op hg)),
      circUnitary_expandOp (hv op List.mem_cons_self), permMat_mul]
    congr 1; funext q i; simp only [Function.comp_apply, ofInf]
    exact evalOps_agree ops (fun g hg => hv g (List.mem_cons_of_mem op hg))
      (toInf_ofInf_agree (evalOp op (toInf q))) i.val i.isLt

lemma natBits_getElem?_getD (n i : ℕ) : n.bits[i]?.getD false = n.testBit i := by
  induction n using Nat.binaryRec generalizing i with
  | zero => simp
  | bit b n ih =>
    cases i with
    | zero =>
      by_cases h : Nat.bit b n = 0
      · have hb : b = false := by
          cases b <;> [rfl; exact absurd h (by simp [Nat.bit])]
        subst hb; simp at h; subst h; simp
      · rw [Nat.bits_append_bit _ _ (fun hn => by subst hn; cases b <;> simp_all [Nat.bit])]
        simp
    | succ i =>
      by_cases h : Nat.bit b n = 0
      · have hb : b = false := by
          cases b <;> [rfl; exact absurd h (by simp [Nat.bit])]
        subst hb; simp at h; subst h; simp
      · rw [Nat.bits_append_bit _ _ (fun hn => by subst hn; cases b <;> simp_all [Nat.bit])]
        simp [ih i, Nat.testBit_bit_succ]

lemma natBits_length_le_iff {n k : ℕ} : n.bits.length ≤ k ↔ n < 2 ^ k := by
  constructor
  · intro h
    induction n using Nat.binaryRec generalizing k with
    | zero => exact Nat.two_pow_pos k
    | bit b n ih =>
      by_cases hn0 : Nat.bit b n = 0
      · rw [hn0]; exact Nat.two_pow_pos k
      · have hb_ne : ¬ (n = 0 ∧ b = false) := by rintro ⟨rfl, rfl⟩; simp [Nat.bit] at hn0
        have hbits := Nat.bits_append_bit n b (fun h0 => by subst h0; cases b <;> simp_all [Nat.bit])
        rw [hbits, List.length_cons] at h
        cases k with
        | zero => omega
        | succ k =>
          have hn : n < 2 ^ k := ih (by omega)
          rw [Nat.pow_succ', Nat.bit_val]
          cases b <;> simp <;> omega
  · intro h
    induction n using Nat.binaryRec generalizing k with
    | zero => simp
    | bit b n ih =>
      by_cases hn0 : Nat.bit b n = 0
      · rw [hn0]; simp
      · have hbits := Nat.bits_append_bit n b (fun h0 => by subst h0; cases b <;> simp_all [Nat.bit])
        cases k with
        | zero => rw [Nat.pow_zero] at h; exact absurd (Nat.lt_one_iff.mp h) hn0
        | succ k =>
          rw [hbits, List.length_cons]
          have hn : n < 2 ^ k := by
            rw [Nat.pow_succ', Nat.bit_val] at h
            cases b <;> simp at h <;> omega
          have := ih hn
          omega

def rangeFuel (fuel : List ℕ) (n : ℕ) : List ℕ :=
  fuel.filter (fun i => decide (i < n))

lemma filter_range_lt_eq {N n : ℕ} (hn : n ≤ N) :
    (List.range N).filter (fun i => decide (i < n)) = List.range n := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn
  rw [hd, List.range_add, List.filter_append]
  have h1 : (List.range n).filter (fun i => decide (i < n)) = List.range n :=
    List.filter_eq_self.mpr fun a ha => by rw [List.mem_range] at ha; exact decide_eq_true ha
  have h2 : ((List.range d).map (fun j => n + j)).filter (fun i => decide (i < n)) = [] :=
    List.filter_eq_nil_iff.mpr fun a ha => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha; simp
  rw [h1, h2, List.append_nil]

lemma rangeFuel_eq_range {N n : ℕ} (hn : n ≤ N) :
    rangeFuel (List.range N) n = List.range n := filter_range_lt_eq hn

def cnotCopyOps (fuel : List ℕ) (src dst len : ℕ) : List Op :=
  (rangeFuel fuel len).map (fun i => opCnot (src + i) (dst + i))

def ctrlCopyOps (fuel : List ℕ) (ctrl src dst len : ℕ) : List Op :=
  (rangeFuel fuel len).map (fun i => opCcx ctrl (src + i) (dst + i))

def ctrlCopyInvOps (fuel : List ℕ) (ctrl src dst len : ℕ) : List Op :=
  [opX ctrl] ++ ctrlCopyOps fuel ctrl src dst len ++ [opX ctrl]

def swapRangeOps (fuel : List ℕ) (a b len : ℕ) : List Op :=
  (rangeFuel fuel len).flatMap (fun i => [opCnot (a + i) (b + i), opCnot (b + i) (a + i), opCnot (a + i) (b + i)])


lemma cnotCopyOps_valid {W N src dst len : ℕ} (hN : len ≤ N) (hs : src + len ≤ W) (hd : dst + len ≤ W)
    (hdisj : src + len ≤ dst ∨ dst + len ≤ src) :
    ∀ op ∈ cnotCopyOps (List.range N) src dst len, ValidOp W op := by
  intro op hop
  simp only [cnotCopyOps, rangeFuel_eq_range hN, List.mem_map, List.mem_range] at hop
  rcases hop with ⟨i, hi, rfl⟩
  dsimp only [ValidOp, opCnot]
  exact Or.inr (Or.inl ⟨rfl, by omega, by omega, by omega⟩)

lemma ctrlCopyOps_valid {W N ctrl src dst len : ℕ} (hN : len ≤ N) (hc : ctrl < W)
    (hs : src + len ≤ W) (hd : dst + len ≤ W)
    (hc1 : ctrl < src ∨ src + len ≤ ctrl) (hc2 : ctrl < dst ∨ dst + len ≤ ctrl)
    (hdisj : src + len ≤ dst ∨ dst + len ≤ src) :
    ∀ op ∈ ctrlCopyOps (List.range N) ctrl src dst len, ValidOp W op := by
  intro op hop
  simp only [ctrlCopyOps, rangeFuel_eq_range hN, List.mem_map, List.mem_range] at hop
  rcases hop with ⟨i, hi, rfl⟩
  dsimp only [ValidOp, opCcx]
  exact Or.inr (Or.inr ⟨rfl, hc, by omega, by omega, by omega, by omega, by omega⟩)

lemma ctrlCopyInvOps_valid {W N ctrl src dst len : ℕ} (hN : len ≤ N) (hc : ctrl < W)
    (hs : src + len ≤ W) (hd : dst + len ≤ W)
    (hc1 : ctrl < src ∨ src + len ≤ ctrl) (hc2 : ctrl < dst ∨ dst + len ≤ ctrl)
    (hdisj : src + len ≤ dst ∨ dst + len ≤ src) :
    ∀ op ∈ ctrlCopyInvOps (List.range N) ctrl src dst len, ValidOp W op := by
  intro op hop
  simp only [ctrlCopyInvOps, List.mem_append, List.mem_singleton] at hop
  rcases hop with (rfl | h1) | rfl
  · exact Or.inl ⟨rfl, hc⟩
  · exact ctrlCopyOps_valid hN hc hs hd hc1 hc2 hdisj op h1
  · exact Or.inl ⟨rfl, hc⟩

lemma swapRangeOps_valid {W N a b len : ℕ} (hN : len ≤ N) (ha : a + len ≤ W) (hb : b + len ≤ W)
    (hdisj : a + len ≤ b ∨ b + len ≤ a) :
    ∀ op ∈ swapRangeOps (List.range N) a b len, ValidOp W op := by
  intro op hop
  simp only [swapRangeOps, rangeFuel_eq_range hN, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with ⟨i, hi, rfl | rfl | rfl⟩ <;> dsimp only [ValidOp, opCnot]
  · exact Or.inr (Or.inl ⟨rfl, by omega, by omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨rfl, by omega, by omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨rfl, by omega, by omega, by omega⟩)


lemma cnotCopyOps_eval {N src dst len : ℕ} (hN : len ≤ N)
    (hdisj : src + len ≤ dst ∨ dst + len ≤ src) (s : ℕ → Bool) :
    ∀ k, evalOps (cnotCopyOps (List.range N) src dst len) s k =
      if dst ≤ k ∧ k < dst + len then xor (s k) (s (src + (k - dst))) else s k := by
  have haux : ∀ m ≤ len, ∀ k,
      evalOps ((List.range m).map (fun i => opCnot (src + i) (dst + i))) s k =
        if dst ≤ k ∧ k < dst + m then xor (s k) (s (src + (k - dst))) else s k := by
    intro m hm
    induction m with
    | zero => intro k; simp
    | succ m ih =>
      intro k; rw [List.range_succ, List.map_append, List.map_singleton, evalOps_append, evalOps_cons, evalOps_nil]
      have hst := ih (Nat.le_of_lt hm)
      simp only [evalOp, opCnot, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, Function.update_apply]
      by_cases hkm : k = dst + m
      · rw [hkm, if_pos rfl, hst, hst]
        have hlt : ¬ (dst + m < dst + m) := Nat.lt_irrefl _
        have hsrc : ¬ (dst ≤ src + m ∧ src + m < dst + m) := by omega
        have hin : dst ≤ dst + m ∧ dst + m < dst + (m + 1) := by omega
        rw [if_pos hin, if_neg hsrc, if_neg (fun h => hlt h.2), show dst + m - dst = m by omega]
      · rw [if_neg hkm, hst]; split_ifs <;> first | rfl | omega
  intro k; simpa [cnotCopyOps, rangeFuel_eq_range hN] using haux len le_rfl k

lemma ctrlCopyOps_eval {N ctrl src dst len : ℕ} (hN : len ≤ N)
    (_hc1 : ctrl < src ∨ src + len ≤ ctrl) (hc2 : ctrl < dst ∨ dst + len ≤ ctrl)
    (hdisj : src + len ≤ dst ∨ dst + len ≤ src) (s : ℕ → Bool) :
    ∀ k, evalOps (ctrlCopyOps (List.range N) ctrl src dst len) s k =
      if dst ≤ k ∧ k < dst + len then xor (s k) (s ctrl && s (src + (k - dst))) else s k := by
  have haux : ∀ m ≤ len, ∀ k,
      evalOps ((List.range m).map (fun i => opCcx ctrl (src + i) (dst + i))) s k =
        if dst ≤ k ∧ k < dst + m then xor (s k) (s ctrl && s (src + (k - dst))) else s k := by
    intro m hm
    induction m with
    | zero => intro k; simp
    | succ m ih =>
      intro k; rw [List.range_succ, List.map_append, List.map_singleton, evalOps_append, evalOps_cons, evalOps_nil]
      have hst := ih (Nat.le_of_lt hm)
      simp only [evalOp, opCcx, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
        Function.update_apply]
      by_cases hkm : k = dst + m
      · rw [hkm, if_pos rfl, hst, hst, hst]
        have hlt : ¬ (dst + m < dst + m) := Nat.lt_irrefl _
        have hctrl : ¬ (dst ≤ ctrl ∧ ctrl < dst + m) := by omega
        have hsrc : ¬ (dst ≤ src + m ∧ src + m < dst + m) := by omega
        have hin : dst ≤ dst + m ∧ dst + m < dst + (m + 1) := by omega
        rw [if_pos hin, if_neg hctrl, if_neg hsrc, if_neg (fun h => hlt h.2), show dst + m - dst = m by omega]
      · rw [if_neg hkm, hst]; split_ifs <;> first | rfl | omega
  intro k; simpa [ctrlCopyOps, rangeFuel_eq_range hN] using haux len le_rfl k

lemma ctrlCopyInvOps_eval {N ctrl src dst len : ℕ} (hN : len ≤ N)
    (hc1 : ctrl < src ∨ src + len ≤ ctrl) (hc2 : ctrl < dst ∨ dst + len ≤ ctrl)
    (hdisj : src + len ≤ dst ∨ dst + len ≤ src) (s : ℕ → Bool) :
    ∀ k, evalOps (ctrlCopyInvOps (List.range N) ctrl src dst len) s k =
      if dst ≤ k ∧ k < dst + len then xor (s k) (!(s ctrl) && s (src + (k - dst))) else s k := by
  intro k
  simp only [ctrlCopyInvOps, evalOps_append, evalOps_cons, evalOps_nil]
  have hmid := ctrlCopyOps_eval hN hc1 hc2 hdisj (evalOp (opX ctrl) s)
  simp only [evalOp, opX, ↓reduceIte, Function.update_apply] at hmid ⊢
  by_cases hk : k = ctrl
  · rw [hk, if_pos rfl, hmid]
    have hnc : ¬ (dst ≤ ctrl ∧ ctrl < dst + len) := by omega
    rw [if_neg hnc, if_neg hnc, if_pos rfl]; cases s ctrl <;> rfl
  · rw [if_neg hk, hmid]
    have hcc : ∀ i, i < len → src + i ≠ ctrl := by intro i hi; omega
    by_cases hrange : dst ≤ k ∧ k < dst + len
    · have hcneq : src + (k - dst) ≠ ctrl := hcc (k - dst) (by omega)
      rw [if_pos hrange, if_pos hrange, if_neg hk, if_neg hcneq]
    · rw [if_neg hrange, if_neg hrange, if_neg hk]

lemma swapRangeOps_eval {N a b len : ℕ} (hN : len ≤ N)
    (hdisj : a + len ≤ b ∨ b + len ≤ a) (s : ℕ → Bool) :
    ∀ k, evalOps (swapRangeOps (List.range N) a b len) s k =
      if a ≤ k ∧ k < a + len then s (b + (k - a))
      else if b ≤ k ∧ k < b + len then s (a + (k - b))
      else s k := by
  have hstep : ∀ (i : ℕ) (_hi : i < len) (st : ℕ → Bool) k,
      evalOps [opCnot (a + i) (b + i), opCnot (b + i) (a + i), opCnot (a + i) (b + i)] st k =
        if k = a + i then st (b + i) else if k = b + i then st (a + i) else st k := by
    intro i hi st k
    have hne : a + i ≠ b + i := by omega
    simp only [evalOps_cons, evalOps_nil, evalOp, opCnot, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide,
      Function.update_apply]
    by_cases ha : k = a + i
    · rw [ha]; simp only [↓reduceIte, hne]; cases st (b + i) <;> cases st (a + i) <;> rfl
    · by_cases hb : k = b + i
      · rw [hb]; have hba : b + i ≠ a + i := hne.symm
        simp only [↓reduceIte, hba, hne]; cases st (b + i) <;> cases st (a + i) <;> rfl
      · simp only [if_neg ha, if_neg hb]
  have haux : ∀ m ≤ len, ∀ k,
      evalOps ((List.range m).flatMap (fun i => [opCnot (a + i) (b + i), opCnot (b + i) (a + i), opCnot (a + i) (b + i)])) s k =
        if a ≤ k ∧ k < a + m then s (b + (k - a))
        else if b ≤ k ∧ k < b + m then s (a + (k - b))
        else s k := by
    intro m hm; induction m with
    | zero => intro k; simp; split_ifs <;> first | rfl | omega
    | succ m ih =>
      intro k; rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalOps_append]
      rw [hstep m (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm)]
      have hst := ih (Nat.le_of_lt hm); rw [hst, hst, hst]
      by_cases hka : k = a + m
      · rw [hka]
        have h1 : a ≤ a + m ∧ a + m < a + (m + 1) := by omega
        have h2 : ¬ (a ≤ b + m ∧ b + m < a + m) := by omega
        have h3 : ¬ (b ≤ b + m ∧ b + m < b + m) := by omega
        rw [if_pos rfl, if_pos h1, if_neg h2, if_neg h3]; congr 1; omega
      · by_cases hkb : k = b + m
        · rw [hkb]; have hna0 : b + m ≠ a + m := by omega
          have h1 : ¬ (a ≤ b + m ∧ b + m < a + (m + 1)) := by omega
          have h2 : b ≤ b + m ∧ b + m < b + (m + 1) := by omega
          have h3 : ¬ (a ≤ a + m ∧ a + m < a + m) := by omega
          have h4 : ¬ (b ≤ a + m ∧ a + m < b + m) := by omega
          rw [if_neg hna0, if_pos rfl, if_neg h1, if_pos h2, if_neg h3, if_neg h4]; congr 1; omega
        · rw [if_neg hka, if_neg hkb]; split_ifs <;> first | (congr 1; omega) | rfl
  intro k; simpa [swapRangeOps, rangeFuel_eq_range hN] using haux len le_rfl k


lemma cnotCopyOps_wires {P : ℕ → Prop} {N src dst len : ℕ} (hN : len ≤ N)
    (h : ∀ i < len, P (src + i) ∧ P (dst + i)) :
    ∀ op ∈ cnotCopyOps (List.range N) src dst len, opAllWires P op := by
  intro op hop; simp only [cnotCopyOps, rangeFuel_eq_range hN, List.mem_map, List.mem_range] at hop
  rcases hop with ⟨i, hi, rfl⟩; exact Or.inr (Or.inl ⟨rfl, (h i hi).1, (h i hi).2⟩)

lemma ctrlCopyOps_wires {P : ℕ → Prop} {N ctrl src dst len : ℕ} (hN : len ≤ N)
    (hc : P ctrl) (h : ∀ i < len, P (src + i) ∧ P (dst + i)) :
    ∀ op ∈ ctrlCopyOps (List.range N) ctrl src dst len, opAllWires P op := by
  intro op hop; simp only [ctrlCopyOps, rangeFuel_eq_range hN, List.mem_map, List.mem_range] at hop
  rcases hop with ⟨i, hi, rfl⟩; exact Or.inr (Or.inr ⟨rfl, hc, (h i hi).1, (h i hi).2⟩)


def allZeroLoop (accStart idx : ℕ) : List ℕ → List Op
  | [] => []
  | w :: ws => opCcx (accStart + idx) w (accStart + idx + 1) :: allZeroLoop accStart (idx + 1) ws

def allZeroInner (ws : List ℕ) (accStart : ℕ) : List Op :=
  match ws with
  | [] => []
  | w :: rest => ws.map opX ++ [opCnot w accStart] ++ allZeroLoop accStart 0 rest

def allZeroFlagOps (ws : List ℕ) (accStart flag : ℕ) : List Op :=
  match ws with
  | [] => [opX flag]
  | w :: rest =>
    let comp := allZeroInner (w :: rest) accStart
    comp ++ [opCnot (accStart + rest.length) flag] ++ comp.reverse

lemma map_opX_valid {W : ℕ} (ws : List ℕ) (hw : ∀ w ∈ ws, w < W) :
    ∀ op ∈ ws.map opX, ValidOp W op := by
  intro op hop; rcases List.mem_map.mp hop with ⟨w, hw_mem, rfl⟩
  exact Or.inl ⟨rfl, hw w hw_mem⟩

lemma map_opX_wires {P : ℕ → Prop} (ws : List ℕ) (hw : ∀ w ∈ ws, P w) :
    ∀ op ∈ ws.map opX, opAllWires P op := by
  intro op hop; rcases List.mem_map.mp hop with ⟨w, hw_mem, rfl⟩
  exact Or.inl ⟨rfl, hw w hw_mem⟩

lemma map_opX_eval (ws : List ℕ) (hnodup : ws.Nodup) (s : ℕ → Bool) :
    ∀ k, evalOps (ws.map opX) s k = if k ∈ ws then !(s k) else s k := by
  induction ws generalizing s with
  | nil => intro k; simp
  | cons w ws ih =>
    intro k
    have hnd := List.nodup_cons.mp hnodup
    rw [List.map_cons, evalOps_cons, ih hnd.2]
    simp only [evalOp, opX, ↓reduceIte, Function.update_apply, List.mem_cons]
    by_cases hkw : k = w
    · subst hkw; simp [hnd.1]
    · simp [hkw]

lemma allZeroLoop_valid {W accStart : ℕ} :
    ∀ (ws : List ℕ) (idx : ℕ), (∀ w ∈ ws, w < W) → accStart + idx + ws.length < W →
      (∀ w ∈ ws, w < accStart + idx ∨ accStart + idx + ws.length + 1 ≤ w) →
      ∀ op ∈ allZeroLoop accStart idx ws, ValidOp W op
  | [], _, _, _, _, _, hop => by cases hop
  | w :: ws, idx, hw, hacc, hdisj, op, hop => by
    simp only [allZeroLoop, List.mem_cons] at hop
    simp only [List.length_cons] at hacc hdisj
    have hw_lt : w < W := hw w List.mem_cons_self
    have hwd : w < accStart + idx ∨ accStart + idx + (ws.length + 1) + 1 ≤ w := hdisj w List.mem_cons_self
    rcases hop with rfl | hop'
    · dsimp only [ValidOp, opCcx]; exact Or.inr (Or.inr ⟨rfl, by omega, hw_lt, by omega, by omega, by omega, by omega⟩)
    · refine allZeroLoop_valid ws (idx + 1) (fun u hu => hw u (List.mem_cons_of_mem w hu)) (by omega) ?_ op hop'
      intro u hu
      have hud := hdisj u (List.mem_cons_of_mem w hu)
      omega

lemma allZeroLoop_wires {P : ℕ → Prop} (accStart : ℕ) :
    ∀ (ws : List ℕ) (idx : ℕ), (∀ w ∈ ws, P w) → (∀ j ≤ ws.length, P (accStart + idx + j)) →
      ∀ op ∈ allZeroLoop accStart idx ws, opAllWires P op
  | [], _, _, _, _, hop => by cases hop
  | w :: ws, idx, hw, hacc, op, hop => by
    simp only [allZeroLoop, List.mem_cons] at hop
    rcases hop with rfl | hop'
    · exact Or.inr (Or.inr ⟨rfl, hacc 0 (Nat.zero_le _), hw w List.mem_cons_self,
        by rw [Nat.add_assoc]; exact hacc 1 (by simp)⟩)
    · refine allZeroLoop_wires accStart ws (idx + 1) (fun u hu => hw u (List.mem_cons_of_mem w hu)) ?_ op hop'
      intro j hj
      have := hacc (j + 1) (by simp at hj ⊢; omega)
      rwa [show accStart + idx + (j + 1) = accStart + (idx + 1) + j by omega] at this

lemma allZeroLoop_eval (accStart : ℕ) :
    ∀ (ws : List ℕ) (idx : ℕ) (s : ℕ → Bool),
      (∀ w ∈ ws, w < accStart + idx + 1 ∨ accStart + idx + ws.length + 1 ≤ w) →
      (∀ j < ws.length, s (accStart + idx + j + 1) = false) →
      (∀ k, ¬ (accStart + idx + 1 ≤ k ∧ k < accStart + idx + ws.length + 1) →
        evalOps (allZeroLoop accStart idx ws) s k = s k) ∧
      evalOps (allZeroLoop accStart idx ws) s (accStart + idx + ws.length) =
        (s (accStart + idx) && ws.all s)
  | [], idx, s, _, _ => ⟨fun k _ => rfl, by simp [allZeroLoop]⟩
  | w :: ws, idx, s, hdisj, hzero => by
    have hst1 : evalOp (opCcx (accStart + idx) w (accStart + idx + 1)) s (accStart + idx + 1) =
        (s (accStart + idx) && s w) := by
      have hne1 : accStart + idx + 1 ≠ accStart + idx := by omega
      have hwd := hdisj w List.mem_cons_self
      have hne2 : accStart + idx + 1 ≠ w := by simp at hwd; omega
      simp [evalOp, Function.update_apply, hzero 0 (by simp)]
    have ih := allZeroLoop_eval accStart ws (idx + 1) (evalOp (opCcx (accStart + idx) w (accStart + idx + 1)) s)
      (fun u hu => by have := hdisj u (List.mem_cons_of_mem w hu); simp at this ⊢; omega)
      (fun j hj => by
        have hne : accStart + (idx + 1) + j + 1 ≠ accStart + idx + 1 := by omega
        simp only [evalOp, opCcx, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
          Function.update_of_ne hne]
        have hz := hzero (j + 1) (by simp at hj ⊢; omega)
        rwa [show accStart + idx + (j + 1) + 1 = accStart + (idx + 1) + j + 1 by omega] at hz)
    constructor
    · intro k hk
      rw [allZeroLoop, evalOps_cons, ih.1 k (by simp at hk ⊢; omega)]
      have hne : k ≠ accStart + idx + 1 := by simp at hk; omega
      simp [evalOp, opCcx, Function.update_of_ne hne]
    · have heq : accStart + idx + (w :: ws).length = accStart + (idx + 1) + ws.length := by simp; omega
      rw [allZeroLoop, evalOps_cons, heq, ih.2]
      rw [show accStart + (idx + 1) = accStart + idx + 1 by omega, hst1]
      have hnw : ∀ u ∈ w :: ws, u ≠ accStart + idx + 1 := fun u hu => by
        have := hdisj u hu; simp at this; omega
      have hws : ws.all (evalOp (opCcx (accStart + idx) w (accStart + idx + 1)) s) = ws.all s := by
        have hind : ∀ l : List ℕ, (∀ u ∈ l, u ≠ accStart + idx + 1) →
            l.all (evalOp (opCcx (accStart + idx) w (accStart + idx + 1)) s) = l.all s := fun l hl => by
          induction l with
          | nil => rfl
          | cons u us ihu =>
            simp only [List.all_cons]
            have hueq : evalOp (opCcx (accStart + idx) w (accStart + idx + 1)) s u = s u := by
              simp [evalOp, opCcx, Function.update_of_ne (hl u List.mem_cons_self)]
            rw [hueq, ihu (fun v hv => hl v (List.mem_cons_of_mem u hv))]
        exact hind ws (fun u hu => hnw u (List.mem_cons_of_mem w hu))
      rw [List.all_cons, hws, Bool.and_assoc]

lemma allZeroFlagOps_valid {W : ℕ} (ws : List ℕ) (accStart flag : ℕ)
    (hw : ∀ w ∈ ws, w < W) (hacc : accStart + ws.length ≤ W) (hflag : flag < W)
    (hdisj : ∀ w ∈ ws, w < accStart ∨ accStart + ws.length ≤ w)
    (hfw : flag ∉ ws) (hfa : flag < accStart ∨ accStart + ws.length ≤ flag) :
    ∀ op ∈ allZeroFlagOps ws accStart flag, ValidOp W op := by
  cases ws with
  | nil => intro op hop; simp only [allZeroFlagOps, List.mem_singleton] at hop; subst hop; exact Or.inl ⟨rfl, hflag⟩
  | cons w rest =>
    intro op hop
    simp only [allZeroFlagOps, allZeroInner, List.mem_append, List.mem_reverse, List.mem_singleton] at hop
    have hacc_lt : accStart + rest.length < W := by simp at hacc; omega
    rcases hop with (((h1 | rfl) | h3) | rfl) | ((h4 | rfl) | h6)
    · exact map_opX_valid (w :: rest) hw op h1
    · dsimp only [ValidOp, opCnot]
      exact Or.inr (Or.inl ⟨rfl, hw w List.mem_cons_self, by simp at hacc; omega,
        by have := hdisj w List.mem_cons_self; simp at this; omega⟩)
    · exact allZeroLoop_valid rest 0 (fun u hu => hw u (List.mem_cons_of_mem w hu))
        (by simp at hacc ⊢; omega) (fun u hu => by have := hdisj u (List.mem_cons_of_mem w hu); simp at this ⊢; omega) op h3
    · dsimp only [ValidOp, opCnot]
      exact Or.inr (Or.inl ⟨rfl, hacc_lt, hflag, by simp at hfa; omega⟩)
    · exact map_opX_valid (w :: rest) hw op h4
    · dsimp only [ValidOp, opCnot]
      exact Or.inr (Or.inl ⟨rfl, hw w List.mem_cons_self, by simp at hacc; omega,
        by have := hdisj w List.mem_cons_self; simp at this; omega⟩)
    · exact allZeroLoop_valid rest 0 (fun u hu => hw u (List.mem_cons_of_mem w hu))
        (by simp at hacc ⊢; omega) (fun u hu => by have := hdisj u (List.mem_cons_of_mem w hu); simp at this ⊢; omega) op h6

lemma allZeroFlagOps_wires {P : ℕ → Prop} (ws : List ℕ) (accStart flag : ℕ)
    (hw : ∀ w ∈ ws, P w) (hacc : ∀ j < ws.length, P (accStart + j)) (hflag : P flag) :
    ∀ op ∈ allZeroFlagOps ws accStart flag, opAllWires P op := by
  cases ws with
  | nil => intro op hop; simp only [allZeroFlagOps, List.mem_singleton] at hop; subst hop; exact Or.inl ⟨rfl, hflag⟩
  | cons w rest =>
    intro op hop
    simp only [allZeroFlagOps, List.mem_append, List.mem_reverse, List.mem_singleton] at hop
    have hcomp : ∀ o ∈ allZeroInner (w :: rest) accStart, opAllWires P o := by
      intro o ho; simp only [allZeroInner, List.mem_append, List.mem_singleton] at ho
      rcases ho with (ho1 | rfl) | ho3
      · exact map_opX_wires (w :: rest) hw o ho1
      · exact Or.inr (Or.inl ⟨rfl, hw w List.mem_cons_self, hacc 0 (by simp)⟩)
      · exact allZeroLoop_wires accStart rest 0 (fun u hu => hw u (List.mem_cons_of_mem w hu))
          (fun j hj => by simpa using hacc j (by simp at hj ⊢; omega)) o ho3
    rcases hop with (h1 | rfl) | h2
    · exact hcomp op h1
    · exact Or.inr (Or.inl ⟨rfl, hacc rest.length (by simp), hflag⟩)
    · exact hcomp op h2

lemma allZeroFlagOps_eval {W : ℕ} (ws : List ℕ) (hnodup : ws.Nodup) (accStart flag : ℕ)
    (hw : ∀ w ∈ ws, w < W) (hacc : accStart + ws.length ≤ W) (hflag : flag < W)
    (hdisj : ∀ w ∈ ws, w < accStart ∨ accStart + ws.length ≤ w)
    (hfw : flag ∉ ws) (hfa : flag < accStart ∨ accStart + ws.length ≤ flag)
    (s : ℕ → Bool) (hzero : ∀ j < ws.length, s (accStart + j) = false) :
    (∀ k, k ≠ flag → evalOps (allZeroFlagOps ws accStart flag) s k = s k) ∧
    evalOps (allZeroFlagOps ws accStart flag) s flag = xor (s flag) (ws.all fun w => !(s w)) := by
  cases ws with
  | nil =>
    refine ⟨fun k hk => ?_, ?_⟩
    · simp [allZeroFlagOps, evalOp, hk]
    · simp [allZeroFlagOps, evalOp]
  | cons w rest =>
    let comp := allZeroInner (w :: rest) accStart
    have hcompV : ∀ op ∈ comp, ValidOp W op := by
      intro op hop
      have := allZeroFlagOps_valid (w :: rest) accStart flag hw hacc hflag hdisj hfw hfa op
      exact this (by simp [allZeroFlagOps, comp, hop])
    have hcompW : ∀ op ∈ comp, opAllWires (fun k => k ≠ flag) op := by
      intro op hop
      simp only [comp, allZeroInner, List.mem_append, List.mem_singleton] at hop
      rcases hop with (h1 | rfl) | h3
      · exact map_opX_wires (w :: rest) (fun u hu => by intro heq; rw [heq] at hu; exact hfw hu) op h1
      · refine Or.inr (Or.inl ⟨rfl, ?_, ?_⟩)
        · dsimp only [opCnot]; intro heq; rw [heq] at hfw; exact hfw List.mem_cons_self
        · dsimp only [opCnot]; intro heq; rw [← heq] at hfa; simp at hfa
      · exact allZeroLoop_wires accStart rest 0 (fun u hu => by intro heq; rw [heq] at hu; exact hfw (List.mem_cons_of_mem w hu))
          (fun j hj => by intro heq; rw [← heq] at hfa; simp at hfa; omega) op h3
    obtain ⟨s1, hs1_def⟩ : ∃ s1, evalOps ((w :: rest).map opX) s = s1 := ⟨_, rfl⟩
    have hs1 : ∀ k, s1 k = if k ∈ w :: rest then !(s k) else s k := fun k => by
      rw [← hs1_def]; exact map_opX_eval (w :: rest) hnodup s k
    obtain ⟨s2, hs2_def⟩ : ∃ s2, evalOp (opCnot w accStart) s1 = s2 := ⟨_, rfl⟩
    have hwa : w ≠ accStart := by have := hdisj w List.mem_cons_self; simp at this; omega
    have hs2 : ∀ k, s2 k = if k = accStart then !(s w) else s1 k := fun k => by
      rw [← hs2_def]
      simp only [evalOp, opCnot, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, Function.update_apply]
      by_cases hk : k = accStart
      · rw [if_pos hk, if_pos hk]
        have hw0 : s1 accStart = false := by
          rw [hs1, if_neg (fun hm => by have := hdisj accStart hm; simp at this)]
          exact hzero 0 (by simp)
        have hsw : s1 w = !(s w) := by rw [hs1, if_pos List.mem_cons_self]
        rw [hw0, hsw, Bool.false_xor]
      · rw [if_neg hk, if_neg hk]
    have hloop := allZeroLoop_eval accStart rest 0 s2
      (fun u hu => by have := hdisj u (List.mem_cons_of_mem w hu); simp at this ⊢; omega)
      (fun j hj => by
        have hne : accStart + 0 + j + 1 ≠ accStart := by omega
        rw [hs2, if_neg hne, hs1, if_neg (fun hm => by have := hdisj _ hm; simp at this; omega)]
        exact hzero (j + 1) (by simp at hj ⊢; omega))
    have hcomp_eval : evalOps comp s (accStart + rest.length) = (w :: rest).all (fun u => !(s u)) := by
      dsimp only [comp, allZeroInner]
      rw [evalOps_append, evalOps_append, hs1_def, evalOps_cons, evalOps_nil, hs2_def,
        show accStart + rest.length = accStart + 0 + rest.length by omega, hloop.2,
        show accStart + 0 = accStart by omega, hs2, if_pos rfl]
      have hrest_eq : rest.all s2 = rest.all (fun u => !(s u)) := by
        have hpt : ∀ u ∈ rest, s2 u = !(s u) := fun u hu => by
          have hu_a : u ≠ accStart := by have := hdisj u (List.mem_cons_of_mem w hu); simp at this; omega
          rw [hs2, if_neg hu_a, hs1, if_pos (List.mem_cons_of_mem w hu)]
        cases h1 : rest.all s2 <;> cases h2 : rest.all (fun u => !(s u))
        · rfl
        · rw [List.all_eq_true] at h2
          have : rest.all s2 = true := List.all_eq_true.mpr fun u hu => (hpt u hu).trans (h2 u hu)
          rw [this] at h1; cases h1
        · rw [List.all_eq_true] at h1
          have : rest.all (fun u => !(s u)) = true := List.all_eq_true.mpr fun u hu => (hpt u hu).symm.trans (h1 u hu)
          rw [this] at h2; cases h2
        · rfl
      rw [hrest_eq]; simp
    have hcomp_flag : evalOps comp s flag = s flag := evalOps_preserves_not (fun k => k ≠ flag) comp hcompW s flag (by simp)
    have hne_fl : accStart + rest.length ≠ flag := by simp at hfa; omega
    have hcopy_out : ∀ k, k ≠ flag → evalOps [opCnot (accStart + rest.length) flag] (evalOps comp s) k = evalOps comp s k := fun k hk => by
      simp [evalOp, Function.update_of_ne hk]
    have hb := evalOps_bennett_at (fun k => k = flag) comp [opCnot (accStart + rest.length) flag] s hcompV
      (fun op hop => by simpa using hcompW op hop) hcopy_out
    refine ⟨fun k hk => hb.1 k hk, ?_⟩
    rw [allZeroFlagOps, hb.2 flag rfl, evalOps_cons, evalOps_nil]
    simp [evalOp, Function.update_apply, hcomp_flag, hcomp_eval]

lemma allZeroFlagOps_length (ws : List ℕ) (accStart flag : ℕ) :
    (allZeroFlagOps ws accStart flag).length ≤ 4 * ws.length + 1 := by
  cases ws with
  | nil => simp [allZeroFlagOps]
  | cons w rest =>
    have hloop : ∀ idx (l : List ℕ), (allZeroLoop accStart idx l).length = l.length := fun idx l => by
      induction l generalizing idx with
      | nil => rfl
      | cons _ _ ih => simp [allZeroLoop, ih]
    simp [allZeroFlagOps, allZeroInner, hloop]
    omega


def polyEvalFq (D : FieldData) (v : ℕ → ℕ) : D.Fq :=
  ∑ j ∈ Finset.range D.r, ((v j : ℕ) : D.Fq) * (AdjoinRoot.root D.f) ^ j

lemma polyEvalFq_congr (D : FieldData) {u v : ℕ → ℕ} (h : ∀ j < D.r, u j = v j) :
    polyEvalFq D u = polyEvalFq D v := by
  unfold polyEvalFq
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h j (Finset.mem_range.mp hj)]

lemma natCast_mod_p_eq (D : FieldData) (n : ℕ) :
    ((n % D.p : ℕ) : D.Fq) = ((n : ℕ) : D.Fq) := by
  have h0 : ((D.p : ℕ) : D.Fq) = 0 := by
    have : ((D.p : ℕ) : ZMod D.p) = 0 := ZMod.natCast_self D.p
    calc ((D.p : ℕ) : D.Fq) = AdjoinRoot.of D.f ((D.p : ℕ) : ZMod D.p) := (map_natCast (AdjoinRoot.of D.f) D.p).symm
      _ = AdjoinRoot.of D.f 0 := by rw [this]
      _ = 0 := map_zero _
  conv_rhs => rw [← Nat.div_add_mod n D.p]
  simp [Nat.cast_add, Nat.cast_mul, h0]

lemma polyEvalFq_digits (D : FieldData) (x : D.Fq) :
    polyEvalFq D (fun j => D.digit x j) = x := by
  let P := AdjoinRoot.modByMonicHom D.f_monic x
  have hmk : AdjoinRoot.mk D.f P = x := by
    induction x using AdjoinRoot.induction_on with
    | ih q =>
      have hdiv := congrArg (AdjoinRoot.mk D.f) (Polynomial.modByMonic_add_div q D.f)
      rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] at hdiv
      simpa [P, AdjoinRoot.modByMonicHom_mk D.f_monic q] using hdiv
  have hP_deg : P = ∑ j ∈ Finset.range D.r, Polynomial.C (P.coeff j) * Polynomial.X ^ j := by
    by_cases h0 : P = 0
    · simp [h0]
    · have hdeg_lt : P.degree < D.f.degree := by
        induction x using AdjoinRoot.induction_on with
        | ih q =>
          dsimp only [P]
          rw [AdjoinRoot.modByMonicHom_mk D.f_monic q]
          exact Polynomial.degree_modByMonic_lt q D.f_monic
      have hlt : P.natDegree < D.r := by
        rw [← D.f_deg]
        exact Polynomial.natDegree_lt_natDegree h0 hdeg_lt
      simpa [Polynomial.C_mul_X_pow_eq_monomial] using Polynomial.as_sum_range' P D.r hlt
  have hev := congrArg (AdjoinRoot.mk D.f) hP_deg
  rw [hmk, map_sum] at hev
  have hdigit : ∀ j, ((D.digit x j : ℕ) : D.Fq) = AdjoinRoot.of D.f (P.coeff j) := fun j => by
    dsimp only [FieldData.digit, P]
    rw [← map_natCast (AdjoinRoot.of D.f), ZMod.natCast_zmod_val]
  unfold polyEvalFq
  conv_rhs => rw [hev]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, hdigit]


lemma polyEvalFq_zero (D : FieldData) : polyEvalFq D (fun _ => 0) = 0 := by
  simp [polyEvalFq]


lemma list_sum_map_const {α : Type*} (l : List α) (c : ℕ) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [ih, Nat.succ_mul, Nat.add_comm]


def allZeroWiresFuel (fuel : List ℕ) (cOff r dW L : ℕ) : List ℕ :=
  (rangeFuel fuel r).flatMap fun j => (rangeFuel fuel dW).map fun d => cOff + j * L + d

def copyInRegOps (fuel : List ℕ) (e r dW dst L : ℕ) : List Op :=
  (rangeFuel fuel r).flatMap fun j => cnotCopyOps fuel ((e * r + j) * dW) (dst + j * L) dW


lemma allZeroWiresFuel_eq {N cOff r dW L : ℕ} (hN : max r dW ≤ N) :
    allZeroWiresFuel (List.range N) cOff r dW L =
      (List.range r).flatMap fun j => (List.range dW).map fun d => cOff + j * L + d := by
  have hrN : r ≤ N := le_trans (le_max_left _ _) hN
  have hdN : dW ≤ N := le_trans (le_max_right _ _) hN
  simp only [allZeroWiresFuel, rangeFuel_eq_range hrN, rangeFuel_eq_range hdN]

lemma allZeroWiresFuel_nodup {N cOff r dW L : ℕ} (hN : max r dW ≤ N) (hdL : dW ≤ L) :
    (allZeroWiresFuel (List.range N) cOff r dW L).Nodup := by
  rw [allZeroWiresFuel_eq hN]
  have hf_inj : ∀ j₁ j₂ d₁ d₂, d₁ < dW → d₂ < dW → cOff + j₁ * L + d₁ = cOff + j₂ * L + d₂ → j₁ = j₂ ∧ d₁ = d₂ := by
    intro j₁ j₂ d₁ d₂ h1 h2 heq
    have hL : 0 < L := by omega
    have hj : j₁ = j₂ := by
      rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · exfalso
        have : j₁ * L + L ≤ j₂ * L := by
          calc j₁ * L + L = (j₁ + 1) * L := by ring
               _ ≤ j₂ * L := Nat.mul_le_mul_right L hlt
        omega
      · rfl
      · exfalso
        have : j₂ * L + L ≤ j₁ * L := by
          calc j₂ * L + L = (j₂ + 1) * L := by ring
               _ ≤ j₁ * L := Nat.mul_le_mul_right L hgt
        omega
    subst hj; exact ⟨rfl, by omega⟩
  rw [List.nodup_flatMap]
  refine ⟨fun j _ => List.Nodup.map (fun d₁ d₂ h => by omega) List.nodup_range, ?_⟩
  rw [List.pairwise_iff_getElem]
  intro i₁ i₂ h1 h2 hlt w hw1 hw2
  simp only [List.length_range] at h1 h2
  simp only [List.getElem_range, List.mem_map, List.mem_range] at hw1 hw2
  rcases hw1 with ⟨d₁, hd₁, rfl⟩
  rcases hw2 with ⟨d₂, hd₂, heq⟩
  have := hf_inj i₁ i₂ d₁ d₂ hd₁ hd₂ heq.symm
  omega

lemma allZeroWiresFuel_mem_iff {N cOff r dW L w : ℕ} (hN : max r dW ≤ N) :
    w ∈ allZeroWiresFuel (List.range N) cOff r dW L ↔ ∃ j < r, ∃ d < dW, w = cOff + j * L + d := by
  rw [allZeroWiresFuel_eq hN, List.mem_flatMap]
  constructor
  · rintro ⟨j, hj, hw⟩; rw [List.mem_map] at hw; rcases hw with ⟨d, hd, rfl⟩
    exact ⟨j, List.mem_range.mp hj, d, List.mem_range.mp hd, rfl⟩
  · rintro ⟨j, hj, d, hd, rfl⟩
    exact ⟨j, List.mem_range.mpr hj, List.mem_map.mpr ⟨d, List.mem_range.mpr hd, rfl⟩⟩

lemma allZeroWiresFuel_length {N cOff r dW L : ℕ} (hN : max r dW ≤ N) :
    (allZeroWiresFuel (List.range N) cOff r dW L).length = r * dW := by
  rw [allZeroWiresFuel_eq hN, List.length_flatMap]
  simp only [List.length_map, List.length_range]
  rw [list_sum_map_const, List.length_range]

lemma copyInRegOps_valid {W N e r dW dst L : ℕ} (hN : max r dW ≤ N) (hdL : dW ≤ L)
    (hin : (e + 1) * r * dW ≤ dst) (hdst : dst + r * L ≤ W) :
    ∀ op ∈ copyInRegOps (List.range N) e r dW dst L, ValidOp W op := by
  have hrN : r ≤ N := le_trans (le_max_left _ _) hN
  have hdN : dW ≤ N := le_trans (le_max_right _ _) hN
  intro op hop; simp only [copyInRegOps, rangeFuel_eq_range hrN, List.mem_flatMap, List.mem_range] at hop
  rcases hop with ⟨j, hj, hop'⟩
  have h1 : (e * r + j) * dW + dW ≤ (e + 1) * r * dW := by
    calc (e * r + j) * dW + dW = (e * r + (j + 1)) * dW := by ring
      _ ≤ (e * r + r) * dW := Nat.mul_le_mul_right dW (by omega)
      _ = (e + 1) * r * dW := by ring
  have hj1 : j * L + dW ≤ r * L := by
    have : j * L + L ≤ r * L := by calc j * L + L = (j + 1) * L := by ring
                                        _ ≤ r * L := Nat.mul_le_mul_right L hj
    omega
  exact cnotCopyOps_valid hdN (by omega) (by omega) (Or.inl (by omega)) op hop'

lemma copyInRegOps_wires {P : ℕ → Prop} {N e r dW dst L : ℕ} (hN : max r dW ≤ N) (hdL : dW ≤ L)
    (hin : ∀ k < r * dW, P (e * r * dW + k)) (hdst : ∀ k < r * L, P (dst + k)) :
    ∀ op ∈ copyInRegOps (List.range N) e r dW dst L, opAllWires P op := by
  have hrN : r ≤ N := le_trans (le_max_left _ _) hN
  have hdN : dW ≤ N := le_trans (le_max_right _ _) hN
  intro op hop; simp only [copyInRegOps, rangeFuel_eq_range hrN, List.mem_flatMap, List.mem_range] at hop
  rcases hop with ⟨j, hj, hop'⟩
  have hj1 : j * dW + dW ≤ r * dW := by calc j * dW + dW = (j + 1) * dW := by ring
                                             _ ≤ r * dW := Nat.mul_le_mul_right dW hj
  have hj2 : j * L + dW ≤ r * L := by
    have : j * L + L ≤ r * L := by calc j * L + L = (j + 1) * L := by ring
                                        _ ≤ r * L := Nat.mul_le_mul_right L hj
    omega
  exact cnotCopyOps_wires hdN (fun i hi => ⟨by
    rw [show (e * r + j) * dW + i = e * r * dW + (j * dW + i) by ring]; exact hin _ (by omega),
    by rw [show dst + j * L + i = dst + (j * L + i) by omega]; exact hdst _ (by omega)⟩) op hop'

lemma copyInRegOps_eval {N e r dW dst L : ℕ} (hN : max r dW ≤ N) (hdL : dW ≤ L)
    (hin : (e + 1) * r * dW ≤ dst) (s : ℕ → Bool) :
    let st := evalOps (copyInRegOps (List.range N) e r dW dst L) s
    (∀ k, ¬ (dst ≤ k ∧ k < dst + r * L) → st k = s k) ∧
    (∀ j < r, ∀ i < L, st (dst + j * L + i) =
      if i < dW then xor (s (dst + j * L + i)) (s ((e * r + j) * dW + i)) else s (dst + j * L + i)) := by
  have hrN : r ≤ N := le_trans (le_max_left _ _) hN
  have hdN : dW ≤ N := le_trans (le_max_right _ _) hN
  have hinv : ∀ m ≤ r,
      let st := evalOps ((List.range m).flatMap fun j => cnotCopyOps (List.range N) ((e * r + j) * dW) (dst + j * L) dW) s
      (∀ k, ¬ (dst ≤ k ∧ k < dst + m * L) → st k = s k) ∧
      (∀ j < m, ∀ i < L, st (dst + j * L + i) =
        if i < dW then xor (s (dst + j * L + i)) (s ((e * r + j) * dW + i)) else s (dst + j * L + i)) := by
    intro m hm; induction m with
    | zero => refine ⟨fun k _ => rfl, fun j hj => by omega⟩
    | succ m ih =>
      obtain ⟨ih_out, ih_in⟩ := ih (Nat.le_of_lt hm)
      have hm1 : (e * r + m) * dW + dW ≤ (e + 1) * r * dW := by
        calc (e * r + m) * dW + dW = (e * r + (m + 1)) * dW := by ring
          _ ≤ (e * r + r) * dW := Nat.mul_le_mul_right dW (by omega)
          _ = (e + 1) * r * dW := by ring
      set st := evalOps ((List.range m).flatMap fun j => cnotCopyOps (List.range N) ((e * r + j) * dW) (dst + j * L) dW) s
      have hc := cnotCopyOps_eval (src := (e * r + m) * dW) (dst := dst + m * L) hdN (Or.inl (by omega)) st
      dsimp only [st] at hc ih_out ih_in
      have hm_le : m * L ≤ (m + 1) * L := Nat.mul_le_mul_right L (Nat.le_succ m)
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalOps_append]
      refine ⟨fun k hk => ?_, fun j hj i hi => ?_⟩
      · rw [hc k, if_neg (by
          intro h; apply hk; constructor
          · omega
          · calc k < dst + m * L + dW := h.2
              _ ≤ dst + m * L + L := by omega
              _ = dst + (m + 1) * L := by ring)]
        exact ih_out k (by intro h; apply hk; omega)
      · by_cases hjm : j < m
        · have hj1 : j * L + i < m * L := by
            calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
              _ = (j + 1) * L := by ring
              _ ≤ m * L := Nat.mul_le_mul_right L hjm
          rw [hc _, if_neg (by omega), ih_in j hjm i hi]
        · have hje : j = m := by omega
          subst hje; rw [hc _]
          by_cases hid : i < dW
          · rw [if_pos (by omega), if_pos hid, show dst + j * L + i - (dst + j * L) = i by omega,
              ih_out _ (by omega), ih_out _ (by omega)]
          · rw [if_neg (by omega), if_neg hid, ih_out _ (by omega)]
  simpa [copyInRegOps, rangeFuel_eq_range hrN] using hinv r le_rfl


lemma digitW_pos (D : FieldData) : 1 ≤ D.digitW :=
  Nat.clog_pos (by decide) D.hp.two_le

lemma digitW_le_labW (D : FieldData) : D.digitW ≤ D.labW := by
  unfold FieldData.digitW FieldData.labW
  have hpq : D.p ≤ D.q ^ 2 := by
    have hq2 : D.q ≤ D.q ^ 2 := Nat.le_self_pow (by decide) D.q
    have hp_q : D.p ≤ D.q := by
      change D.p ≤ D.p ^ D.r
      exact Nat.le_self_pow D.hr.ne' D.p
    exact le_trans hp_q hq2
  exact Nat.clog_mono_right 2 hpq

lemma digitW_eq_bits_length (D : FieldData) : D.digitW = (D.p - 1).bits.length := by
  have hp2 : 2 ≤ D.p := D.hp.two_le
  have hle : D.digitW ≤ (D.p - 1).bits.length := by
    unfold FieldData.digitW
    rw [Nat.clog_le_iff_le_pow (by decide)]
    have hlt := natBits_length_le_iff.mp (le_refl (D.p - 1).bits.length)
    omega
  have hge : (D.p - 1).bits.length ≤ D.digitW := by
    rw [natBits_length_le_iff]
    have hp := Nat.le_pow_clog (by decide : 1 < 2) D.p
    change D.p ≤ 2 ^ D.digitW at hp
    omega
  omega

lemma digit_lt_p (D : FieldData) (x : D.Fq) (j : ℕ) : D.digit x j < D.p :=
  ZMod.val_lt _

lemma two_mul_p_lt_pow_L (D : FieldData) : 2 * D.p < 2 ^ (D.digitW + 2) := by
  have hp_le : D.p ≤ 2 ^ D.digitW := Nat.le_pow_clog (by decide : 1 < 2) D.p
  have hp2 : 2 ≤ D.p := D.hp.two_le
  have hdW1 : 1 ≤ D.digitW := digitW_pos D
  have hpow : 1 ≤ 2 ^ D.digitW := Nat.one_le_two_pow
  rw [Nat.pow_add]; norm_num; omega

lemma digit_testBit_of_ge (D : FieldData) (x : D.Fq) (j i : ℕ) (hi : D.digitW ≤ i) :
    (D.digit x j).testBit i = false := by
  have hlt : D.digit x j < 2 ^ D.digitW :=
    lt_of_lt_of_le (digit_lt_p D x j) (Nat.le_pow_clog (by decide : 1 < 2) D.p)
  have hlt_i : D.digit x j < 2 ^ i :=
    lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hi)
  exact Nat.testBit_eq_false_of_lt hlt_i

lemma digit_zero (D : FieldData) (j : ℕ) : D.digit 0 j = 0 := by
  simp [FieldData.digit]

lemma eq_zero_of_testBit_lt {x W : ℕ} (hx : x < 2 ^ W) (ht : ∀ i < W, x.testBit i = false) :
    x = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.zero_testBit]
  by_cases hi : i < W
  · exact ht i hi
  · exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (not_lt.mp hi)))

lemma fq_eq_zero_iff_digits_zero (D : FieldData) (x : D.Fq) :
    x = 0 ↔ ∀ j < D.r, D.digit x j = 0 := by
  constructor
  · rintro rfl j _; exact digit_zero D j
  · intro h
    rw [← polyEvalFq_digits D x]
    rw [polyEvalFq_congr D h, polyEvalFq_zero]


def copyOutInRegOps (fuel : List ℕ) (e r dW src L : ℕ) : List Op :=
  (rangeFuel fuel r).flatMap fun j => cnotCopyOps fuel (src + j * L) ((e * r + j) * dW) dW


lemma copyOutInRegOps_valid {W N e r dW src L : ℕ} (hN : max r dW ≤ N) (hdL : dW ≤ L)
    (hin : (e + 1) * r * dW ≤ src) (hsrc : src + r * L ≤ W) :
    ∀ op ∈ copyOutInRegOps (List.range N) e r dW src L, ValidOp W op := by
  have hrN : r ≤ N := le_trans (le_max_left _ _) hN
  have hdN : dW ≤ N := le_trans (le_max_right _ _) hN
  intro op hop; simp only [copyOutInRegOps, rangeFuel_eq_range hrN, List.mem_flatMap, List.mem_range] at hop
  rcases hop with ⟨j, hj, hop'⟩
  have h1 : (e * r + j) * dW + dW ≤ (e + 1) * r * dW := by
    calc (e * r + j) * dW + dW = (e * r + (j + 1)) * dW := by ring
      _ ≤ (e * r + r) * dW := Nat.mul_le_mul_right dW (by omega)
      _ = (e + 1) * r * dW := by ring
  have hj1 : j * L + dW ≤ r * L := by
    have : j * L + L ≤ r * L := by calc j * L + L = (j + 1) * L := by ring
                                        _ ≤ r * L := Nat.mul_le_mul_right L hj
    omega
  exact cnotCopyOps_valid hdN (by omega) (by omega) (Or.inr (by omega)) op hop'

lemma copyOutInRegOps_eval {N e r dW src L : ℕ} (hN : max r dW ≤ N) (hdL : dW ≤ L)
    (hin : (e + 1) * r * dW ≤ src) (s : ℕ → Bool) :
    let st := evalOps (copyOutInRegOps (List.range N) e r dW src L) s
    (∀ k, ¬ (e * r * dW ≤ k ∧ k < (e + 1) * r * dW) → st k = s k) ∧
    (∀ j < r, ∀ i < dW, st ((e * r + j) * dW + i) = xor (s ((e * r + j) * dW + i)) (s (src + j * L + i))) := by
  have hrN : r ≤ N := le_trans (le_max_left _ _) hN
  have hdN : dW ≤ N := le_trans (le_max_right _ _) hN
  have hinv : ∀ m ≤ r,
      let st := evalOps ((List.range m).flatMap fun j => cnotCopyOps (List.range N) (src + j * L) ((e * r + j) * dW) dW) s
      (∀ k, ¬ (e * r * dW ≤ k ∧ k < (e * r + m) * dW) → st k = s k) ∧
      (∀ j < m, ∀ i < dW, st ((e * r + j) * dW + i) = xor (s ((e * r + j) * dW + i)) (s (src + j * L + i))) := by
    intro m hm; induction m with
    | zero => refine ⟨fun k _ => rfl, fun j hj => by omega⟩
    | succ m ih =>
      obtain ⟨ih_out, ih_in⟩ := ih (Nat.le_of_lt hm)
      have hm1 : (e * r + m) * dW + dW ≤ (e + 1) * r * dW := by
        calc (e * r + m) * dW + dW = (e * r + (m + 1)) * dW := by ring
          _ ≤ (e * r + r) * dW := Nat.mul_le_mul_right dW (by omega)
          _ = (e + 1) * r * dW := by ring
      have heq_add : (e * r + m) * dW = e * r * dW + m * dW := by ring
      have heq_succ : (e * r + (m + 1)) * dW = (e * r + m) * dW + dW := by ring
      set st := evalOps ((List.range m).flatMap fun j => cnotCopyOps (List.range N) (src + j * L) ((e * r + j) * dW) dW) s
      have hc := cnotCopyOps_eval (src := src + m * L) (dst := (e * r + m) * dW) hdN (Or.inr (by omega)) st
      dsimp only [st] at hc ih_out ih_in
      have hm_le : (e * r + m) * dW ≤ (e * r + (m + 1)) * dW := Nat.mul_le_mul_right dW (by omega)
      have hjL_le : m * L + dW ≤ r * L := by
        have : m * L + L ≤ r * L := by
          calc m * L + L = (m + 1) * L := by ring
            _ ≤ r * L := Nat.mul_le_mul_right L hm
        omega
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalOps_append]
      refine ⟨fun k hk => ?_, fun j hj i hi => ?_⟩
      · rw [hc k, if_neg (by omega)]; exact ih_out k (by omega)
      · by_cases hjm : j < m
        · have hj1 : (e * r + j) * dW + i < (e * r + m) * dW := by
            calc (e * r + j) * dW + i < (e * r + j) * dW + dW := Nat.add_lt_add_left hi _
              _ = (e * r + (j + 1)) * dW := by ring
              _ ≤ (e * r + m) * dW := Nat.mul_le_mul_right dW (by omega)
          rw [hc _, if_neg (by omega), ih_in j hjm i hi]
        · have hje : j = m := by omega
          subst hje; rw [hc _, if_pos (by omega), show (e * r + j) * dW + i - (e * r + j) * dW = i by omega,
            ih_out _ (by omega), ih_out _ (by omega)]
  have hfin := hinv r le_rfl
  rw [show e * r + r = (e + 1) * r by ring] at hfin
  simpa [copyOutInRegOps, rangeFuel_eq_range hrN] using hfin


section PolyTimeBuilders

open QAlgorithms.LocalHamiltonian OAI.MetricKMedian.Binary
open Automatic

lemma polyTime_of_automatic_str {f : Str → Str} (hf : Automatic.Poly f) :
    PolyTimeComputable f := by
  rcases hf with ⟨P⟩
  exact ⟨((BooleanLists.packProgram.comp P).comp BooleanLists.unpackProgram).stock⟩

lemma poly_natAdd_comp {α : Type} [Automatic.Coding α] {a b : α → ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) : Automatic.Poly (fun x => a x + b x) :=
  Automatic.Poly.comp Automatic.Poly.nat_add (Automatic.Poly.pair ha hb)

lemma poly_natSub_comp {α : Type} [Automatic.Coding α] {a b : α → ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) : Automatic.Poly (fun x => a x - b x) :=
  Automatic.Poly.comp Automatic.Poly.nat_sub (Automatic.Poly.pair ha hb)

lemma poly_natMul_comp {α : Type} [Automatic.Coding α] {a b : α → ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) : Automatic.Poly (fun x => a x * b x) :=
  Automatic.Poly.comp Automatic.Poly.nat_mul (Automatic.Poly.pair ha hb)

lemma poly_boolAnd_comp {α : Type} [Automatic.Coding α] {a b : α → Bool}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) : Automatic.Poly (fun x => a x && b x) :=
  Automatic.Poly.comp Automatic.Poly.bool_and (Automatic.Poly.pair ha hb)

lemma poly_boolNot_comp {α : Type} [Automatic.Coding α] {a : α → Bool}
    (ha : Automatic.Poly a) : Automatic.Poly (fun x => !a x) :=
  Automatic.Poly.comp Automatic.Poly.bool_not ha

lemma poly_append_comp {α β : Type} [Automatic.Coding α] [Automatic.Coding β] [Inhabited β]
    {a b : α → List β} (ha : Automatic.Poly a) (hb : Automatic.Poly b) :
    Automatic.Poly (fun x => a x ++ b x) :=
  Automatic.Poly.comp Automatic.Poly.list_append (Automatic.Poly.pair ha hb)

lemma poly_cons_comp {α β : Type} [Automatic.Coding α] [Automatic.Coding β]
    {a : α → β} {b : α → List β} (ha : Automatic.Poly a) (hb : Automatic.Poly b) :
    Automatic.Poly (fun x => a x :: b x) :=
  Automatic.Poly.comp Automatic.Poly.list_cons (Automatic.Poly.pair ha hb)

lemma poly_natBits : Automatic.Poly Nat.bits :=
  ⟨BooleanLists.packProgram.recode Nat.bits (fun _ => rfl) (fun _ => rfl)⟩

lemma poly_natBits_comp {α : Type} [Automatic.Coding α] {f : α → ℕ}
    (hf : Automatic.Poly f) : Automatic.Poly (fun x => (f x).bits) := by
  rcases hf with ⟨Pf⟩; rcases poly_natBits with ⟨Pb⟩
  exact ⟨(Pf.comp Pb).congr _ (fun _ => rfl)⟩

lemma poly_natBodd_comp {α : Type} [Automatic.Coding α] {f : α → ℕ}
    (hf : Automatic.Poly f) : Automatic.Poly (fun x => (f x).bodd) := by
  rcases hf with ⟨Pf⟩; exact ⟨(Pf.comp PolyProgram.natOdd).congr _ (fun _ => rfl)⟩

lemma poly_listReverse {α : Type} [Automatic.Coding α] [Inhabited α] :
    Automatic.Poly (List.reverse : List α → List α) :=
  ⟨PolyProgram.listReverse Automatic.enc default⟩

lemma poly_listReverse_comp {α β : Type} [Automatic.Coding α] [Automatic.Coding β]
    [Inhabited β] {l : α → List β} (hl : Automatic.Poly l) :
    Automatic.Poly (fun x => (l x).reverse) := by
  rcases hl with ⟨Pl⟩
  exact ⟨(Pl.comp (PolyProgram.listReverse Automatic.enc default)).congr _ (fun _ => rfl)⟩

lemma poly_list_indices_comp {α β : Type} [Automatic.Coding α] [Automatic.Coding β]
    [Inhabited β] {l : α → List β} (hl : Automatic.Poly l) :
    Automatic.Poly (fun x => List.range (l x).length) := by
  rcases hl with ⟨Pl⟩
  rcases (Automatic.Poly.list_indices : Automatic.Poly fun xs : List β => List.range xs.length) with ⟨Pi⟩
  exact ⟨(Pl.comp Pi).congr _ (fun _ => rfl)⟩

lemma poly_comp_fst {α β γ : Type} [Automatic.Coding α] [Automatic.Coding β] [Automatic.Coding γ]
    {f : α → γ} (hf : Automatic.Poly f) : Automatic.Poly (fun x : α × β => f x.1) :=
  Automatic.Poly.comp hf Automatic.Poly.fst

def decodeBits : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * decodeBits bs

lemma decodeBits_take_succ (bs : List Bool) (t : ℕ) (ht : t < bs.length) :
    decodeBits (bs.take (t + 1)) = decodeBits (bs.take t) + (if bs[t]?.getD false then 2 ^ t else 0) := by
  induction bs generalizing t with
  | nil => simp at ht
  | cons b bs ih =>
    cases t with
    | zero => cases b <;> simp [decodeBits]
    | succ t =>
      simp only [List.take_succ_cons, decodeBits, List.length_cons, List.getElem?_cons_succ] at ht ⊢
      rw [ih t (by omega), Nat.pow_succ']
      by_cases hbt : bs[t]?.getD false = true <;> simp [hbt] <;> ring

lemma decodeBits_bits (n : ℕ) : decodeBits n.bits = n := by
  induction n using Nat.binaryRec with
  | zero => simp [decodeBits]
  | bit b n ih =>
    by_cases h0 : Nat.bit b n = 0
    · have hb : b = false := by cases b <;> [rfl; exact absurd h0 (by simp [Nat.bit])]
      subst hb; simp at h0; subst h0; simp [decodeBits]
    · rw [Nat.bits_append_bit n b (fun hn => by subst hn; cases b <;> simp_all [Nat.bit])]
      simp only [decodeBits, ih, Nat.bit_val]
      cases b <;> simp <;> ring

lemma decodeBits_eq_foldl (bs : List Bool) :
    decodeBits bs = bs.reverse.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [decodeBits, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]
    cases b <;> simp <;> ring

lemma poly_decodeBits : Automatic.Poly decodeBits := by
  have hstep : Automatic.Poly (fun p : ℕ × Bool => 2 * p.1 + if p.2 then 1 else 0) :=
    poly_natAdd_comp
      (poly_natMul_comp (Automatic.Poly.const 2) Automatic.Poly.fst)
      (Automatic.Poly.ite Automatic.Poly.snd (Automatic.Poly.const 1) (Automatic.Poly.const 0))
  have hfold : Automatic.Poly
      (fun x : List Bool × ℕ => List.foldl (fun acc b => 2 * acc + if b then 1 else 0) x.2 x.1) := by
    rcases hstep with ⟨Ps⟩
    refine ⟨PolyProgram.listFoldLinear Ps false 1 fun b a => ?_⟩
    have hstep_le : (2 * b + if a then 1 else 0).bits.length ≤ b.bits.length + 1 := by
      rw [natBits_length_le_iff, Nat.pow_succ']
      have hb0 := natBits_length_le_iff.mp (le_refl b.bits.length)
      cases a <;> simp <;> omega
    exact hstep_le.trans (by change _ ≤ b.bits.length + 1 * (2 * (encodeBool a).length + 1); omega)
  rcases poly_listReverse (α := Bool) with ⟨Prev⟩
  rcases (Automatic.Poly.const (0 : ℕ) : Automatic.Poly fun _ : List Bool => (0 : ℕ)) with ⟨P0⟩
  rcases hfold with ⟨Pfold⟩
  exact ⟨((Prev.fanout P0).comp Pfold).congr decodeBits (fun bs => (decodeBits_eq_foldl bs).symm)⟩

lemma poly_decodeBits_comp {α : Type} [Automatic.Coding α] {bs : α → List Bool}
    (hbs : Automatic.Poly bs) : Automatic.Poly (fun x => decodeBits (bs x)) := by
  rcases hbs with ⟨Pbs⟩; rcases poly_decodeBits with ⟨Pd⟩
  exact ⟨(Pbs.comp Pd).congr _ (fun _ => rfl)⟩

def prodList (as : List ℕ) : ℕ := as.foldl (· * ·) 1

lemma natBits_mul_length_le (x y : ℕ) :
    (x * y).bits.length ≤ x.bits.length + y.bits.length := by
  rw [natBits_length_le_iff, Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (natBits_length_le_iff.mp le_rfl) (natBits_length_le_iff.mp le_rfl)

lemma poly_prodList : Automatic.Poly prodList := by
  have hfold : Automatic.Poly (fun x : List ℕ × ℕ => List.foldl (· * ·) x.2 x.1) := by
    rcases (Automatic.Poly.nat_mul : Automatic.Poly (fun p : ℕ × ℕ => p.1 * p.2)) with ⟨Pop⟩
    refine ⟨PolyProgram.listFoldLinear Pop 0 1 fun b a => ?_⟩
    exact (natBits_mul_length_le b a).trans (by change _ ≤ b.bits.length + 1 * (2 * a.bits.length + 1); omega)
  rcases (Automatic.Poly.identity : Automatic.Poly (fun as : List ℕ => as)) with ⟨Pid⟩
  rcases (Automatic.Poly.const (1 : ℕ) : Automatic.Poly (fun _ : List ℕ => (1 : ℕ))) with ⟨P1⟩
  rcases hfold with ⟨Pfold⟩
  exact ⟨((Pid.fanout P1).comp Pfold).congr _ (fun _ => rfl)⟩

lemma poly_prodList_comp {α : Type} [Automatic.Coding α] {as : α → List ℕ}
    (has : Automatic.Poly as) : Automatic.Poly (fun x => prodList (as x)) := by
  rcases has with ⟨Pas⟩; rcases poly_prodList with ⟨Pp⟩
  exact ⟨(Pas.comp Pp).congr _ (fun _ => rfl)⟩

lemma prodList_replicate (n p : ℕ) : prodList (List.replicate n p) = p ^ n := by
  unfold prodList
  have h : ∀ acc, (List.replicate n p).foldl (· * ·) acc = acc * p ^ n := fun acc => by
    induction n generalizing acc with
    | zero => simp
    | succ n ih => rw [List.replicate_succ, List.foldl_cons, ih, pow_succ', mul_assoc]
  simpa using h 1

lemma flatMap_pair_length (bs : List Bool) :
    (bs.flatMap (fun β => [true, β])).length = 2 * bs.length := by
  induction bs with | nil => simp | cons _ _ ih => simp; omega

lemma encBin_length (m : ℕ) : (encBin m).length = 2 * m.bits.length + 2 := by
  simp only [encBin, List.length_append, List.length_cons, List.length_nil, flatMap_pair_length]

lemma flatMap_pair_getElem_even (bs : List Bool) (j : ℕ) (hj : j < bs.length) :
    (bs.flatMap (fun β => [true, β]))[2 * j]'(by rw [flatMap_pair_length]; omega) = true := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons _ _ ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.flatMap_cons, List.cons_append]
      simpa [show 2 * (j + 1) = (2 * j + 1) + 1 by omega] using ih j (by simpa using hj)

lemma flatMap_pair_getElem_odd (bs : List Bool) (j : ℕ) (hj : j < bs.length) :
    (bs.flatMap (fun β => [true, β]))[2 * j + 1]'(by rw [flatMap_pair_length]; omega) = bs[j] := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons _ _ ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.flatMap_cons, List.cons_append]
      simpa [show 2 * (j + 1) + 1 = (2 * j + 1 + 1) + 1 by omega] using ih j (by simpa using hj)

lemma encBin_getElem?_even {m j : ℕ} (hj : j < m.bits.length) :
    (encBin m)[2 * j]? = some true := by
  rw [List.getElem?_eq_getElem (by rw [encBin_length]; omega)]
  simp only [encBin]
  rw [List.getElem_append_left (by rw [flatMap_pair_length]; omega)]
  exact congrArg some (flatMap_pair_getElem_even m.bits j hj)

lemma encBin_getElem?_odd {m j : ℕ} (hj : j < m.bits.length) :
    (encBin m)[2 * j + 1]? = some m.bits[j] := by
  rw [List.getElem?_eq_getElem (by rw [encBin_length]; omega)]
  simp only [encBin]
  rw [List.getElem_append_left (by rw [flatMap_pair_length]; omega)]
  exact congrArg some (flatMap_pair_getElem_odd m.bits j hj)

lemma encBin_getElem?_end (m : ℕ) :
    (encBin m)[2 * m.bits.length]? = some false := by
  simp only [encBin]
  rw [List.getElem?_append_right (by rw [flatMap_pair_length]), flatMap_pair_length, Nat.sub_self]
  rfl

def binEndAfter (xs : List Bool) (start : ℕ) : ℕ :=
  ((List.range xs.length).filter (fun i => decide (start ≤ i) && !Nat.bodd i && !xs[i]?.getD false)).head?.getD 0

lemma poly_binEndAfter_pair :
    Automatic.Poly (fun p : List Bool × ℕ => binEndAfter p.1 p.2) := by
  unfold binEndAfter
  have hidx := poly_list_indices_comp (Automatic.Poly.fst : Automatic.Poly fun p : List Bool × ℕ => p.1)
  have hpred : Automatic.Poly (fun x : (List Bool × ℕ) × ℕ =>
      decide (x.1.2 ≤ x.2) && !Nat.bodd x.2 && !x.1.1[x.2]?.getD false) :=
    poly_boolAnd_comp
      (poly_boolAnd_comp
        (Automatic.Poly.nat_le_comp (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst) Automatic.Poly.snd)
        (poly_boolNot_comp (poly_natBodd_comp Automatic.Poly.snd)))
      (poly_boolNot_comp
        (Automatic.Poly.list_getD_comp false
          (Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.fst) Automatic.Poly.snd))
  exact Automatic.Poly.list_head_comp 0 (Automatic.Poly.list_filter hpred hidx)

lemma poly_binEndAfter_comp {α : Type} [Automatic.Coding α] {xs : α → List Bool} {s : α → ℕ}
    (hxs : Automatic.Poly xs) (hs : Automatic.Poly s) :
    Automatic.Poly (fun x => binEndAfter (xs x) (s x)) := by
  rcases hxs with ⟨Pxs⟩; rcases hs with ⟨Ps⟩; rcases poly_binEndAfter_pair with ⟨Pb⟩
  exact ⟨((Pxs.fanout Ps).comp Pb).congr _ (fun _ => rfl)⟩

def parseBinFrom (xs : List Bool) (start : ℕ) : ℕ :=
  decodeBits
    (((List.range xs.length).filter
      (fun i => decide (start ≤ i) && decide (i < binEndAfter xs start) && Nat.bodd i)).map
      (fun i => xs[i]?.getD false))

lemma poly_parseBinFrom_pair :
    Automatic.Poly (fun p : List Bool × ℕ => parseBinFrom p.1 p.2) := by
  unfold parseBinFrom
  have hidx := poly_list_indices_comp (Automatic.Poly.fst : Automatic.Poly fun p : List Bool × ℕ => p.1)
  have hpred : Automatic.Poly (fun x : (List Bool × ℕ) × ℕ =>
      decide (x.1.2 ≤ x.2) && decide (x.2 < binEndAfter x.1.1 x.1.2) && Nat.bodd x.2) :=
    poly_boolAnd_comp
      (poly_boolAnd_comp
        (Automatic.Poly.nat_le_comp (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst) Automatic.Poly.snd)
        (Automatic.Poly.nat_lt_comp Automatic.Poly.snd
          (poly_binEndAfter_comp
            (Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.fst)
            (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst))))
      (poly_natBodd_comp Automatic.Poly.snd)
  have hget : Automatic.Poly (fun x : (List Bool × ℕ) × ℕ => x.1.1[x.2]?.getD false) :=
    Automatic.Poly.list_getD_comp false
      (Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.fst) Automatic.Poly.snd
  exact poly_decodeBits_comp (Automatic.Poly.list_map hget (Automatic.Poly.list_filter hpred hidx))

lemma poly_parseBinFrom_comp {α : Type} [Automatic.Coding α] {xs : α → List Bool} {s : α → ℕ}
    (hxs : Automatic.Poly xs) (hs : Automatic.Poly s) :
    Automatic.Poly (fun x => parseBinFrom (xs x) (s x)) := by
  rcases hxs with ⟨Pxs⟩; rcases hs with ⟨Ps⟩; rcases poly_parseBinFrom_pair with ⟨Pp⟩
  exact ⟨((Pxs.fanout Ps).comp Pp).congr _ (fun _ => rfl)⟩

lemma head?_filter_range {N E : ℕ} (p : ℕ → Bool) (hEN : E < N)
    (hpre : ∀ i < E, p i = false) (hpE : p E = true) :
    ((List.range N).filter p).head?.getD 0 = E := by
  obtain ⟨d, hN⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hEN)
  have hr : List.range N = List.range E ++ E :: (List.range d).map (fun t => E + 1 + t) := by
    rw [hN, List.range_add, List.range_succ]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hr, List.filter_append]
  have hnil : (List.range E).filter p = [] :=
    List.filter_eq_nil_iff.mpr fun i hi => by rw [List.mem_range] at hi; simp [hpre i hi]
  rw [hnil, List.nil_append, List.filter_cons, hpE]; rfl

lemma binEndAfter_eq (pre : List Bool) (m : ℕ) (suf : List Bool)
    (heven : ∃ s, pre.length = 2 * s) :
    binEndAfter (pre ++ encBin m ++ suf) pre.length = pre.length + 2 * m.bits.length := by
  rcases heven with ⟨s, hs⟩; unfold binEndAfter
  have hlen : pre.length + 2 * m.bits.length < (pre ++ encBin m ++ suf).length := by
    simp only [List.length_append, encBin_length]; omega
  refine head?_filter_range _ hlen ?_ ?_
  · intro i hi
    by_cases hsi : i < pre.length
    · simp [show ¬ (pre.length ≤ i) by omega]
    · have hsub_len : i - pre.length < (encBin m).length := by rw [encBin_length]; omega
      by_cases hb : Nat.bodd i
      · simp [hb]
      · have hbi : Nat.bodd (i - pre.length) = false := by
          have hbe : Nat.bodd (2 * s) = false := by simp [Nat.bodd_mul]
          have hieq : i = 2 * s + (i - 2 * s) := by omega
          rw [hs] at *; have hadd := congrArg Nat.bodd hieq
          rw [Nat.bodd_add, hbe, Bool.false_xor] at hadd; rw [← hadd]; simpa using hb
        have heq_two : i - pre.length = 2 * ((i - pre.length) / 2) := by
          have hmod : (i - pre.length) % 2 = 0 := by rw [Nat.mod_two_of_bodd, hbi]; rfl
          omega
        have hj : (i - pre.length) / 2 < m.bits.length := by omega
        have hget : (pre ++ encBin m ++ suf)[i]? = some true := by
          rw [List.append_assoc, List.getElem?_append_right (by omega),
            List.getElem?_append_left hsub_len, heq_two]
          exact encBin_getElem?_even hj
        rw [hget]; simp
  · have hsub_len : 2 * m.bits.length < (encBin m).length := by rw [encBin_length]; omega
    have hb : Nat.bodd (pre.length + 2 * m.bits.length) = false := by rw [hs, ← Nat.mul_add, Nat.bodd_mul]; simp
    have hget : (pre ++ encBin m ++ suf)[pre.length + 2 * m.bits.length]? = some false := by
      rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_left hsub_len]
      exact encBin_getElem?_end m
    rw [hget]; simp [hb]

lemma filter_range_odd_between (N s k : ℕ) (hN : 2 * s + 2 * k ≤ N) :
    (List.range N).filter (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) =
      (List.range k).map (fun j => 2 * s + 2 * j + 1) := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, List.range_zero, List.map_nil]
    apply List.filter_eq_nil_iff.mpr; intro i _; simp
  | succ k ih =>
    have hk : 2 * s + 2 * k + 1 < N := by omega
    have hr : (List.range N).filter (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) =
        (List.range N).filter (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) ++
          [2 * s + 2 * k + 1] := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hk)
      have hsplit : List.range N = List.range (2 * s + 2 * k) ++
          [2 * s + 2 * k, 2 * s + 2 * k + 1] ++ (List.range d).map (fun t => 2 * s + 2 * k + 2 + t) := by
        rw [hd, List.range_add, List.range_succ, List.range_succ]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [hsplit]
      have hnil_left1 : (List.range (2 * s + 2 * k)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) =
          (List.range (2 * s + 2 * k)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) :=
        List.filter_congr fun i hi => by rw [List.mem_range] at hi; simp [hi, show i < 2 * s + 2 * (k + 1) by omega]
      have hnil_right0 : ((List.range d).map (fun t => 2 * s + 2 * k + 2 + t)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) = [] :=
        List.filter_eq_nil_iff.mpr fun i hi => by obtain ⟨t, _, rfl⟩ := List.mem_map.mp hi; simp; omega
      have hnil_right1 : ((List.range d).map (fun t => 2 * s + 2 * k + 2 + t)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) = [] :=
        List.filter_eq_nil_iff.mpr fun i hi => by obtain ⟨t, _, rfl⟩ := List.mem_map.mp hi; simp; omega
      have hmid0 : [2 * s + 2 * k, 2 * s + 2 * k + 1].filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) = [] := by
        simp [show ¬ (2 * s + 2 * k + 1 < 2 * s + 2 * k) by omega]
      have hb_even : Nat.bodd (2 * s + 2 * k) = false := by rw [← Nat.mul_add, Nat.bodd_mul]; simp
      have hmid1 : [2 * s + 2 * k, 2 * s + 2 * k + 1].filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) =
          [2 * s + 2 * k + 1] := by
        simp [hb_even, show 2 * s ≤ 2 * s + 2 * k + 1 by omega, show 2 * s + 2 * k + 1 < 2 * s + 2 * (k + 1) by omega]
      simp only [List.filter_append, hnil_left1, hmid0, hmid1, hnil_right0, hnil_right1, List.append_nil]
    rw [hr, ih (by omega), List.range_succ, List.map_append]; rfl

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
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.length_map, List.length_range] at hj1
      simp only [List.getElem_map, List.getElem_range]
      have hget : (pre ++ encBin m ++ suf)[2 * s + 2 * j + 1]? = some m.bits[j] := by
        rw [List.append_assoc, List.getElem?_append_right (by omega),
          show 2 * s + 2 * j + 1 - pre.length = 2 * j + 1 by omega,
          List.getElem?_append_left (by rw [encBin_length]; omega)]
        exact encBin_getElem?_odd hj1
      rw [hget, Option.getD_some]
  rw [hmap, decodeBits_bits]

def tokenEnds (xs : List Bool) : List ℕ :=
  (List.range xs.length).filter (fun i => !Nat.bodd i && !xs[i]?.getD true)

def tokenStarts (xs : List Bool) : List ℕ :=
  0 :: (tokenEnds xs).map (· + 2)

lemma poly_tokenStarts : Automatic.Poly tokenStarts := by
  unfold tokenStarts tokenEnds
  have hidx := poly_list_indices_comp (Automatic.Poly.identity : Automatic.Poly fun xs : List Bool => xs)
  have hpred : Automatic.Poly (fun x : List Bool × ℕ => !Nat.bodd x.2 && !x.1[x.2]?.getD true) :=
    poly_boolAnd_comp
      (poly_boolNot_comp (poly_natBodd_comp Automatic.Poly.snd))
      (poly_boolNot_comp (Automatic.Poly.list_getD_comp true Automatic.Poly.fst Automatic.Poly.snd))
  exact poly_cons_comp (Automatic.Poly.const 0)
    (Automatic.Poly.list_map
      (poly_natAdd_comp Automatic.Poly.snd (Automatic.Poly.const 2))
      (Automatic.Poly.list_filter hpred hidx))

def encBinList (ms : List ℕ) : List Bool := ms.flatMap encBin

lemma encBinList_length_even (ms : List ℕ) : ∃ s, (encBinList ms).length = 2 * s := by
  induction ms with
  | nil => exact ⟨0, rfl⟩
  | cons m ms ih =>
    rcases ih with ⟨s, hs⟩
    dsimp only [encBinList] at hs
    refine ⟨m.bits.length + 1 + s, ?_⟩
    simp only [encBinList, List.flatMap_cons, List.length_append, encBin_length, hs]
    ring

lemma tokenEnds_encBin_append (m : ℕ) (rest : List Bool) :
    tokenEnds (encBin m ++ rest) = 2 * m.bits.length :: (tokenEnds rest).map (· + (encBin m).length) := by
  unfold tokenEnds
  have hlen : (encBin m ++ rest).length = 2 * m.bits.length + 2 + rest.length := by
    simp only [List.length_append, encBin_length]
  rw [hlen, List.range_add (n := 2 * m.bits.length + 2) (m := rest.length),
    List.range_add (n := 2 * m.bits.length) (m := 2), List.filter_append, List.filter_append]
  have hpre : (List.range (2 * m.bits.length)).filter
      (fun i => !Nat.bodd i && !(encBin m ++ rest)[i]?.getD true) = [] := by
    refine List.filter_eq_nil_iff.mpr fun i hi => ?_
    rw [List.mem_range] at hi
    by_cases hbi : Nat.bodd i = true
    · simp [hbi]
    · have hb_false : Nat.bodd i = false := Bool.eq_false_iff.mpr hbi
      have hdiv := Nat.bodd_add_div2 i
      rw [Nat.div2_val, hb_false] at hdiv
      have heq : i = 2 * (i / 2) := by simp at hdiv; exact hdiv.symm
      have hget : (encBin m ++ rest)[i]? = some true := by
        rw [List.getElem?_append_left (by rw [encBin_length]; omega), heq]
        exact encBin_getElem?_even (by omega)
      simp [hb_false, hget]
  have hmid : ((List.range 2).map (2 * m.bits.length + ·)).filter
      (fun i => !Nat.bodd i && !(encBin m ++ rest)[i]?.getD true) = [2 * m.bits.length] := by
    have h0 : Nat.bodd (2 * m.bits.length) = false := by simp [Nat.bodd_mul]
    have h1 : Nat.bodd (2 * m.bits.length + 1) = true := by simp [Nat.bodd_add, Nat.bodd_mul]
    have hg0 : (encBin m ++ rest)[2 * m.bits.length]? = some false := by
      rw [List.getElem?_append_left (by rw [encBin_length]; omega)]
      exact encBin_getElem?_end m
    simp [List.range_succ, h0, h1, hg0]
  have hrst : ((List.range rest.length).map (2 * m.bits.length + 2 + ·)).filter
      (fun i => !Nat.bodd i && !(encBin m ++ rest)[i]?.getD true) =
      ((List.range rest.length).filter (fun i => !Nat.bodd i && !rest[i]?.getD true)).map (· + (encBin m).length) := by
    rw [List.filter_map]
    have hfilt_eq : (List.range rest.length).filter
        ((fun i => !Nat.bodd i && !(encBin m ++ rest)[i]?.getD true) ∘ fun x => 2 * m.bits.length + 2 + x) =
        (List.range rest.length).filter (fun i => !Nat.bodd i && !rest[i]?.getD true) := by
      apply List.filter_congr; intro j hj
      have hbe : Nat.bodd (2 * m.bits.length + 2 + j) = Nat.bodd j := by
        rw [show 2 * m.bits.length + 2 + j = 2 * (m.bits.length + 1) + j by omega,
          Nat.bodd_add, Nat.bodd_mul]; simp
      have hget : (encBin m ++ rest)[2 * m.bits.length + 2 + j]? = rest[j]? := by
        rw [List.getElem?_append_right (by rw [encBin_length]; omega), encBin_length,
          show 2 * m.bits.length + 2 + j - (2 * m.bits.length + 2) = j by omega]
      simp [Function.comp, hbe, hget]
    rw [hfilt_eq]
    refine List.map_congr_left fun k _ => ?_
    rw [encBin_length]; omega
  rw [hpre, hmid, hrst, List.nil_append, List.singleton_append]

lemma tokenStarts_encBin_append_getElem? (m : ℕ) (rest : List Bool) (j : ℕ) :
    (tokenStarts (encBin m ++ rest))[j + 1]? = ((tokenStarts rest)[j]?).map (· + (encBin m).length) := by
  unfold tokenStarts
  rw [tokenEnds_encBin_append, List.map_cons, List.map_map]
  cases j with
  | zero => simp [encBin_length]
  | succ j =>
    simp only [List.getElem?_cons_succ, List.getElem?_map]
    cases (tokenEnds rest)[j]? with
    | none => simp
    | some v => simp [Function.comp, Nat.add_assoc, Nat.add_comm 2 (encBin m).length]

lemma tokenStarts_encBinList (ms : List ℕ) (suf : List Bool) (j : ℕ) (hj : j < ms.length) :
    (tokenStarts (encBinList ms ++ suf))[j]?.getD 0 = (encBinList (ms.take j)).length := by
  induction ms generalizing j with
  | nil => simp at hj
  | cons m ms ih =>
    cases j with
    | zero => simp [tokenStarts, encBinList]
    | succ j =>
      simp only [encBinList, List.flatMap_cons, List.append_assoc, List.take_succ_cons, List.length_append]
      rw [tokenStarts_encBin_append_getElem?]
      have hj' : j < ms.length := by simpa using hj
      have ihj := ih j hj'
      cases hg : (tokenStarts (encBinList ms ++ suf))[j]? with
      | none =>
        exfalso
        have hlen : j < (tokenStarts (encBinList ms ++ suf)).length := by
          clear hj ih ihj hg
          induction ms generalizing j with
          | nil => simp at hj'
          | cons m' ms' ih2 =>
            cases j with
            | zero => simp [tokenStarts]
            | succ j' =>
              have hj'' : j' < ms'.length := by simp at hj'; exact hj'
              have hlt' := ih2 j' hj''
              simp only [encBinList, List.flatMap_cons, List.append_assoc, tokenStarts,
                tokenEnds_encBin_append, List.map_cons, List.map_map, List.length_cons, List.length_map] at hlt' ⊢
              exact Nat.succ_lt_succ hlt'
        exact absurd hg (ne_of_eq_of_ne (List.getElem?_eq_getElem hlen) (Option.some_ne_none _))
      | some v =>
        dsimp only [encBinList] at hg ihj ⊢
        rw [hg, Option.getD_some] at ihj
        rw [hg]
        simp only [Option.map_some, Option.getD_some, ihj, Nat.add_comm]

lemma parseBinFrom_tokenStarts (ms : List ℕ) (suf : List Bool) (j : ℕ) (hj : j < ms.length) :
    parseBinFrom (encBinList ms ++ suf) ((tokenStarts (encBinList ms ++ suf))[j]?.getD 0) = ms[j] := by
  rw [tokenStarts_encBinList ms suf j hj]
  have hsplit : ms = ms.take j ++ [ms[j]] ++ ms.drop (j + 1) := by
    have h1 := List.take_append_drop j ms
    have h2 : ms.drop j = [ms[j]] ++ ms.drop (j + 1) := by simpa using List.drop_eq_getElem_cons hj
    exact h1.symm.trans (congrArg (ms.take j ++ ·) h2) |>.trans (List.append_assoc _ _ _).symm
  have hstr : encBinList ms ++ suf = encBinList (ms.take j) ++ encBin ms[j] ++ (encBinList (ms.drop (j + 1)) ++ suf) := by
    conv_lhs => rw [hsplit]
    simp only [encBinList, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  rw [hstr]
  exact parseBinFrom_eq _ _ _ (encBinList_length_even _)

def pRaw (xs : List Bool) : ℕ := parseBinFrom xs 0
def pEndRaw (xs : List Bool) : ℕ := binEndAfter xs 0
def rRaw (xs : List Bool) : ℕ := parseBinFrom xs (pEndRaw xs + 2)
def qRaw (xs : List Bool) : ℕ :=
  prodList (((List.range xs.length).filter (fun i => decide (i < rRaw xs))).map (fun _ => pRaw xs))
def dWRaw (xs : List Bool) : ℕ := (pRaw xs - 1).bits.length
def labWRaw (xs : List Bool) : ℕ := (qRaw xs * qRaw xs - 1).bits.length
def expBitsRaw (xs : List Bool) : List Bool := (qRaw xs - 2).bits
def negFRaw (xs : List Bool) : List ℕ :=
  ((List.range xs.length).filter (fun i => decide (i < rRaw xs))).map fun j =>
    if parseBinFrom xs ((tokenStarts xs)[2 + j]?.getD 0) = 0 then 0
    else pRaw xs - parseBinFrom xs ((tokenStarts xs)[2 + j]?.getD 0)

lemma poly_pRaw : Automatic.Poly pRaw :=
  poly_parseBinFrom_comp Automatic.Poly.identity (Automatic.Poly.const 0)
lemma poly_pEndRaw : Automatic.Poly pEndRaw :=
  poly_binEndAfter_comp Automatic.Poly.identity (Automatic.Poly.const 0)
lemma poly_rRaw : Automatic.Poly rRaw :=
  poly_parseBinFrom_comp Automatic.Poly.identity
    (poly_natAdd_comp poly_pEndRaw (Automatic.Poly.const 2))
lemma poly_qRaw : Automatic.Poly qRaw := by
  unfold qRaw
  have hfilt : Automatic.Poly (fun xs : List Bool => (List.range xs.length).filter (fun i => decide (i < rRaw xs))) :=
    Automatic.Poly.list_filter (f := fun xs i => decide (i < rRaw xs))
      (Automatic.Poly.nat_lt_comp Automatic.Poly.snd (Automatic.Poly.comp poly_rRaw Automatic.Poly.fst))
      (poly_list_indices_comp Automatic.Poly.identity)
  exact poly_prodList_comp (Automatic.Poly.list_map (Automatic.Poly.comp poly_pRaw Automatic.Poly.fst) hfilt)
lemma poly_dWRaw : Automatic.Poly dWRaw := by
  unfold dWRaw
  exact Automatic.Poly.comp Automatic.Poly.list_length
    (poly_natBits_comp (poly_natSub_comp poly_pRaw (Automatic.Poly.const 1)))
lemma poly_labWRaw : Automatic.Poly labWRaw := by
  unfold labWRaw
  exact Automatic.Poly.comp Automatic.Poly.list_length
    (poly_natBits_comp (poly_natSub_comp (poly_natMul_comp poly_qRaw poly_qRaw) (Automatic.Poly.const 1)))
lemma poly_expBitsRaw : Automatic.Poly expBitsRaw := by
  unfold expBitsRaw
  exact poly_natBits_comp (poly_natSub_comp poly_qRaw (Automatic.Poly.const 2))
lemma poly_negFRaw : Automatic.Poly negFRaw := by
  unfold negFRaw
  have hfilt : Automatic.Poly (fun xs : List Bool => (List.range xs.length).filter (fun i => decide (i < rRaw xs))) :=
    Automatic.Poly.list_filter (f := fun xs i => decide (i < rRaw xs))
      (Automatic.Poly.nat_lt_comp Automatic.Poly.snd (Automatic.Poly.comp poly_rRaw Automatic.Poly.fst))
      (poly_list_indices_comp Automatic.Poly.identity)
  have hxs : Automatic.Poly (fun x : List Bool × ℕ => x.1) := Automatic.Poly.fst
  have hj : Automatic.Poly (fun x : List Bool × ℕ => x.2) := Automatic.Poly.snd
  have htok : Automatic.Poly (fun x : List Bool × ℕ => (tokenStarts x.1)[2 + x.2]?.getD 0) :=
    Automatic.Poly.list_getD_comp 0 (Automatic.Poly.comp poly_tokenStarts hxs)
      (poly_natAdd_comp (Automatic.Poly.const 2) hj)
  have hc : Automatic.Poly (fun x : List Bool × ℕ => parseBinFrom x.1 ((tokenStarts x.1)[2 + x.2]?.getD 0)) :=
    poly_parseBinFrom_comp hxs htok
  exact Automatic.Poly.list_map
    (Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hc (Automatic.Poly.const 0))
      (Automatic.Poly.const 0)
      (poly_natSub_comp (Automatic.Poly.comp poly_pRaw hxs) hc))
    hfilt

lemma flatMap_encBin_length_ge (l : List ℕ) (f : ℕ → ℕ) :
    2 * l.length ≤ (l.flatMap (fun j => encBin (f j))).length := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, encBin_length]; omega

lemma encData_eq_encBin_p_r (D : FieldData) :
    ∃ suf : List Bool, D.encData = encBin D.p ++ encBin D.r ++ suf := by
  unfold FieldData.encData; simp only [List.append_assoc]; exact ⟨_, rfl⟩

lemma encData_eq_encBinList (D : FieldData) :
    ∃ suf : List Bool, D.encData = encBinList ([D.p, D.r] ++ (List.range (D.r + 1)).map fun j => (D.f.coeff j).val) ++ suf := by
  unfold FieldData.encData encBinList
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_map, List.append_assoc]
  exact ⟨_, rfl⟩

lemma encData_length_ge_r (D : FieldData) : D.r ≤ D.encData.length := by
  unfold FieldData.encData
  have h2 := flatMap_encBin_length_ge (List.range (D.r + 1)) (fun j => (D.f.coeff j).val)
  simp only [List.length_append, List.length_range] at *; omega

lemma encData_length_ge_p_bits (D : FieldData) : D.p.bits.length ≤ D.encData.length := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  rw [hsuf, List.length_append, List.length_append, encBin_length]; omega

lemma pRaw_encData (D : FieldData) (k : ℕ) : pRaw (D.encData ++ encNat k) = D.p := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  unfold pRaw
  have h : D.encData ++ encNat k = [] ++ encBin D.p ++ (encBin D.r ++ suf ++ encNat k) := by
    rw [hsuf]; simp [List.append_assoc]
  rw [h]; exact parseBinFrom_eq [] D.p (encBin D.r ++ suf ++ encNat k) ⟨0, rfl⟩

lemma pEndRaw_encData (D : FieldData) (k : ℕ) : pEndRaw (D.encData ++ encNat k) = 2 * D.p.bits.length := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  unfold pEndRaw
  have h : D.encData ++ encNat k = [] ++ encBin D.p ++ (encBin D.r ++ suf ++ encNat k) := by
    rw [hsuf]; simp [List.append_assoc]
  rw [h]; simpa using binEndAfter_eq [] D.p (encBin D.r ++ suf ++ encNat k) ⟨0, rfl⟩

lemma rRaw_encData (D : FieldData) (k : ℕ) : rRaw (D.encData ++ encNat k) = D.r := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  unfold rRaw; rw [pEndRaw_encData]
  have hpre : (encBin D.p).length = 2 * D.p.bits.length + 2 := encBin_length D.p
  have h : D.encData ++ encNat k = encBin D.p ++ encBin D.r ++ (suf ++ encNat k) := by
    rw [hsuf]; simp [List.append_assoc]
  rw [h, ← hpre]
  exact parseBinFrom_eq (encBin D.p) D.r (suf ++ encNat k) ⟨D.p.bits.length + 1, by rw [hpre]; omega⟩

lemma qRaw_encData (D : FieldData) (k : ℕ) : qRaw (D.encData ++ encNat k) = D.q := by
  unfold qRaw; rw [rRaw_encData, pRaw_encData, filter_range_lt_eq ((encData_length_ge_r D).trans (by simp))]
  have hrep : (List.range D.r).map (fun _ => D.p) = List.replicate D.r D.p := by
    apply List.ext_getElem <;> simp
  rw [hrep, prodList_replicate]; rfl

lemma dWRaw_encData (D : FieldData) (k : ℕ) : dWRaw (D.encData ++ encNat k) = D.digitW := by
  unfold dWRaw; rw [pRaw_encData]; exact (digitW_eq_bits_length D).symm

lemma labWRaw_encData (D : FieldData) (k : ℕ) : labWRaw (D.encData ++ encNat k) = D.labW := by
  unfold labWRaw; rw [qRaw_encData]
  have hq : 2 ≤ D.q := D.one_lt_q
  have h4 : 4 ≤ D.q * D.q := Nat.mul_le_mul hq hq
  have hle : D.labW ≤ (D.q * D.q - 1).bits.length := by
    unfold FieldData.labW
    rw [Nat.clog_le_iff_le_pow (by decide), sq]
    have hlt := natBits_length_le_iff.mp (le_refl (D.q * D.q - 1).bits.length)
    omega
  have hge : (D.q * D.q - 1).bits.length ≤ D.labW := by
    rw [natBits_length_le_iff]
    have hp := Nat.le_pow_clog (by decide : 1 < 2) (D.q ^ 2)
    change D.q ^ 2 ≤ 2 ^ D.labW at hp
    rw [sq] at hp; omega
  omega

def fuelVec (xs : List Bool) : List ℕ :=
  let a := true :: true :: xs
  let b := a.flatMap fun _ => a
  let c := b.flatMap fun _ => b
  let d := c.flatMap fun _ => c
  d.flatMap fun _ => (List.range 64).flatMap fun _ => (List.range 64).flatMap fun _ => List.range 64

def fuelIdx (xs : List Bool) : List ℕ := List.range (fuelVec xs).length
def fuelTake (fuel : List ℕ) (n : ℕ) : List ℕ := fuel.filter (fun i => decide (i < n))
def encNatFuel (fuel : List ℕ) (n : ℕ) : List Bool := ((fuelTake fuel n).map (fun _ => true)) ++ [false]
def pow2Fuel (fuel : List ℕ) (n : ℕ) : ℕ := ((fuelTake fuel n).map (fun _ => false)).foldl (fun acc _ => 2 * acc) 1

def encRawInstrFuel (fuel : List ℕ) (g : ℕ × ℕ × ℕ) : List Bool :=
  if g.1 = 4 then encNatFuel fuel g.1 ++ encNatFuel fuel g.2.1 ++ encNatFuel fuel g.2.2
  else encNatFuel fuel g.1 ++ encNatFuel fuel g.2.1

def encRawLayerFuel (fuel : List ℕ) (gs : List (ℕ × ℕ × ℕ)) : List Bool :=
  encNatFuel fuel gs.length ++ gs.flatMap (encRawInstrFuel fuel)

lemma flatMap_const_length {α β : Type} (xs : List α) (c : List β) :
    (xs.flatMap (fun _ => c)).length = xs.length * c.length := by
  induction xs with | nil => simp | cons _ _ ih => simp [ih, Nat.succ_mul, Nat.add_comm]

lemma fuelVec_length (xs : List Bool) :
    (fuelVec xs).length = 262144 * (xs.length + 2) ^ 8 := by
  unfold fuelVec
  simp only [flatMap_const_length, List.length_range, List.length_cons]
  ring

lemma poly_fuelIdx : Automatic.Poly fuelIdx := by
  unfold fuelIdx fuelVec
  have hxs : Automatic.Poly (fun xs : List Bool => true :: true :: xs) :=
    poly_cons_comp (Automatic.Poly.const true) (poly_cons_comp (Automatic.Poly.const true) Automatic.Poly.identity)
  have ha : Automatic.Poly (fun xs : List Bool => (true :: true :: xs).flatMap fun _ => true :: true :: xs) :=
    Automatic.Poly.list_flatMap (poly_comp_fst hxs) hxs
  have hb : Automatic.Poly (fun xs : List Bool =>
      ((true :: true :: xs).flatMap fun _ => true :: true :: xs).flatMap fun _ =>
        (true :: true :: xs).flatMap fun _ => true :: true :: xs) :=
    Automatic.Poly.list_flatMap (poly_comp_fst ha) ha
  have hc : Automatic.Poly (fun xs : List Bool =>
      (((true :: true :: xs).flatMap fun _ => true :: true :: xs).flatMap fun _ =>
        (true :: true :: xs).flatMap fun _ => true :: true :: xs).flatMap fun _ =>
        ((true :: true :: xs).flatMap fun _ => true :: true :: xs).flatMap fun _ =>
          (true :: true :: xs).flatMap fun _ => true :: true :: xs) :=
    Automatic.Poly.list_flatMap (poly_comp_fst hb) hb
  have h64 : Automatic.Poly (fun _ : List Bool => List.range 64) := Automatic.Poly.const (List.range 64)
  have hc2 : Automatic.Poly (fun _ : List Bool => (List.range 64).flatMap fun _ => List.range 64) :=
    Automatic.Poly.list_flatMap (poly_comp_fst h64) h64
  have hc3 : Automatic.Poly (fun _ : List Bool => (List.range 64).flatMap fun _ => (List.range 64).flatMap fun _ => List.range 64) :=
    Automatic.Poly.list_flatMap (poly_comp_fst hc2) h64
  exact poly_list_indices_comp (Automatic.Poly.list_flatMap (poly_comp_fst hc3) hc)

lemma poly_fuelTake : Automatic.Poly (fun p : List ℕ × ℕ => fuelTake p.1 p.2) := by
  unfold fuelTake
  exact Automatic.Poly.list_filter
    (Automatic.Poly.nat_lt_comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst))
    Automatic.Poly.fst

lemma poly_fuelTake_comp {α : Type} [Automatic.Coding α] {fuel : α → List ℕ} {n : α → ℕ}
    (hf : Automatic.Poly fuel) (hn : Automatic.Poly n) : Automatic.Poly (fun x => fuelTake (fuel x) (n x)) := by
  rcases hf with ⟨Pf⟩; rcases hn with ⟨Pn⟩; rcases poly_fuelTake with ⟨Pr⟩
  exact ⟨((Pf.fanout Pn).comp Pr).congr _ (fun _ => rfl)⟩

lemma poly_encNatFuel : Automatic.Poly (fun p : List ℕ × ℕ => encNatFuel p.1 p.2) := by
  unfold encNatFuel
  exact poly_append_comp (Automatic.Poly.list_map (Automatic.Poly.const true) poly_fuelTake) (Automatic.Poly.const [false])

lemma poly_encNatFuel_comp {α : Type} [Automatic.Coding α] {fuel : α → List ℕ} {n : α → ℕ}
    (hf : Automatic.Poly fuel) (hn : Automatic.Poly n) : Automatic.Poly (fun x => encNatFuel (fuel x) (n x)) := by
  rcases hf with ⟨Pf⟩; rcases hn with ⟨Pn⟩; rcases poly_encNatFuel with ⟨Pe⟩
  exact ⟨((Pf.fanout Pn).comp Pe).congr _ (fun _ => rfl)⟩

lemma poly_pow2Fuel : Automatic.Poly (fun p : List ℕ × ℕ => pow2Fuel p.1 p.2) := by
  have hop : Automatic.Poly (fun p : ℕ × Bool => 2 * p.1) :=
    poly_natMul_comp (Automatic.Poly.const 2) Automatic.Poly.fst
  have hfold : Automatic.Poly (fun x : List Bool × ℕ => x.1.foldl (fun acc _ => 2 * acc) x.2) := by
    rcases hop with ⟨Pop⟩
    refine ⟨PolyProgram.listFoldLinear Pop false 1 fun acc a => ?_⟩
    have hle : (2 * acc).bits.length ≤ acc.bits.length + 1 := by
      rw [natBits_length_le_iff, Nat.pow_succ']
      have h := natBits_length_le_iff.mp (le_refl acc.bits.length); omega
    exact hle.trans (by change _ ≤ acc.bits.length + 1 * (2 * (encodeBool a).length + 1); omega)
  have hf1 : Automatic.Poly (fun p : List ℕ × ℕ => (fuelTake p.1 p.2).map (fun _ => false)) :=
    Automatic.Poly.list_map (Automatic.Poly.const false) poly_fuelTake
  have h1 : Automatic.Poly (fun _ : List ℕ × ℕ => (1 : ℕ)) := Automatic.Poly.const 1
  rcases hf1 with ⟨Pf⟩; rcases h1 with ⟨P1⟩; rcases hfold with ⟨Pfold⟩
  exact ⟨((Pf.fanout P1).comp Pfold).congr _ (fun _ => rfl)⟩

lemma poly_pow2Fuel_comp {α : Type} [Automatic.Coding α] {fuel : α → List ℕ} {n : α → ℕ}
    (hf : Automatic.Poly fuel) (hn : Automatic.Poly n) : Automatic.Poly (fun x => pow2Fuel (fuel x) (n x)) := by
  rcases hf with ⟨Pf⟩; rcases hn with ⟨Pn⟩; rcases poly_pow2Fuel with ⟨Pp⟩
  exact ⟨((Pf.fanout Pn).comp Pp).congr _ (fun _ => rfl)⟩

lemma poly_encRawInstrFuel : Automatic.Poly (fun p : List ℕ × (ℕ × ℕ × ℕ) => encRawInstrFuel p.1 p.2) := by
  unfold encRawInstrFuel
  have hF : Automatic.Poly (fun p : List ℕ × (ℕ × ℕ × ℕ) => p.1) := Automatic.Poly.fst
  have hg1 : Automatic.Poly (fun p : List ℕ × (ℕ × ℕ × ℕ) => p.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.snd
  have hg21 : Automatic.Poly (fun p : List ℕ × (ℕ × ℕ × ℕ) => p.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have hg22 : Automatic.Poly (fun p : List ℕ × (ℕ × ℕ × ℕ) => p.2.2.2) :=
    Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have h12 := poly_append_comp (poly_encNatFuel_comp hF hg1) (poly_encNatFuel_comp hF hg21)
  exact Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hg1 (Automatic.Poly.const 4))
    (poly_append_comp h12 (poly_encNatFuel_comp hF hg22)) h12

lemma poly_encRawLayerFuel : Automatic.Poly (fun p : List ℕ × List (ℕ × ℕ × ℕ) => encRawLayerFuel p.1 p.2) := by
  unfold encRawLayerFuel
  have hF : Automatic.Poly (fun p : List ℕ × List (ℕ × ℕ × ℕ) => p.1) := Automatic.Poly.fst
  have hgs : Automatic.Poly (fun p : List ℕ × List (ℕ × ℕ × ℕ) => p.2) := Automatic.Poly.snd
  have hlen : Automatic.Poly (fun p : List ℕ × List (ℕ × ℕ × ℕ) => p.2.length) :=
    Automatic.Poly.comp Automatic.Poly.list_length hgs
  have hmap : Automatic.Poly (fun p : List ℕ × List (ℕ × ℕ × ℕ) => p.2.flatMap (encRawInstrFuel p.1)) :=
    Automatic.Poly.list_flatMap
      (Automatic.Poly.comp poly_encRawInstrFuel
        (Automatic.Poly.pair (Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.fst) Automatic.Poly.snd))
      hgs
  exact poly_append_comp (poly_encNatFuel_comp hF hlen) hmap

lemma poly_encRawLayerFuel_comp {α : Type} [Automatic.Coding α] {fuel : α → List ℕ}
    {gs : α → List (ℕ × ℕ × ℕ)} (hf : Automatic.Poly fuel) (hgs : Automatic.Poly gs) :
    Automatic.Poly (fun x => encRawLayerFuel (fuel x) (gs x)) := by
  rcases hf with ⟨Pf⟩; rcases hgs with ⟨Pgs⟩; rcases poly_encRawLayerFuel with ⟨Pe⟩
  exact ⟨((Pf.fanout Pgs).comp Pe).congr _ (fun _ => rfl)⟩

lemma encNatFuel_eq {F n : ℕ} (hn : n ≤ F) : encNatFuel (List.range F) n = encNat n := by
  unfold encNatFuel fuelTake encNat
  rw [filter_range_lt_eq hn]
  have hrep : (List.range n).map (fun _ => true) = List.replicate n true := by apply List.ext_getElem <;> simp
  rw [hrep]

lemma pow2Fuel_eq {F n : ℕ} (hn : n ≤ F) : pow2Fuel (List.range F) n = 2 ^ n := by
  unfold pow2Fuel fuelTake
  rw [filter_range_lt_eq hn]
  have h : ∀ acc, ((List.range n).map (fun _ => false)).foldl (fun a _ => 2 * a) acc = acc * 2 ^ n := by
    intro acc; induction n generalizing acc with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega), pow_succ]; ring
  simpa using h 1

def toRawInstr {n : ℕ} : Instr n → ℕ × ℕ × ℕ
  | .h i => (0, i.val, 0)
  | .s i => (1, i.val, 0)
  | .t i => (2, i.val, 0)
  | .x i => (3, i.val, 0)
  | .cnot i j _ => (4, i.val, j.val)

lemma encRawInstrFuel_eq {F m : ℕ} (h4 : 4 ≤ F) (hm : m ≤ F) (g : Instr m) :
    encRawInstrFuel (List.range F) (toRawInstr g) = encInstr g := by
  cases g with
  | h i => simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq (by omega : 0 ≤ F), encNatFuel_eq (by omega : i.val ≤ F)]
  | s i => simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq (by omega : 1 ≤ F), encNatFuel_eq (by omega : i.val ≤ F)]
  | t i => simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq (by omega : 2 ≤ F), encNatFuel_eq (by omega : i.val ≤ F)]
  | x i => simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq (by omega : 3 ≤ F), encNatFuel_eq (by omega : i.val ≤ F)]
  | cnot i j _ => simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq h4, encNatFuel_eq (by omega : i.val ≤ F), encNatFuel_eq (by omega : j.val ≤ F)]

lemma encRawLayerFuel_eq {F m : ℕ} (h4 : 4 ≤ F) (hm : m ≤ F) (c : List (Instr m)) (hc : c.length ≤ F) :
    encRawLayerFuel (List.range F) (c.map toRawInstr) = encLayer c := by
  unfold encRawLayerFuel encLayer encStr
  simp only [List.length_map]; rw [encNatFuel_eq hc, List.flatMap_map]; congr 1
  induction c with
  | nil => rfl
  | cons g gs ih => simp only [List.flatMap_cons, List.map_cons, List.flatten_cons, encRawInstrFuel_eq h4 hm g, ih (by simp at hc; omega)]

def rawCcx3 : List (ℕ × ℕ × ℕ) :=
  [(0, 2, 0), (4, 1, 2), (1, 2, 0), (1, 2, 0), (1, 2, 0), (2, 2, 0),
   (4, 0, 2), (2, 2, 0), (4, 1, 2), (1, 2, 0), (1, 2, 0), (1, 2, 0),
   (2, 2, 0), (4, 0, 2), (2, 2, 0), (0, 2, 0), (2, 1, 0), (4, 0, 1),
   (2, 0, 0), (1, 1, 0), (1, 1, 0), (1, 1, 0), (2, 1, 0), (4, 0, 1)]

def rawCcx (a b c : ℕ) : List (ℕ × ℕ × ℕ) :=
  rawCcx3.map (fun g =>
    (g.1, if g.2.1 = 0 then a else if g.2.1 = 1 then b else c,
     if g.1 = 4 then (if g.2.2 = 0 then a else if g.2.2 = 1 then b else c) else 0))

lemma poly_rawCcx_pair : Automatic.Poly (fun p : ℕ × ℕ × ℕ => rawCcx p.1 p.2.1 p.2.2) := by
  unfold rawCcx
  have ha : Automatic.Poly (fun x : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.1.1) :=
    Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.fst
  have hb : Automatic.Poly (fun x : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.1.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst)
  have hc : Automatic.Poly (fun x : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.1.2.2) :=
    Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst)
  have hg1 : Automatic.Poly (fun x : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.snd
  have hg21 : Automatic.Poly (fun x : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have hg22 : Automatic.Poly (fun x : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.2.2.2) :=
    Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have hs1 := Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hg21 (Automatic.Poly.const 0)) ha
    (Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hg21 (Automatic.Poly.const 1)) hb hc)
  have hs2 := Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hg1 (Automatic.Poly.const 4))
    (Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hg22 (Automatic.Poly.const 0)) ha
      (Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hg22 (Automatic.Poly.const 1)) hb hc))
    (Automatic.Poly.const 0)
  exact Automatic.Poly.list_map (Automatic.Poly.pair hg1 (Automatic.Poly.pair hs1 hs2)) (Automatic.Poly.const rawCcx3)

lemma poly_rawCcx_comp {α : Type} [Automatic.Coding α] {a b c : α → ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) (hc : Automatic.Poly c) :
    Automatic.Poly (fun x => rawCcx (a x) (b x) (c x)) := by
  rcases ha with ⟨Pa⟩; rcases hb with ⟨Pb⟩; rcases hc with ⟨Pc⟩; rcases poly_rawCcx_pair with ⟨Pr⟩
  exact ⟨((Pa.fanout (Pb.fanout Pc)).comp Pr).congr _ (fun _ => rfl)⟩

def rawExpandOp (op : Op) : List (ℕ × ℕ × ℕ) :=
  if op.1 = 0 then [(3, op.2.1, 0)]
  else if op.1 = 1 then [(4, op.2.1, op.2.2.1)]
  else if op.1 = 2 then rawCcx op.2.1 op.2.2.1 op.2.2.2
  else []

def rawCompileOps (ops : List Op) : List (ℕ × ℕ × ℕ) := ops.flatMap rawExpandOp

lemma poly_rawExpandOp : Automatic.Poly rawExpandOp := by
  unfold rawExpandOp
  have h0 : Automatic.Poly (fun op : Op => op.1) := Automatic.Poly.fst
  have h1 : Automatic.Poly (fun op : Op => op.2.1) := Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.snd
  have h2 : Automatic.Poly (fun op : Op => op.2.2.1) := Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have h3 : Automatic.Poly (fun op : Op => op.2.2.2) := Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  exact Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp h0 (Automatic.Poly.const 0))
    (poly_cons_comp (Automatic.Poly.pair (Automatic.Poly.const 3) (Automatic.Poly.pair h1 (Automatic.Poly.const 0))) (Automatic.Poly.const []))
    (Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp h0 (Automatic.Poly.const 1))
      (poly_cons_comp (Automatic.Poly.pair (Automatic.Poly.const 4) (Automatic.Poly.pair h1 h2)) (Automatic.Poly.const []))
      (Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp h0 (Automatic.Poly.const 2))
        (poly_rawCcx_comp h1 h2 h3) (Automatic.Poly.const [])))

lemma poly_rawCompileOps_comp {α : Type} [Automatic.Coding α] {ops : α → List Op} (hops : Automatic.Poly ops) :
    Automatic.Poly (fun x => rawCompileOps (ops x)) := by
  have hraw : Automatic.Poly rawCompileOps :=
    Automatic.Poly.list_flatMap (Automatic.Poly.comp poly_rawExpandOp Automatic.Poly.snd) Automatic.Poly.identity
  rcases hops with ⟨Po⟩; rcases hraw with ⟨Pc⟩
  exact ⟨(Po.comp Pc).congr _ (fun _ => rfl)⟩

lemma expandOp_toRawInstr {W : ℕ} (op : Op) (hv : ValidOp W op) :
    (expandOp W op).map toRawInstr = rawExpandOp op := by
  by_cases h0 : op.1 = 0
  · have hlt : op.2.1 < W := by simpa [ValidOp, h0] using hv
    simp [expandOp, rawExpandOp, h0, hlt, toRawInstr]
  · by_cases h1 : op.1 = 1
    · rcases hv with ⟨h0', _⟩ | ⟨_, ha, hb, hne⟩ | ⟨h2', _⟩
      · exact absurd h0' h0
      · simp [expandOp, rawExpandOp, h0, h1, ha, hb, hne, toRawInstr]
      · omega
    · rcases hv with ⟨h0', _⟩ | ⟨h1', _⟩ | ⟨h2, ha, hb, hc, h12, h13, h23⟩
      · exact absurd h0' h0
      · exact absurd h1' h1
      · simp [expandOp, rawExpandOp, h0, h1, h2, ha, hb, hc, h12, h13, h23,
          mapCirc, ccx3, ccx3Mid, tdg, rawCcx, rawCcx3, wire3, toRawInstr, mapInstr]
        repeat (first | exact rfl | constructor)

lemma compileOps_toRawInstr {W : ℕ} (ops : List Op) (hv : ∀ op ∈ ops, ValidOp W op) :
    (compileOps W ops).map toRawInstr = rawCompileOps ops := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    simp only [compileOps, rawCompileOps, List.flatMap_cons, List.map_append]
    dsimp only [compileOps] at ih
    rw [expandOp_toRawInstr op (hv op List.mem_cons_self),
      ih (fun g hg => hv g (List.mem_cons_of_mem op hg))]
    rfl

-- Poly combinators directly on Op builders
lemma poly_rangeFuel_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {n : α → ℕ}
    (hf : Automatic.Poly fuel) (hn : Automatic.Poly n) : Automatic.Poly (fun x => rangeFuel (fuel x) (n x)) :=
  Automatic.Poly.list_filter (f := fun x i => decide (i < n x))
    (Automatic.Poly.nat_lt_comp Automatic.Poly.snd (poly_comp_fst hn)) hf

lemma poly_opX_comp {α : Type} [Automatic.Coding α] {i : α → ℕ} (hi : Automatic.Poly i) :
    Automatic.Poly (fun x => opX (i x)) :=
  Automatic.Poly.pair (Automatic.Poly.const 0)
    (Automatic.Poly.pair hi (Automatic.Poly.pair (Automatic.Poly.const 0) (Automatic.Poly.const 0)))

lemma poly_opCnot_comp {α : Type} [Automatic.Coding α] {c t : α → ℕ} (hc : Automatic.Poly c) (ht : Automatic.Poly t) :
    Automatic.Poly (fun x => opCnot (c x) (t x)) :=
  Automatic.Poly.pair (Automatic.Poly.const 1)
    (Automatic.Poly.pair hc (Automatic.Poly.pair ht (Automatic.Poly.const 0)))

lemma poly_opCcx_comp {α : Type} [Automatic.Coding α] {a b c : α → ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) (hc : Automatic.Poly c) :
    Automatic.Poly (fun x => opCcx (a x) (b x) (c x)) :=
  Automatic.Poly.pair (Automatic.Poly.const 2) (Automatic.Poly.pair ha (Automatic.Poly.pair hb hc))

lemma poly_cnotCopyOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {src dst len : α → ℕ}
    (hf : Automatic.Poly fuel) (hs : Automatic.Poly src) (hd : Automatic.Poly dst) (hl : Automatic.Poly len) :
    Automatic.Poly (fun x => cnotCopyOps (fuel x) (src x) (dst x) (len x)) :=
  Automatic.Poly.list_map
    (poly_opCnot_comp (poly_natAdd_comp (poly_comp_fst hs) Automatic.Poly.snd)
      (poly_natAdd_comp (poly_comp_fst hd) Automatic.Poly.snd))
    (poly_rangeFuel_comp hf hl)

lemma poly_ctrlCopyOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {ctrl src dst len : α → ℕ}
    (hf : Automatic.Poly fuel) (hc : Automatic.Poly ctrl) (hs : Automatic.Poly src) (hd : Automatic.Poly dst) (hl : Automatic.Poly len) :
    Automatic.Poly (fun x => ctrlCopyOps (fuel x) (ctrl x) (src x) (dst x) (len x)) :=
  Automatic.Poly.list_map
    (poly_opCcx_comp (poly_comp_fst hc)
      (poly_natAdd_comp (poly_comp_fst hs) Automatic.Poly.snd)
      (poly_natAdd_comp (poly_comp_fst hd) Automatic.Poly.snd))
    (poly_rangeFuel_comp hf hl)

lemma poly_ctrlCopyInvOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {ctrl src dst len : α → ℕ}
    (hf : Automatic.Poly fuel) (hc : Automatic.Poly ctrl) (hs : Automatic.Poly src) (hd : Automatic.Poly dst) (hl : Automatic.Poly len) :
    Automatic.Poly (fun x => ctrlCopyInvOps (fuel x) (ctrl x) (src x) (dst x) (len x)) :=
  poly_append_comp (poly_cons_comp (poly_opX_comp hc) (poly_ctrlCopyOps_comp hf hc hs hd hl))
    (poly_cons_comp (poly_opX_comp hc) (Automatic.Poly.const []))

lemma poly_swapRangeOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {a b len : α → ℕ}
    (hf : Automatic.Poly fuel) (ha : Automatic.Poly a) (hb : Automatic.Poly b) (hl : Automatic.Poly len) :
    Automatic.Poly (fun x => swapRangeOps (fuel x) (a x) (b x) (len x)) := by
  have hai : Automatic.Poly (fun p : α × ℕ => a p.1 + p.2) := poly_natAdd_comp (poly_comp_fst ha) Automatic.Poly.snd
  have hbi : Automatic.Poly (fun p : α × ℕ => b p.1 + p.2) := poly_natAdd_comp (poly_comp_fst hb) Automatic.Poly.snd
  exact Automatic.Poly.list_flatMap
    (poly_cons_comp (poly_opCnot_comp hai hbi)
      (poly_cons_comp (poly_opCnot_comp hbi hai)
        (poly_cons_comp (poly_opCnot_comp hai hbi) (Automatic.Poly.const []))))
    (poly_rangeFuel_comp hf hl)


def allZeroInnerRaw (ws : List ℕ) (accStart : ℕ) : List Op :=
  if ws.length = 0 then []
  else
    ws.map opX ++ [opCnot (ws.head?.getD 0) accStart] ++
    ((List.range ws.length).filter (fun i => decide (1 ≤ i))).map
      (fun i => opCcx (accStart + (i - 1)) (ws[i]?.getD 0) (accStart + i))

def allZeroFlagOpsRaw (ws : List ℕ) (accStart flag : ℕ) : List Op :=
  if ws.length = 0 then [opX flag]
  else
    let comp := allZeroInnerRaw ws accStart
    comp ++ [opCnot (accStart + (ws.length - 1)) flag] ++ comp.reverse

lemma allZeroLoop_eq_range (accStart idx : ℕ) (rest : List ℕ) :
    allZeroLoop accStart idx rest =
      (List.range rest.length).map (fun j => opCcx (accStart + idx + j) (rest[j]?.getD 0) (accStart + idx + j + 1)) := by
  induction rest generalizing idx with
  | nil => rfl
  | cons w ws ih =>
    simp only [allZeroLoop, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    rw [ih (idx + 1)]
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_def, Nat.succ_eq_add_one, List.getElem?_cons_succ, show accStart + (idx + 1) + j = accStart + idx + (j + 1) by omega]

lemma allZeroFlagOpsRaw_eq (ws : List ℕ) (accStart flag : ℕ) :
    allZeroFlagOpsRaw ws accStart flag = allZeroFlagOps ws accStart flag := by
  cases ws with
  | nil => simp [allZeroFlagOpsRaw, allZeroFlagOps]
  | cons w rest =>
    have hcomp : allZeroInnerRaw (w :: rest) accStart = allZeroInner (w :: rest) accStart := by
      unfold allZeroInnerRaw allZeroInner
      rw [if_neg (by simp)]
      congr 1
      have hr : (List.range (rest.length + 1)).filter (fun i => decide (1 ≤ i)) =
          (List.range rest.length).map (· + 1) := by
        rw [List.range_succ_eq_map, List.filter_cons]
        simp only [decide_eq_false (by omega : ¬ 1 ≤ 0), Bool.false_eq_true, ↓reduceIte, List.filter_map,
          Function.comp_def]
        have htr : (List.range rest.length).filter (fun i => decide (1 ≤ i + 1)) = List.range rest.length := by
          rw [List.filter_eq_self]; intro i _; simp
        rw [htr]
      rw [List.length_cons, hr, List.map_map, allZeroLoop_eq_range accStart 0 rest]
      refine List.map_congr_left fun j _ => ?_
      simp [Function.comp, Nat.add_assoc]
    simp only [allZeroFlagOpsRaw, allZeroFlagOps, List.length_cons, Nat.succ_ne_zero, ↓reduceIte, hcomp]
    simp

lemma poly_allZeroFlagOpsRaw_comp {α : Type} [Automatic.Coding α] [Inhabited α] {ws : α → List ℕ} {accStart flag : α → ℕ}
    (hws : Automatic.Poly ws) (hacc : Automatic.Poly accStart) (hflag : Automatic.Poly flag) :
    Automatic.Poly (fun x => allZeroFlagOpsRaw (ws x) (accStart x) (flag x)) := by
  have hlen : Automatic.Poly (fun x => (ws x).length) := Automatic.Poly.comp Automatic.Poly.list_length hws
  have hmapX : Automatic.Poly (fun x => (ws x).map opX) :=
    Automatic.Poly.list_map (poly_opX_comp Automatic.Poly.snd) hws
  have hhead : Automatic.Poly (fun x => (ws x).head?.getD 0) :=
    Automatic.Poly.list_head_comp 0 hws
  have hloop : Automatic.Poly (fun x => ((List.range (ws x).length).filter (fun i => decide (1 ≤ i))).map
      (fun i => opCcx (accStart x + (i - 1)) ((ws x)[i]?.getD 0) (accStart x + i))) :=
    Automatic.Poly.list_map
      (poly_opCcx_comp
        (poly_natAdd_comp (poly_comp_fst hacc) (poly_natSub_comp Automatic.Poly.snd (Automatic.Poly.const 1)))
        (Automatic.Poly.list_getD_comp 0 (poly_comp_fst hws) Automatic.Poly.snd)
        (poly_natAdd_comp (poly_comp_fst hacc) Automatic.Poly.snd))
      (Automatic.Poly.list_filter (f := fun _ i => decide (1 ≤ i))
        (Automatic.Poly.nat_le_comp (Automatic.Poly.const 1) Automatic.Poly.snd)
        (poly_list_indices_comp hws))
  have hinner : Automatic.Poly (fun x => allZeroInnerRaw (ws x) (accStart x)) :=
    Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hlen (Automatic.Poly.const 0))
      (Automatic.Poly.const [])
      (poly_append_comp (poly_append_comp hmapX (poly_cons_comp (poly_opCnot_comp hhead hacc) (Automatic.Poly.const []))) hloop)
  exact Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hlen (Automatic.Poly.const 0))
    (poly_cons_comp (poly_opX_comp hflag) (Automatic.Poly.const []))
    (poly_append_comp
      (poly_append_comp hinner
        (poly_cons_comp
          (poly_opCnot_comp (poly_natAdd_comp hacc (poly_natSub_comp hlen (Automatic.Poly.const 1))) hflag)
          (Automatic.Poly.const [])))
      (poly_listReverse_comp hinner))

lemma poly_allZeroFlagOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {ws : α → List ℕ} {accStart flag : α → ℕ}
    (hws : Automatic.Poly ws) (hacc : Automatic.Poly accStart) (hflag : Automatic.Poly flag) :
    Automatic.Poly (fun x => allZeroFlagOps (ws x) (accStart x) (flag x)) := by
  rcases poly_allZeroFlagOpsRaw_comp hws hacc hflag with ⟨P⟩
  exact ⟨P.congr _ fun x => allZeroFlagOpsRaw_eq (ws x) (accStart x) (flag x)⟩


lemma poly_copyInRegOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {e r dW dst L : α → ℕ}
    (hf : Automatic.Poly fuel) (he : Automatic.Poly e) (hr : Automatic.Poly r)
    (hdW : Automatic.Poly dW) (hdst : Automatic.Poly dst) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => copyInRegOps (fuel x) (e x) (r x) (dW x) (dst x) (L x)) :=
  Automatic.Poly.list_flatMap
    (poly_cnotCopyOps_comp (poly_comp_fst hf)
      (poly_natMul_comp (poly_natAdd_comp (poly_natMul_comp (poly_comp_fst he) (poly_comp_fst hr)) Automatic.Poly.snd) (poly_comp_fst hdW))
      (poly_natAdd_comp (poly_comp_fst hdst) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hL)))
      (poly_comp_fst hdW))
    (poly_rangeFuel_comp hf hr)


lemma poly_allZeroWiresFuel_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {cOff r dW L : α → ℕ}
    (hf : Automatic.Poly fuel) (hc : Automatic.Poly cOff) (hr : Automatic.Poly r)
    (hdW : Automatic.Poly dW) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => allZeroWiresFuel (fuel x) (cOff x) (r x) (dW x) (L x)) :=
  Automatic.Poly.list_flatMap
    (Automatic.Poly.list_map
      (poly_natAdd_comp (poly_natAdd_comp (poly_comp_fst (poly_comp_fst hc)) (poly_natMul_comp (poly_comp_fst Automatic.Poly.snd) (poly_comp_fst (poly_comp_fst hL)))) Automatic.Poly.snd)
      (poly_rangeFuel_comp (poly_comp_fst hf) (poly_comp_fst hdW)))
    (poly_rangeFuel_comp hf hr)


lemma digitW_le_encData (D : FieldData) : D.digitW ≤ D.encData.length := by
  rw [digitW_eq_bits_length]
  have hp : (D.p - 1).bits.length ≤ D.p.bits.length := by
    rw [natBits_length_le_iff]
    have hlt := natBits_length_le_iff.mp (le_refl D.p.bits.length)
    omega
  exact le_trans hp (encData_length_ge_p_bits D)

lemma labW_le_two_encData_sq (D : FieldData) : D.labW ≤ 2 * D.encData.length ^ 2 := by
  have hp : D.p < 2 ^ D.p.bits.length := natBits_length_le_iff.mp le_rfl
  have hq : D.q < 2 ^ (D.p.bits.length * D.r) := by
    change D.p ^ D.r < 2 ^ (D.p.bits.length * D.r)
    rw [Nat.pow_mul]; exact Nat.pow_lt_pow_left hp (by have := D.hr; omega)
  have hq2 : D.q ^ 2 < 2 ^ (2 * D.p.bits.length * D.r) := by
    calc D.q ^ 2 = D.q * D.q := sq D.q
      _ < 2 ^ (D.p.bits.length * D.r) * 2 ^ (D.p.bits.length * D.r) := Nat.mul_lt_mul_of_lt_of_lt hq hq
      _ = 2 ^ (2 * D.p.bits.length * D.r) := by rw [← Nat.pow_add]; ring_nf
  have hclog : D.labW ≤ 2 * D.p.bits.length * D.r := by
    unfold FieldData.labW; rw [Nat.clog_le_iff_le_pow (by decide)]; exact le_of_lt hq2
  have hmul_len := Nat.mul_le_mul (encData_length_ge_p_bits D) (encData_length_ge_r D)
  calc D.labW ≤ 2 * D.p.bits.length * D.r := hclog
    _ = 2 * (D.p.bits.length * D.r) := Nat.mul_assoc 2 _ _
    _ ≤ 2 * (D.encData.length * D.encData.length) := Nat.mul_le_mul_left 2 hmul_len
    _ = 2 * D.encData.length ^ 2 := by rw [sq]



lemma poly_copyOutInRegOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {e r dW src L : α → ℕ}
    (hf : Automatic.Poly fuel) (he : Automatic.Poly e) (hr : Automatic.Poly r)
    (hdW : Automatic.Poly dW) (hsrc : Automatic.Poly src) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => copyOutInRegOps (fuel x) (e x) (r x) (dW x) (src x) (L x)) :=
  Automatic.Poly.list_flatMap
    (poly_cnotCopyOps_comp (poly_comp_fst hf)
      (poly_natAdd_comp (poly_comp_fst hsrc) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hL)))
      (poly_natMul_comp (poly_natAdd_comp (poly_natMul_comp (poly_comp_fst he) (poly_comp_fst hr)) Automatic.Poly.snd) (poly_comp_fst hdW))
      (poly_comp_fst hdW))
    (poly_rangeFuel_comp hf hr)



lemma poly_inToTagInW_comp {α : Type} [Automatic.Coding α] {r dW : α → ℕ}
    (hr : Automatic.Poly r) (hdW : Automatic.Poly dW) :
    Automatic.Poly (fun x => 4 * r x * dW x) :=
  poly_natMul_comp (poly_natMul_comp (Automatic.Poly.const 4) hr) hdW

def inToTagInW (r dW : ℕ) : ℕ := 4 * r * dW
def inToTagOutW (r labW : ℕ) : ℕ := 1 + 4 * ((r + 1) * labW)
def inToTagOutStart (r dW labW : ℕ) : ℕ := max (inToTagInW r dW) (inToTagOutW r labW)
def inToTagTotalW (r dW labW : ℕ) : ℕ := inToTagOutStart r dW labW + inToTagOutW r labW + r * dW

def inToTagOps (fuel : List ℕ) (r dW labW : ℕ) : List Op :=
  let tagW := (r + 1) * labW
  let outStart := inToTagOutStart r dW labW
  let scr := outStart + inToTagOutW r labW
  let t0 := outStart + 1 + labW
  let t1 := outStart + 1 + tagW + labW
  let t2 := outStart + 1 + 2 * tagW + labW
  let t3 := outStart + 1 + 3 * tagW + labW
  allZeroFlagOps (allZeroWiresFuel fuel (2 * r * dW) r dW dW) scr outStart ++
  [opX outStart] ++
  copyInRegOps fuel 0 r dW t0 labW ++
  copyInRegOps fuel 1 r dW t1 labW ++
  copyInRegOps fuel 2 r dW t2 labW ++
  copyInRegOps fuel 3 r dW t3 labW ++
  copyOutInRegOps fuel 0 r dW t0 labW ++
  copyOutInRegOps fuel 1 r dW t1 labW ++
  copyOutInRegOps fuel 2 r dW t2 labW ++
  copyOutInRegOps fuel 3 r dW t3 labW ++
  swapRangeOps fuel 0 outStart (inToTagOutW r labW)

lemma poly_inToTagOutW_comp {α : Type} [Automatic.Coding α] {r labW : α → ℕ}
    (hr : Automatic.Poly r) (hlabW : Automatic.Poly labW) :
    Automatic.Poly (fun x => inToTagOutW (r x) (labW x)) := by
  unfold inToTagOutW
  exact poly_natAdd_comp (Automatic.Poly.const 1)
    (poly_natMul_comp (Automatic.Poly.const 4)
      (poly_natMul_comp (poly_natAdd_comp hr (Automatic.Poly.const 1)) hlabW))

lemma poly_inToTagOutStart_comp {α : Type} [Automatic.Coding α] {r dW labW : α → ℕ}
    (hr : Automatic.Poly r) (hdW : Automatic.Poly dW) (hlabW : Automatic.Poly labW) :
    Automatic.Poly (fun x => inToTagOutStart (r x) (dW x) (labW x)) := by
  have ha := poly_inToTagInW_comp hr hdW
  have hb := poly_inToTagOutW_comp hr hlabW
  have hcond : Automatic.Poly (fun x => decide (4 * r x * dW x ≤ inToTagOutW (r x) (labW x))) :=
    Automatic.Poly.comp Automatic.Poly.nat_le (Automatic.Poly.pair ha hb)
  rcases Automatic.Poly.ite hcond hb ha with ⟨P⟩
  exact ⟨P.congr _ fun x => by simp [inToTagOutStart, inToTagInW, Nat.max_def]⟩

lemma poly_inToTagTotalW_comp {α : Type} [Automatic.Coding α] {r dW labW : α → ℕ}
    (hr : Automatic.Poly r) (hdW : Automatic.Poly dW) (hlabW : Automatic.Poly labW) :
    Automatic.Poly (fun x => inToTagTotalW (r x) (dW x) (labW x)) := by
  unfold inToTagTotalW
  exact poly_natAdd_comp
    (poly_natAdd_comp (poly_inToTagOutStart_comp hr hdW hlabW) (poly_inToTagOutW_comp hr hlabW))
    (poly_natMul_comp hr hdW)

lemma poly_inToTagOps_comp {α : Type} [Automatic.Coding α] [Inhabited α]
    {fuel : α → List ℕ} {r dW labW : α → ℕ}
    (hf : Automatic.Poly fuel) (hr : Automatic.Poly r) (hdW : Automatic.Poly dW)
    (hlabW : Automatic.Poly labW) :
    Automatic.Poly (fun x => inToTagOps (fuel x) (r x) (dW x) (labW x)) := by
  unfold inToTagOps
  have htagW := poly_natMul_comp (poly_natAdd_comp hr (Automatic.Poly.const 1)) hlabW
  have houtStart := poly_inToTagOutStart_comp hr hdW hlabW
  have houtW := poly_inToTagOutW_comp hr hlabW
  have hscr := poly_natAdd_comp houtStart houtW
  have hc0 := poly_natAdd_comp (poly_natAdd_comp houtStart (Automatic.Poly.const 1)) hlabW
  have hc1 := poly_natAdd_comp (poly_natAdd_comp (poly_natAdd_comp houtStart (Automatic.Poly.const 1)) htagW) hlabW
  have hc2 := poly_natAdd_comp (poly_natAdd_comp (poly_natAdd_comp houtStart (Automatic.Poly.const 1))
    (poly_natMul_comp (Automatic.Poly.const 2) htagW)) hlabW
  have hc3 := poly_natAdd_comp (poly_natAdd_comp (poly_natAdd_comp houtStart (Automatic.Poly.const 1))
    (poly_natMul_comp (Automatic.Poly.const 3) htagW)) hlabW
  have hws := poly_allZeroWiresFuel_comp hf
    (poly_natMul_comp (poly_natMul_comp (Automatic.Poly.const 2) hr) hdW) hr hdW hdW
  have p1 := poly_allZeroFlagOps_comp hws hscr houtStart
  have p2 := poly_cons_comp (poly_opX_comp houtStart) (Automatic.Poly.const [])
  have pi0 := poly_copyInRegOps_comp hf (Automatic.Poly.const 0) hr hdW hc0 hlabW
  have pi1 := poly_copyInRegOps_comp hf (Automatic.Poly.const 1) hr hdW hc1 hlabW
  have pi2 := poly_copyInRegOps_comp hf (Automatic.Poly.const 2) hr hdW hc2 hlabW
  have pi3 := poly_copyInRegOps_comp hf (Automatic.Poly.const 3) hr hdW hc3 hlabW
  have po0 := poly_copyOutInRegOps_comp hf (Automatic.Poly.const 0) hr hdW hc0 hlabW
  have po1 := poly_copyOutInRegOps_comp hf (Automatic.Poly.const 1) hr hdW hc1 hlabW
  have po2 := poly_copyOutInRegOps_comp hf (Automatic.Poly.const 2) hr hdW hc2 hlabW
  have po3 := poly_copyOutInRegOps_comp hf (Automatic.Poly.const 3) hr hdW hc3 hlabW
  have psw := poly_swapRangeOps_comp hf (Automatic.Poly.const 0) houtStart houtW
  exact poly_append_comp (poly_append_comp (poly_append_comp (poly_append_comp (poly_append_comp
    (poly_append_comp (poly_append_comp (poly_append_comp (poly_append_comp (poly_append_comp
    p1 p2) pi0) pi1) pi2) pi3) po0) po1) po2) po3) psw

def inToTagBuilder (xs : List Bool) : List Bool :=
  let F := fuelIdx xs
  let r := rRaw xs
  let dW := dWRaw xs
  let labW := labWRaw xs
  let W := inToTagTotalW r dW labW
  let ops := inToTagOps F r dW labW
  encNatFuel F W ++ encRawLayerFuel F (rawCompileOps ops)

lemma poly_inToTagBuilder : Automatic.Poly inToTagBuilder := by
  unfold inToTagBuilder; dsimp only
  have hF := poly_fuelIdx
  have hr := poly_rRaw; have hdW := poly_dWRaw; have hlabW := poly_labWRaw
  exact poly_append_comp (poly_encNatFuel_comp hF (poly_inToTagTotalW_comp hr hdW hlabW))
    (poly_encRawLayerFuel_comp hF (poly_rawCompileOps_comp (poly_inToTagOps_comp hF hr hdW hlabW)))

lemma finAppend_left_lt {m n : ℕ} (a : Fin m → Bool) (b : Fin n → Bool)
    {k : ℕ} (hk : k < m) (hk' : k < m + n) :
    Fin.append a b ⟨k, hk'⟩ = a ⟨k, hk⟩ := by
  dsimp [Fin.append, Fin.addCases]
  rw [dif_pos hk]

lemma finAppend_right_ge {m n : ℕ} (a : Fin m → Bool) (b : Fin n → Bool)
    {k : ℕ} (hge : m ≤ k) (hk' : k < m + n) :
    Fin.append a b ⟨k, hk'⟩ = b ⟨k - m, by omega⟩ := by
  dsimp [Fin.append, Fin.addCases]
  simp [show ¬ k < m by omega]

lemma inToTagOps_valid (D : FieldData) {N : ℕ}
    (hN : max (inToTagOutW D.r D.labW) (max D.r D.digitW) ≤ N) :
    ∀ op ∈ inToTagOps (List.range N) D.r D.digitW D.labW,
      ValidOp (inToTagTotalW D.r D.digitW D.labW) op := by
  have hOutN : inToTagOutW D.r D.labW ≤ N := le_trans (le_max_left _ _) hN
  have hNd : max D.r D.digitW ≤ N := le_trans (le_max_right _ _) hN
  have hdL : D.digitW ≤ D.labW := digitW_le_labW D
  let tagW := (D.r + 1) * D.labW
  let outW := inToTagOutW D.r D.labW
  let outStart := inToTagOutStart D.r D.digitW D.labW
  let scr := outStart + outW
  let W := inToTagTotalW D.r D.digitW D.labW
  have hW_eq : W = scr + D.r * D.digitW := rfl
  have h4rd : 4 * D.r * D.digitW = 4 * (D.r * D.digitW) := by ring
  have h3rd : 3 * D.r * D.digitW = 3 * (D.r * D.digitW) := by ring
  have h2rd : 2 * D.r * D.digitW = 2 * (D.r * D.digitW) := by ring
  have h1rd : 1 * D.r * D.digitW = D.r * D.digitW := by ring
  have hin_out : 4 * (D.r * D.digitW) ≤ outStart := by
    have := le_max_left (inToTagInW D.r D.digitW) (inToTagOutW D.r D.labW)
    dsimp [outStart, inToTagOutStart, inToTagInW] at *; omega
  have houtW_out : outW ≤ outStart := le_max_right _ _
  have htag_eq : tagW = D.labW + D.r * D.labW := by dsimp [tagW]; ring
  have hout_eq : outW = 1 + 4 * tagW := rfl
  have hr_d_l : D.r * D.digitW ≤ D.r * D.labW := Nat.mul_le_mul_left _ hdL
  have hlen_ws : (allZeroWiresFuel (List.range N) (2 * D.r * D.digitW) D.r D.digitW D.digitW).length = D.r * D.digitW :=
    allZeroWiresFuel_length hNd
  intro op hop
  dsimp only [inToTagOps] at hop
  simp only [List.mem_append, List.mem_singleton] at hop
  have ht0_ge : (0 + 1) * D.r * D.digitW ≤ outStart + 1 + D.labW := by rw [zero_add, one_mul]; omega
  have ht1_ge : (1 + 1) * D.r * D.digitW ≤ outStart + 1 + tagW + D.labW := by
    rw [show (1 + 1) * D.r * D.digitW = 2 * (D.r * D.digitW) by ring]; omega
  have ht2_ge : (2 + 1) * D.r * D.digitW ≤ outStart + 1 + 2 * tagW + D.labW := by
    rw [show (2 + 1) * D.r * D.digitW = 3 * (D.r * D.digitW) by ring]; omega
  have ht3_ge : (3 + 1) * D.r * D.digitW ≤ outStart + 1 + 3 * tagW + D.labW := by
    rw [show (3 + 1) * D.r * D.digitW = 4 * (D.r * D.digitW) by ring]; omega
  have ht0_end : outStart + 1 + D.labW + D.r * D.labW ≤ W := by omega
  have ht1_end : outStart + 1 + tagW + D.labW + D.r * D.labW ≤ W := by omega
  have ht2_end : outStart + 1 + 2 * tagW + D.labW + D.r * D.labW ≤ W := by omega
  have ht3_end : outStart + 1 + 3 * tagW + D.labW + D.r * D.labW ≤ W := by omega
  have hs0_end : 0 + outW ≤ W := by dsimp only [W, scr, outW] at hW_eq hout_eq ⊢; omega
  have hs_end : outStart + outW ≤ W := by dsimp only [W, scr, outW] at hW_eq hout_eq ⊢; omega
  rcases hop with (((((((((h1 | rfl) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11
  · refine allZeroFlagOps_valid _ scr outStart ?_ ?_ ?_ ?_ ?_ ?_ op h1
    · intro w hw; rw [allZeroWiresFuel_mem_iff hNd] at hw
      rcases hw with ⟨j, hj, d, hd, rfl⟩
      have h1 : j * D.digitW + d < D.r * D.digitW := by
        calc j * D.digitW + d < j * D.digitW + D.digitW := by omega
          _ = (j + 1) * D.digitW := by ring
          _ ≤ D.r * D.digitW := Nat.mul_le_mul_right _ hj
      omega
    · omega
    · dsimp only [outW] at hout_eq houtW_out; omega
    · intro w hw; rw [allZeroWiresFuel_mem_iff hNd] at hw
      rcases hw with ⟨j, hj, d, hd, rfl⟩
      have h1 : j * D.digitW + d < D.r * D.digitW := by
        calc j * D.digitW + d < j * D.digitW + D.digitW := by omega
          _ = (j + 1) * D.digitW := by ring
          _ ≤ D.r * D.digitW := Nat.mul_le_mul_right _ hj
      left; omega
    · intro hm; rw [allZeroWiresFuel_mem_iff hNd] at hm
      rcases hm with ⟨j, hj, d, hd, heq⟩
      have h1 : j * D.digitW + d < D.r * D.digitW := by
        calc j * D.digitW + d < j * D.digitW + D.digitW := by omega
          _ = (j + 1) * D.digitW := by ring
          _ ≤ D.r * D.digitW := Nat.mul_le_mul_right _ hj
      omega
    · left; dsimp only [outW] at hout_eq houtW_out; omega
  · exact Or.inl ⟨rfl, by dsimp only [W, scr, outW] at hW_eq hout_eq ⊢; omega⟩
  · exact copyInRegOps_valid hNd hdL ht0_ge ht0_end op h3
  · exact copyInRegOps_valid hNd hdL ht1_ge ht1_end op h4
  · exact copyInRegOps_valid hNd hdL ht2_ge ht2_end op h5
  · exact copyInRegOps_valid hNd hdL ht3_ge ht3_end op h6
  · exact copyOutInRegOps_valid hNd hdL ht0_ge ht0_end op h7
  · exact copyOutInRegOps_valid hNd hdL ht1_ge ht1_end op h8
  · exact copyOutInRegOps_valid hNd hdL ht2_ge ht2_end op h9
  · exact copyOutInRegOps_valid hNd hdL ht3_ge ht3_end op h10
  · exact swapRangeOps_valid hOutN hs0_end hs_end (Or.inl (by dsimp only [outW] at houtW_out ⊢; omega)) op h11

lemma inToTagOps_eval (D : FieldData) {N : ℕ}
    (hN : max (inToTagOutW D.r D.labW) (max D.r D.digitW) ≤ N) (g : D.G) :
    let W := inToTagTotalW D.r D.digitW D.labW
    let ops := inToTagOps (List.range N) D.r D.digitW D.labW
    let M : Matrix (Fin 2) (Fin 2) D.Fq := g
    let res := (decide (M 1 0 ≠ 0), (M 0 0, (M 0 1, (M 1 0, M 1 1))))
    let outCode := boolAppCode (fun p : D.Fq × (D.Fq × (D.Fq × D.Fq)) =>
      appendCode (fun a : D.Fq => D.tagCode (.inl a))
        (appendCode (fun b : D.Fq => D.tagCode (.inl b))
          (appendCode (fun c : D.Fq => D.tagCode (.inl c)) (fun d : D.Fq => D.tagCode (.inl d)))) p)
    ofInf (evalOps ops (toInf (padTo W (D.inCode g)))) = padTo W (outCode res) := by
  intro W ops M res outCode
  have hOutN : inToTagOutW D.r D.labW ≤ N := le_trans (le_max_left _ _) hN
  have hNd : max D.r D.digitW ≤ N := le_trans (le_max_right _ _) hN
  have hdL : D.digitW ≤ D.labW := digitW_le_labW D
  have hd_pos : 1 ≤ D.digitW := digitW_pos D
  let tagW := (D.r + 1) * D.labW
  let outW := inToTagOutW D.r D.labW
  let outStart := inToTagOutStart D.r D.digitW D.labW
  let scr := outStart + outW
  let t0 := outStart + 1 + D.labW
  let t1 := outStart + 1 + tagW + D.labW
  let t2 := outStart + 1 + 2 * tagW + D.labW
  let t3 := outStart + 1 + 3 * tagW + D.labW
  have h4rd : 4 * D.r * D.digitW = 4 * (D.r * D.digitW) := by ring
  have h3rd : 3 * D.r * D.digitW = 3 * (D.r * D.digitW) := by ring
  have h2rd : 2 * D.r * D.digitW = 2 * (D.r * D.digitW) := by ring
  have h1rd : 1 * D.r * D.digitW = D.r * D.digitW := by ring
  have h0rd : 0 * D.r * D.digitW = 0 := by ring
  have hin_out : 4 * (D.r * D.digitW) ≤ outStart := by
    have := le_max_left (inToTagInW D.r D.digitW) (inToTagOutW D.r D.labW)
    dsimp [outStart, inToTagOutStart, inToTagInW] at *; omega
  have houtW_out : outW ≤ outStart := le_max_right _ _
  have hW_eq : W = scr + D.r * D.digitW := rfl
  have htag_eq : tagW = D.labW + D.r * D.labW := by dsimp [tagW]; ring
  have hout_eq : outW = 1 + 4 * tagW := rfl
  have hr_d_l : D.r * D.digitW ≤ D.r * D.labW := Nat.mul_le_mul_left _ hdL
  let s0 := toInf (padTo W (D.inCode g))
  have hs0_in : ∀ (e : Fin 4) (j : ℕ) (hj : j < D.r) (d : ℕ) (hd : d < D.digitW),
      s0 ((e.val * D.r + j) * D.digitW + d) =
        (D.digit (M ⟨e.val / 2, Nat.div_lt_of_lt_mul e.isLt⟩ ⟨e.val % 2, Nat.mod_lt _ (by decide)⟩) j).testBit d := by
    intro e j hj d hd
    have hlt_in : (e.val * D.r + j) * D.digitW + d < 4 * D.r * D.digitW := by
      have h1 : e.val * D.r + j < 4 * D.r := by
        calc e.val * D.r + j < e.val * D.r + D.r := Nat.add_lt_add_left hj _
          _ = (e.val + 1) * D.r := by ring
          _ ≤ 4 * D.r := Nat.mul_le_mul_right _ e.isLt
      calc (e.val * D.r + j) * D.digitW + d < (e.val * D.r + j) * D.digitW + D.digitW := by omega
        _ = (e.val * D.r + j + 1) * D.digitW := by ring
        _ ≤ (4 * D.r) * D.digitW := Nat.mul_le_mul_right _ h1
        _ = 4 * D.r * D.digitW := by ring
    dsimp only [s0, toInf, padTo]
    rw [dif_pos (by omega), dif_pos (by change _ < 4 * D.r * D.digitW; omega)]
    exact inCode_bit D g e j hj d hd
  have hs0_zero : ∀ k, 4 * D.r * D.digitW ≤ k → s0 k = false := fun k hk => by
    dsimp only [s0, toInf, padTo]
    by_cases hkW : k < W
    · rw [dif_pos hkW, dif_neg (by change ¬ k < 4 * D.r * D.digitW; omega)]
    · rw [dif_neg hkW]
  let ws := allZeroWiresFuel (List.range N) (2 * D.r * D.digitW) D.r D.digitW D.digitW
  have hws_nd : ws.Nodup := allZeroWiresFuel_nodup hNd le_rfl
  have hws_len : ws.length = D.r * D.digitW := allZeroWiresFuel_length hNd
  have hws_mem : ∀ w ∈ ws, 2 * (D.r * D.digitW) ≤ w ∧ w < 3 * (D.r * D.digitW) := fun w hw => by
    rw [allZeroWiresFuel_mem_iff hNd] at hw
    rcases hw with ⟨j, hj, d, hd, rfl⟩
    have h1 : j * D.digitW + d < D.r * D.digitW := by
      calc j * D.digitW + d < j * D.digitW + D.digitW := by omega
        _ = (j + 1) * D.digitW := by ring
        _ ≤ D.r * D.digitW := Nat.mul_le_mul_right _ hj
    have h_eq : 2 * D.r * D.digitW + j * D.digitW + d = 2 * (D.r * D.digitW) + (j * D.digitW + d) := by ring
    omega
  obtain ⟨s1, hs1_def⟩ : ∃ s1, evalOps (allZeroFlagOps ws scr outStart) s0 = s1 := ⟨_, rfl⟩
  have h3rd_W : 3 * (D.r * D.digitW) ≤ W := by
    have hW1 : outStart + outW ≤ W := by change outStart + outW ≤ outStart + outW + D.r * D.digitW; omega
    omega
  have hc1 := allZeroFlagOps_eval (W := W) ws hws_nd scr outStart
    (fun w hw => by have := hws_mem w hw; omega)
    (by change scr + ws.length ≤ scr + D.r * D.digitW; omega)
    (by change outStart < scr + D.r * D.digitW; omega)
    (fun w hw => by have := hws_mem w hw; left; omega)
    (fun hm => by have := hws_mem outStart hm; omega)
    (by left; change outStart < scr; omega)
    s0 (fun j _ => hs0_zero _ (by change 4 * D.r * D.digitW ≤ scr + j; omega))
  rw [hs1_def] at hc1
  have hc1_flag : s1 outStart = decide (M 1 0 = 0) := by
    rw [hc1.2, hs0_zero _ (by omega), Bool.false_xor]
    by_cases hM0 : M 1 0 = 0
    · rw [decide_eq_true hM0, List.all_eq_true]
      intro w hw
      rw [allZeroWiresFuel_mem_iff hNd] at hw
      rcases hw with ⟨j, hj, d, hd, rfl⟩
      have heq : 2 * D.r * D.digitW + j * D.digitW + d = ((2 : Fin 4).val * D.r + j) * D.digitW + d := by
        change 2 * D.r * D.digitW + j * D.digitW + d = (2 * D.r + j) * D.digitW + d; ring
      rw [heq, hs0_in 2 j hj d hd]
      have h10 : M ⟨(2 : Fin 4).val / 2, Nat.div_lt_of_lt_mul (2 : Fin 4).isLt⟩
          ⟨(2 : Fin 4).val % 2, Nat.mod_lt _ (by decide)⟩ = M 1 0 := rfl
      rw [h10, hM0, digit_zero, Nat.zero_testBit]; rfl
    · rw [decide_eq_false hM0]
      by_contra htrue
      have htr : ws.all (fun w => !(s0 w)) = true := Bool.eq_true_of_not_eq_false (by simpa using htrue)
      rw [List.all_eq_true] at htr
      apply hM0
      rw [fq_eq_zero_iff_digits_zero]
      intro j hj
      refine eq_zero_of_testBit_lt (W := D.digitW) ?_ fun d hd => ?_
      · have h2p := two_mul_p_lt_pow_L D
        have hp_lt : D.digit (M 1 0) j < D.p := digit_lt_p D _ j
        have hlt_pow : D.p ≤ 2 ^ D.digitW := by
          rw [digitW_eq_bits_length]
          have h1 := natBits_length_le_iff.mp (le_refl (D.p - 1).bits.length)
          have hp1 : 1 ≤ D.p := D.hp.pos
          omega
        omega
      · have hmem : 2 * D.r * D.digitW + j * D.digitW + d ∈ ws :=
          (allZeroWiresFuel_mem_iff hNd).mpr ⟨j, hj, d, hd, rfl⟩
        have hbit := htr _ hmem
        have heq : 2 * D.r * D.digitW + j * D.digitW + d = ((2 : Fin 4).val * D.r + j) * D.digitW + d := by
          change 2 * D.r * D.digitW + j * D.digitW + d = (2 * D.r + j) * D.digitW + d; ring
        rw [heq, hs0_in 2 j hj d hd] at hbit
        have h10 : M ⟨(2 : Fin 4).val / 2, Nat.div_lt_of_lt_mul (2 : Fin 4).isLt⟩
            ⟨(2 : Fin 4).val % 2, Nat.mod_lt _ (by decide)⟩ = M 1 0 := rfl
        rw [h10] at hbit
        simpa using hbit
  obtain ⟨s2, hs2_def⟩ : ∃ s2, evalOps [opX outStart] s1 = s2 := ⟨_, rfl⟩
  have hs2 : ∀ k, s2 k = if k = outStart then decide (M 1 0 ≠ 0) else s1 k := fun k => by
    rw [← hs2_def, evalOps_cons, evalOps_nil]
    simp only [evalOp, opX, ↓reduceIte, Function.update_apply]
    by_cases hk : k = outStart
    · subst hk; simp [hc1_flag]
    · simp [hk]
  have ht0_ge : (0 + 1) * D.r * D.digitW ≤ t0 := by rw [zero_add, one_mul]; dsimp [t0]; omega
  have ht1_ge : (1 + 1) * D.r * D.digitW ≤ t1 := by rw [show (1 + 1) * D.r * D.digitW = 2 * (D.r * D.digitW) by ring]; dsimp [t1]; omega
  have ht2_ge : (2 + 1) * D.r * D.digitW ≤ t2 := by rw [show (2 + 1) * D.r * D.digitW = 3 * (D.r * D.digitW) by ring]; dsimp [t2]; omega
  have ht3_ge : (3 + 1) * D.r * D.digitW ≤ t3 := by rw [show (3 + 1) * D.r * D.digitW = 4 * (D.r * D.digitW) by ring]; dsimp [t3]; omega
  have ht0_lt : t0 + D.r * D.labW ≤ t1 := by dsimp [t0, t1]; omega
  have ht1_lt : t1 + D.r * D.labW ≤ t2 := by dsimp [t1, t2]; omega
  have ht2_lt : t2 + D.r * D.labW ≤ t3 := by dsimp [t2, t3]; omega
  have ht3_lt : t3 + D.r * D.labW ≤ outStart + outW := by dsimp [t3]; omega
  obtain ⟨s3, hs3_def⟩ : ∃ s3, evalOps (copyInRegOps (List.range N) 0 D.r D.digitW t0 D.labW) s2 = s3 := ⟨_, rfl⟩
  have hc3 := copyInRegOps_eval (e := 0) (dst := t0) (L := D.labW) hNd hdL ht0_ge s2
  rw [hs3_def] at hc3
  obtain ⟨s4, hs4_def⟩ : ∃ s4, evalOps (copyInRegOps (List.range N) 1 D.r D.digitW t1 D.labW) s3 = s4 := ⟨_, rfl⟩
  have hc4 := copyInRegOps_eval (e := 1) (dst := t1) (L := D.labW) hNd hdL ht1_ge s3
  rw [hs4_def] at hc4
  obtain ⟨s5, hs5_def⟩ : ∃ s5, evalOps (copyInRegOps (List.range N) 2 D.r D.digitW t2 D.labW) s4 = s5 := ⟨_, rfl⟩
  have hc5 := copyInRegOps_eval (e := 2) (dst := t2) (L := D.labW) hNd hdL ht2_ge s4
  rw [hs5_def] at hc5
  obtain ⟨s6, hs6_def⟩ : ∃ s6, evalOps (copyInRegOps (List.range N) 3 D.r D.digitW t3 D.labW) s5 = s6 := ⟨_, rfl⟩
  have hc6 := copyInRegOps_eval (e := 3) (dst := t3) (L := D.labW) hNd hdL ht3_ge s5
  rw [hs6_def] at hc6
  have hs6_in_eq : ∀ k < 4 * D.r * D.digitW, s6 k = s0 k := fun k hk => by
    rw [hc6.1 _ (by omega), hc5.1 _ (by omega), hc4.1 _ (by omega), hc3.1 _ (by omega),
      hs2, if_neg (by omega), hc1.1 _ (by omega)]
  have hs6_t0 : ∀ j < D.r, ∀ i < D.labW, s6 (t0 + j * D.labW + i) =
      if i < D.digitW then (D.digit (M 0 0) j).testBit i else false := fun j hj i hi => by
    have hjL : j * D.labW + i < D.r * D.labW := by
      calc j * D.labW + i < j * D.labW + D.labW := by omega
        _ = (j + 1) * D.labW := by ring
        _ ≤ D.r * D.labW := Nat.mul_le_mul_right _ hj
    rw [hc6.1 _ (by omega), hc5.1 _ (by omega), hc4.1 _ (by omega), hc3.2 j hj i hi]
    have h0z : s2 (t0 + j * D.labW + i) = false := by
      rw [hs2, if_neg (by omega), hc1.1 _ (by omega), hs0_zero _ (by omega)]
    rw [h0z, Bool.false_xor]
    split_ifs with hid
    · have hjd : j * D.digitW + i < D.r * D.digitW := by
        calc j * D.digitW + i < j * D.digitW + D.digitW := by omega
          _ = (j + 1) * D.digitW := by ring
          _ ≤ D.r * D.digitW := Nat.mul_le_mul_right _ hj
      have heq0 : (0 * D.r + j) * D.digitW + i = j * D.digitW + i := by ring
      rw [hs2, if_neg (by rw [heq0]; omega), hc1.1 _ (by rw [heq0]; omega)]
      have heq : (0 * D.r + j) * D.digitW + i = ((0 : Fin 4).val * D.r + j) * D.digitW + i := rfl
      rw [heq, hs0_in 0 j hj i hid]; rfl
    · rfl
  have hs6_t1 : ∀ j < D.r, ∀ i < D.labW, s6 (t1 + j * D.labW + i) =
      if i < D.digitW then (D.digit (M 0 1) j).testBit i else false := fun j hj i hi => by
    have hjL : j * D.labW + i < D.r * D.labW := by
      calc j * D.labW + i < j * D.labW + D.labW := by omega
        _ = (j + 1) * D.labW := by ring
        _ ≤ D.r * D.labW := Nat.mul_le_mul_right _ hj
    rw [hc6.1 _ (by omega), hc5.1 _ (by omega), hc4.2 j hj i hi]
    have h0z : s3 (t1 + j * D.labW + i) = false := by
      rw [hc3.1 _ (by omega), hs2, if_neg (by omega), hc1.1 _ (by omega), hs0_zero _ (by omega)]
    rw [h0z, Bool.false_xor]
    split_ifs with hid
    · have hjd : j * D.digitW + i < D.r * D.digitW := by
        calc j * D.digitW + i < j * D.digitW + D.digitW := by omega
          _ = (j + 1) * D.digitW := by ring
          _ ≤ D.r * D.digitW := Nat.mul_le_mul_right _ hj
      have heq0 : (1 * D.r + j) * D.digitW + i = D.r * D.digitW + (j * D.digitW + i) := by ring
      rw [hc3.1 _ (by rw [heq0]; omega), hs2, if_neg (by rw [heq0]; omega), hc1.1 _ (by rw [heq0]; omega)]
      have heq : (1 * D.r + j) * D.digitW + i = ((1 : Fin 4).val * D.r + j) * D.digitW + i := rfl
      rw [heq, hs0_in 1 j hj i hid]; rfl
    · rfl
  have hs6_t2 : ∀ j < D.r, ∀ i < D.labW, s6 (t2 + j * D.labW + i) =
      if i < D.digitW then (D.digit (M 1 0) j).testBit i else false := fun j hj i hi => by
    have hjL : j * D.labW + i < D.r * D.labW := by
      calc j * D.labW + i < j * D.labW + D.labW := by omega
        _ = (j + 1) * D.labW := by ring
        _ ≤ D.r * D.labW := Nat.mul_le_mul_right _ hj
    rw [hc6.1 _ (by omega), hc5.2 j hj i hi]
    have h0z : s4 (t2 + j * D.labW + i) = false := by
      rw [hc4.1 _ (by omega), hc3.1 _ (by omega), hs2, if_neg (by omega), hc1.1 _ (by omega), hs0_zero _ (by omega)]
    rw [h0z, Bool.false_xor]
    split_ifs with hid
    · have hjd : j * D.digitW + i < D.r * D.digitW := by
        calc j * D.digitW + i < j * D.digitW + D.digitW := by omega
          _ = (j + 1) * D.digitW := by ring
          _ ≤ D.r * D.digitW := Nat.mul_le_mul_right _ hj
      have heq0 : (2 * D.r + j) * D.digitW + i = 2 * (D.r * D.digitW) + (j * D.digitW + i) := by ring
      rw [hc4.1 _ (by rw [heq0]; omega), hc3.1 _ (by rw [heq0]; omega), hs2, if_neg (by rw [heq0]; omega), hc1.1 _ (by rw [heq0]; omega)]
      have heq : (2 * D.r + j) * D.digitW + i = ((2 : Fin 4).val * D.r + j) * D.digitW + i := rfl
      rw [heq, hs0_in 2 j hj i hid]; rfl
    · rfl
  have hs6_t3 : ∀ j < D.r, ∀ i < D.labW, s6 (t3 + j * D.labW + i) =
      if i < D.digitW then (D.digit (M 1 1) j).testBit i else false := fun j hj i hi => by
    have hjL : j * D.labW + i < D.r * D.labW := by
      calc j * D.labW + i < j * D.labW + D.labW := by omega
        _ = (j + 1) * D.labW := by ring
        _ ≤ D.r * D.labW := Nat.mul_le_mul_right _ hj
    rw [hc6.2 j hj i hi]
    have h0z : s5 (t3 + j * D.labW + i) = false := by
      rw [hc5.1 _ (by omega), hc4.1 _ (by omega), hc3.1 _ (by omega), hs2, if_neg (by omega), hc1.1 _ (by omega), hs0_zero _ (by omega)]
    rw [h0z, Bool.false_xor]
    split_ifs with hid
    · have hjd : j * D.digitW + i < D.r * D.digitW := by
        calc j * D.digitW + i < j * D.digitW + D.digitW := by omega
          _ = (j + 1) * D.digitW := by ring
          _ ≤ D.r * D.digitW := Nat.mul_le_mul_right _ hj
      have heq0 : (3 * D.r + j) * D.digitW + i = 3 * (D.r * D.digitW) + (j * D.digitW + i) := by ring
      rw [hc5.1 _ (by rw [heq0]; omega), hc4.1 _ (by rw [heq0]; omega), hc3.1 _ (by rw [heq0]; omega), hs2, if_neg (by rw [heq0]; omega), hc1.1 _ (by rw [heq0]; omega)]
      have heq : (3 * D.r + j) * D.digitW + i = ((3 : Fin 4).val * D.r + j) * D.digitW + i := rfl
      rw [heq, hs0_in 3 j hj i hid]; rfl
    · rfl
  obtain ⟨s7, hs7_def⟩ : ∃ s7, evalOps (copyOutInRegOps (List.range N) 0 D.r D.digitW t0 D.labW) s6 = s7 := ⟨_, rfl⟩
  have hc7 := copyOutInRegOps_eval (e := 0) (src := t0) (L := D.labW) hNd hdL ht0_ge s6
  rw [hs7_def] at hc7
  obtain ⟨s8, hs8_def⟩ : ∃ s8, evalOps (copyOutInRegOps (List.range N) 1 D.r D.digitW t1 D.labW) s7 = s8 := ⟨_, rfl⟩
  have hc8 := copyOutInRegOps_eval (e := 1) (src := t1) (L := D.labW) hNd hdL ht1_ge s7
  rw [hs8_def] at hc8
  obtain ⟨s9, hs9_def⟩ : ∃ s9, evalOps (copyOutInRegOps (List.range N) 2 D.r D.digitW t2 D.labW) s8 = s9 := ⟨_, rfl⟩
  have hc9 := copyOutInRegOps_eval (e := 2) (src := t2) (L := D.labW) hNd hdL ht2_ge s8
  rw [hs9_def] at hc9
  obtain ⟨s10, hs10_def⟩ : ∃ s10, evalOps (copyOutInRegOps (List.range N) 3 D.r D.digitW t3 D.labW) s9 = s10 := ⟨_, rfl⟩
  have hc10 := copyOutInRegOps_eval (e := 3) (src := t3) (L := D.labW) hNd hdL ht3_ge s9
  rw [hs10_def] at hc10
  simp only [Nat.mul_assoc] at hc7 hc8 hc9 hc10
  have hs10_out : ∀ k, 4 * D.r * D.digitW ≤ k → s10 k = s6 k := fun k hk => by
    rw [h4rd] at hk
    rw [hc10.1 _ (by omega), hc9.1 _ (by omega), hc8.1 _ (by omega), hc7.1 _ (by omega)]
  have hs10_in_zero : ∀ k < 4 * D.r * D.digitW, s10 k = false := fun k hk => by
    let reg := k / (D.r * D.digitW)
    let rem := k % (D.r * D.digitW)
    let j := rem / D.digitW
    let d := rem % D.digitW
    have hrd_pos : 0 < D.r * D.digitW := Nat.mul_pos D.hr hd_pos
    have hk_4 : k < 4 * (D.r * D.digitW) := by omega
    have hreg : reg < 4 := Nat.div_lt_of_lt_mul (show k < (D.r * D.digitW) * 4 by omega)
    have hrem : rem < D.r * D.digitW := Nat.mod_lt k hrd_pos
    have hj : j < D.r := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm] at hrem; exact hrem)
    have hd : d < D.digitW := Nat.mod_lt rem hd_pos
    have hdm1 : reg * (D.r * D.digitW) + rem = k := by
      have := Nat.div_add_mod k (D.r * D.digitW); rw [Nat.mul_comm] at this; exact this
    have hdm2 : j * D.digitW + d = rem := by
      have := Nat.div_add_mod rem D.digitW; rw [Nat.mul_comm] at this; exact this
    have hk_eq : k = (reg * D.r + j) * D.digitW + d := by
      have : (reg * D.r + j) * D.digitW + d = reg * (D.r * D.digitW) + (j * D.digitW + d) := by ring
      omega
    have hk_in : reg * (D.r * D.digitW) ≤ k ∧ k < (reg + 1) * (D.r * D.digitW) := by
      have h1 : j * D.digitW + d < D.r * D.digitW := by
        calc j * D.digitW + d < j * D.digitW + D.digitW := by omega
          _ = (j + 1) * D.digitW := by ring
          _ ≤ D.r * D.digitW := Nat.mul_le_mul_right _ hj
      have h_mul1 : (reg + 1) * (D.r * D.digitW) = reg * (D.r * D.digitW) + D.r * D.digitW := by ring
      omega
    have hreg_cases : reg = 0 ∨ reg = 1 ∨ reg = 2 ∨ reg = 3 := by
      revert hreg; generalize reg = reg'; intro hreg'; omega
    rcases hreg_cases with hreg_eq | hreg_eq | hreg_eq | hreg_eq
    · rw [hreg_eq] at hk_eq hk_in
      rw [hc10.1 _ (by omega), hc9.1 _ (by omega), hc8.1 _ (by omega), hk_eq, hc7.2 j hj d hd,
        hs6_t0 j hj d (lt_of_lt_of_le hd hdL), if_pos hd, ← hk_eq, hs6_in_eq k hk, hk_eq]
      have heq : (0 * D.r + j) * D.digitW + d = ((0 : Fin 4).val * D.r + j) * D.digitW + d := rfl
      rw [heq, hs0_in 0 j hj d hd]; exact Bool.xor_self _
    · rw [hreg_eq] at hk_eq hk_in
      rw [hc10.1 _ (by omega), hc9.1 _ (by omega), hk_eq, hc8.2 j hj d hd,
        hc7.1 _ (by omega), hc7.1 _ (by omega), hs6_t1 j hj d (lt_of_lt_of_le hd hdL), if_pos hd,
        ← hk_eq, hs6_in_eq k hk, hk_eq]
      have heq : (1 * D.r + j) * D.digitW + d = ((1 : Fin 4).val * D.r + j) * D.digitW + d := rfl
      rw [heq, hs0_in 1 j hj d hd]; exact Bool.xor_self _
    · rw [hreg_eq] at hk_eq hk_in
      rw [hc10.1 _ (by omega), hk_eq, hc9.2 j hj d hd,
        hc8.1 _ (by omega), hc7.1 _ (by omega), hc8.1 _ (by omega), hc7.1 _ (by omega),
        hs6_t2 j hj d (lt_of_lt_of_le hd hdL), if_pos hd, ← hk_eq, hs6_in_eq k hk, hk_eq]
      have heq : (2 * D.r + j) * D.digitW + d = ((2 : Fin 4).val * D.r + j) * D.digitW + d := rfl
      rw [heq, hs0_in 2 j hj d hd]; exact Bool.xor_self _
    · rw [hreg_eq] at hk_eq hk_in
      rw [hk_eq, hc10.2 j hj d hd,
        hc9.1 _ (by omega), hc8.1 _ (by omega), hc7.1 _ (by omega),
        hc9.1 _ (by omega), hc8.1 _ (by omega), hc7.1 _ (by omega),
        hs6_t3 j hj d (lt_of_lt_of_le hd hdL), if_pos hd, ← hk_eq, hs6_in_eq k hk, hk_eq]
      have heq : (3 * D.r + j) * D.digitW + d = ((3 : Fin 4).val * D.r + j) * D.digitW + d := rfl
      rw [heq, hs0_in 3 j hj d hd]; exact Bool.xor_self _
  have hs10_low_zero : ∀ k < outStart, s10 k = false := fun k hk => by
    by_cases h4 : k < 4 * D.r * D.digitW
    · exact hs10_in_zero k h4
    · rw [hs10_out k (by omega), hc6.1 _ (by omega), hc5.1 _ (by omega), hc4.1 _ (by omega),
        hc3.1 _ (by omega), hs2, if_neg (by omega), hc1.1 _ (by omega), hs0_zero k (by omega)]
  have hs10_high_zero : ∀ k, outStart + outW ≤ k → s10 k = false := fun k hk => by
    rw [hs10_out k (by omega), hc6.1 _ (by omega), hc5.1 _ (by omega), hc4.1 _ (by omega),
      hc3.1 _ (by omega), hs2, if_neg (by omega), hc1.1 _ (by omega), hs0_zero k (by omega)]
  have hs10_tag : ∀ (x : D.Fq) (off : ℕ) (k : ℕ) (hk : k < tagW),
      (∀ j < D.r, ∀ i < D.labW, s10 (off + D.labW + j * D.labW + i) =
        if i < D.digitW then (D.digit x j).testBit i else false) →
      (∀ i < D.labW, s10 (off + i) = false) →
      s10 (off + k) = D.tagCode (.inl x) ⟨k, hk⟩ := by
    intro x off k hk hbody hhead
    rw [tagCode_inl_bit D x k hk]
    by_cases hkl : k < D.labW
    · rw [if_pos hkl]; exact hhead k hkl
    · rw [if_neg hkl]
      have hlab_pos : 0 < D.labW := lt_of_lt_of_le hd_pos hdL
      let j := k / D.labW - 1
      let i := k % D.labW
      have hj1 : 1 ≤ k / D.labW := Nat.div_pos (by omega) hlab_pos
      have hj_r : j < D.r := by
        have hlt : k / D.labW < D.r + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk)
        dsimp [j]; omega
      have hi_l : i < D.labW := Nat.mod_lt k hlab_pos
      have hk_eq : k = D.labW + j * D.labW + i := by
        have hdm := Nat.div_add_mod k D.labW; rw [Nat.mul_comm D.labW _] at hdm
        have : (k / D.labW) * D.labW = D.labW + j * D.labW := by
          rw [show k / D.labW = j + 1 by dsimp [j]; omega]; ring
        omega
      rw [show off + k = off + D.labW + j * D.labW + i by omega, hbody j hj_r i hi_l]
      split_ifs with hid
      · rfl
      · exact (digit_testBit_of_ge D x j i (by omega)).symm
  have hs10_out_eq : ∀ (k : ℕ) (hk : k < outW), s10 (outStart + k) = outCode res ⟨k, by dsimp [outW, inToTagOutW] at hk; omega⟩ := fun k hk => by
    dsimp only [outCode, boolAppCode, appendCode]
    by_cases hk0 : k = 0
    · subst hk0
      rw [finAppend_left_lt _ _ (by omega) (by dsimp [outW] at hk; omega), add_zero, hs10_out _ (by omega),
        hc6.1 _ (by omega), hc5.1 _ (by omega), hc4.1 _ (by omega), hc3.1 _ (by omega),
        hs2, if_pos rfl]
    · rw [finAppend_right_ge _ _ (by omega) (by dsimp [outW] at hk; omega)]
      have hk4 : k - 1 < tagW + (tagW + (tagW + tagW)) := by dsimp [outW] at hk; omega
      by_cases hk1 : k - 1 < tagW
      · rw [finAppend_left_lt _ _ hk1 hk4]
        rw [show outStart + k = (outStart + 1) + (k - 1) by omega]
        exact hs10_tag (M 0 0) (outStart + 1) (k - 1) hk1
          (fun j hj i hi => by
            have hjL : j * D.labW + i < D.r * D.labW := by
              calc j * D.labW + i < j * D.labW + D.labW := by omega
                _ = (j + 1) * D.labW := by ring
                _ ≤ D.r * D.labW := Nat.mul_le_mul_right _ hj
            rw [show outStart + 1 + D.labW + j * D.labW + i = t0 + j * D.labW + i by rfl,
              hs10_out _ (by omega), hs6_t0 j hj i hi])
          (fun i hi => by
            rw [hs10_out _ (by omega), hc6.1 _ (by omega), hc5.1 _ (by omega),
              hc4.1 _ (by omega), hc3.1 _ (by omega), hs2, if_neg (by omega),
              hc1.1 _ (by omega), hs0_zero _ (by omega)])
      · by_cases hk2 : k - 1 - tagW < tagW
        · rw [finAppend_right_ge _ _ (by omega) hk4, finAppend_left_lt _ _ hk2 (by omega)]
          rw [show outStart + k = (outStart + 1 + tagW) + (k - 1 - tagW) by omega]
          exact hs10_tag (M 0 1) (outStart + 1 + tagW) (k - 1 - tagW) hk2
            (fun j hj i hi => by
              have hjL : j * D.labW + i < D.r * D.labW := by
                calc j * D.labW + i < j * D.labW + D.labW := by omega
                  _ = (j + 1) * D.labW := by ring
                  _ ≤ D.r * D.labW := Nat.mul_le_mul_right _ hj
              rw [show outStart + 1 + tagW + D.labW + j * D.labW + i = t1 + j * D.labW + i by rfl,
                hs10_out _ (by omega), hs6_t1 j hj i hi])
            (fun i hi => by
              rw [hs10_out _ (by omega), hc6.1 _ (by omega), hc5.1 _ (by omega),
                hc4.1 _ (by omega), hc3.1 _ (by omega), hs2, if_neg (by omega),
                hc1.1 _ (by omega), hs0_zero _ (by omega)])
        · by_cases hk3 : k - 1 - tagW - tagW < tagW
          · rw [finAppend_right_ge _ _ (by omega) hk4, finAppend_right_ge _ _ (by omega) (by omega),
              finAppend_left_lt _ _ hk3 (by omega)]
            rw [show outStart + k = (outStart + 1 + 2 * tagW) + (k - 1 - tagW - tagW) by omega]
            exact hs10_tag (M 1 0) (outStart + 1 + 2 * tagW) (k - 1 - tagW - tagW) hk3
              (fun j hj i hi => by
                have hjL : j * D.labW + i < D.r * D.labW := by
                  calc j * D.labW + i < j * D.labW + D.labW := by omega
                    _ = (j + 1) * D.labW := by ring
                    _ ≤ D.r * D.labW := Nat.mul_le_mul_right _ hj
                rw [show outStart + 1 + 2 * tagW + D.labW + j * D.labW + i = t2 + j * D.labW + i by rfl,
                  hs10_out _ (by omega), hs6_t2 j hj i hi])
              (fun i hi => by
                rw [hs10_out _ (by omega), hc6.1 _ (by omega), hc5.1 _ (by omega),
                  hc4.1 _ (by omega), hc3.1 _ (by omega), hs2, if_neg (by omega),
                  hc1.1 _ (by omega), hs0_zero _ (by omega)])
          · have hk4' : k - 1 - tagW - tagW - tagW < tagW := by omega
            rw [finAppend_right_ge _ _ (by omega) hk4, finAppend_right_ge _ _ (by omega) (by omega),
              finAppend_right_ge _ _ (by omega) (by omega)]
            rw [show outStart + k = (outStart + 1 + 3 * tagW) + (k - 1 - tagW - tagW - tagW) by omega]
            exact hs10_tag (M 1 1) (outStart + 1 + 3 * tagW) (k - 1 - tagW - tagW - tagW) hk4'
              (fun j hj i hi => by
                have hjL : j * D.labW + i < D.r * D.labW := by
                  calc j * D.labW + i < j * D.labW + D.labW := by omega
                    _ = (j + 1) * D.labW := by ring
                    _ ≤ D.r * D.labW := Nat.mul_le_mul_right _ hj
                rw [show outStart + 1 + 3 * tagW + D.labW + j * D.labW + i = t3 + j * D.labW + i by rfl,
                  hs10_out _ (by omega), hs6_t3 j hj i hi])
              (fun i hi => by
                rw [hs10_out _ (by omega), hc6.1 _ (by omega), hc5.1 _ (by omega),
                  hc4.1 _ (by omega), hc3.1 _ (by omega), hs2, if_neg (by omega),
                  hc1.1 _ (by omega), hs0_zero _ (by omega)])
  obtain ⟨s11, hs11_def⟩ : ∃ s11, evalOps (swapRangeOps (List.range N) 0 outStart outW) s10 = s11 := ⟨_, rfl⟩
  have hc11 := swapRangeOps_eval hOutN (Or.inl (by change 0 + outW ≤ outStart; omega)) s10
  rw [hs11_def] at hc11
  have hev : evalOps ops s0 = s11 := by
    dsimp only [ops, inToTagOps]; simp only [evalOps_append]
    rw [hs1_def, hs2_def, hs3_def, hs4_def, hs5_def, hs6_def, hs7_def, hs8_def, hs9_def, hs10_def, hs11_def]
  change ofInf (evalOps ops s0) = padTo W (outCode res)
  rw [hev]
  funext ⟨k, hkW⟩
  dsimp [ofInf, padTo]
  rw [hc11 k]
  by_cases hko : k < outW
  · rw [if_pos ⟨Nat.zero_le k, by omega⟩, Nat.sub_zero, dif_pos (by dsimp [outW] at hko; omega)]
    exact hs10_out_eq k hko
  · rw [if_neg (by omega), dif_neg (by dsimp [outW] at hko; omega)]
    by_cases hko2 : outStart ≤ k ∧ k < outStart + outW
    · rw [if_pos hko2, zero_add]; exact hs10_low_zero (k - outStart) (by omega)
    · rw [if_neg hko2]
      by_cases hks : k < outStart
      · exact hs10_low_zero k hks
      · exact hs10_high_zero k (by omega)

lemma inToTagOps_length_le {N r dW labW : ℕ} (hN : max (inToTagOutW r labW) (max r dW) ≤ N) :
    (inToTagOps (List.range N) r dW labW).length ≤ 12 * (r * dW) + 3 * inToTagOutW r labW + 2 := by
  have hOutN : inToTagOutW r labW ≤ N := le_trans (le_max_left _ _) hN
  have hNd : max r dW ≤ N := le_trans (le_max_right _ _) hN
  have hrN : r ≤ N := le_trans (le_max_left _ _) hNd
  have hdN : dW ≤ N := le_trans (le_max_right _ _) hNd
  have hlen_ws : (allZeroWiresFuel (List.range N) (2 * r * dW) r dW dW).length = r * dW :=
    allZeroWiresFuel_length hNd
  have h1 := allZeroFlagOps_length (allZeroWiresFuel (List.range N) (2 * r * dW) r dW dW)
    (inToTagOutStart r dW labW + inToTagOutW r labW) (inToTagOutStart r dW labW)
  have hci : ∀ e dst, (copyInRegOps (List.range N) e r dW dst labW).length = r * dW := fun e dst => by
    simp [copyInRegOps, cnotCopyOps, rangeFuel_eq_range hrN, rangeFuel_eq_range hdN, List.length_flatMap, list_sum_map_const]
  have hco : ∀ e src, (copyOutInRegOps (List.range N) e r dW src labW).length = r * dW := fun e src => by
    simp [copyOutInRegOps, cnotCopyOps, rangeFuel_eq_range hrN, rangeFuel_eq_range hdN, List.length_flatMap, list_sum_map_const]
  have hsw : (swapRangeOps (List.range N) 0 (inToTagOutStart r dW labW) (inToTagOutW r labW)).length =
      3 * inToTagOutW r labW := by
    simp [swapRangeOps, rangeFuel_eq_range hOutN, List.length_flatMap, list_sum_map_const, Nat.mul_comm]
  dsimp only [inToTagOps]; simp only [List.length_append, List.length_singleton]
  rw [hci, hci, hci, hci, hco, hco, hco, hco, hsw]
  rw [hlen_ws] at h1
  omega

lemma inToTag_uniform_sol :
    UniformlyImplementsOn (fun _ => True)
      (fun D => D.inCode)
      (fun D => boolAppCode (fun p : D.Fq × (D.Fq × (D.Fq × D.Fq)) =>
        appendCode (fun a : D.Fq => D.tagCode (.inl a))
          (appendCode (fun b : D.Fq => D.tagCode (.inl b))
            (appendCode (fun c : D.Fq => D.tagCode (.inl c)) (fun d : D.Fq => D.tagCode (.inl d)))) p))
      (fun D => Matrix.of fun (y : Bool × (D.Fq × (D.Fq × (D.Fq × D.Fq)))) (g : D.G) =>
        if y = (decide ((g : Matrix (Fin 2) (Fin 2) D.Fq) 1 0 ≠ 0),
            ((g : Matrix (Fin 2) (Fin 2) D.Fq) 0 0,
              ((g : Matrix (Fin 2) (Fin 2) D.Fq) 0 1,
                ((g : Matrix (Fin 2) (Fin 2) D.Fq) 1 0, (g : Matrix (Fin 2) (Fin 2) D.Fq) 1 1))))
        then 1 else 0) := by
  let F0 : FieldData → ℕ → ℕ := fun D k => (fuelVec (D.encData ++ encNat k)).length
  let W0 : FieldData → ℕ := fun D => inToTagTotalW D.r D.digitW D.labW
  let ops0 : FieldData → ℕ → List Op := fun D k => inToTagOps (List.range (F0 D k)) D.r D.digitW D.labW
  let C0 : ∀ (D : FieldData) (k : ℕ), List (Instr (W0 D)) := fun D k => compileOps (W0 D) (ops0 D k)
  refine ⟨fun D _ => W0 D, C0, inToTagBuilder, 10, polyTime_of_automatic_str poly_inToTagBuilder,
    fun D _ k => ?_, fun D _ k => ?_, fun D _ k => ?_⟩
  · let F := F0 D k
    let Mlen := (D.encData ++ encNat k).length + 2
    have hF' : F = 262144 * Mlen ^ 8 := fuelVec_length _
    have h4 : 4 ≤ F := by
      have : 1 ≤ Mlen ^ 8 := Nat.one_le_pow 8 Mlen (by dsimp [Mlen]; omega)
      rw [hF']; omega
    have h_enc_M : D.encData.length + 2 ≤ Mlen := by dsimp [Mlen]; simp
    have hrN : D.r ≤ Mlen := le_trans (encData_length_ge_r D) (by omega)
    have hdN : D.digitW ≤ Mlen := le_trans (digitW_le_encData D) (by omega)
    have hlabM : D.labW ≤ 2 * Mlen ^ 2 := by
      have h1 := labW_le_two_encData_sq D
      have h2 : D.encData.length ^ 2 ≤ Mlen ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hr1 : D.r + 1 ≤ Mlen + 1 := by omega
    have hr1_M : D.r + 1 ≤ Mlen + Mlen := by dsimp [Mlen] at *; omega
    have htagM : (D.r + 1) * D.labW ≤ 4 * Mlen ^ 3 := by
      calc (D.r + 1) * D.labW ≤ (2 * Mlen) * (2 * Mlen ^ 2) := Nat.mul_le_mul (by omega) hlabM
        _ = 4 * Mlen ^ 3 := by ring
    have houtM : inToTagOutW D.r D.labW ≤ 16 * Mlen ^ 3 + 1 := by
      dsimp [inToTagOutW]; omega
    have hinM : inToTagInW D.r D.digitW ≤ 4 * Mlen ^ 2 := by
      have : D.r * D.digitW ≤ Mlen * Mlen := Nat.mul_le_mul hrN hdN
      dsimp [inToTagInW]; nlinarith
    have hpow2 : Mlen ^ 2 ≤ Mlen ^ 8 := Nat.pow_le_pow_right (by dsimp [Mlen]; omega) (by decide)
    have hpow3 : Mlen ^ 3 ≤ Mlen ^ 8 := Nat.pow_le_pow_right (by dsimp [Mlen]; omega) (by decide)
    have hpow1 : Mlen ≤ Mlen ^ 8 := le_trans (Nat.le_self_pow (by decide) Mlen) hpow2
    have h1 : 1 ≤ Mlen ^ 8 := Nat.one_le_pow 8 Mlen (by dsimp [Mlen]; omega)
    have hNmax : max (inToTagOutW D.r D.labW) (max D.r D.digitW) ≤ F := by
      rw [hF']; omega
    have hrd : D.r * D.digitW ≤ Mlen ^ 2 := by
      calc D.r * D.digitW ≤ Mlen * Mlen := Nat.mul_le_mul hrN hdN
        _ = Mlen ^ 2 := by ring
    have houtStart_M : inToTagOutStart D.r D.digitW D.labW ≤ 16 * Mlen ^ 3 + 1 := by
      have hpow23 : Mlen ^ 2 ≤ Mlen ^ 3 := Nat.pow_le_pow_right (by dsimp [Mlen]; omega) (by decide)
      dsimp only [inToTagOutStart, inToTagInW]
      rw [show 4 * D.r * D.digitW = 4 * (D.r * D.digitW) by ring]
      exact max_le (by omega) houtM
    have hW_F : W0 D ≤ F := by
      dsimp [W0, inToTagTotalW]
      rw [hF']; omega
    have hC_F : (C0 D k).length ≤ F := by
      have hc := compileOps_length_le (W0 D) (ops0 D k)
      have hl := inToTagOps_length_le hNmax
      change (C0 D k).length ≤ 24 * (ops0 D k).length at hc
      change (ops0 D k).length ≤ _ at hl
      rw [hF']
      omega
    have hv := inToTagOps_valid D hNmax
    unfold inToTagBuilder; dsimp only [fuelIdx]
    rw [rRaw_encData, dWRaw_encData, labWRaw_encData, encNatFuel_eq hW_F,
      ← compileOps_toRawInstr (ops0 D k) hv, encRawLayerFuel_eq h4 hW_F (C0 D k) hC_F]
  · let F := F0 D k
    let Mlen := (D.encData ++ encNat k).length + 2
    have hF' : F = 262144 * Mlen ^ 8 := fuelVec_length _
    have h_enc_M : D.encData.length + 2 ≤ Mlen := by dsimp [Mlen]; simp
    have hrN : D.r ≤ Mlen := le_trans (encData_length_ge_r D) (by omega)
    have hdN : D.digitW ≤ Mlen := le_trans (digitW_le_encData D) (by omega)
    have hlabM : D.labW ≤ 2 * Mlen ^ 2 := by
      have h1 := labW_le_two_encData_sq D
      have h2 : D.encData.length ^ 2 ≤ Mlen ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have htagM : (D.r + 1) * D.labW ≤ 4 * Mlen ^ 3 := by
      calc (D.r + 1) * D.labW ≤ (2 * Mlen) * (2 * Mlen ^ 2) := Nat.mul_le_mul (by dsimp [Mlen] at *; omega) hlabM
        _ = 4 * Mlen ^ 3 := by ring
    have houtM : inToTagOutW D.r D.labW ≤ 16 * Mlen ^ 3 + 1 := by dsimp [inToTagOutW]; omega
    have hpow3 : Mlen ^ 3 ≤ Mlen ^ 8 := Nat.pow_le_pow_right (by dsimp [Mlen]; omega) (by decide)
    have hpow1 : Mlen ≤ Mlen ^ 8 := le_trans (Nat.le_self_pow (by decide) Mlen) hpow3
    have h1 : 1 ≤ Mlen ^ 8 := Nat.one_le_pow 8 Mlen (by dsimp [Mlen]; omega)
    have hNmax : max (inToTagOutW D.r D.labW) (max D.r D.digitW) ≤ F := by rw [hF']; omega
    let B := Nat.log 2 D.q + k + 2
    have hB : 2 ≤ B := by omega
    have hrB : D.r ≤ B := by
      have hp2 : 2 ≤ D.p := D.hp.two_le
      have hpow : 2 ^ D.r ≤ D.q := Nat.pow_le_pow_left hp2 D.r
      have hq0 : D.q ≠ 0 := by have := D.one_lt_q; omega
      have hr_log : D.r ≤ Nat.log 2 D.q := by rw [← Nat.log2_eq_log_two]; exact (Nat.le_log2 hq0).mpr hpow
      omega
    have hdWB : D.digitW ≤ B := by
      have hpq : D.p ≤ D.q := by change D.p ≤ D.p ^ D.r; exact Nat.le_self_pow D.hr.ne' D.p
      have hclog : D.digitW ≤ Nat.clog 2 D.q := Nat.clog_mono_right 2 hpq
      have hq_lt : D.q < 2 ^ (Nat.log 2 D.q + 1) := Nat.lt_pow_succ_log_self (by decide) D.q
      have hq_clog : Nat.clog 2 D.q ≤ Nat.log 2 D.q + 1 := (Nat.clog_le_iff_le_pow (by decide)).mpr (le_of_lt hq_lt)
      omega
    have hlabB : D.labW ≤ 2 * B := by
      have hq_lt : D.q < 2 ^ (Nat.log 2 D.q + 1) := Nat.lt_pow_succ_log_self (by decide) D.q
      have hq2 : D.q ^ 2 < 2 ^ (2 * Nat.log 2 D.q + 2) := by
        calc D.q ^ 2 = D.q * D.q := sq D.q
          _ < 2 ^ (Nat.log 2 D.q + 1) * 2 ^ (Nat.log 2 D.q + 1) := Nat.mul_lt_mul_of_lt_of_lt hq_lt hq_lt
          _ = 2 ^ (2 * Nat.log 2 D.q + 2) := by rw [← Nat.pow_add]; ring_nf
      have hclog : D.labW ≤ 2 * Nat.log 2 D.q + 2 := (Nat.clog_le_iff_le_pow (by decide)).mpr (le_of_lt hq2)
      omega
    have htagB : (D.r + 1) * D.labW ≤ 4 * B ^ 2 := by
      calc (D.r + 1) * D.labW ≤ (2 * B) * (2 * B) := Nat.mul_le_mul (by dsimp [B] at *; omega) hlabB
        _ = 4 * B ^ 2 := by ring
    have hrdB : D.r * D.digitW ≤ B ^ 2 := by
      calc D.r * D.digitW ≤ B * B := Nat.mul_le_mul hrB hdWB
        _ = B ^ 2 := by ring
    have hc := compileOps_length_le (W0 D) (ops0 D k)
    have hl := inToTagOps_length_le hNmax
    change (C0 D k).length ≤ 24 * (ops0 D k).length at hc
    change (ops0 D k).length ≤ _ at hl
    have hB1 : 1 ≤ B ^ 2 := Nat.one_le_pow 2 B (by omega)
    calc (C0 D k).length ≤ 24 * (12 * (D.r * D.digitW) + 3 * inToTagOutW D.r D.labW + 2) := by omega
      _ ≤ 24 * (12 * B ^ 2 + 3 * (1 + 16 * B ^ 2) + 2) := by dsimp [inToTagOutW]; omega
      _ ≤ 24 * (65 * B ^ 2) := by omega
      _ = 1560 * B ^ 2 := by ring
      _ ≤ 10 * B ^ 10 := by
          have h1560 : 1560 ≤ 10 * B ^ 8 := by
            have h1' : 2 ^ 8 ≤ B ^ 8 := Nat.pow_le_pow_left hB 8; norm_num at h1'; omega
          calc 1560 * B ^ 2 ≤ (10 * B ^ 8) * B ^ 2 := Nat.mul_le_mul_right _ h1560
            _ = 10 * B ^ 10 := by ring
  · let F := F0 D k
    let Mlen := (D.encData ++ encNat k).length + 2
    have hF' : F = 262144 * Mlen ^ 8 := fuelVec_length _
    have h_enc_M : D.encData.length + 2 ≤ Mlen := by dsimp [Mlen]; simp
    have hrN : D.r ≤ Mlen := le_trans (encData_length_ge_r D) (by omega)
    have hdN : D.digitW ≤ Mlen := le_trans (digitW_le_encData D) (by omega)
    have hlabM : D.labW ≤ 2 * Mlen ^ 2 := by
      have h1 := labW_le_two_encData_sq D
      have h2 : D.encData.length ^ 2 ≤ Mlen ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have htagM : (D.r + 1) * D.labW ≤ 4 * Mlen ^ 3 := by
      calc (D.r + 1) * D.labW ≤ (2 * Mlen) * (2 * Mlen ^ 2) := Nat.mul_le_mul (by dsimp [Mlen] at *; omega) hlabM
        _ = 4 * Mlen ^ 3 := by ring
    have houtM : inToTagOutW D.r D.labW ≤ 16 * Mlen ^ 3 + 1 := by dsimp [inToTagOutW]; omega
    have hpow3 : Mlen ^ 3 ≤ Mlen ^ 8 := Nat.pow_le_pow_right (by dsimp [Mlen]; omega) (by decide)
    have hpow1 : Mlen ≤ Mlen ^ 8 := le_trans (Nat.le_self_pow (by decide) Mlen) hpow3
    have h1 : 1 ≤ Mlen ^ 8 := Nat.one_le_pow 8 Mlen (by dsimp [Mlen]; omega)
    have hNmax : max (inToTagOutW D.r D.labW) (max D.r D.digitW) ≤ F := by rw [hF']; omega
    refine ⟨?_, ?_, ?_⟩
    · change 4 * D.r * D.digitW ≤ inToTagTotalW D.r D.digitW D.labW
      have h_in_le : inToTagInW D.r D.digitW ≤ inToTagOutStart D.r D.digitW D.labW := le_max_left _ _
      dsimp [inToTagTotalW, inToTagInW] at h_in_le ⊢; omega
    · change 1 + ((D.r + 1) * D.labW + ((D.r + 1) * D.labW + ((D.r + 1) * D.labW + (D.r + 1) * D.labW))) ≤ inToTagTotalW D.r D.digitW D.labW
      have hout_eq : inToTagOutW D.r D.labW = 1 + ((D.r + 1) * D.labW + ((D.r + 1) * D.labW + ((D.r + 1) * D.labW + (D.r + 1) * D.labW))) := by
        dsimp [inToTagOutW]; ring
      dsimp [inToTagTotalW, inToTagOutStart]; omega
    · refine implements_of_act_ket_perm _ _ _ _ ((1 / 2 : ℝ) ^ k) (by positivity) fun g => ?_
      have hv := inToTagOps_valid D hNmax
      rw [circUnitary_compileOps (ops0 D k) hv, act_permMat]
      exact congrArg ket (inToTagOps_eval D hNmax g)

end PolyTimeBuilders

end GL2QFT_InToTag_Aux

open GL2QFT GL2QFT.Circuits GL2QFT.Supplement GL2QFT.Supplement.TotalA
  GL2QFT.Supplement.AGammaGates QAlgorithms QAlgorithms.Complexity

theorem solution :
    UniformlyImplementsOn (fun _ => True)
      (fun D => D.inCode)
      (fun D => boolAppCode (fun p : D.Fq × (D.Fq × (D.Fq × D.Fq)) =>
        appendCode (fun a : D.Fq => D.tagCode (.inl a))
          (appendCode (fun b : D.Fq => D.tagCode (.inl b))
            (appendCode (fun c : D.Fq => D.tagCode (.inl c)) (fun d : D.Fq => D.tagCode (.inl d)))) p))
      (fun D => Matrix.of fun (y : Bool × (D.Fq × (D.Fq × (D.Fq × D.Fq)))) (g : D.G) =>
        if y = (decide ((g : Matrix (Fin 2) (Fin 2) D.Fq) 1 0 ≠ 0),
            ((g : Matrix (Fin 2) (Fin 2) D.Fq) 0 0,
              ((g : Matrix (Fin 2) (Fin 2) D.Fq) 0 1,
                ((g : Matrix (Fin 2) (Fin 2) D.Fq) 1 0, (g : Matrix (Fin 2) (Fin 2) D.Fq) 1 1))))
        then 1 else 0) :=
  GL2QFT_InToTag_Aux.inToTag_uniform_sol
