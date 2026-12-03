-- Prove2me | solution 1 for GL2QFT.Circuits.shorDlog_gcdRecover_circuit
-- status  : ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-12-02T21:51:18.438017+00:00
-- url     : https://prove2.me/submissions/ae2723b4-d91c-4c95-a044-bf02a70181df

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Theorems.hex_5b.hex_3f.Thm_Turing_TM2ComputableInPolyTime_comp_of_polytime
import Theorems.hex_11.hex_97.Thm_QAlgorithms_DeWolf_clocked_tm2_polytime

/-!
# A reversible extended-gcd circuit recovering a discrete logarithm from Fourier samples

Given sample pairs `(u_i, v_i)` with `v_i = u_i d (mod N)` and `gcd(N, u_1, …, u_M) = 1`, the
circuit adds `d` onto an answer word and restores all ancillas.

The recovered value is the function `GR.gcdRec`. A state `(a, b, ha, hb)` keeps two numbers
and two residues with `ha = a d`, `hb = b d (mod N)`. It starts as `(N, 0, 0, 0)`; a sample
is merged in as `(a + b, u, ha + hb, v)`; an Euclid step divides `a` by `b` by `L = W + 1`
compare-and-subtract rounds on shifted copies of `b` and applies the same quotient to the
residues, giving `(b, a − q b, hb, ha − q hb)`. Two steps at least halve the product `a b`, so
after `4 L` steps one of the two numbers is `0` and the other is the gcd; at the end the gcd
is `1` and the residue is `d`.

The circuit runs this computation on a register machine in static single assignment form
(ten instruction kinds, each a short network of X, CNOT and Toffoli gates that writes a fresh
register and restores its scratch wires), copies the final residue onto the answer word, and
runs the machine backwards.

Parts: (1) the reversible gate engine with adders and arithmetic modulo a constant (namespace
`FA`); (2) polynomial-time glue for the supplied printers of `N`, `W`, `M`
(`IntervalPTGlue`); (3) comparison and conditional subtraction of registers (`GR.geOps`,
`GR.csubOps`); (4) the register machine (`GR.ins_step`, `GR.mach_eval`, `GR.mach_valid`,
`GR.mach_wires`, `GR.mach_length`, `GR.poly_machOps`); (5) the Euclid step, its invariants,
termination and `GR.gcdRec_correct`; (6) the program and its run (`GR.gcdProg_run`); (7) the
circuit on bit strings (`GR.gcd_stream`); (8) the printer, the size bounds and the theorem
(`GR.print_spec`, `GR.gcdRecover_main`).

Part (1) is adapted from dmitry, Prove2Me submission b21c5de7-7614-4c40-845e-0dfba8fad98f, and
marozols, submissions 80849078-bad2-4210-b1f7-6725ef84a215
(`GL2QFT.Circuits.bruhatFieldCoordinates_uniform`) and
`GL2QFT.Circuits.fq_powMul_and_exp_uniform`; part (2) is adapted from the accepted proof of
`GL2QFT.Circuits.qftModN_phaseMul_uniform`. Apache-2.0.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

noncomputable section

open Classical

namespace FA

open GL2QFT GL2QFT.Circuits GL2QFT.Supplement GL2QFT.Supplement.TotalA
  GL2QFT.Supplement.AGammaGates QAlgorithms QAlgorithms.Complexity

lemma card_Fq (D : FieldData) : Fintype.card D.Fq = D.q := by
  have hdim : Module.finrank (ZMod D.p) D.Fq = D.r := by
    rw [(AdjoinRoot.powerBasis' D.f_monic).finrank, AdjoinRoot.powerBasis'_dim, D.f_deg]
  have hc := Module.card_eq_pow_finrank (K := ZMod D.p) (V := D.Fq)
  rw [ZMod.card, hdim] at hc
  exact hc

lemma card_Fq_units (D : FieldData) : Fintype.card D.Fqˣ = D.q - 1 := by
  rw [Fintype.card_units, card_Fq]

lemma fq_pow_q_sub_two_eq_inv (D : FieldData) {x : D.Fq} (hx : x ≠ 0) :
    x ^ (D.q - 2) = x⁻¹ := by
  have hq : 2 ≤ D.q := D.one_lt_q
  let u : D.Fqˣ := Units.mk0 x hx
  have hu : u ^ (D.q - 1) = 1 := by
    rw [← card_Fq_units D]
    exact pow_card_eq_one
  have hxpow : x ^ (D.q - 1) = 1 := by
    have := congrArg Units.val hu
    simpa [u, Units.val_pow_eq_pow_val] using this
  have hmul : x ^ (D.q - 2) * x = 1 := by
    calc x ^ (D.q - 2) * x = x ^ (D.q - 2 + 1) := (pow_succ x (D.q - 2)).symm
      _ = x ^ (D.q - 1) := by congr 1; omega
      _ = 1 := hxpow
  exact (inv_eq_of_mul_eq_one_left hmul).symm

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

def initConstOps (fuel : List ℕ) (dst val len : ℕ) : List Op :=
  ((rangeFuel fuel len).filter (fun i => val.bits[i]?.getD false)).map (fun i => opX (dst + i))

def flipRangeOps (fuel : List ℕ) (dst len : ℕ) : List Op :=
  (rangeFuel fuel len).map (fun i => opX (dst + i))

def rippleAddOps (fuel : List ℕ) (a b d c len : ℕ) : List Op :=
  (rangeFuel fuel len).flatMap (fun i =>
    [opCnot (a + i) (d + i), opCnot (b + i) (d + i),
     opCcx (a + i) (b + i) (c + i + 1), opCcx (d + i) (c + i) (c + i + 1),
     opCnot (c + i) (d + i)])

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

lemma initConstOps_valid {W N dst val len : ℕ} (hN : len ≤ N) (h : dst + len ≤ W) :
    ∀ op ∈ initConstOps (List.range N) dst val len, ValidOp W op := by
  intro op hop
  simp only [initConstOps, rangeFuel_eq_range hN, List.mem_map, List.mem_filter, List.mem_range] at hop
  rcases hop with ⟨i, ⟨hi, _⟩, rfl⟩
  dsimp only [ValidOp, opX]
  exact Or.inl ⟨rfl, by omega⟩

lemma flipRangeOps_valid {W N dst len : ℕ} (hN : len ≤ N) (h : dst + len ≤ W) :
    ∀ op ∈ flipRangeOps (List.range N) dst len, ValidOp W op := by
  intro op hop
  simp only [flipRangeOps, rangeFuel_eq_range hN, List.mem_map, List.mem_range] at hop
  rcases hop with ⟨i, hi, rfl⟩
  dsimp only [ValidOp, opX]
  exact Or.inl ⟨rfl, by omega⟩

lemma rippleAddOps_valid {W N a b d c len : ℕ} (hN : len ≤ N)
    (ha : a + len ≤ W) (hb : b + len ≤ W) (hd : d + len ≤ W) (hc : c + len + 1 ≤ W)
    (hab : a + len ≤ b ∨ b + len ≤ a) (had : a + len ≤ d ∨ d + len ≤ a)
    (hac : a + len ≤ c ∨ c + len + 1 ≤ a) (hbd : b + len ≤ d ∨ d + len ≤ b)
    (hbc : b + len ≤ c ∨ c + len + 1 ≤ b) (hdc : d + len ≤ c ∨ c + len + 1 ≤ d) :
    ∀ op ∈ rippleAddOps (List.range N) a b d c len, ValidOp W op := by
  intro op hop
  simp only [rippleAddOps, rangeFuel_eq_range hN, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with ⟨i, hi, rfl | rfl | rfl | rfl | rfl⟩ <;> dsimp only [ValidOp, opCnot, opCcx]
  · exact Or.inr (Or.inl ⟨rfl, by omega, by omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨rfl, by omega, by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩)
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

lemma initConstOps_eval {N dst val len : ℕ} (hN : len ≤ N) (s : ℕ → Bool) :
    ∀ k, evalOps (initConstOps (List.range N) dst val len) s k =
      if dst ≤ k ∧ k < dst + len then xor (s k) (val.testBit (k - dst)) else s k := by
  have haux : ∀ m ≤ len, ∀ k,
      evalOps (((List.range m).filter (fun i => val.bits[i]?.getD false)).map (fun i => opX (dst + i))) s k =
        if dst ≤ k ∧ k < dst + m then xor (s k) (val.testBit (k - dst)) else s k := by
    intro m hm; induction m with
    | zero => intro k; simp
    | succ m ih =>
      intro k; rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
      have hst := ih (Nat.le_of_lt hm)
      cases hbit : val.bits[m]?.getD false
      · simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]; rw [hst]
        by_cases hkm : k = dst + m
        · rw [hkm]; have htb : val.testBit m = false := by rw [← natBits_getElem?_getD, hbit]
          have h1 : dst ≤ dst + m ∧ dst + m < dst + (m + 1) := by omega
          have h2 : ¬ (dst ≤ dst + m ∧ dst + m < dst + m) := by omega
          rw [if_neg h2, if_pos h1, show dst + m - dst = m by omega, htb, Bool.xor_false]
        · split_ifs <;> first | rfl | omega
      · simp only [↓reduceIte, List.map_append, List.map_singleton, evalOps_append, evalOps_cons,
          evalOps_nil, evalOp, opX, Function.update_apply]
        by_cases hkm : k = dst + m
        · rw [hkm, if_pos rfl, hst]; have htb : val.testBit m = true := by rw [← natBits_getElem?_getD, hbit]
          have hlt : ¬ (dst + m < dst + m) := Nat.lt_irrefl _
          have h1 : dst ≤ dst + m ∧ dst + m < dst + (m + 1) := by omega
          rw [if_neg (fun h => hlt h.2), if_pos h1, show dst + m - dst = m by omega, htb, Bool.xor_true]
        · rw [if_neg hkm, hst]; split_ifs <;> first | rfl | omega
  intro k; simpa [initConstOps, rangeFuel_eq_range hN] using haux len le_rfl k

lemma flipRangeOps_eval {N dst len : ℕ} (hN : len ≤ N) (s : ℕ → Bool) :
    ∀ k, evalOps (flipRangeOps (List.range N) dst len) s k =
      if dst ≤ k ∧ k < dst + len then !s k else s k := by
  have haux : ∀ m ≤ len, ∀ k,
      evalOps ((List.range m).map (fun i => opX (dst + i))) s k =
        if dst ≤ k ∧ k < dst + m then !s k else s k := by
    intro m hm; induction m with
    | zero => intro k; simp
    | succ m ih =>
      intro k; rw [List.range_succ, List.map_append, List.map_singleton, evalOps_append, evalOps_cons, evalOps_nil]
      have hst := ih (Nat.le_of_lt hm)
      simp only [evalOp, opX, ↓reduceIte, Function.update_apply]
      by_cases hkm : k = dst + m
      · rw [hkm, if_pos rfl, hst]; have hlt : ¬ (dst + m < dst + m) := Nat.lt_irrefl _
        have h1 : dst ≤ dst + m ∧ dst + m < dst + (m + 1) := by omega
        rw [if_neg (fun h => hlt h.2), if_pos h1]
      · rw [if_neg hkm, hst]; split_ifs <;> first | rfl | omega
  intro k; simpa [flipRangeOps, rangeFuel_eq_range hN] using haux len le_rfl k

lemma rippleAdd_bit_carry (x y : ℕ) (cin : Bool) (i : ℕ) :
    let tot := x + y + cin.toNat
    let c := fun j => decide (2 ^ j ≤ x % 2 ^ j + y % 2 ^ j + cin.toNat)
    tot.testBit i = xor (xor (x.testBit i) (y.testBit i)) (c i) ∧
    c (i + 1) = xor (x.testBit i && y.testBit i) (xor (x.testBit i) (y.testBit i) && c i) := by
  intro tot c
  set r := x % 2 ^ i + y % 2 ^ i + cin.toNat
  have hx : x % 2 ^ (i + 1) = x % 2 ^ i + (x.testBit i).toNat * 2 ^ i := by
    rw [Nat.mod_pow_succ]; simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ i) with h | h <;> simp [h]
  have hy : y % 2 ^ (i + 1) = y % 2 ^ i + (y.testBit i).toNat * 2 ^ i := by
    rw [Nat.mod_pow_succ]; simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    rcases Nat.mod_two_eq_zero_or_one (y / 2 ^ i) with h | h <;> simp [h]
  have hdiv : tot / 2 ^ i = x / 2 ^ i + y / 2 ^ i + (r / 2 ^ i) := by
    have hxt := Nat.div_add_mod x (2 ^ i)
    have hyt := Nat.div_add_mod y (2 ^ i)
    have hsum : tot = r + (x / 2 ^ i + y / 2 ^ i) * 2 ^ i := by dsimp [tot, r]; linarith
    rw [hsum, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i), Nat.add_comm]
  have htb : ∀ n : ℕ, n.testBit i = decide ((n / 2 ^ i) % 2 = 1) := by
    intro n; simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ i) with h | h <;> simp [h]
  have hrbnd : r < 2 * 2 ^ i := by
    have h1 := Nat.mod_lt x (Nat.two_pow_pos i)
    have h2 := Nat.mod_lt y (Nat.two_pow_pos i)
    dsimp [r]; cases cin <;> simp <;> omega
  have hci : c i = decide (r / 2 ^ i = 1) := by
    dsimp [c]; change decide (2 ^ i ≤ r) = decide (r / 2 ^ i = 1)
    by_cases hle : 2 ^ i ≤ r
    · have hdiv1 : r / 2 ^ i = 1 := Nat.div_eq_of_lt_le (by omega) (by simpa [two_mul] using hrbnd)
      rw [decide_eq_true hle, decide_eq_true hdiv1]
    · have hdiv0 : r / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      rw [decide_eq_false hle, decide_eq_false (by omega)]
  have htot_bit : tot.testBit i = xor (xor (x.testBit i) (y.testBit i)) (c i) := by
    rw [htb tot, htb x, htb y, hci, hdiv]
    have hrl : r / 2 ^ i < 2 := Nat.div_lt_of_lt_mul (mul_comm 2 (2 ^ i) ▸ hrbnd)
    have hrl01 : r / 2 ^ i = 0 ∨ r / 2 ^ i = 1 := by
      rcases h : r / 2 ^ i with _ | _ | n <;> simp_all
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ i) with hx0 | hx0 <;>
      rcases Nat.mod_two_eq_zero_or_one (y / 2 ^ i) with hy0 | hy0 <;>
      rcases hrl01 with hrl_eq | hrl_eq <;>
      (rw [Nat.add_mod, Nat.add_mod (x / 2 ^ i), hx0, hy0, hrl_eq]; simp)
  refine ⟨htot_bit, ?_⟩
  dsimp [c]
  have hr2 : x % 2 ^ (i + 1) + y % 2 ^ (i + 1) + cin.toNat =
      r + ((x.testBit i).toNat + (y.testBit i).toNat) * 2 ^ i := by rw [hx, hy]; dsimp [r]; ring
  rw [hr2, Nat.pow_succ']; have hr_def : x % 2 ^ i + y % 2 ^ i + cin.toNat = r := rfl; rw [hr_def]
  by_cases hci_b : 2 ^ i ≤ r <;> cases hbx : x.testBit i <;> cases hby : y.testBit i
  · simp only [Bool.toNat_false, Nat.add_zero, Nat.zero_mul]; rw [decide_eq_false (by omega), decide_eq_true hci_b]; rfl
  · simp only [Bool.toNat_false, Bool.toNat_true, Nat.zero_add, Nat.one_mul]; rw [decide_eq_true (by omega), decide_eq_true hci_b]; rfl
  · simp only [Bool.toNat_true, Bool.toNat_false, Nat.add_zero, Nat.one_mul]; rw [decide_eq_true (by omega), decide_eq_true hci_b]; rfl
  · simp only [Bool.toNat_true]; rw [decide_eq_true (by omega), decide_eq_true hci_b]; rfl
  · simp only [Bool.toNat_false, Nat.add_zero, Nat.zero_mul]; rw [decide_eq_false (by omega), decide_eq_false hci_b]; rfl
  · simp only [Bool.toNat_false, Bool.toNat_true, Nat.zero_add, Nat.one_mul]; rw [decide_eq_false (by omega), decide_eq_false hci_b]; rfl
  · simp only [Bool.toNat_true, Bool.toNat_false, Nat.add_zero, Nat.one_mul]; rw [decide_eq_false (by omega), decide_eq_false hci_b]; rfl
  · simp only [Bool.toNat_true]; rw [decide_eq_true (by omega), decide_eq_false hci_b]; rfl

lemma rippleAddOps_eval {N a b d c len : ℕ} (hN : len ≤ N)
    (_hab : a + len ≤ b ∨ b + len ≤ a) (had : a + len ≤ d ∨ d + len ≤ a)
    (hac : a + len ≤ c ∨ c + len + 1 ≤ a) (hbd : b + len ≤ d ∨ d + len ≤ b)
    (hbc : b + len ≤ c ∨ c + len + 1 ≤ b) (hdc : d + len ≤ c ∨ c + len + 1 ≤ d)
    (x y : ℕ) (cin : Bool) (s : ℕ → Bool)
    (ha_val : ∀ i < len, s (a + i) = x.testBit i)
    (hb_val : ∀ i < len, s (b + i) = y.testBit i)
    (hd_zero : ∀ i < len, s (d + i) = false)
    (hc_zero : s c = cin ∧ ∀ i < len, s (c + i + 1) = false) :
    ∀ k, evalOps (rippleAddOps (List.range N) a b d c len) s k =
      if d ≤ k ∧ k < d + len then (x + y + cin.toNat).testBit (k - d)
      else if c + 1 ≤ k ∧ k < c + len + 1 then
        decide (2 ^ (k - c) ≤ x % 2 ^ (k - c) + y % 2 ^ (k - c) + cin.toNat)
      else s k := by
  let carry := fun j => decide (2 ^ j ≤ x % 2 ^ j + y % 2 ^ j + cin.toNat)
  have hcarry0 : carry 0 = cin := by cases cin <;> simp [carry, Nat.mod_one]
  have haux : ∀ m ≤ len, ∀ k,
      evalOps ((List.range m).flatMap (fun i =>
        [opCnot (a + i) (d + i), opCnot (b + i) (d + i),
         opCcx (a + i) (b + i) (c + i + 1), opCcx (d + i) (c + i) (c + i + 1),
         opCnot (c + i) (d + i)])) s k =
        if d ≤ k ∧ k < d + m then (x + y + cin.toNat).testBit (k - d)
        else if c + 1 ≤ k ∧ k < c + m + 1 then carry (k - c)
        else s k := by
    intro m hm; induction m with
    | zero => intro k; simp only [List.range_zero, List.flatMap_nil, evalOps_nil]; split_ifs <;> first | rfl | omega
    | succ m ih =>
      intro k; rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalOps_append]
      obtain ⟨st, hst_def⟩ : ∃ st', evalOps ((List.range m).flatMap (fun i =>
        [opCnot (a + i) (d + i), opCnot (b + i) (d + i),
         opCcx (a + i) (b + i) (c + i + 1), opCcx (d + i) (c + i) (c + i + 1),
         opCnot (c + i) (d + i)])) s = st' := ⟨_, rfl⟩
      rw [hst_def]
      have hst : ∀ j, st j =
          if d ≤ j ∧ j < d + m then (x + y + cin.toNat).testBit (j - d)
          else if c + 1 ≤ j ∧ j < c + m + 1 then carry (j - c)
          else s j := by rw [← hst_def]; exact ih (Nat.le_of_lt hm)
      have hm_lt : m < len := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm
      have h_am : st (a + m) = x.testBit m := by rw [hst]; split_ifs <;> first | omega | exact ha_val m hm_lt
      have h_bm : st (b + m) = y.testBit m := by rw [hst]; split_ifs <;> first | omega | exact hb_val m hm_lt
      have h_dm : st (d + m) = false := by rw [hst]; split_ifs <;> first | omega | exact hd_zero m hm_lt
      have h_cm : st (c + m) = carry m := by
        rw [hst]; cases m with
        | zero => rw [if_neg (by omega), if_neg (by omega), Nat.add_zero, hc_zero.1, hcarry0]
        | succ m' => rw [if_neg (by omega), if_pos (by omega)]; congr 1; omega
      have h_cm1 : st (c + m + 1) = false := by rw [hst]; split_ifs <;> first | omega | exact hc_zero.2 m hm_lt
      have hbc_step := rippleAdd_bit_carry x y cin m
      have hne_ad : a + m ≠ d + m := by omega
      have hne_bd : b + m ≠ d + m := by omega
      have hne_cd : c + m ≠ d + m := by omega
      have hne_ac : a + m ≠ c + m + 1 := by omega
      have hne_bc : b + m ≠ c + m + 1 := by omega
      have hne_dc : d + m ≠ c + m + 1 := by omega
      have hne_cc : c + m ≠ c + m + 1 := by omega
      simp only [evalOps_cons, evalOps_nil, evalOp, opCnot, opCcx, ↓reduceIte,
        show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
        Function.update_apply]
      by_cases hkd : k = d + m
      · rw [hkd]; simp only [↓reduceIte, hne_bd, hne_cd, hne_dc, hne_cc, h_dm, h_am, h_bm, h_cm]
        have h1 : d ≤ d + m ∧ d + m < d + (m + 1) := by omega
        rw [if_pos h1, show d + m - d = m by omega, hbc_step.1]
        change (false ^^ x.testBit m ^^ y.testBit m ^^ carry m) = (x.testBit m ^^ y.testBit m ^^ carry m)
        cases x.testBit m <;> cases y.testBit m <;> cases carry m <;> rfl
      · by_cases hkc1 : k = c + m + 1
        · rw [hkc1]; simp only [↓reduceIte, hne_ad, hne_bd, hne_cd, hne_dc, hne_dc.symm, hne_cc,
            h_dm, h_am, h_bm, h_cm, h_cm1]
          have h1 : ¬ (d ≤ c + m + 1 ∧ c + m + 1 < d + (m + 1)) := by omega
          have h2 : c + 1 ≤ c + m + 1 ∧ c + m + 1 < c + (m + 1) + 1 := by omega
          rw [if_neg h1, if_pos h2, show c + m + 1 - c = m + 1 by omega]
          change _ = (fun j => decide (2 ^ j ≤ x % 2 ^ j + y % 2 ^ j + cin.toNat)) (m + 1)
          rw [hbc_step.2]
          change (false ^^ x.testBit m && y.testBit m ^^ (false ^^ x.testBit m ^^ y.testBit m) && carry m) =
            (x.testBit m && y.testBit m ^^ (x.testBit m ^^ y.testBit m) && carry m)
          cases x.testBit m <;> cases y.testBit m <;> cases carry m <;> rfl
        · simp only [hkd, hkc1, ↓reduceIte]; rw [hst]; split_ifs <;> first | (congr 1; omega) | rfl
  intro k; simpa [rippleAddOps, rangeFuel_eq_range hN, carry] using haux len le_rfl k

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

lemma ctrlCopyInvOps_wires {P : ℕ → Prop} {N ctrl src dst len : ℕ} (hN : len ≤ N)
    (hc : P ctrl) (h : ∀ i < len, P (src + i) ∧ P (dst + i)) :
    ∀ op ∈ ctrlCopyInvOps (List.range N) ctrl src dst len, opAllWires P op := by
  intro op hop; simp only [ctrlCopyInvOps, List.mem_append, List.mem_singleton] at hop
  rcases hop with (rfl | h1) | rfl
  · exact Or.inl ⟨rfl, hc⟩
  · exact ctrlCopyOps_wires hN hc h op h1
  · exact Or.inl ⟨rfl, hc⟩

lemma initConstOps_wires {P : ℕ → Prop} {N dst val len : ℕ} (hN : len ≤ N)
    (h : ∀ i < len, P (dst + i)) :
    ∀ op ∈ initConstOps (List.range N) dst val len, opAllWires P op := by
  intro op hop; simp only [initConstOps, rangeFuel_eq_range hN, List.mem_map, List.mem_filter, List.mem_range] at hop
  rcases hop with ⟨i, ⟨hi, _⟩, rfl⟩; exact Or.inl ⟨rfl, h i hi⟩

lemma flipRangeOps_wires {P : ℕ → Prop} {N dst len : ℕ} (hN : len ≤ N)
    (h : ∀ i < len, P (dst + i)) :
    ∀ op ∈ flipRangeOps (List.range N) dst len, opAllWires P op := by
  intro op hop; simp only [flipRangeOps, rangeFuel_eq_range hN, List.mem_map, List.mem_range] at hop
  rcases hop with ⟨i, hi, rfl⟩; exact Or.inl ⟨rfl, h i hi⟩

lemma rippleAddOps_wires {P : ℕ → Prop} {N a b d c len : ℕ} (hN : len ≤ N)
    (h : ∀ i < len, P (a + i) ∧ P (b + i) ∧ P (d + i) ∧ P (c + i) ∧ P (c + i + 1)) :
    ∀ op ∈ rippleAddOps (List.range N) a b d c len, opAllWires P op := by
  intro op hop
  simp only [rippleAddOps, rangeFuel_eq_range hN, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with ⟨i, hi, rfl | rfl | rfl | rfl | rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, (h i hi).1, (h i hi).2.2.1⟩)
  · exact Or.inr (Or.inl ⟨rfl, (h i hi).2.1, (h i hi).2.2.1⟩)
  · exact Or.inr (Or.inr ⟨rfl, (h i hi).1, (h i hi).2.1, (h i hi).2.2.2.2⟩)
  · exact Or.inr (Or.inr ⟨rfl, (h i hi).2.2.1, (h i hi).2.2.2.1, (h i hi).2.2.2.2⟩)
  · exact Or.inr (Or.inl ⟨rfl, (h i hi).2.2.2.1, (h i hi).2.2.1⟩)

lemma testBit_two_pow_add (u L i : ℕ) (hi : i < L) :
    (2 ^ L + u).testBit i = u.testBit i := by
  have h1 : ((2 ^ L + u) % 2 ^ L).testBit i = (decide (i < L) && (2 ^ L + u).testBit i) :=
    Nat.testBit_mod_two_pow (2 ^ L + u) L i
  have h2 : (u % 2 ^ L).testBit i = (decide (i < L) && u.testBit i) :=
    Nat.testBit_mod_two_pow u L i
  rw [Nat.add_mod_left] at h1
  rw [h1, decide_eq_true hi, Bool.true_and] at h2
  exact h2

lemma testBit_two_pow_sub_one_sub (L y i : ℕ) (hy : y < 2 ^ L) (hi : i < L) :
    (2 ^ L - 1 - y).testBit i = !y.testBit i := by
  induction L generalizing y i with
  | zero => omega
  | succ L ih =>
    have hy_div : y / 2 < 2 ^ L := Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ'] at hy; omega)
    have hsub_eq : 2 ^ (L + 1) - 1 - y = 2 * (2 ^ L - 1 - y / 2) + (1 - y % 2) := by
      have hpow1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow; rw [Nat.pow_succ']; omega
    rw [hsub_eq]; cases i with
    | zero => rw [Nat.testBit_zero, Nat.testBit_zero]; rcases Nat.mod_two_eq_zero_or_one y with hy0 | hy1 <;> simp_all
    | succ i =>
      have hi' : i < L := Nat.lt_of_succ_lt_succ hi
      have hdiv_sub : (2 * (2 ^ L - 1 - y / 2) + (1 - y % 2)) / 2 = 2 ^ L - 1 - y / 2 := by
        rcases Nat.mod_two_eq_zero_or_one y with hy0 | hy1
        · simp [hy0]; omega
        · simp [hy1]
      rw [Nat.testBit_succ, hdiv_sub, Nat.testBit_succ]; exact ih (y / 2) i hy_div hi'

def modReduceComp (fuel : List ℕ) (sOff scr K L : ℕ) : List Op :=
  initConstOps fuel scr K L ++ rippleAddOps fuel sOff scr (scr + L) (scr + 2 * L) L

def modReduceCopy (fuel : List ℕ) (xDst sOff scr L : ℕ) : List Op :=
  ctrlCopyOps fuel (scr + 3 * L) (scr + L) xDst L ++ ctrlCopyInvOps fuel (scr + 3 * L) sOff xDst L

def modReduceOps (fuel : List ℕ) (xDst sOff scr K L : ℕ) : List Op :=
  modReduceComp fuel sOff scr K L ++ modReduceCopy fuel xDst sOff scr L ++ (modReduceComp fuel sOff scr K L).reverse

lemma modReduceComp_valid {W N sOff scr K L : ℕ} (hN : L ≤ N) (hL : 1 ≤ L)
    (hs : sOff + L ≤ W) (hscr : scr + 3 * L + 1 ≤ W) (hdisj : sOff + L ≤ scr ∨ scr + 3 * L + 1 ≤ sOff) :
    ∀ op ∈ modReduceComp (List.range N) sOff scr K L, ValidOp W op := by
  intro op hop; rw [modReduceComp, List.mem_append] at hop
  rcases hop with h1 | h2
  · exact initConstOps_valid hN (by omega) op h1
  · exact rippleAddOps_valid hN hs (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) op h2

lemma modReduceOps_valid {W N xDst sOff scr K L : ℕ} (hN : L ≤ N) (hL : 1 ≤ L)
    (hx : xDst + L ≤ W) (hs : sOff + L ≤ W) (hscr : scr + 3 * L + 1 ≤ W)
    (hxs : xDst + L ≤ sOff ∨ sOff + L ≤ xDst) (hxscr : xDst + L ≤ scr ∨ scr + 3 * L + 1 ≤ xDst)
    (hsscr : sOff + L ≤ scr ∨ scr + 3 * L + 1 ≤ sOff) :
    ∀ op ∈ modReduceOps (List.range N) xDst sOff scr K L, ValidOp W op := by
  intro op hop; simp only [modReduceOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | h2) | h3
  · exact modReduceComp_valid hN hL hs hscr hsscr op h1
  · rw [modReduceCopy, List.mem_append] at h2; rcases h2 with h2a | h2b
    · exact ctrlCopyOps_valid hN (by omega) (by omega) hx (by omega) (by omega) (by omega) op h2a
    · exact ctrlCopyInvOps_valid hN (by omega) hs hx (by omega) (by omega) hxs.symm op h2b
  · exact modReduceComp_valid hN hL hs hscr hsscr op h3

lemma modReduceOps_eval {W N xDst sOff scr M K L : ℕ} (hN : L ≤ N) (hL : 1 ≤ L)
    (_hx : xDst + L ≤ W) (hs : sOff + L ≤ W) (hscr : scr + 3 * L + 1 ≤ W)
    (hxs : xDst + L ≤ sOff ∨ sOff + L ≤ xDst) (hxscr : xDst + L ≤ scr ∨ scr + 3 * L + 1 ≤ xDst)
    (hsscr : sOff + L ≤ scr ∨ scr + 3 * L + 1 ≤ sOff)
    (hM1 : 1 ≤ M) (hML : 2 * M < 2 ^ L) (hK : K = 2 ^ L - M) (v : ℕ) (hv : v < 2 * M)
    (s : ℕ → Bool) (hs_val : ∀ i < L, s (sOff + i) = v.testBit i) (hscr_zero : ∀ j < 3 * L + 1, s (scr + j) = false) :
    (∀ k, ¬ (xDst ≤ k ∧ k < xDst + L) → evalOps (modReduceOps (List.range N) xDst sOff scr K L) s k = s k) ∧
    (∀ k, xDst ≤ k ∧ k < xDst + L → evalOps (modReduceOps (List.range N) xDst sOff scr K L) s k = xor (s k) ((v % M).testBit (k - xDst))) := by
  let outP := fun k => xDst ≤ k ∧ k < xDst + L
  have hcompV : ∀ op ∈ modReduceComp (List.range N) sOff scr K L, ValidOp W op := modReduceComp_valid hN hL hs hscr hsscr
  have hcompW : ∀ op ∈ modReduceComp (List.range N) sOff scr K L, opAllWires (fun k => ¬ outP k) op := by
    intro op hop; rw [modReduceComp, List.mem_append] at hop; rcases hop with h1 | h2
    · exact initConstOps_wires hN (fun i hi => by dsimp [outP]; omega) op h1
    · exact rippleAddOps_wires hN (fun i hi => by dsimp [outP]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩) op h2
  obtain ⟨s1, hs1_def⟩ : ∃ s1, evalOps (initConstOps (List.range N) scr K L) s = s1 := ⟨_, rfl⟩
  have hs1 : ∀ k, s1 k = if scr ≤ k ∧ k < scr + L then xor (s k) (K.testBit (k - scr)) else s k := by
    rw [← hs1_def]; exact initConstOps_eval hN s
  have hs1_sOff : ∀ i < L, s1 (sOff + i) = v.testBit i := fun i hi => by rw [hs1, if_neg (by omega)]; exact hs_val i hi
  have hs1_K : ∀ i < L, s1 (scr + i) = K.testBit i := fun i hi => by
    rw [hs1, if_pos (by omega), hscr_zero i (by omega), show scr + i - scr = i by omega, Bool.false_xor]
  have hs1_diff : ∀ i < L, s1 (scr + L + i) = false := fun i hi => by
    rw [hs1, if_neg (by omega)]; simpa [Nat.add_assoc] using hscr_zero (L + i) (by omega)
  have hs1_c : s1 (scr + 2 * L) = false ∧ ∀ i < L, s1 (scr + 2 * L + i + 1) = false :=
    ⟨by rw [hs1, if_neg (by omega)]; exact hscr_zero (2 * L) (by omega),
     fun i hi => by rw [hs1, if_neg (by omega)]; simpa [Nat.add_assoc] using hscr_zero (2 * L + i + 1) (by omega)⟩
  obtain ⟨s2, hs2_def⟩ : ∃ s2, evalOps (modReduceComp (List.range N) sOff scr K L) s = s2 := ⟨_, rfl⟩
  have hs2_eval : ∀ k, s2 k =
      if scr + L ≤ k ∧ k < scr + L + L then (v + K + (false : Bool).toNat).testBit (k - (scr + L))
      else if scr + 2 * L + 1 ≤ k ∧ k < scr + 2 * L + L + 1 then
        decide (2 ^ (k - (scr + 2 * L)) ≤ v % 2 ^ (k - (scr + 2 * L)) + K % 2 ^ (k - (scr + 2 * L)) + (false : Bool).toNat)
      else s1 k := by
    rw [← hs2_def, modReduceComp, evalOps_append, hs1_def]
    exact rippleAddOps_eval hN (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) v K false s1 hs1_sOff hs1_K hs1_diff hs1_c
  have hcopy_eval : ∀ k, evalOps (modReduceCopy (List.range N) xDst sOff scr L) s2 k =
      if xDst ≤ k ∧ k < xDst + L then xor (s k) ((v % M).testBit (k - xDst)) else s2 k := by
    intro k; rw [modReduceCopy, evalOps_append]
    obtain ⟨s3, hs3_def⟩ : ∃ s3, evalOps (ctrlCopyOps (List.range N) (scr + 3 * L) (scr + L) xDst L) s2 = s3 := ⟨_, rfl⟩
    rw [hs3_def]
    have hs3 : ∀ j, s3 j = if xDst ≤ j ∧ j < xDst + L then xor (s2 j) (s2 (scr + 3 * L) && s2 (scr + L + (j - xDst))) else s2 j := by
      rw [← hs3_def]; exact ctrlCopyOps_eval hN (by omega) (by omega) (by omega) s2
    rw [ctrlCopyInvOps_eval hN (by omega) (by omega) hxs.symm s3 k]
    by_cases hk : xDst ≤ k ∧ k < xDst + L
    · simp only [hk]
      have hs2_k : s2 k = s k := by rw [hs2_eval, if_neg (by omega), if_neg (by omega), hs1, if_neg (by omega)]
      have hs3_k : s3 k = xor (s k) (s2 (scr + 3 * L) && s2 (scr + L + (k - xDst))) := by rw [hs3, if_pos hk, hs2_k]
      have hs3_ctrl : s3 (scr + 3 * L) = s2 (scr + 3 * L) := by rw [hs3, if_neg (by omega)]
      have hs3_sOff : s3 (sOff + (k - xDst)) = v.testBit (k - xDst) := by
        rw [hs3, if_neg (by omega), hs2_eval, if_neg (by omega), if_neg (by omega), hs1, if_neg (by omega)]
        exact hs_val (k - xDst) (by omega)
      have hv_bnd : v < 2 ^ L := by omega
      have hK_bnd : K < 2 ^ L := by rw [hK]; omega
      have hctrl_val : s2 (scr + 3 * L) = decide (M ≤ v) := by
        rw [hs2_eval, if_neg (by omega), if_pos (by omega), show scr + 3 * L - (scr + 2 * L) = L by omega,
          Nat.mod_eq_of_lt hv_bnd, Nat.mod_eq_of_lt hK_bnd, Bool.toNat_false, Nat.add_zero]
        by_cases hmv : M ≤ v
        · rw [decide_eq_true (by omega), decide_eq_true hmv]
        · rw [decide_eq_false (by omega), decide_eq_false hmv]
      rw [hs3_k, hs3_ctrl, hs3_sOff, hctrl_val]
      by_cases hmv : M ≤ v
      · have hmod : v % M = v - M := Nat.mod_eq_sub_mod hmv |>.trans (Nat.mod_eq_of_lt (by omega))
        have hdiff_val : s2 (scr + L + (k - xDst)) = (v - M).testBit (k - xDst) := by
          rw [hs2_eval, if_pos (by omega), show scr + L + (k - xDst) - (scr + L) = k - xDst by omega,
            Bool.toNat_false, Nat.add_zero, hK, show v + (2 ^ L - M) = 2 ^ L + (v - M) by omega]
          exact testBit_two_pow_add (v - M) L (k - xDst) (by omega)
        simp [hmv, hmod, hdiff_val]
      · have hmod : v % M = v := Nat.mod_eq_of_lt (by omega); simp [hmv, hmod]
    · simp only [hk, ↓reduceIte, hs3]
  have hcopy_out : ∀ k, ¬ outP k → evalOps (modReduceCopy (List.range N) xDst sOff scr L) s2 k = s2 k := fun k hk => by
    rw [hcopy_eval k, if_neg hk]
  have hb := evalOps_bennett_at outP (modReduceComp (List.range N) sOff scr K L)
    (modReduceCopy (List.range N) xDst sOff scr L) s hcompV hcompW (fun k hk => by rw [hs2_def]; exact hcopy_out k hk)
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · dsimp only [modReduceOps]; exact hb.1 k hk
  · dsimp only [modReduceOps]; rw [hb.2 k hk, hs2_def, hcopy_eval k, if_pos hk]

lemma modReduceOps_wires {P : ℕ → Prop} {N xDst sOff scr K L : ℕ} (hN : L ≤ N)
    (hx : ∀ i < L, P (xDst + i)) (hs : ∀ i < L, P (sOff + i)) (hscr : ∀ j < 3 * L + 1, P (scr + j)) :
    ∀ op ∈ modReduceOps (List.range N) xDst sOff scr K L, opAllWires P op := by
  intro op hop; simp only [modReduceOps, modReduceCopy, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | (h2a | h2b)) | h3
  · simp only [modReduceComp, List.mem_append] at h1; rcases h1 with h1a | h1b
    · exact initConstOps_wires hN (fun i hi => hscr i (by omega)) op h1a
    · exact rippleAddOps_wires hN (fun i hi => ⟨hs i hi, hscr i (by omega),
        by rw [show scr + L + i = scr + (L + i) by omega]; exact hscr (L + i) (by omega),
        by rw [show scr + 2 * L + i = scr + (2 * L + i) by omega]; exact hscr (2 * L + i) (by omega),
        by rw [show scr + 2 * L + i + 1 = scr + (2 * L + i + 1) by omega]; exact hscr (2 * L + i + 1) (by omega)⟩) op h1b
  · exact ctrlCopyOps_wires hN (hscr (3 * L) (by omega)) (fun i hi => ⟨by rw [show scr + L + i = scr + (L + i) by omega]; exact hscr (L + i) (by omega), hx i hi⟩) op h2a
  · exact ctrlCopyInvOps_wires hN (hscr (3 * L) (by omega)) (fun i hi => ⟨hs i hi, hx i hi⟩) op h2b
  · simp only [modReduceComp, List.mem_append] at h3; rcases h3 with h3a | h3b
    · exact initConstOps_wires hN (fun i hi => hscr i (by omega)) op h3a
    · exact rippleAddOps_wires hN (fun i hi => ⟨hs i hi, hscr i (by omega),
        by rw [show scr + L + i = scr + (L + i) by omega]; exact hscr (L + i) (by omega),
        by rw [show scr + 2 * L + i = scr + (2 * L + i) by omega]; exact hscr (2 * L + i) (by omega),
        by rw [show scr + 2 * L + i + 1 = scr + (2 * L + i + 1) by omega]; exact hscr (2 * L + i + 1) (by omega)⟩) op h3b

def modAddOps (fuel : List ℕ) (aOff bOff dst scr K L : ℕ) : List Op :=
  let comp := rippleAddOps fuel aOff bOff scr (scr + L) L
  let copy := modReduceOps fuel dst scr (scr + 2 * L + 1) K L
  comp ++ copy ++ comp.reverse

lemma modAddOps_valid {W N aOff bOff dst scr K L : ℕ} (hN : L ≤ N) (hL : 1 ≤ L)
    (ha : aOff + L ≤ W) (hb : bOff + L ≤ W) (hd : dst + L ≤ W) (hscr : scr + 5 * L + 2 ≤ W)
    (hab : aOff + L ≤ bOff ∨ bOff + L ≤ aOff) (_had : aOff + L ≤ dst ∨ dst + L ≤ aOff)
    (has : aOff + L ≤ scr ∨ scr + 5 * L + 2 ≤ aOff) (hbd : bOff + L ≤ dst ∨ dst + L ≤ bOff)
    (hbs : bOff + L ≤ scr ∨ scr + 5 * L + 2 ≤ bOff) (hds : dst + L ≤ scr ∨ scr + 5 * L + 2 ≤ dst) :
    ∀ op ∈ modAddOps (List.range N) aOff bOff dst scr K L, ValidOp W op := by
  intro op hop; simp only [modAddOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | h2) | h3
  · exact rippleAddOps_valid hN ha hb (by omega) (by omega) hab (by omega) (by omega) (by omega) (by omega) (by omega) op h1
  · exact modReduceOps_valid hN hL hd (by omega) (by omega) (by omega) (by omega) (by omega) op h2
  · exact rippleAddOps_valid hN ha hb (by omega) (by omega) hab (by omega) (by omega) (by omega) (by omega) (by omega) op h3

lemma modAddOps_eval {W N aOff bOff dst scr M K L : ℕ} (hN : L ≤ N) (hL : 1 ≤ L)
    (ha : aOff + L ≤ W) (hb : bOff + L ≤ W) (hd : dst + L ≤ W) (hscr : scr + 5 * L + 2 ≤ W)
    (hab : aOff + L ≤ bOff ∨ bOff + L ≤ aOff) (had : aOff + L ≤ dst ∨ dst + L ≤ aOff)
    (has : aOff + L ≤ scr ∨ scr + 5 * L + 2 ≤ aOff) (hbd : bOff + L ≤ dst ∨ dst + L ≤ bOff)
    (hbs : bOff + L ≤ scr ∨ scr + 5 * L + 2 ≤ bOff) (hds : dst + L ≤ scr ∨ scr + 5 * L + 2 ≤ dst)
    (hM1 : 1 ≤ M) (hML : 2 * M < 2 ^ L) (hK : K = 2 ^ L - M) (x y : ℕ) (hx : x < M) (hy : y < M)
    (s : ℕ → Bool) (ha_val : ∀ i < L, s (aOff + i) = x.testBit i)
    (hb_val : ∀ i < L, s (bOff + i) = y.testBit i) (hscr_zero : ∀ j < 5 * L + 2, s (scr + j) = false) :
    (∀ k, ¬ (dst ≤ k ∧ k < dst + L) → evalOps (modAddOps (List.range N) aOff bOff dst scr K L) s k = s k) ∧
    (∀ k, dst ≤ k ∧ k < dst + L → evalOps (modAddOps (List.range N) aOff bOff dst scr K L) s k = xor (s k) (((x + y) % M).testBit (k - dst))) := by
  let outP := fun k => dst ≤ k ∧ k < dst + L
  let comp := rippleAddOps (List.range N) aOff bOff scr (scr + L) L
  let copy := modReduceOps (List.range N) dst scr (scr + 2 * L + 1) K L
  have hcompV : ∀ op ∈ comp, ValidOp W op := rippleAddOps_valid hN ha hb (by omega) (by omega) hab (by omega) (by omega) (by omega) (by omega) (by omega)
  have hcompW : ∀ op ∈ comp, opAllWires (fun k => ¬ outP k) op := rippleAddOps_wires hN fun i hi => by
    dsimp [outP]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨s1, hs1_def⟩ : ∃ s1, evalOps comp s = s1 := ⟨_, rfl⟩
  have hs1 : ∀ k, s1 k =
      if scr ≤ k ∧ k < scr + L then (x + y + (false : Bool).toNat).testBit (k - scr)
      else if scr + L + 1 ≤ k ∧ k < scr + L + L + 1 then
        decide (2 ^ (k - (scr + L)) ≤ x % 2 ^ (k - (scr + L)) + y % 2 ^ (k - (scr + L)) + (false : Bool).toNat)
      else s k := by
    rw [← hs1_def]; exact rippleAddOps_eval hN hab (by omega) (by omega) (by omega) (by omega) (by omega)
      x y false s ha_val hb_val (fun i hi => hscr_zero i (by omega))
      ⟨hscr_zero L (by omega), fun i hi => by simpa [Nat.add_assoc] using hscr_zero (L + i + 1) (by omega)⟩
  have hs1_sum : ∀ i < L, s1 (scr + i) = (x + y).testBit i := fun i hi => by
    rw [hs1, if_pos (by omega), show scr + i - scr = i by omega, Bool.toNat_false, Nat.add_zero]
  have hs1_scr2 : ∀ j < 3 * L + 1, s1 (scr + 2 * L + 1 + j) = false := fun j hj => by
    rw [hs1, if_neg (by omega), if_neg (by omega)]; simpa [Nat.add_assoc] using hscr_zero (2 * L + 1 + j) (by omega)
  have hred := modReduceOps_eval hN hL hd (by omega) (by omega) (by omega) (by omega) (by omega)
    hM1 hML hK (x + y) (by omega) s1 hs1_sum hs1_scr2
  have hb := evalOps_bennett_at outP comp copy s hcompV hcompW (fun k hk => by rw [hs1_def]; exact hred.1 k hk)
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · dsimp only [modAddOps]; exact hb.1 k hk
  · dsimp only [modAddOps]; rw [hb.2 k hk, hs1_def, hred.2 k hk]
    have hs1_k : s1 k = s k := by rw [hs1, if_neg (by omega), if_neg (by omega)]
    rw [hs1_k]

lemma modAddOps_wires {P : ℕ → Prop} {N aOff bOff dst scr K L : ℕ} (hN : L ≤ N)
    (ha : ∀ i < L, P (aOff + i)) (hb : ∀ i < L, P (bOff + i))
    (hd : ∀ i < L, P (dst + i)) (hscr : ∀ j < 5 * L + 2, P (scr + j)) :
    ∀ op ∈ modAddOps (List.range N) aOff bOff dst scr K L, opAllWires P op := by
  intro op hop; simp only [modAddOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | h2) | h3
  · exact rippleAddOps_wires hN (fun i hi => ⟨ha i hi, hb i hi, hscr i (by omega),
      by rw [show scr + L + i = scr + (L + i) by omega]; exact hscr (L + i) (by omega),
      by rw [show scr + L + i + 1 = scr + (L + i + 1) by omega]; exact hscr (L + i + 1) (by omega)⟩) op h1
  · exact modReduceOps_wires hN hd (fun i hi => hscr i (by omega)) (fun j hj => by
      rw [show scr + 2 * L + 1 + j = scr + (2 * L + 1 + j) by omega]; exact hscr (2 * L + 1 + j) (by omega)) op h2
  · exact rippleAddOps_wires hN (fun i hi => ⟨ha i hi, hb i hi, hscr i (by omega),
      by rw [show scr + L + i = scr + (L + i) by omega]; exact hscr (L + i) (by omega),
      by rw [show scr + L + i + 1 = scr + (L + i + 1) by omega]; exact hscr (L + i + 1) (by omega)⟩) op h3

def modSubComp (fuel : List ℕ) (aOff bOff scr M L : ℕ) : List Op :=
  initConstOps fuel scr M L ++ rippleAddOps fuel scr aOff (scr + L) (scr + 2 * L) L ++
  cnotCopyOps fuel bOff (scr + 3 * L + 1) L ++ flipRangeOps fuel (scr + 3 * L + 1) L ++
  [opX (scr + 5 * L + 1)] ++ rippleAddOps fuel (scr + L) (scr + 3 * L + 1) (scr + 4 * L + 1) (scr + 5 * L + 1) L

def modSubOps (fuel : List ℕ) (aOff bOff dst scr M K L : ℕ) : List Op :=
  modSubComp fuel aOff bOff scr M L ++ modReduceOps fuel dst (scr + 4 * L + 1) (scr + 6 * L + 2) K L ++
  (modSubComp fuel aOff bOff scr M L).reverse

lemma modSubComp_valid {W N aOff bOff scr M L : ℕ} (hN : L ≤ N) (hL : 1 ≤ L)
    (ha : aOff + L ≤ W) (hb : bOff + L ≤ W) (hscr : scr + 6 * L + 2 ≤ W)
    (has : aOff + L ≤ scr ∨ scr + 6 * L + 2 ≤ aOff) (hbs : bOff + L ≤ scr ∨ scr + 6 * L + 2 ≤ bOff) :
    ∀ op ∈ modSubComp (List.range N) aOff bOff scr M L, ValidOp W op := by
  intro op hop; simp only [modSubComp, List.mem_append, List.mem_singleton] at hop
  rcases hop with ((((h1 | h2) | h3) | h4) | rfl) | h6
  · exact initConstOps_valid hN (by omega) op h1
  · exact rippleAddOps_valid hN (by omega) ha (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) op h2
  · exact cnotCopyOps_valid hN hb (by omega) (by omega) op h3
  · exact flipRangeOps_valid hN (by omega) op h4
  · dsimp only [ValidOp, opX]; exact Or.inl ⟨rfl, by omega⟩
  · exact rippleAddOps_valid hN (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) op h6

lemma modSubOps_valid {W N aOff bOff dst scr M K L : ℕ} (hN : L ≤ N) (hL : 1 ≤ L)
    (ha : aOff + L ≤ W) (hb : bOff + L ≤ W) (hd : dst + L ≤ W) (hscr : scr + 9 * L + 3 ≤ W)
    (has : aOff + L ≤ scr ∨ scr + 9 * L + 3 ≤ aOff) (hbs : bOff + L ≤ scr ∨ scr + 9 * L + 3 ≤ bOff)
    (hds : dst + L ≤ scr ∨ scr + 9 * L + 3 ≤ dst) :
    ∀ op ∈ modSubOps (List.range N) aOff bOff dst scr M K L, ValidOp W op := by
  intro op hop; simp only [modSubOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | h2) | h3
  · exact modSubComp_valid hN hL ha hb (by omega) (by omega) (by omega) op h1
  · exact modReduceOps_valid hN hL hd (by omega) (by omega) (by omega) (by omega) (by omega) op h2
  · exact modSubComp_valid hN hL ha hb (by omega) (by omega) (by omega) op h3

lemma modSubComp_wires {P : ℕ → Prop} {N aOff bOff scr M L : ℕ} (hN : L ≤ N)
    (ha : ∀ i < L, P (aOff + i)) (hb : ∀ i < L, P (bOff + i)) (hscr : ∀ j < 6 * L + 2, P (scr + j)) :
    ∀ op ∈ modSubComp (List.range N) aOff bOff scr M L, opAllWires P op := by
  intro op hop; simp only [modSubComp, List.mem_append, List.mem_singleton] at hop
  rcases hop with ((((h1 | h2) | h3) | h4) | rfl) | h6
  · exact initConstOps_wires hN (fun i hi => hscr i (by omega)) op h1
  · exact rippleAddOps_wires hN (fun i hi => ⟨hscr i (by omega), ha i hi,
      by rw [show scr + L + i = scr + (L + i) by omega]; exact hscr (L + i) (by omega),
      by rw [show scr + 2 * L + i = scr + (2 * L + i) by omega]; exact hscr (2 * L + i) (by omega),
      by rw [show scr + 2 * L + i + 1 = scr + (2 * L + i + 1) by omega]; exact hscr (2 * L + i + 1) (by omega)⟩) op h2
  · exact cnotCopyOps_wires hN (fun i hi => ⟨hb i hi, by rw [show scr + 3 * L + 1 + i = scr + (3 * L + 1 + i) by omega]; exact hscr (3 * L + 1 + i) (by omega)⟩) op h3
  · exact flipRangeOps_wires hN (fun i hi => by rw [show scr + 3 * L + 1 + i = scr + (3 * L + 1 + i) by omega]; exact hscr (3 * L + 1 + i) (by omega)) op h4
  · exact Or.inl ⟨rfl, hscr (5 * L + 1) (by omega)⟩
  · exact rippleAddOps_wires hN (fun i hi => ⟨
      by rw [show scr + L + i = scr + (L + i) by omega]; exact hscr (L + i) (by omega),
      by rw [show scr + 3 * L + 1 + i = scr + (3 * L + 1 + i) by omega]; exact hscr (3 * L + 1 + i) (by omega),
      by rw [show scr + 4 * L + 1 + i = scr + (4 * L + 1 + i) by omega]; exact hscr (4 * L + 1 + i) (by omega),
      by rw [show scr + 5 * L + 1 + i = scr + (5 * L + 1 + i) by omega]; exact hscr (5 * L + 1 + i) (by omega),
      by rw [show scr + 5 * L + 1 + i + 1 = scr + (5 * L + 1 + i + 1) by omega]; exact hscr (5 * L + 1 + i + 1) (by omega)⟩) op h6

lemma modSubOps_wires {P : ℕ → Prop} {N aOff bOff dst scr M K L : ℕ} (hN : L ≤ N)
    (ha : ∀ i < L, P (aOff + i)) (hb : ∀ i < L, P (bOff + i))
    (hd : ∀ i < L, P (dst + i)) (hscr : ∀ j < 9 * L + 3, P (scr + j)) :
    ∀ op ∈ modSubOps (List.range N) aOff bOff dst scr M K L, opAllWires P op := by
  intro op hop; simp only [modSubOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | h2) | h3
  · exact modSubComp_wires hN ha hb (fun j hj => hscr j (by omega)) op h1
  · exact modReduceOps_wires hN hd (fun i hi => by rw [show scr + 4 * L + 1 + i = scr + (4 * L + 1 + i) by omega]; exact hscr (4 * L + 1 + i) (by omega))
      (fun j hj => by rw [show scr + 6 * L + 2 + j = scr + (6 * L + 2 + j) by omega]; exact hscr (6 * L + 2 + j) (by omega)) op h2
  · exact modSubComp_wires hN ha hb (fun j hj => hscr j (by omega)) op h3

lemma modSubOps_eval {W N aOff bOff dst scr M K L : ℕ} (hN : L ≤ N) (hL : 1 ≤ L)
    (ha : aOff + L ≤ W) (hb : bOff + L ≤ W) (hd : dst + L ≤ W) (hscr : scr + 9 * L + 3 ≤ W)
    (had : aOff + L ≤ dst ∨ dst + L ≤ aOff) (has : aOff + L ≤ scr ∨ scr + 9 * L + 3 ≤ aOff)
    (hbd : bOff + L ≤ dst ∨ dst + L ≤ bOff) (hbs : bOff + L ≤ scr ∨ scr + 9 * L + 3 ≤ bOff)
    (hds : dst + L ≤ scr ∨ scr + 9 * L + 3 ≤ dst)
    (hM1 : 1 ≤ M) (hML : 2 * M < 2 ^ L) (hK : K = 2 ^ L - M) (x y : ℕ) (hx : x < M) (hy : y < M)
    (s : ℕ → Bool) (ha_val : ∀ i < L, s (aOff + i) = x.testBit i)
    (hb_val : ∀ i < L, s (bOff + i) = y.testBit i) (hscr_zero : ∀ j < 9 * L + 3, s (scr + j) = false) :
    (∀ k, ¬ (dst ≤ k ∧ k < dst + L) → evalOps (modSubOps (List.range N) aOff bOff dst scr M K L) s k = s k) ∧
    (∀ k, dst ≤ k ∧ k < dst + L → evalOps (modSubOps (List.range N) aOff bOff dst scr M K L) s k = xor (s k) (((M + x - y) % M).testBit (k - dst))) := by
  let outP := fun k => dst ≤ k ∧ k < dst + L
  have hcompV : ∀ op ∈ modSubComp (List.range N) aOff bOff scr M L, ValidOp W op :=
    modSubComp_valid hN hL ha hb (by omega) (by omega) (by omega)
  have hcompW : ∀ op ∈ modSubComp (List.range N) aOff bOff scr M L, opAllWires (fun k => ¬ outP k) op :=
    modSubComp_wires hN (fun i hi => by dsimp [outP]; omega) (fun i hi => by dsimp [outP]; omega) (fun j hj => by dsimp [outP]; omega)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, evalOps (initConstOps (List.range N) scr M L) s = s1 := ⟨_, rfl⟩
  have hs1 : ∀ k, s1 k = if scr ≤ k ∧ k < scr + L then xor (s k) (M.testBit (k - scr)) else s k := by
    rw [← hs1_def]; exact initConstOps_eval hN s
  obtain ⟨s2, hs2_def⟩ : ∃ s2, evalOps (rippleAddOps (List.range N) scr aOff (scr + L) (scr + 2 * L) L) s1 = s2 := ⟨_, rfl⟩
  have hs2 : ∀ k, s2 k =
      if scr + L ≤ k ∧ k < scr + L + L then (M + x + (false : Bool).toNat).testBit (k - (scr + L))
      else if scr + 2 * L + 1 ≤ k ∧ k < scr + 2 * L + L + 1 then
        decide (2 ^ (k - (scr + 2 * L)) ≤ M % 2 ^ (k - (scr + 2 * L)) + x % 2 ^ (k - (scr + 2 * L)) + (false : Bool).toNat)
      else s1 k := by
    rw [← hs2_def]; apply rippleAddOps_eval hN (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) M x false s1
    · intro i hi; rw [hs1, if_pos (by omega), hscr_zero i (by omega), show scr + i - scr = i by omega, Bool.false_xor]
    · intro i hi; rw [hs1, if_neg (by omega)]; exact ha_val i hi
    · intro i hi; rw [hs1, if_neg (by omega)]; simpa [Nat.add_assoc] using hscr_zero (L + i) (by omega)
    · refine ⟨by rw [hs1, if_neg (by omega)]; exact hscr_zero (2 * L) (by omega),
        fun i hi => by rw [hs1, if_neg (by omega)]; simpa [Nat.add_assoc] using hscr_zero (2 * L + i + 1) (by omega)⟩
  obtain ⟨s3, hs3_def⟩ : ∃ s3, evalOps (cnotCopyOps (List.range N) bOff (scr + 3 * L + 1) L) s2 = s3 := ⟨_, rfl⟩
  have hs3 : ∀ k, s3 k = if scr + 3 * L + 1 ≤ k ∧ k < scr + 3 * L + 1 + L then xor (s2 k) (s2 (bOff + (k - (scr + 3 * L + 1)))) else s2 k := by
    rw [← hs3_def]; exact cnotCopyOps_eval hN (by omega) s2
  obtain ⟨s4, hs4_def⟩ : ∃ s4, evalOps (flipRangeOps (List.range N) (scr + 3 * L + 1) L) s3 = s4 := ⟨_, rfl⟩
  have hs4 : ∀ k, s4 k = if scr + 3 * L + 1 ≤ k ∧ k < scr + 3 * L + 1 + L then !s3 k else s3 k := by
    rw [← hs4_def]; exact flipRangeOps_eval hN s3
  obtain ⟨s5, hs5_def⟩ : ∃ s5, evalOp (opX (scr + 5 * L + 1)) s4 = s5 := ⟨_, rfl⟩
  have hs5 : ∀ k, s5 k = if k = scr + 5 * L + 1 then !s4 (scr + 5 * L + 1) else s4 k := by
    intro k; simp [← hs5_def, evalOp, Function.update_apply]
  obtain ⟨s6, hs6_def⟩ : ∃ s6, evalOps (modSubComp (List.range N) aOff bOff scr M L) s = s6 := ⟨_, rfl⟩
  have hs_comp_eq : s6 = evalOps (rippleAddOps (List.range N) (scr + L) (scr + 3 * L + 1) (scr + 4 * L + 1) (scr + 5 * L + 1) L) s5 := by
    rw [← hs6_def, modSubComp]; simp only [evalOps_append, evalOps_cons, evalOps_nil, hs1_def, hs2_def, hs3_def, hs4_def, hs5_def]
  have hs5_unchanged : ∀ k, ¬ (scr ≤ k ∧ k < scr + 6 * L + 2) → s5 k = s k := fun k hk => by
    rw [hs5, if_neg (by omega), hs4, if_neg (by omega), hs3, if_neg (by omega), hs2, if_neg (by omega), if_neg (by omega), hs1, if_neg (by omega)]
  have hs5_Mx : ∀ i < L, s5 (scr + L + i) = (M + x).testBit i := fun i hi => by
    rw [hs5, if_neg (by omega), hs4, if_neg (by omega), hs3, if_neg (by omega), hs2, if_pos (by omega),
      show scr + L + i - (scr + L) = i by omega, Bool.toNat_false, Nat.add_zero]
  have hs5_notY : ∀ i < L, s5 (scr + 3 * L + 1 + i) = (2 ^ L - 1 - y).testBit i := fun i hi => by
    rw [hs5, if_neg (by omega), hs4, if_pos (by omega), hs3, if_pos (by omega)]
    have hs2_zero : s2 (scr + 3 * L + 1 + i) = false := by
      rw [hs2, if_neg (by omega), if_neg (by omega), hs1, if_neg (by omega)]
      simpa [Nat.add_assoc] using hscr_zero (3 * L + 1 + i) (by omega)
    have hs2_b : s2 (bOff + (scr + 3 * L + 1 + i - (scr + 3 * L + 1))) = y.testBit i := by
      rw [show scr + 3 * L + 1 + i - (scr + 3 * L + 1) = i by omega, hs2, if_neg (by omega), if_neg (by omega), hs1, if_neg (by omega)]
      exact hb_val i hi
    rw [hs2_zero, hs2_b, Bool.false_xor]; exact (testBit_two_pow_sub_one_sub L y i (by omega) hi).symm
  have hs5_diff0 : ∀ i < L, s5 (scr + 4 * L + 1 + i) = false := fun i hi => by
    rw [hs5, if_neg (by omega), hs4, if_neg (by omega), hs3, if_neg (by omega), hs2, if_neg (by omega), if_neg (by omega), hs1, if_neg (by omega)]
    simpa [Nat.add_assoc] using hscr_zero (4 * L + 1 + i) (by omega)
  have hs5_c0 : s5 (scr + 5 * L + 1) = true ∧ ∀ i < L, s5 (scr + 5 * L + 1 + i + 1) = false := by
    refine ⟨?_, fun i hi => ?_⟩
    · rw [hs5, if_pos rfl, hs4, if_neg (by omega), hs3, if_neg (by omega), hs2, if_neg (by omega), if_neg (by omega), hs1, if_neg (by omega)]
      rw [show scr + 5 * L + 1 = scr + (5 * L + 1) by omega, hscr_zero (5 * L + 1) (by omega)]; rfl
    · rw [hs5, if_neg (by omega), hs4, if_neg (by omega), hs3, if_neg (by omega), hs2, if_neg (by omega), if_neg (by omega), hs1, if_neg (by omega)]
      simpa [Nat.add_assoc] using hscr_zero (5 * L + 1 + i + 1) (by omega)
  clear hs1_def hs2_def hs3_def hs4_def hs5_def
  have hs6_eval : ∀ k, s6 k =
      if scr + 4 * L + 1 ≤ k ∧ k < scr + 4 * L + 1 + L then
        (M + x + (2 ^ L - 1 - y) + (true : Bool).toNat).testBit (k - (scr + 4 * L + 1))
      else if scr + 5 * L + 2 ≤ k ∧ k < scr + 5 * L + 2 + L then
        decide (2 ^ (k - (scr + 5 * L + 1)) ≤ (M + x) % 2 ^ (k - (scr + 5 * L + 1)) +
          (2 ^ L - 1 - y) % 2 ^ (k - (scr + 5 * L + 1)) + (true : Bool).toNat)
      else s5 k := by
    rw [hs_comp_eq]
    have hrip := rippleAddOps_eval hN (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (M + x) (2 ^ L - 1 - y) true s5 hs5_Mx hs5_notY hs5_diff0 hs5_c0
    intro k
    have hk := hrip k
    rw [show scr + 5 * L + 1 + 1 = scr + 5 * L + 2 by omega,
      show scr + 5 * L + 1 + L + 1 = scr + 5 * L + 2 + L by omega] at hk
    by_cases ha : scr + 4 * L + 1 ≤ k ∧ k < scr + 4 * L + 1 + L
    · rw [if_pos ha] at hk ⊢; exact hk
    · rw [if_neg ha] at hk ⊢
      by_cases hb : scr + 5 * L + 2 ≤ k ∧ k < scr + 5 * L + 2 + L
      · rw [if_pos hb] at hk ⊢; exact hk
      · rw [if_neg hb] at hk ⊢; exact hk
  have hs6_sum : ∀ i < L, s6 (scr + 4 * L + 1 + i) = (M + x - y).testBit i := fun i hi => by
    rw [hs6_eval, if_pos (by omega), show scr + 4 * L + 1 + i - (scr + 4 * L + 1) = i by omega,
      Bool.toNat_true, show M + x + (2 ^ L - 1 - y) + 1 = 2 ^ L + (M + x - y) by omega]
    exact testBit_two_pow_add (M + x - y) L i hi
  have hs6_scr2 : ∀ j < 3 * L + 1, s6 (scr + 6 * L + 2 + j) = false := fun j hj => by
    rw [hs6_eval, if_neg (by omega), if_neg (by omega), hs5_unchanged _ (by omega)]
    simpa [Nat.add_assoc] using hscr_zero (6 * L + 2 + j) (by omega)
  have hred := modReduceOps_eval hN hL hd (by omega) (by omega) (by omega) (by omega) (by omega)
    hM1 hML hK (M + x - y) (by omega) s6 hs6_sum hs6_scr2
  have hb := evalOps_bennett_at outP (modSubComp (List.range N) aOff bOff scr M L)
    (modReduceOps (List.range N) dst (scr + 4 * L + 1) (scr + 6 * L + 2) K L) s hcompV hcompW
    (fun k hk => by rw [hs6_def]; exact hred.1 k hk)
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · dsimp only [modSubOps]; exact hb.1 k hk
  · dsimp only [modSubOps]; rw [hb.2 k hk, hs6_def, hred.2 k hk]
    have hs6_k : s6 k = s k := by rw [hs6_eval, if_neg (by omega), if_neg (by omega)]; exact hs5_unchanged k (by omega)
    rw [hs6_k]

def muxCopyOps (fuel : List ℕ) (ctrl aOff bOff dst len : ℕ) : List Op :=
  ctrlCopyOps fuel ctrl aOff dst len ++ [opX ctrl] ++ ctrlCopyOps fuel ctrl bOff dst len ++ [opX ctrl]

lemma muxCopyOps_valid {W N ctrl aOff bOff dst len : ℕ} (hN : len ≤ N)
    (hc : ctrl < W) (ha : aOff + len ≤ W) (hb : bOff + len ≤ W) (hd : dst + len ≤ W)
    (hca : ctrl < aOff ∨ aOff + len ≤ ctrl) (hcb : ctrl < bOff ∨ bOff + len ≤ ctrl)
    (hcd : ctrl < dst ∨ dst + len ≤ ctrl) (had : aOff + len ≤ dst ∨ dst + len ≤ aOff)
    (hbd : bOff + len ≤ dst ∨ dst + len ≤ bOff) :
    ∀ op ∈ muxCopyOps (List.range N) ctrl aOff bOff dst len, ValidOp W op := by
  intro op hop; simp only [muxCopyOps, List.mem_append, List.mem_singleton] at hop
  rcases hop with ((h1 | rfl) | h3) | rfl
  · exact ctrlCopyOps_valid hN hc ha hd hca hcd had op h1
  · exact Or.inl ⟨rfl, hc⟩
  · exact ctrlCopyOps_valid hN hc hb hd hcb hcd hbd op h3
  · exact Or.inl ⟨rfl, hc⟩

lemma muxCopyOps_wires {P : ℕ → Prop} {N ctrl aOff bOff dst len : ℕ} (hN : len ≤ N)
    (hc : P ctrl) (ha : ∀ i < len, P (aOff + i)) (hb : ∀ i < len, P (bOff + i))
    (hd : ∀ i < len, P (dst + i)) :
    ∀ op ∈ muxCopyOps (List.range N) ctrl aOff bOff dst len, opAllWires P op := by
  intro op hop; simp only [muxCopyOps, List.mem_append, List.mem_singleton] at hop
  rcases hop with ((h1 | rfl) | h3) | rfl
  · exact ctrlCopyOps_wires hN hc (fun i hi => ⟨ha i hi, hd i hi⟩) op h1
  · exact Or.inl ⟨rfl, hc⟩
  · exact ctrlCopyOps_wires hN hc (fun i hi => ⟨hb i hi, hd i hi⟩) op h3
  · exact Or.inl ⟨rfl, hc⟩

lemma muxCopyOps_eval {N ctrl aOff bOff dst len : ℕ} (hN : len ≤ N)
    (hca : ctrl < aOff ∨ aOff + len ≤ ctrl) (hcb : ctrl < bOff ∨ bOff + len ≤ ctrl)
    (hcd : ctrl < dst ∨ dst + len ≤ ctrl) (had : aOff + len ≤ dst ∨ dst + len ≤ aOff)
    (hbd : bOff + len ≤ dst ∨ dst + len ≤ bOff) (s : ℕ → Bool) :
    ∀ k, evalOps (muxCopyOps (List.range N) ctrl aOff bOff dst len) s k =
      if dst ≤ k ∧ k < dst + len then
        xor (s k) (if s ctrl then s (aOff + (k - dst)) else s (bOff + (k - dst)))
      else s k := by
  intro k
  simp only [muxCopyOps, evalOps_append, evalOps_cons, evalOps_nil]
  obtain ⟨s1, hs1_def⟩ : ∃ s1, evalOps (ctrlCopyOps (List.range N) ctrl aOff dst len) s = s1 := ⟨_, rfl⟩
  have hs1 : ∀ j, s1 j = if dst ≤ j ∧ j < dst + len then xor (s j) (s ctrl && s (aOff + (j - dst))) else s j := by
    rw [← hs1_def]; exact ctrlCopyOps_eval hN hca hcd had s
  obtain ⟨s2, hs2_def⟩ : ∃ s2, evalOp (opX ctrl) s1 = s2 := ⟨_, rfl⟩
  have hs2 : ∀ j, s2 j = if j = ctrl then !(s ctrl) else s1 j := fun j => by
    rw [← hs2_def]; simp only [evalOp, opX, ↓reduceIte, Function.update_apply]
    by_cases hj : j = ctrl
    · rw [hj, if_pos rfl, hs1, if_neg (by omega), if_pos rfl]
    · rw [if_neg hj, if_neg hj]
  rw [hs1_def, hs2_def]
  simp only [evalOp, opX, ↓reduceIte, Function.update_apply]
  simp_rw [ctrlCopyOps_eval hN hcb hcd hbd s2]
  by_cases hkc : k = ctrl
  · have hnotd : ¬ (dst ≤ ctrl ∧ ctrl < dst + len) := by omega
    simp only [hkc, hnotd, ↓reduceIte, hs2]
    cases s ctrl <;> rfl
  · by_cases hkd : dst ≤ k ∧ k < dst + len
    · have ha_ne : aOff + (k - dst) ≠ ctrl := by omega
      have hb_ne : bOff + (k - dst) ≠ ctrl := by omega
      have hb_not_dst : ¬ (dst ≤ bOff + (k - dst) ∧ bOff + (k - dst) < dst + len) := by omega
      simp only [hkc, hkd, ↓reduceIte, hs2, hs1, hb_ne, hb_not_dst]
      cases s ctrl <;> simp
    · simp only [hkc, hkd, ↓reduceIte, hs2, hs1]

lemma muxCopyOps_length (N ctrl aOff bOff dst len : ℕ) :
    (muxCopyOps (List.range N) ctrl aOff bOff dst len).length ≤ 2 * len + 2 := by
  simp [muxCopyOps, ctrlCopyOps, rangeFuel, List.length_map]
  have : ((List.range N).filter fun i => decide (i < len)).length ≤ len := by
    by_cases h : len ≤ N
    · rw [filter_range_lt_eq h, List.length_range]
    · have : (List.range N).filter (fun i => decide (i < len)) = List.range N :=
        List.filter_eq_self.mpr fun i hi => by rw [List.mem_range] at hi; exact decide_eq_true (by omega)
      rw [this, List.length_range]; omega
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

lemma digit_polyEvalFq (D : FieldData) (u : ℕ → ℕ) (hu : ∀ j < D.r, u j < D.p)
    (j : ℕ) (hj : j < D.r) :
    D.digit (polyEvalFq D u) j = u j := by
  let P : Polynomial (ZMod D.p) := ∑ i ∈ Finset.range D.r, Polynomial.C (u i : ZMod D.p) * Polynomial.X ^ i
  have hmk : AdjoinRoot.mk D.f P = polyEvalFq D u := by
    simp only [P, map_sum, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, polyEvalFq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_natCast]
  have hdeg : P.degree < D.f.degree := by
    rw [Polynomial.degree_eq_natDegree (Polynomial.Monic.ne_zero D.f_monic), D.f_deg,
      Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    exact Finset.sum_eq_zero fun i hi => if_neg (by rw [Finset.mem_range] at hi; omega)
  have hmod : AdjoinRoot.modByMonicHom D.f_monic (AdjoinRoot.mk D.f P) = P := by
    change (P %ₘ D.f) = P
    exact Polynomial.modByMonic_eq_self_iff D.f_monic |>.mpr hdeg
  unfold FieldData.digit
  rw [← hmk, hmod]
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp [ZMod.val_natCast, Nat.mod_eq_of_lt (hu j hj)]
  · intro i _ hne; simp [hne.symm]
  · intro hm; exact absurd (Finset.mem_range.mpr hj) hm

lemma polyEvalFq_add (D : FieldData) (u v : ℕ → ℕ) :
    polyEvalFq D u + polyEvalFq D v = polyEvalFq D (fun j => (u j + v j) % D.p) := by
  unfold polyEvalFq
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [natCast_mod_p_eq, Nat.cast_add, add_mul]

lemma polyEvalFq_sub (D : FieldData) (u v : ℕ → ℕ) (hu : ∀ j < D.r, u j < D.p) (hv : ∀ j < D.r, v j < D.p) :
    polyEvalFq D u - polyEvalFq D v = polyEvalFq D (fun j => (D.p + u j - v j) % D.p) := by
  unfold polyEvalFq
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjr := Finset.mem_range.mp hj
  rw [natCast_mod_p_eq, ← sub_mul]
  congr 1
  have hle : v j ≤ D.p + u j := by have := hv j hjr; omega
  have h0 : ((D.p : ℕ) : D.Fq) = 0 := by
    have := natCast_mod_p_eq D D.p; rw [Nat.mod_self, Nat.cast_zero] at this; exact this.symm
  zify [hle]
  rw [h0]; ring

lemma polyEvalFq_smul (D : FieldData) (c : ℕ) (u : ℕ → ℕ) :
    ((c : ℕ) : D.Fq) * polyEvalFq D u = polyEvalFq D (fun j => (c * u j) % D.p) := by
  unfold polyEvalFq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [natCast_mod_p_eq, Nat.cast_mul, mul_assoc]

lemma polyEvalFq_one (D : FieldData) :
    polyEvalFq D (fun j => if j = 0 then 1 else 0) = 1 := by
  unfold polyEvalFq
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj; simp [hj]
  · intro hm; exact absurd (Finset.mem_range.mpr D.hr) hm

lemma polyEvalFq_zero (D : FieldData) : polyEvalFq D (fun _ => 0) = 0 := by
  simp [polyEvalFq]

lemma polyEvalFq_mulX (D : FieldData) (u : ℕ → ℕ) :
    polyEvalFq D u * AdjoinRoot.root D.f =
      polyEvalFq D (fun j => ((if j = 0 then 0 else u (j - 1)) +
        u (D.r - 1) * ((D.p - (D.f.coeff j).val) % D.p)) % D.p) := by
  let X : D.Fq := AdjoinRoot.root D.f
  have hroot : Polynomial.aeval X D.f = 0 := by
    rw [AdjoinRoot.aeval_eq D.f, AdjoinRoot.mk_self]
  have hf_sum : D.f = Polynomial.X ^ D.r + ∑ j ∈ Finset.range D.r, Polynomial.C (D.f.coeff j) * Polynomial.X ^ j := by
    have hsplit := Polynomial.as_sum_range' D.f (D.r + 1) (by rw [D.f_deg]; omega)
    rw [Finset.sum_range_succ] at hsplit
    simp only [← Polynomial.C_mul_X_pow_eq_monomial] at hsplit
    have hlead : Polynomial.C (D.f.coeff D.r) * Polynomial.X ^ D.r = Polynomial.X ^ D.r := by
      have hm : D.f.leadingCoeff = 1 := D.f_monic
      rw [Polynomial.leadingCoeff, D.f_deg] at hm
      simp [hm]
    rw [hlead, add_comm] at hsplit
    exact hsplit
  have hXr : X ^ D.r = ∑ j ∈ Finset.range D.r, (((D.p - (D.f.coeff j).val) % D.p : ℕ) : D.Fq) * X ^ j := by
    have h0 : Polynomial.aeval X (Polynomial.X ^ D.r + ∑ j ∈ Finset.range D.r, Polynomial.C (D.f.coeff j) * Polynomial.X ^ j) = 0 := by
      rw [← hf_sum]; exact hroot
    simp only [map_add, map_sum, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at h0
    have hneg : X ^ D.r = - ∑ j ∈ Finset.range D.r, algebraMap (ZMod D.p) D.Fq (D.f.coeff j) * X ^ j :=
      eq_neg_of_add_eq_zero_left h0
    rw [hneg, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← neg_mul]; congr 1
    rw [natCast_mod_p_eq]
    have hval := ZMod.natCast_zmod_val (D.f.coeff j)
    have hle : (D.f.coeff j).val ≤ D.p := (ZMod.val_lt _).le
    have hp0 : ((D.p : ℕ) : D.Fq) = 0 := by
      have := natCast_mod_p_eq D D.p; rw [Nat.mod_self, Nat.cast_zero] at this; exact this.symm
    have hcast : ((D.p - (D.f.coeff j).val : ℕ) : D.Fq) = -(((D.f.coeff j).val : ℕ) : D.Fq) := by
      zify [hle]; rw [hp0]; ring
    rw [hcast, ← map_natCast (AdjoinRoot.of D.f), hval]
    rfl
  unfold polyEvalFq
  rw [Finset.sum_mul]
  have hr_pos : 0 < D.r := D.hr
  have hsplit_lhs : (∑ j ∈ Finset.range D.r, ((u j : ℕ) : D.Fq) * X ^ j * X) =
      (∑ j ∈ Finset.range (D.r - 1), ((u j : ℕ) : D.Fq) * X ^ (j + 1)) +
        ((u (D.r - 1) : ℕ) : D.Fq) * X ^ D.r := by
    conv_lhs => rw [show D.r = (D.r - 1) + 1 by omega, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => by rw [mul_assoc, ← pow_succ]
    · rw [mul_assoc, ← pow_succ, show D.r - 1 + 1 = D.r by omega]
  have hshift : (∑ j ∈ Finset.range (D.r - 1), ((u j : ℕ) : D.Fq) * X ^ (j + 1)) =
      ∑ j ∈ Finset.range D.r, (if j = 0 then (0 : D.Fq) else ((u (j - 1) : ℕ) : D.Fq)) * X ^ j := by
    have : D.r - 1 + 1 = D.r := by omega
    rw [show Finset.range D.r = Finset.range (D.r - 1 + 1) by rw [this], Finset.sum_range_succ']
    simp only [↓reduceIte, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  rw [hsplit_lhs, hshift, hXr, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [X]
  simp only [natCast_mod_p_eq, Nat.cast_add, Nat.cast_mul, mul_assoc, add_mul]
  cases j with
  | zero => simp
  | succ k => simp

def modMulScrW (L : ℕ) : ℕ := 3 * L * L + 8 * L + 2

def modMulStepOps (fuel : List ℕ) (aOff scr K L j : ℕ) : List Op :=
  let accBase := scr
  let dblBase := scr + (L + 1) * L
  let sumBase := scr + 2 * (L + 1) * L
  let tmp := scr + (3 * L + 2) * L
  let mScr := scr + (3 * L + 3) * L
  modAddOps fuel (accBase + j * L) (dblBase + j * L) (sumBase + j * L) mScr K L ++
  muxCopyOps fuel (aOff + j) (sumBase + j * L) (accBase + j * L) (accBase + (j + 1) * L) L ++
  cnotCopyOps fuel (dblBase + j * L) tmp L ++
  modAddOps fuel (dblBase + j * L) tmp (dblBase + (j + 1) * L) mScr K L ++
  cnotCopyOps fuel (dblBase + j * L) tmp L

def modMulPComp (fuel : List ℕ) (aOff bOff scr K L : ℕ) : List Op :=
  cnotCopyOps fuel bOff (scr + (L + 1) * L) L ++
  (rangeFuel fuel L).flatMap (modMulStepOps fuel aOff scr K L)

def modMulPOps (fuel : List ℕ) (aOff bOff dst scr K L : ℕ) : List Op :=
  modMulPComp fuel aOff bOff scr K L ++
  cnotCopyOps fuel (scr + L * L) dst L ++
  (modMulPComp fuel aOff bOff scr K L).reverse

lemma modMulStepOps_valid {W N aOff scr K L j : ℕ} (hN : L ≤ N) (hL : 1 ≤ L) (hj : j < L)
    (ha : aOff + L ≤ W) (hscr : scr + modMulScrW L ≤ W)
    (has : aOff + L ≤ scr ∨ scr + modMulScrW L ≤ aOff) :
    ∀ op ∈ modMulStepOps (List.range N) aOff scr K L j, ValidOp W op := by
  have hj1 : j * L + L ≤ L * L := by
    calc j * L + L = (j + 1) * L := by ring
      _ ≤ L * L := Nat.mul_le_mul_right L hj
  have hL1L : (L + 1) * L = L * L + L := by ring
  have h2L1L : 2 * (L + 1) * L = 2 * (L * L) + 2 * L := by ring
  have h3L2L : (3 * L + 2) * L = 3 * (L * L) + 2 * L := by ring
  have h3L3L : (3 * L + 3) * L = 3 * (L * L) + 3 * L := by ring
  have hjL_eq : (j + 1) * L = j * L + L := by ring
  have hscrW : modMulScrW L = 3 * (L * L) + 8 * L + 2 := by dsimp [modMulScrW]; ring
  rw [hscrW] at hscr has
  intro op hop
  simp only [modMulStepOps, List.mem_append] at hop
  rcases hop with (((h1 | h2) | h3) | h4) | h5
  · exact modAddOps_valid hN hL (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) op h1
  · exact muxCopyOps_valid hN (by omega) (by omega) (by omega) (by omega)
      (by rcases has with h | h <;> [left; right] <;> omega)
      (by rcases has with h | h <;> [left; right] <;> omega)
      (by rcases has with h | h <;> [left; right] <;> omega)
      (Or.inr (by omega)) (Or.inl (by omega)) op h2
  · exact cnotCopyOps_valid hN (by omega) (by omega) (Or.inl (by omega)) op h3
  · exact modAddOps_valid hN hL (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) op h4
  · exact cnotCopyOps_valid hN (by omega) (by omega) (Or.inl (by omega)) op h5

lemma modMulStepOps_wires {P : ℕ → Prop} {N aOff scr K L j : ℕ} (hN : L ≤ N) (hj : j < L)
    (ha : ∀ i < L, P (aOff + i)) (hscr : ∀ k < modMulScrW L, P (scr + k)) :
    ∀ op ∈ modMulStepOps (List.range N) aOff scr K L j, opAllWires P op := by
  have hj1 : j * L + L ≤ L * L := by
    calc j * L + L = (j + 1) * L := by ring
      _ ≤ L * L := Nat.mul_le_mul_right L hj
  have hL1L : (L + 1) * L = L * L + L := by ring
  have h2L1L : 2 * (L + 1) * L = 2 * (L * L) + 2 * L := by ring
  have h3L2L : (3 * L + 2) * L = 3 * (L * L) + 2 * L := by ring
  have h3L3L : (3 * L + 3) * L = 3 * (L * L) + 3 * L := by ring
  have hjL_eq : (j + 1) * L = j * L + L := by ring
  have hscrW : modMulScrW L = 3 * (L * L) + 8 * L + 2 := by dsimp [modMulScrW]; ring
  have hmem : ∀ off len, off + len ≤ modMulScrW L → ∀ i < len, P (scr + off + i) := by
    intro off len hle i hi
    rw [show scr + off + i = scr + (off + i) by omega]
    exact hscr (off + i) (by omega)
  have hmem2 : ∀ a b len, a + b + len ≤ modMulScrW L → ∀ i < len, P (scr + a + b + i) := by
    intro a b len hle i hi
    rw [show scr + a + b + i = scr + (a + b + i) by omega]
    exact hscr (a + b + i) (by omega)
  have hscr_exp : (3 * L + 3) * L + (5 * L + 2) ≤ modMulScrW L := by omega
  intro op hop
  simp only [modMulStepOps, List.mem_append] at hop
  rcases hop with (((h1 | h2) | h3) | h4) | h5
  · exact modAddOps_wires hN (hmem (j * L) L (by omega))
      (hmem2 ((L + 1) * L) (j * L) L (by omega))
      (hmem2 (2 * (L + 1) * L) (j * L) L (by omega))
      (hmem ((3 * L + 3) * L) (5 * L + 2) hscr_exp) op h1
  · exact muxCopyOps_wires hN (ha j hj)
      (hmem2 (2 * (L + 1) * L) (j * L) L (by omega))
      (hmem (j * L) L (by omega))
      (hmem ((j + 1) * L) L (by omega)) op h2
  · exact cnotCopyOps_wires hN (fun i hi => ⟨hmem2 ((L + 1) * L) (j * L) L (by omega) i hi,
      hmem ((3 * L + 2) * L) L (by omega) i hi⟩) op h3
  · exact modAddOps_wires hN (hmem2 ((L + 1) * L) (j * L) L (by omega))
      (hmem ((3 * L + 2) * L) L (by omega))
      (hmem2 ((L + 1) * L) ((j + 1) * L) L (by omega))
      (hmem ((3 * L + 3) * L) (5 * L + 2) hscr_exp) op h4
  · exact cnotCopyOps_wires hN (fun i hi => ⟨hmem2 ((L + 1) * L) (j * L) L (by omega) i hi,
      hmem ((3 * L + 2) * L) L (by omega) i hi⟩) op h5

lemma modMulPComp_valid {W N aOff bOff scr K L : ℕ} (hN : L ≤ N) (hL : 1 ≤ L)
    (ha : aOff + L ≤ W) (hb : bOff + L ≤ W) (hscr : scr + modMulScrW L ≤ W)
    (has : aOff + L ≤ scr ∨ scr + modMulScrW L ≤ aOff)
    (hbs : bOff + L ≤ scr ∨ scr + modMulScrW L ≤ bOff) :
    ∀ op ∈ modMulPComp (List.range N) aOff bOff scr K L, ValidOp W op := by
  have hscr_dbl : scr + (L + 1) * L + L ≤ scr + modMulScrW L := by
    have h1 : (L + 1) * L = L * L + L := by ring
    have h2 : modMulScrW L = 3 * (L * L) + 8 * L + 2 := by dsimp [modMulScrW]; ring
    omega
  intro op hop
  simp only [modMulPComp, rangeFuel_eq_range hN, List.mem_append, List.mem_flatMap, List.mem_range] at hop
  rcases hop with h1 | ⟨j, hj, h2⟩
  · exact cnotCopyOps_valid hN hb (by omega) (by rcases hbs with h | h <;> [left; right] <;> omega) op h1
  · exact modMulStepOps_valid hN hL hj ha hscr has op h2

lemma modMulPComp_wires {P : ℕ → Prop} {N aOff bOff scr K L : ℕ} (hN : L ≤ N)
    (ha : ∀ i < L, P (aOff + i)) (hb : ∀ i < L, P (bOff + i))
    (hscr : ∀ k < modMulScrW L, P (scr + k)) :
    ∀ op ∈ modMulPComp (List.range N) aOff bOff scr K L, opAllWires P op := by
  have hscr_dbl : (L + 1) * L + L ≤ modMulScrW L := by
    have h1 : (L + 1) * L = L * L + L := by ring
    have h2 : modMulScrW L = 3 * (L * L) + 8 * L + 2 := by dsimp [modMulScrW]; ring
    omega
  intro op hop
  simp only [modMulPComp, rangeFuel_eq_range hN, List.mem_append, List.mem_flatMap, List.mem_range] at hop
  rcases hop with h1 | ⟨j, hj, h2⟩
  · exact cnotCopyOps_wires hN (fun i hi => ⟨hb i hi, by
      rw [show scr + (L + 1) * L + i = scr + ((L + 1) * L + i) by omega]
      exact hscr _ (by omega)⟩) op h1
  · exact modMulStepOps_wires hN hj ha hscr op h2

lemma modMulPOps_valid {W N aOff bOff dst scr K L : ℕ} (hN : L ≤ N) (hL : 1 ≤ L)
    (ha : aOff + L ≤ W) (hb : bOff + L ≤ W) (hd : dst + L ≤ W) (hscr : scr + modMulScrW L ≤ W)
    (has : aOff + L ≤ scr ∨ scr + modMulScrW L ≤ aOff)
    (hbs : bOff + L ≤ scr ∨ scr + modMulScrW L ≤ bOff)
    (hds : dst + L ≤ scr ∨ scr + modMulScrW L ≤ dst) :
    ∀ op ∈ modMulPOps (List.range N) aOff bOff dst scr K L, ValidOp W op := by
  have hscr_acc : scr + L * L + L ≤ scr + modMulScrW L := by
    have h2 : modMulScrW L = 3 * (L * L) + 8 * L + 2 := by dsimp [modMulScrW]; ring
    omega
  intro op hop; simp only [modMulPOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | h2) | h3
  · exact modMulPComp_valid hN hL ha hb hscr has hbs op h1
  · exact cnotCopyOps_valid hN (by omega) hd (by rcases hds with h | h <;> [right; left] <;> omega) op h2
  · exact modMulPComp_valid hN hL ha hb hscr has hbs op h3

lemma modMulPOps_wires {P : ℕ → Prop} {N aOff bOff dst scr K L : ℕ} (hN : L ≤ N)
    (ha : ∀ i < L, P (aOff + i)) (hb : ∀ i < L, P (bOff + i)) (hd : ∀ i < L, P (dst + i))
    (hscr : ∀ k < modMulScrW L, P (scr + k)) :
    ∀ op ∈ modMulPOps (List.range N) aOff bOff dst scr K L, opAllWires P op := by
  have hscr_acc : L * L + L ≤ modMulScrW L := by
    have h2 : modMulScrW L = 3 * (L * L) + 8 * L + 2 := by dsimp [modMulScrW]; ring
    omega
  intro op hop; simp only [modMulPOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | h2) | h3
  · exact modMulPComp_wires hN ha hb hscr op h1
  · exact cnotCopyOps_wires hN (fun i hi => ⟨by
      rw [show scr + L * L + i = scr + (L * L + i) by omega]; exact hscr _ (by omega), hd i hi⟩) op h2
  · exact modMulPComp_wires hN ha hb hscr op h3

lemma sum_testBit_mul (a b L : ℕ) (ha : a < 2 ^ L) :
    (∑ i ∈ Finset.range L, if a.testBit i then 2 ^ i * b else 0) = a * b := by
  induction L generalizing a with
  | zero => simp at ha; subst ha; simp
  | succ L ih =>
    have ha2 : a / 2 < 2 ^ L := Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ'] at ha; omega)
    rw [Finset.sum_range_succ']
    have ih' := ih (a / 2) ha2
    have hshift : (∑ x ∈ Finset.range L, if a.testBit (x + 1) then 2 ^ (x + 1) * b else 0) =
        2 * (∑ x ∈ Finset.range L, if (a / 2).testBit x then 2 ^ x * b else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Nat.testBit_succ, Nat.pow_succ']
      split_ifs <;> ring
    rw [hshift, ih', Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
    · rw [h0]; simp only [Nat.zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
      conv_rhs => rw [show a = 2 * (a / 2) by omega]
      ring
    · rw [h1]; simp only [decide_true, ↓reduceIte, pow_zero, one_mul]
      conv_rhs => rw [show a = 2 * (a / 2) + 1 by omega]
      ring

lemma modMulStepOps_eval {W N aOff scr M K L j : ℕ} (hN : L ≤ N) (hL : 1 ≤ L) (hj : j < L)
    (ha : aOff + L ≤ W) (hscr : scr + modMulScrW L ≤ W)
    (has : aOff + L ≤ scr ∨ scr + modMulScrW L ≤ aOff)
    (hM1 : 1 ≤ M) (hML : 2 * M < 2 ^ L) (hK : K = 2 ^ L - M)
    (x y acc dbl : ℕ) (hacc : acc < M) (hdbl : dbl < M)
    (s : ℕ → Bool)
    (ha_val : ∀ i < L, s (aOff + i) = x.testBit i)
    (hacc_val : ∀ i < L, s (scr + j * L + i) = acc.testBit i)
    (hdbl_val : ∀ i < L, s (scr + (L + 1) * L + j * L + i) = dbl.testBit i)
    (hacc1_zero : ∀ i < L, s (scr + (j + 1) * L + i) = false)
    (hdbl1_zero : ∀ i < L, s (scr + (L + 1) * L + (j + 1) * L + i) = false)
    (hsum_zero : ∀ i < L, s (scr + 2 * (L + 1) * L + j * L + i) = false)
    (htmp_zero : ∀ i < L, s (scr + (3 * L + 2) * L + i) = false)
    (hmScr_zero : ∀ t < 5 * L + 2, s (scr + (3 * L + 3) * L + t) = false) :
    let st := evalOps (modMulStepOps (List.range N) aOff scr K L j) s
    (∀ k, k < scr ∨ scr + modMulScrW L ≤ k → st k = s k) ∧
    (∀ i < L, st (scr + (j + 1) * L + i) = ((acc + (if x.testBit j then dbl else 0)) % M).testBit i) ∧
    (∀ i < L, st (scr + (L + 1) * L + (j + 1) * L + i) = ((2 * dbl) % M).testBit i) ∧
    (∀ i < L, st (scr + (3 * L + 2) * L + i) = false) ∧
    (∀ t < 5 * L + 2, st (scr + (3 * L + 3) * L + t) = false) ∧
    (∀ m ≤ j, ∀ i < L, st (scr + m * L + i) = s (scr + m * L + i)) ∧
    (∀ m ≤ j, ∀ i < L, st (scr + (L + 1) * L + m * L + i) = s (scr + (L + 1) * L + m * L + i)) ∧
    (∀ m, j < m → m < L → ∀ i < L, st (scr + (L + 1) * L + (m + 1) * L + i) = s (scr + (L + 1) * L + (m + 1) * L + i)) ∧
    (∀ m, j < m → m < L → ∀ i < L, st (scr + (m + 1) * L + i) = s (scr + (m + 1) * L + i)) ∧
    (∀ m, j < m → m < L → ∀ i < L, st (scr + 2 * (L + 1) * L + m * L + i) = s (scr + 2 * (L + 1) * L + m * L + i)) := by
  have hj1 : j * L + L ≤ L * L := by
    calc j * L + L = (j + 1) * L := by ring
      _ ≤ L * L := Nat.mul_le_mul_right L hj
  have hL1L : (L + 1) * L = L * L + L := by ring
  have h2L1L : 2 * (L + 1) * L = 2 * (L * L) + 2 * L := by ring
  have h3L2L : (3 * L + 2) * L = 3 * (L * L) + 2 * L := by ring
  have h3L3L : (3 * L + 3) * L = 3 * (L * L) + 3 * L := by ring
  have hjL_eq : (j + 1) * L = j * L + L := by ring
  have hscrW : modMulScrW L = 3 * (L * L) + 8 * L + 2 := by dsimp [modMulScrW]; ring
  have hscr_exp : scr + (3 * L + 3) * L + (5 * L + 2) ≤ scr + modMulScrW L := by omega
  let accBase := scr
  let dblBase := scr + (L + 1) * L
  let sumBase := scr + 2 * (L + 1) * L
  let tmp := scr + (3 * L + 2) * L
  let mScr := scr + (3 * L + 3) * L
  obtain ⟨s1, hs1_def⟩ : ∃ s1, evalOps (modAddOps (List.range N) (accBase + j * L) (dblBase + j * L) (sumBase + j * L) mScr K L) s = s1 := ⟨_, rfl⟩
  have hm1 := modAddOps_eval (W := W) (aOff := accBase + j * L) (bOff := dblBase + j * L) (dst := sumBase + j * L) (scr := mScr)
    hN hL (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    hM1 hML hK acc dbl hacc hdbl s hacc_val hdbl_val hmScr_zero
  have hs1_out : ∀ k, ¬ (sumBase + j * L ≤ k ∧ k < sumBase + j * L + L) → s1 k = s k := fun k hk => by
    rw [← hs1_def]; exact hm1.1 k hk
  have hs1_in : ∀ i < L, s1 (sumBase + j * L + i) = ((acc + dbl) % M).testBit i := fun i hi => by
    rw [← hs1_def, hm1.2 _ (by omega), show sumBase + j * L + i - (sumBase + j * L) = i by omega, hsum_zero i hi, Bool.false_xor]
  obtain ⟨s2, hs2_def⟩ : ∃ s2, evalOps (muxCopyOps (List.range N) (aOff + j) (sumBase + j * L) (accBase + j * L) (accBase + (j + 1) * L) L) s1 = s2 := ⟨_, rfl⟩
  have hs2 : ∀ k, s2 k =
      if accBase + (j + 1) * L ≤ k ∧ k < accBase + (j + 1) * L + L then
        xor (s1 k) (if s1 (aOff + j) then s1 (sumBase + j * L + (k - (accBase + (j + 1) * L))) else s1 (accBase + j * L + (k - (accBase + (j + 1) * L))))
      else s1 k := by
    rw [← hs2_def]; exact muxCopyOps_eval hN (by rcases has with h | h <;> [left; right] <;> omega)
      (by rcases has with h | h <;> [left; right] <;> omega)
      (by rcases has with h | h <;> [left; right] <;> omega)
      (Or.inr (by omega)) (Or.inl (by omega)) s1
  obtain ⟨s3, hs3_def⟩ : ∃ s3, evalOps (cnotCopyOps (List.range N) (dblBase + j * L) tmp L) s2 = s3 := ⟨_, rfl⟩
  have hs3 : ∀ k, s3 k = if tmp ≤ k ∧ k < tmp + L then xor (s2 k) (s2 (dblBase + j * L + (k - tmp))) else s2 k := by
    rw [← hs3_def]; exact cnotCopyOps_eval hN (Or.inl (by omega)) s2
  obtain ⟨s4, hs4_def⟩ : ∃ s4, evalOps (modAddOps (List.range N) (dblBase + j * L) tmp (dblBase + (j + 1) * L) mScr K L) s3 = s4 := ⟨_, rfl⟩
  have hs3_dbl : ∀ i < L, s3 (dblBase + j * L + i) = dbl.testBit i := fun i hi => by
    rw [hs3, if_neg (by omega), hs2, if_neg (by omega), hs1_out _ (by omega)]
    exact hdbl_val i hi
  have hs3_tmp : ∀ i < L, s3 (tmp + i) = dbl.testBit i := fun i hi => by
    rw [hs3, if_pos (by omega), show tmp + i - tmp = i by omega, hs2, if_neg (by omega), hs1_out _ (by omega),
      hs2, if_neg (by omega), hs1_out _ (by omega), htmp_zero i hi, hdbl_val i hi, Bool.false_xor]
  have hs3_mScr : ∀ t < 5 * L + 2, s3 (mScr + t) = false := fun t ht => by
    rw [hs3, if_neg (by omega), hs2, if_neg (by omega), hs1_out _ (by omega)]
    exact hmScr_zero t ht
  have hm4 := modAddOps_eval (W := W) (aOff := dblBase + j * L) (bOff := tmp) (dst := dblBase + (j + 1) * L) (scr := mScr)
    hN hL (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    hM1 hML hK dbl dbl hdbl hdbl s3 hs3_dbl hs3_tmp hs3_mScr
  have hs4_out : ∀ k, ¬ (dblBase + (j + 1) * L ≤ k ∧ k < dblBase + (j + 1) * L + L) → s4 k = s3 k := fun k hk => by
    rw [← hs4_def]; exact hm4.1 k hk
  have hs4_in : ∀ i < L, s4 (dblBase + (j + 1) * L + i) = ((2 * dbl) % M).testBit i := fun i hi => by
    rw [← hs4_def, hm4.2 _ (by omega), show dblBase + (j + 1) * L + i - (dblBase + (j + 1) * L) = i by omega,
      hs3, if_neg (by omega), hs2, if_neg (by omega), hs1_out _ (by omega), hdbl1_zero i hi, Bool.false_xor, two_mul]
  obtain ⟨s5, hs5_def⟩ : ∃ s5, evalOps (cnotCopyOps (List.range N) (dblBase + j * L) tmp L) s4 = s5 := ⟨_, rfl⟩
  have hs5 : ∀ k, s5 k = if tmp ≤ k ∧ k < tmp + L then xor (s4 k) (s4 (dblBase + j * L + (k - tmp))) else s4 k := by
    rw [← hs5_def]; exact cnotCopyOps_eval hN (Or.inl (by omega)) s4
  have hst_eq : evalOps (modMulStepOps (List.range N) aOff scr K L j) s = s5 := by
    dsimp only [accBase, dblBase, sumBase, tmp, mScr] at hs1_def hs2_def hs3_def hs4_def hs5_def
    dsimp only [modMulStepOps]
    rw [evalOps_append, evalOps_append, evalOps_append, evalOps_append,
      hs1_def, hs2_def, hs3_def, hs4_def, hs5_def]
  dsimp only
  rw [hst_eq]
  have hs5_unchanged : ∀ k, k < scr + (j + 1) * L ∨ (scr + (j + 1) * L + L ≤ k ∧ k < dblBase + (j + 1) * L) ∨
      (dblBase + (j + 1) * L + L ≤ k ∧ k < sumBase + j * L) ∨
      (sumBase + j * L + L ≤ k ∧ k < tmp) ∨ tmp + L ≤ k → s5 k = s k := fun k hk => by
    rw [hs5, if_neg (by omega), hs4_out _ (by omega), hs3, if_neg (by omega), hs2, if_neg (by omega), hs1_out _ (by omega)]
  clear hs1_def hs2_def hs3_def hs4_def hs5_def hm1 hm4
  refine ⟨fun k hk => hs5_unchanged k (by rcases hk with h | h; exact Or.inl (by omega); exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))),
    fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun t ht => ?_,
    fun m hm i hi => ?_, fun m hm i hi => ?_, fun m hm1 hm2 i hi => ?_, fun m hm1 hm2 i hi => ?_, fun m hm1 hm2 i hi => ?_⟩
  · rw [hs5, if_neg (by omega), hs4_out _ (by omega), hs3, if_neg (by omega), hs2, if_pos (by omega),
      show accBase + (j + 1) * L + i - (accBase + (j + 1) * L) = i by omega,
      hs1_out _ (by omega), hacc1_zero i hi, Bool.false_xor,
      hs1_out (aOff + j) (by rcases has with h | h <;> omega), ha_val j hj]
    cases hx : x.testBit j
    · rw [hs1_out (accBase + j * L + i) (by omega)]
      dsimp only [accBase]
      rw [hacc_val i hi]
      simp [Nat.mod_eq_of_lt hacc]
    · simp [hs1_in i hi]
  · rw [hs5, if_neg (by omega), hs4_in i hi]
  · rw [hs5, if_pos (by omega), show tmp + i - tmp = i by omega, hs4_out _ (by omega), hs4_out _ (by omega),
      hs3_tmp i hi, hs3_dbl i hi, Bool.xor_self]
  · rw [hs5, if_neg (by omega), hs4_out _ (by omega), hs3, if_neg (by omega), hs2, if_neg (by omega),
      hs1_out _ (by omega), hmScr_zero t ht]
  · have hmj : m * L ≤ j * L := Nat.mul_le_mul_right L hm
    exact hs5_unchanged _ (by left; omega)
  · have hmj : m * L + L ≤ (j + 1) * L := by
      calc m * L + L = (m + 1) * L := by ring
        _ ≤ (j + 1) * L := Nat.mul_le_mul_right L (by omega)
    have hj2 : (j + 2) * L ≤ (L + 1) * L := Nat.mul_le_mul_right L (by omega)
    have hj2_eq : (j + 2) * L = (j + 1) * L + L := by ring
    exact hs5_unchanged _ (by right; left; omega)
  · have h1 : (j + 2) * L ≤ (m + 1) * L := Nat.mul_le_mul_right L (by omega)
    have h2 : (m + 2) * L ≤ (L + 1) * L := Nat.mul_le_mul_right L (by omega)
    have h1_eq : (j + 2) * L = (j + 1) * L + L := by ring
    have h2_eq : (m + 2) * L = (m + 1) * L + L := by ring
    exact hs5_unchanged _ (by right; right; left; omega)
  · have h1 : (j + 2) * L ≤ (m + 1) * L := Nat.mul_le_mul_right L (by omega)
    have h2 : (m + 2) * L ≤ (L + 1) * L := Nat.mul_le_mul_right L (by omega)
    have h1_eq : (j + 2) * L = (j + 1) * L + L := by ring
    have h2_eq : (m + 2) * L = (m + 1) * L + L := by ring
    exact hs5_unchanged _ (by right; left; omega)
  · have h1 : (j + 1) * L ≤ m * L := Nat.mul_le_mul_right L (by omega)
    have h2 : (m + 1) * L ≤ L * L := Nat.mul_le_mul_right L (by omega)
    have h2_eq : (m + 1) * L = m * L + L := by ring
    exact hs5_unchanged _ (by right; right; right; left; omega)

lemma modMulPOps_eval {W N aOff bOff dst scr M K L : ℕ} (hN : L ≤ N) (hL : 1 ≤ L)
    (ha : aOff + L ≤ W) (hb : bOff + L ≤ W) (hd : dst + L ≤ W) (hscr : scr + modMulScrW L ≤ W)
    (had : aOff + L ≤ dst ∨ dst + L ≤ aOff) (has : aOff + L ≤ scr ∨ scr + modMulScrW L ≤ aOff)
    (hbd : bOff + L ≤ dst ∨ dst + L ≤ bOff) (hbs : bOff + L ≤ scr ∨ scr + modMulScrW L ≤ bOff)
    (hds : dst + L ≤ scr ∨ scr + modMulScrW L ≤ dst)
    (hM1 : 1 ≤ M) (hML : 2 * M < 2 ^ L) (hK : K = 2 ^ L - M) (x y : ℕ) (hx : x < M) (hy : y < M)
    (s : ℕ → Bool)
    (ha_val : ∀ i < L, s (aOff + i) = x.testBit i)
    (hb_val : ∀ i < L, s (bOff + i) = y.testBit i)
    (hscr_zero : ∀ j < modMulScrW L, s (scr + j) = false) :
    (∀ k, ¬ (dst ≤ k ∧ k < dst + L) → evalOps (modMulPOps (List.range N) aOff bOff dst scr K L) s k = s k) ∧
    (∀ k, dst ≤ k ∧ k < dst + L → evalOps (modMulPOps (List.range N) aOff bOff dst scr K L) s k = xor (s k) (((x * y) % M).testBit (k - dst))) := by
  let outP := fun k => dst ≤ k ∧ k < dst + L
  have hLL : L ≤ L * L := Nat.le_mul_of_pos_left L hL
  have hL1L : (L + 1) * L = L * L + L := by ring
  have h2L1L : 2 * (L + 1) * L = 2 * (L * L) + 2 * L := by ring
  have h3L2L : (3 * L + 2) * L = 3 * (L * L) + 2 * L := by ring
  have h3L3L : (3 * L + 3) * L = 3 * (L * L) + 3 * L := by ring
  have hscrW : modMulScrW L = 3 * (L * L) + 8 * L + 2 := by dsimp [modMulScrW]; ring
  have hcompV : ∀ op ∈ modMulPComp (List.range N) aOff bOff scr K L, ValidOp W op :=
    modMulPComp_valid hN hL ha hb hscr has hbs
  have hcompW : ∀ op ∈ modMulPComp (List.range N) aOff bOff scr K L, opAllWires (fun k => ¬ outP k) op :=
    modMulPComp_wires hN (fun i hi => by dsimp [outP]; omega) (fun i hi => by dsimp [outP]; omega)
      (fun j hj => by dsimp [outP]; omega)
  obtain ⟨s0, hs0_def⟩ : ∃ s0, evalOps (cnotCopyOps (List.range N) bOff (scr + (L + 1) * L) L) s = s0 := ⟨_, rfl⟩
  have hs0 : ∀ k, s0 k = if scr + (L + 1) * L ≤ k ∧ k < scr + (L + 1) * L + L then xor (s k) (s (bOff + (k - (scr + (L + 1) * L)))) else s k := by
    rw [← hs0_def]; exact cnotCopyOps_eval hN (by rcases hbs with h | h <;> [left; right] <;> omega) s
  have hs0_a : ∀ i < L, s0 (aOff + i) = x.testBit i := fun i hi => by
    rw [hs0, if_neg (by rcases has with h | h <;> omega)]
    exact ha_val i hi
  have hinv : ∀ m ≤ L,
      let st := evalOps ((List.range m).flatMap (modMulStepOps (List.range N) aOff scr K L)) s0
      (∀ k, k < scr ∨ scr + modMulScrW L ≤ k → st k = s0 k) ∧
      (∀ i < L, st (scr + m * L + i) = ((∑ j ∈ Finset.range m, if x.testBit j then (2 ^ j * y) % M else 0) % M).testBit i) ∧
      (∀ i < L, st (scr + (L + 1) * L + m * L + i) = ((2 ^ m * y) % M).testBit i) ∧
      (∀ t, m * L + L ≤ t → t < (L + 1) * L → st (scr + t) = false) ∧
      (∀ t, (L + 1) * L + m * L + L ≤ t → t < 2 * (L + 1) * L → st (scr + t) = false) ∧
      (∀ t, 2 * (L + 1) * L + m * L ≤ t → t < (3 * L + 2) * L → st (scr + t) = false) ∧
      (∀ t, (3 * L + 2) * L ≤ t → t < modMulScrW L → st (scr + t) = false) := by
    intro m hm
    have hL2_dbl : (L + 1) * L + L ≤ 2 * (L + 1) * L := by omega
    have hsum_end : 2 * (L + 1) * L + L * L = (3 * L + 2) * L := by ring
    induction m with
    | zero =>
      refine ⟨fun k _ => rfl, fun i hi => ?_, fun i hi => ?_, fun t ht1 ht2 => ?_,
        fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_⟩
      · simp only [List.range_zero, List.flatMap_nil, evalOps_nil, Nat.zero_mul, Nat.add_zero, Finset.range_zero,
          Finset.sum_empty, Nat.zero_mod, Nat.zero_testBit]
        rw [hs0, if_neg (by omega)]; exact hscr_zero i (by omega)
      · simp only [List.range_zero, List.flatMap_nil, evalOps_nil, Nat.zero_mul, Nat.add_zero, pow_zero, one_mul,
          Nat.mod_eq_of_lt hy]
        rw [hs0, if_pos (by omega), show scr + (L + 1) * L + i - (scr + (L + 1) * L) = i by omega,
          show scr + (L + 1) * L + i = scr + ((L + 1) * L + i) by omega,
          hscr_zero _ (by omega), hb_val i hi, Bool.false_xor]
      · simp only [List.range_zero, List.flatMap_nil, evalOps_nil]
        rw [hs0, if_neg (by omega)]; exact hscr_zero t (by omega)
      · simp only [List.range_zero, List.flatMap_nil, evalOps_nil]
        rw [hs0, if_neg (by omega)]; exact hscr_zero t (by omega)
      · simp only [List.range_zero, List.flatMap_nil, evalOps_nil]
        rw [hs0, if_neg (by omega)]; exact hscr_zero t (by omega)
      · simp only [List.range_zero, List.flatMap_nil, evalOps_nil]
        rw [hs0, if_neg (by omega)]; exact hscr_zero t ht2
    | succ m ih =>
      have hm_le : m ≤ L := Nat.le_of_lt hm
      obtain ⟨ih_out, ih_acc, ih_dbl, ih_hi1, ih_hi2, ih_hi3, ih_hi4⟩ := ih hm_le
      have hm1L : (m + 1) * L + L ≤ (L + 1) * L := by
        calc (m + 1) * L + L = (m + 2) * L := by ring
          _ ≤ (L + 1) * L := Nat.mul_le_mul_right L (by omega)
      have hstep_pres_a : ∀ i < L, evalOps ((List.range m).flatMap (modMulStepOps (List.range N) aOff scr K L)) s0 (aOff + i) = x.testBit i := fun i hi => by
        rw [ih_out _ (by rcases has with h | h <;> [left; right] <;> omega)]; exact hs0_a i hi
      have hacc_lt : (∑ j ∈ Finset.range m, if x.testBit j then (2 ^ j * y) % M else 0) % M < M := Nat.mod_lt _ (by omega)
      have hdbl_lt : (2 ^ m * y) % M < M := Nat.mod_lt _ (by omega)
      have hmL_eq : (m + 1) * L = m * L + L := by ring
      have hm1_le_LL : m * L + L ≤ L * L := by
        have := Nat.mul_le_mul_right L hm; rw [hmL_eq] at this; exact this
      obtain ⟨hstep_out, hstep_acc, hstep_dbl, hstep_tmp, hstep_mScr,
          hstep_acc_le, hstep_dbl_le, hstep_dbl_gt, hstep_acc_gt, hstep_sum_gt⟩ :=
        modMulStepOps_eval hN hL hm ha hscr has hM1 hML hK x y
          ((∑ j ∈ Finset.range m, if x.testBit j then (2 ^ j * y) % M else 0) % M) ((2 ^ m * y) % M) hacc_lt hdbl_lt
          (evalOps ((List.range m).flatMap (modMulStepOps (List.range N) aOff scr K L)) s0)
          hstep_pres_a ih_acc ih_dbl
          (fun i hi => by rw [show scr + (m + 1) * L + i = scr + ((m + 1) * L + i) by ring]; exact ih_hi1 _ (by omega) (by omega))
          (fun i hi => by
            rw [show scr + (L + 1) * L + (m + 1) * L + i = scr + ((L + 1) * L + (m + 1) * L + i) by ring]
            exact ih_hi2 _ (by omega) (by omega))
          (fun i hi => by
            rw [show scr + 2 * (L + 1) * L + m * L + i = scr + (2 * (L + 1) * L + m * L + i) by ring]
            exact ih_hi3 _ (by omega) (by omega))
          (fun i hi => by
            rw [show scr + (3 * L + 2) * L + i = scr + ((3 * L + 2) * L + i) by ring]
            exact ih_hi4 _ (by omega) (by omega))
          (fun t ht => by
            rw [show scr + (3 * L + 3) * L + t = scr + ((3 * L + 3) * L + t) by ring]
            exact ih_hi4 _ (by omega) (by omega))
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalOps_append]
      refine ⟨fun k hk => by rw [hstep_out k hk, ih_out k hk], fun i hi => ?_, fun i hi => ?_,
        fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_⟩
      · rw [hstep_acc i hi]; congr 1; rw [Finset.sum_range_succ]
        cases x.testBit m <;> simp [Nat.add_mod, Nat.mod_mod]
      · rw [hstep_dbl i hi, Nat.pow_succ', mul_assoc, Nat.mul_mod_mod]
      · have hq : t = ((m + (t - (m + 1) * L) / L) + 1) * L + (t - (m + 1) * L) % L := by
          have := Nat.div_add_mod (t - (m + 1) * L) L; rw [Nat.mul_comm L _] at this; ring_nf at *; omega
        set off := (t - (m + 1) * L) / L
        set rem := (t - (m + 1) * L) % L
        have hrem : rem < L := Nat.mod_lt _ (by omega)
        have hoff_pos : 1 ≤ off := Nat.div_pos (by omega) hL
        have hoff_lt : m + off < L := by
          by_contra hge
          have : (L + 1) * L ≤ ((m + off) + 1) * L := Nat.mul_le_mul_right L (by omega)
          omega
        rw [hq]
        have heq_scr : scr + (((m + off) + 1) * L + rem) = scr + ((m + off) + 1) * L + rem := by ring
        rw [heq_scr, hstep_acc_gt (m + off) (by omega) hoff_lt rem hrem]
        rw [← heq_scr, ← hq]
        exact ih_hi1 t (by
          have : (m + 1) * L = m * L + L := by ring
          omega) ht2
      · have hq : t = (L + 1) * L + ((m + (t - ((L + 1) * L + (m + 1) * L)) / L) + 1) * L +
            (t - ((L + 1) * L + (m + 1) * L)) % L := by
          have := Nat.div_add_mod (t - ((L + 1) * L + (m + 1) * L)) L; rw [Nat.mul_comm L _] at this; ring_nf at *; omega
        set off := (t - ((L + 1) * L + (m + 1) * L)) / L
        set rem := (t - ((L + 1) * L + (m + 1) * L)) % L
        have hrem : rem < L := Nat.mod_lt _ (by omega)
        have hoff_pos : 1 ≤ off := Nat.div_pos (by omega) hL
        have hoff_lt : m + off < L := by
          by_contra hge
          have : (L + 1) * L ≤ ((m + off) + 1) * L := Nat.mul_le_mul_right L (by omega)
          omega
        rw [hq]
        have heq_scr : scr + ((L + 1) * L + ((m + off) + 1) * L + rem) =
            scr + (L + 1) * L + ((m + off) + 1) * L + rem := by ring
        rw [heq_scr, hstep_dbl_gt (m + off) (by omega) hoff_lt rem hrem]
        rw [← heq_scr, ← hq]
        exact ih_hi2 t (by
          have : (m + 1) * L = m * L + L := by ring
          omega) ht2
      · set d := t - 2 * (L + 1) * L
        set q := d / L
        set rem := d % L
        have hrem : rem < L := Nat.mod_lt _ (by omega)
        have hqm : m < q := by
          have : 1 ≤ d / L - m := by
            have := Nat.div_le_div_right (c := L) (show (m + 1) * L ≤ d by omega)
            rw [Nat.mul_div_left _ (by omega)] at this; omega
          omega
        have hq_lt : q < L := by
          have hLL : 2 * (L + 1) * L + L * L = (3 * L + 2) * L := by ring
          exact Nat.div_lt_of_lt_mul (by omega)
        have heq_scr : scr + t = scr + 2 * (L + 1) * L + q * L + rem := by
          have hdiv : q * L + rem = d := by
            dsimp [q, rem]; rw [Nat.mul_comm]; exact Nat.div_add_mod d L
          omega
        rw [heq_scr, hstep_sum_gt q hqm hq_lt rem hrem]
        rw [← heq_scr]
        exact ih_hi3 t (by have : m * L ≤ (m + 1) * L := Nat.mul_le_mul_right L (by omega); omega) ht2
      · by_cases htm : t < (3 * L + 3) * L
        · rw [show scr + t = scr + (3 * L + 2) * L + (t - (3 * L + 2) * L) by omega]
          exact hstep_tmp _ (by omega)
        · rw [show scr + t = scr + (3 * L + 3) * L + (t - (3 * L + 3) * L) by omega]
          exact hstep_mScr _ (by omega)
  have hcomp_eval := hinv L le_rfl
  obtain ⟨sc, hsc_def⟩ : ∃ sc, evalOps (modMulPComp (List.range N) aOff bOff scr K L) s = sc := ⟨_, rfl⟩
  have hsc_eq : sc = evalOps ((List.range L).flatMap (modMulStepOps (List.range N) aOff scr K L)) s0 := by
    rw [← hsc_def, modMulPComp, rangeFuel_eq_range hN, evalOps_append, hs0_def]
  have hsc_out : ∀ k, ¬ outP k → evalOps (cnotCopyOps (List.range N) (scr + L * L) dst L) sc k = sc k := fun k hk => by
    have hdisj_copy : (scr + L * L) + L ≤ dst ∨ dst + L ≤ scr + L * L := by
      rcases hds with h | h <;> [right; left] <;> omega
    rw [cnotCopyOps_eval hN hdisj_copy sc k, if_neg (by dsimp [outP] at hk; exact hk)]
  have hb := evalOps_bennett_at outP (modMulPComp (List.range N) aOff bOff scr K L)
    (cnotCopyOps (List.range N) (scr + L * L) dst L) s hcompV hcompW
    (fun k hk => by rw [hsc_def]; exact hsc_out k hk)
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · dsimp only [modMulPOps]; exact hb.1 k hk
  · dsimp only [modMulPOps]
    have hdisj_copy : (scr + L * L) + L ≤ dst ∨ dst + L ≤ scr + L * L := by
      rcases hds with h | h <;> [right; left] <;> omega
    rw [hb.2 k hk, hsc_def, cnotCopyOps_eval hN hdisj_copy sc k, if_pos hk]
    have hsc_k : sc k = s k := by
      rw [hsc_eq, hcomp_eval.1 k (by rcases hds with h | h <;> [left; right] <;> omega),
        hs0, if_neg (by rcases hds with h | h <;> omega)]
    have hmod_sum : (∑ j ∈ Finset.range L, if x.testBit j then (2 ^ j * y) % M else 0) % M =
        (∑ j ∈ Finset.range L, if x.testBit j then 2 ^ j * y else 0) % M := by
      have hterm : ∀ j, (if x.testBit j then (2 ^ j * y) % M else 0) % M =
          (if x.testBit j then 2 ^ j * y else 0) % M := fun j => by
        cases x.testBit j <;> simp [Nat.mod_mod]
      rw [Finset.sum_nat_mod]; conv_rhs => rw [Finset.sum_nat_mod]
      simp_rw [hterm]
    have hsc_acc : sc (scr + L * L + (k - dst)) = ((x * y) % M).testBit (k - dst) := by
      rw [hsc_eq, hcomp_eval.2.1 (k - dst) (by omega), hmod_sum, sum_testBit_mul x y L (by omega)]
    rw [hsc_k, hsc_acc]

lemma list_sum_map_const {α : Type*} (l : List α) (c : ℕ) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [ih, Nat.succ_mul, Nat.add_comm]

lemma modAddOps_length_le {N aOff bOff dst scr K L : ℕ} (hN : L ≤ N) :
    (modAddOps (List.range N) aOff bOff dst scr K L).length ≤ 25 * L + 2 := by
  have h1 : (rippleAddOps (List.range N) aOff bOff scr (scr + L) L).length = 5 * L := by
    simp [rippleAddOps, rangeFuel_eq_range hN, List.length_flatMap]
    ring
  have h2 : (modReduceOps (List.range N) dst scr (scr + 2 * L + 1) K L).length ≤ 15 * L + 2 := by
    have hc : (modReduceComp (List.range N) scr (scr + 2 * L + 1) K L).length ≤ 6 * L := by
      simp [modReduceComp, initConstOps, rippleAddOps, rangeFuel_eq_range hN, List.length_flatMap]
      have : ((List.range L).filter fun i => K.bits[i]?.getD false).length ≤ L :=
        (List.length_filter_le _ _).trans (by simp)
      omega
    have hcp : (modReduceCopy (List.range N) dst scr (scr + 2 * L + 1) L).length = 2 * L + 2 := by
      simp [modReduceCopy, ctrlCopyInvOps, ctrlCopyOps, rangeFuel_eq_range hN]
      omega
    simp [modReduceOps]; omega
  simp [modAddOps]; omega

lemma modSubOps_length_le {N aOff bOff dst scr M K L : ℕ} (hN : L ≤ N) :
    (modSubOps (List.range N) aOff bOff dst scr M K L).length ≤ 41 * L + 4 := by
  have hc : (modSubComp (List.range N) aOff bOff scr M L).length ≤ 13 * L + 1 := by
    simp [modSubComp, initConstOps, rippleAddOps, cnotCopyOps, flipRangeOps, rangeFuel_eq_range hN, List.length_flatMap]
    have : ((List.range L).filter fun i => M.bits[i]?.getD false).length ≤ L :=
      (List.length_filter_le _ _).trans (by simp)
    omega
  have hr : (modReduceOps (List.range N) dst (scr + 4 * L + 1) (scr + 6 * L + 2) K L).length ≤ 15 * L + 2 := by
    have hc1 : (modReduceComp (List.range N) (scr + 4 * L + 1) (scr + 6 * L + 2) K L).length ≤ 6 * L := by
      simp [modReduceComp, initConstOps, rippleAddOps, rangeFuel_eq_range hN, List.length_flatMap]
      have : ((List.range L).filter fun i => K.bits[i]?.getD false).length ≤ L :=
        (List.length_filter_le _ _).trans (by simp)
      omega
    have hcp : (modReduceCopy (List.range N) dst (scr + 4 * L + 1) (scr + 6 * L + 2) L).length = 2 * L + 2 := by
      simp [modReduceCopy, ctrlCopyInvOps, ctrlCopyOps, rangeFuel_eq_range hN]
      omega
    simp [modReduceOps]; omega
  simp [modSubOps]; omega

lemma modMulPOps_length_le {N aOff bOff dst scr K L : ℕ} (hN : L ≤ N) :
    (modMulPOps (List.range N) aOff bOff dst scr K L).length ≤ 112 * L * L + 15 * L := by
  have hstep : ∀ j, (modMulStepOps (List.range N) aOff scr K L j).length ≤ 56 * L + 6 := fun j => by
    have h1 := modAddOps_length_le (N := N) (aOff := scr + j * L) (bOff := scr + (L + 1) * L + j * L)
      (dst := scr + 2 * (L + 1) * L + j * L) (scr := scr + (3 * L + 3) * L) (K := K) hN
    have h2 := muxCopyOps_length N (aOff + j) (scr + 2 * (L + 1) * L + j * L) (scr + j * L) (scr + (j + 1) * L) L
    have h3 : (cnotCopyOps (List.range N) (scr + (L + 1) * L + j * L) (scr + (3 * L + 2) * L) L).length = L := by
      simp [cnotCopyOps, rangeFuel_eq_range hN]
    have h4 := modAddOps_length_le (N := N) (aOff := scr + (L + 1) * L + j * L) (bOff := scr + (3 * L + 2) * L)
      (dst := scr + (L + 1) * L + (j + 1) * L) (scr := scr + (3 * L + 3) * L) (K := K) hN
    simp [modMulStepOps]; omega
  have hflat : ((List.range L).flatMap (modMulStepOps (List.range N) aOff scr K L)).length ≤ L * (56 * L + 6) := by
    rw [List.length_flatMap]
    calc (List.map (fun j => (modMulStepOps (List.range N) aOff scr K L j).length) (List.range L)).sum
        ≤ (List.map (fun _ => 56 * L + 6) (List.range L)).sum := by
          have hs : ∀ l : List ℕ, (l.map (fun j => (modMulStepOps (List.range N) aOff scr K L j).length)).sum ≤
              (l.map (fun _ => 56 * L + 6)).sum := fun l => by
            induction l with
            | nil => simp
            | cons j _ ih => simp only [List.map_cons, List.sum_cons]; have := hstep j; omega
          exact hs (List.range L)
      _ = L * (56 * L + 6) := by rw [list_sum_map_const, List.length_range]
  have hcomp : (modMulPComp (List.range N) aOff bOff scr K L).length ≤ L * (56 * L + 6) + L := by
    dsimp [modMulPComp]; rw [rangeFuel_eq_range hN, List.length_append]
    have hc : (cnotCopyOps (List.range N) bOff (scr + (L + 1) * L) L).length = L := by
      simp [cnotCopyOps, rangeFuel_eq_range hN]
    omega
  have hcopy : (cnotCopyOps (List.range N) (scr + L * L) dst L).length = L := by
    simp [cnotCopyOps, rangeFuel_eq_range hN]
  simp only [modMulPOps, List.length_append, List.length_reverse]
  have : 2 * (L * (56 * L + 6) + L) + L = 112 * L * L + 15 * L := by ring
  omega

def fqAddOps (fuel : List ℕ) (r aOff bOff dst scr K L : ℕ) : List Op :=
  (rangeFuel fuel r).flatMap (fun j => modAddOps fuel (aOff + j * L) (bOff + j * L) (dst + j * L) scr K L)

def fqSubOps (fuel : List ℕ) (r aOff bOff dst scr M K L : ℕ) : List Op :=
  (rangeFuel fuel r).flatMap (fun j => modSubOps fuel (aOff + j * L) (bOff + j * L) (dst + j * L) scr M K L)

def fqScalarMulOps (fuel : List ℕ) (r cOff bOff dst scr K L : ℕ) : List Op :=
  (rangeFuel fuel r).flatMap (fun j => modMulPOps fuel cOff (bOff + j * L) (dst + j * L) scr K L)

def fqMulXScrW (r L : ℕ) : ℕ := 3 * (r * L) + modMulScrW L

def fqMulXComp (fuel : List ℕ) (negF : List ℕ) (r xOff scr K L : ℕ) : List Op :=
  let R := r * L
  (rangeFuel fuel r).flatMap (fun j => initConstOps fuel (scr + j * L) (negF[j]?.getD 0) L) ++
  fqScalarMulOps fuel r (xOff + (r - 1) * L) scr (scr + R) (scr + 3 * R) K L ++
  cnotCopyOps fuel (scr + R) (scr + 2 * R) L ++
  (rangeFuel fuel (r - 1)).flatMap (fun j =>
    modAddOps fuel (xOff + j * L) (scr + R + (j + 1) * L) (scr + 2 * R + (j + 1) * L) (scr + 3 * R) K L)

def fqMulXOps (fuel : List ℕ) (negF : List ℕ) (r xOff dst scr K L : ℕ) : List Op :=
  let R := r * L
  fqMulXComp fuel negF r xOff scr K L ++
  cnotCopyOps fuel (scr + 2 * R) dst R ++
  (fqMulXComp fuel negF r xOff scr K L).reverse

def fqMulScrW (r L : ℕ) : ℕ := (3 * r + 1) * (r * L) + fqMulXScrW r L

def fqMulComp (fuel : List ℕ) (negF : List ℕ) (r aOff bOff scr K L : ℕ) : List Op :=
  let R := r * L
  let accBase := scr
  let shiftBase := scr + (r + 1) * R
  let termBase := scr + (2 * r + 1) * R
  let subScr := scr + (3 * r + 1) * R
  (rangeFuel fuel r).flatMap fun k =>
    fqMulXOps fuel negF r (accBase + k * R) (shiftBase + k * R) subScr K L ++
    fqScalarMulOps fuel r (aOff + (r - 1 - k) * L) bOff (termBase + k * R) subScr K L ++
    fqAddOps fuel r (shiftBase + k * R) (termBase + k * R) (accBase + (k + 1) * R) subScr K L

def fqMulOps (fuel : List ℕ) (negF : List ℕ) (r aOff bOff dst scr K L : ℕ) : List Op :=
  let R := r * L
  fqMulComp fuel negF r aOff bOff scr K L ++
  cnotCopyOps fuel (scr + r * R) dst R ++
  (fqMulComp fuel negF r aOff bOff scr K L).reverse

def fqPowScrW (E r L : ℕ) : ℕ := 2 * (E + 1) * (r * L) + fqMulScrW r L

def fqPowComp (fuel : List ℕ) (negF : List ℕ) (expBits : List Bool) (r xOff scr K L : ℕ) : List Op :=
  let R := r * L
  let E := expBits.length
  let sqBase := scr
  let resBase := scr + (E + 1) * R
  let subScr := scr + 2 * (E + 1) * R
  cnotCopyOps fuel xOff sqBase R ++
  [opX resBase] ++
  (rangeFuel fuel E).flatMap fun t =>
    fqMulOps fuel negF r (sqBase + t * R) (sqBase + t * R) (sqBase + (t + 1) * R) subScr K L ++
    (if expBits[t]?.getD false then
      fqMulOps fuel negF r (resBase + t * R) (sqBase + t * R) (resBase + (t + 1) * R) subScr K L
     else cnotCopyOps fuel (resBase + t * R) (resBase + (t + 1) * R) R)

def fqPowOps (fuel : List ℕ) (negF : List ℕ) (expBits : List Bool) (r xOff dst scr K L : ℕ) : List Op :=
  let R := r * L
  let E := expBits.length
  fqPowComp fuel negF expBits r xOff scr K L ++
  cnotCopyOps fuel (scr + (E + 1 + E) * R) dst R ++
  (fqPowComp fuel negF expBits r xOff scr K L).reverse

lemma fqAddOps_valid {W N r aOff bOff dst scr K L : ℕ} (hN : max r L ≤ N) (hL : 1 ≤ L)
    (ha : aOff + r * L ≤ W) (hb : bOff + r * L ≤ W) (hd : dst + r * L ≤ W) (hscr : scr + 5 * L + 2 ≤ W)
    (hab : aOff + r * L ≤ bOff ∨ bOff + r * L ≤ aOff)
    (had : aOff + r * L ≤ dst ∨ dst + r * L ≤ aOff)
    (has : aOff + r * L ≤ scr ∨ scr + 5 * L + 2 ≤ aOff)
    (hbd : bOff + r * L ≤ dst ∨ dst + r * L ≤ bOff)
    (hbs : bOff + r * L ≤ scr ∨ scr + 5 * L + 2 ≤ bOff)
    (hds : dst + r * L ≤ scr ∨ scr + 5 * L + 2 ≤ dst) :
    ∀ op ∈ fqAddOps (List.range N) r aOff bOff dst scr K L, ValidOp W op := by
  have hNL : L ≤ N := le_trans (le_max_right _ _) hN
  have hNr : r ≤ N := le_trans (le_max_left _ _) hN
  intro op hop
  simp only [fqAddOps, rangeFuel_eq_range hNr, List.mem_flatMap, List.mem_range] at hop
  rcases hop with ⟨j, hj, hop'⟩
  have hj1 : j * L + L ≤ r * L := by
    calc j * L + L = (j + 1) * L := by ring
      _ ≤ r * L := Nat.mul_le_mul_right L hj
  exact modAddOps_valid hNL hL (by omega) (by omega) (by omega) hscr
    (by rcases hab with h | h <;> [left; right] <;> omega)
    (by rcases had with h | h <;> [left; right] <;> omega)
    (by rcases has with h | h <;> [left; right] <;> omega)
    (by rcases hbd with h | h <;> [left; right] <;> omega)
    (by rcases hbs with h | h <;> [left; right] <;> omega)
    (by rcases hds with h | h <;> [left; right] <;> omega) op hop'

lemma fqAddOps_wires {P : ℕ → Prop} {N r aOff bOff dst scr K L : ℕ} (hN : max r L ≤ N)
    (ha : ∀ i < r * L, P (aOff + i)) (hb : ∀ i < r * L, P (bOff + i))
    (hd : ∀ i < r * L, P (dst + i)) (hscr : ∀ k < 5 * L + 2, P (scr + k)) :
    ∀ op ∈ fqAddOps (List.range N) r aOff bOff dst scr K L, opAllWires P op := by
  have hNL : L ≤ N := le_trans (le_max_right _ _) hN
  have hNr : r ≤ N := le_trans (le_max_left _ _) hN
  intro op hop
  simp only [fqAddOps, rangeFuel_eq_range hNr, List.mem_flatMap, List.mem_range] at hop
  rcases hop with ⟨j, hj, hop'⟩
  have hj1 : j * L + L ≤ r * L := by
    calc j * L + L = (j + 1) * L := by ring
      _ ≤ r * L := Nat.mul_le_mul_right L hj
  exact modAddOps_wires hNL
    (fun i hi => by rw [show aOff + j * L + i = aOff + (j * L + i) by omega]; exact ha _ (by omega))
    (fun i hi => by rw [show bOff + j * L + i = bOff + (j * L + i) by omega]; exact hb _ (by omega))
    (fun i hi => by rw [show dst + j * L + i = dst + (j * L + i) by omega]; exact hd _ (by omega))
    hscr op hop'

lemma fqAddOps_eval {W N r aOff bOff dst scr M K L : ℕ} (hN : max r L ≤ N) (hL : 1 ≤ L)
    (ha : aOff + r * L ≤ W) (hb : bOff + r * L ≤ W) (hd : dst + r * L ≤ W) (hscr : scr + 5 * L + 2 ≤ W)
    (hab : aOff + r * L ≤ bOff ∨ bOff + r * L ≤ aOff)
    (had : aOff + r * L ≤ dst ∨ dst + r * L ≤ aOff)
    (has : aOff + r * L ≤ scr ∨ scr + 5 * L + 2 ≤ aOff)
    (hbd : bOff + r * L ≤ dst ∨ dst + r * L ≤ bOff)
    (hbs : bOff + r * L ≤ scr ∨ scr + 5 * L + 2 ≤ bOff)
    (hds : dst + r * L ≤ scr ∨ scr + 5 * L + 2 ≤ dst)
    (hM1 : 1 ≤ M) (hML : 2 * M < 2 ^ L) (hK : K = 2 ^ L - M) (u v : ℕ → ℕ)
    (hu : ∀ j < r, u j < M) (hv : ∀ j < r, v j < M) (s : ℕ → Bool)
    (ha_val : ∀ j < r, ∀ i < L, s (aOff + j * L + i) = (u j).testBit i)
    (hb_val : ∀ j < r, ∀ i < L, s (bOff + j * L + i) = (v j).testBit i)
    (hscr_zero : ∀ k < 5 * L + 2, s (scr + k) = false) :
    (∀ k, ¬ (dst ≤ k ∧ k < dst + r * L) → evalOps (fqAddOps (List.range N) r aOff bOff dst scr K L) s k = s k) ∧
    (∀ j < r, ∀ i < L, evalOps (fqAddOps (List.range N) r aOff bOff dst scr K L) s (dst + j * L + i) =
      xor (s (dst + j * L + i)) (((u j + v j) % M).testBit i)) := by
  have hNL : L ≤ N := le_trans (le_max_right _ _) hN
  have hNr : r ≤ N := le_trans (le_max_left _ _) hN
  have hinv : ∀ m ≤ r,
      let st := evalOps ((List.range m).flatMap (fun j => modAddOps (List.range N) (aOff + j * L) (bOff + j * L) (dst + j * L) scr K L)) s
      (∀ k, ¬ (dst ≤ k ∧ k < dst + m * L) → st k = s k) ∧
      (∀ j < m, ∀ i < L, st (dst + j * L + i) = xor (s (dst + j * L + i)) (((u j + v j) % M).testBit i)) := by
    intro m hm
    induction m with
    | zero => refine ⟨fun k _ => rfl, fun j hj => by omega⟩
    | succ m ih =>
      have hm_le : m ≤ r := Nat.le_of_lt hm
      obtain ⟨ih_out, ih_in⟩ := ih hm_le
      have hm1 : m * L + L ≤ r * L := by
        calc m * L + L = (m + 1) * L := by ring
          _ ≤ r * L := Nat.mul_le_mul_right L hm
      have hLr : L ≤ r * L := Nat.le_mul_of_pos_left L (by omega)
      set st := evalOps ((List.range m).flatMap (fun j => modAddOps (List.range N) (aOff + j * L) (bOff + j * L) (dst + j * L) scr K L)) s
      have hma : ∀ i < L, st (aOff + m * L + i) = (u m).testBit i := fun i hi => by
        rw [ih_out _ (by rcases had with h | h <;> omega)]; exact ha_val m hm i hi
      have hmb : ∀ i < L, st (bOff + m * L + i) = (v m).testBit i := fun i hi => by
        rw [ih_out _ (by rcases hbd with h | h <;> omega)]; exact hb_val m hm i hi
      have hmscr : ∀ k < 5 * L + 2, st (scr + k) = false := fun k hk => by
        rw [ih_out _ (by rcases hds with h | h <;> omega)]; exact hscr_zero k hk
      have hstep := modAddOps_eval (W := W) (aOff := aOff + m * L) (bOff := bOff + m * L) (dst := dst + m * L) (scr := scr)
        hNL hL (by omega) (by omega) (by omega) hscr
        (by rcases hab with h | h <;> [left; right] <;> omega)
        (by rcases had with h | h <;> [left; right] <;> omega)
        (by rcases has with h | h <;> [left; right] <;> omega)
        (by rcases hbd with h | h <;> [left; right] <;> omega)
        (by rcases hbs with h | h <;> [left; right] <;> omega)
        (by rcases hds with h | h <;> [left; right] <;> omega)
        hM1 hML hK (u m) (v m) (hu m hm) (hv m hm) st hma hmb hmscr
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalOps_append]
      refine ⟨fun k hk => ?_, fun j hj i hi => ?_⟩
      · have hk1 : ¬ (dst + m * L ≤ k ∧ k < dst + m * L + L) := by
          intro h; apply hk; constructor
          · omega
          · calc k < dst + m * L + L := h.2
              _ = dst + (m + 1) * L := by ring
        have hm_eq : (m + 1) * L = m * L + L := by ring
        rw [hstep.1 k hk1, ih_out k (by intro h; apply hk; omega)]
      · by_cases hjm : j < m
        · have hj1 : j * L + i < m * L := by
            calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
              _ = (j + 1) * L := by ring
              _ ≤ m * L := Nat.mul_le_mul_right L hjm
          rw [hstep.1 _ (by omega), ih_in j hjm i hi]
        · have hje : j = m := by omega
          subst hje
          rw [hstep.2 _ (by omega), show dst + j * L + i - (dst + j * L) = i by omega,
            ih_out _ (by omega)]
  simpa [fqAddOps, rangeFuel_eq_range hNr] using hinv r le_rfl

lemma fqSubOps_valid {W N r aOff bOff dst scr M K L : ℕ} (hN : max r L ≤ N) (hL : 1 ≤ L)
    (ha : aOff + r * L ≤ W) (hb : bOff + r * L ≤ W) (hd : dst + r * L ≤ W) (hscr : scr + 9 * L + 3 ≤ W)
    (has : aOff + r * L ≤ scr ∨ scr + 9 * L + 3 ≤ aOff)
    (hbs : bOff + r * L ≤ scr ∨ scr + 9 * L + 3 ≤ bOff)
    (hds : dst + r * L ≤ scr ∨ scr + 9 * L + 3 ≤ dst) :
    ∀ op ∈ fqSubOps (List.range N) r aOff bOff dst scr M K L, ValidOp W op := by
  have hNL : L ≤ N := le_trans (le_max_right _ _) hN
  have hNr : r ≤ N := le_trans (le_max_left _ _) hN
  intro op hop; simp only [fqSubOps, rangeFuel_eq_range hNr, List.mem_flatMap, List.mem_range] at hop
  rcases hop with ⟨j, hj, hop'⟩
  have hj1 : j * L + L ≤ r * L := by rw [show j * L + L = (j + 1) * L by ring]; exact Nat.mul_le_mul_right L hj
  exact modSubOps_valid hNL hL (by omega) (by omega) (by omega) hscr
    (by rcases has with h | h <;> [left; right] <;> omega)
    (by rcases hbs with h | h <;> [left; right] <;> omega)
    (by rcases hds with h | h <;> [left; right] <;> omega) op hop'

lemma fqSubOps_wires {P : ℕ → Prop} {N r aOff bOff dst scr M K L : ℕ} (hN : max r L ≤ N)
    (ha : ∀ i < r * L, P (aOff + i)) (hb : ∀ i < r * L, P (bOff + i))
    (hd : ∀ i < r * L, P (dst + i)) (hscr : ∀ k < 9 * L + 3, P (scr + k)) :
    ∀ op ∈ fqSubOps (List.range N) r aOff bOff dst scr M K L, opAllWires P op := by
  have hNL : L ≤ N := le_trans (le_max_right _ _) hN
  have hNr : r ≤ N := le_trans (le_max_left _ _) hN
  intro op hop; simp only [fqSubOps, rangeFuel_eq_range hNr, List.mem_flatMap, List.mem_range] at hop
  rcases hop with ⟨j, hj, hop'⟩
  have hj1 : j * L + L ≤ r * L := by rw [show j * L + L = (j + 1) * L by ring]; exact Nat.mul_le_mul_right L hj
  exact modSubOps_wires hNL
    (fun i hi => by rw [show aOff + j * L + i = aOff + (j * L + i) by omega]; exact ha _ (by omega))
    (fun i hi => by rw [show bOff + j * L + i = bOff + (j * L + i) by omega]; exact hb _ (by omega))
    (fun i hi => by rw [show dst + j * L + i = dst + (j * L + i) by omega]; exact hd _ (by omega))
    hscr op hop'

lemma fqSubOps_eval {W N r aOff bOff dst scr M K L : ℕ} (hN : max r L ≤ N) (hL : 1 ≤ L)
    (ha : aOff + r * L ≤ W) (hb : bOff + r * L ≤ W) (hd : dst + r * L ≤ W) (hscr : scr + 9 * L + 3 ≤ W)
    (had : aOff + r * L ≤ dst ∨ dst + r * L ≤ aOff)
    (has : aOff + r * L ≤ scr ∨ scr + 9 * L + 3 ≤ aOff)
    (hbd : bOff + r * L ≤ dst ∨ dst + r * L ≤ bOff)
    (hbs : bOff + r * L ≤ scr ∨ scr + 9 * L + 3 ≤ bOff)
    (hds : dst + r * L ≤ scr ∨ scr + 9 * L + 3 ≤ dst)
    (hM1 : 1 ≤ M) (hML : 2 * M < 2 ^ L) (hK : K = 2 ^ L - M) (u v : ℕ → ℕ)
    (hu : ∀ j < r, u j < M) (hv : ∀ j < r, v j < M) (s : ℕ → Bool)
    (ha_val : ∀ j < r, ∀ i < L, s (aOff + j * L + i) = (u j).testBit i)
    (hb_val : ∀ j < r, ∀ i < L, s (bOff + j * L + i) = (v j).testBit i)
    (hscr_zero : ∀ k < 9 * L + 3, s (scr + k) = false) :
    (∀ k, ¬ (dst ≤ k ∧ k < dst + r * L) → evalOps (fqSubOps (List.range N) r aOff bOff dst scr M K L) s k = s k) ∧
    (∀ j < r, ∀ i < L, evalOps (fqSubOps (List.range N) r aOff bOff dst scr M K L) s (dst + j * L + i) =
      xor (s (dst + j * L + i)) (((M + u j - v j) % M).testBit i)) := by
  have hNL : L ≤ N := le_trans (le_max_right _ _) hN
  have hNr : r ≤ N := le_trans (le_max_left _ _) hN
  have hinv : ∀ m ≤ r,
      let st := evalOps ((List.range m).flatMap (fun j => modSubOps (List.range N) (aOff + j * L) (bOff + j * L) (dst + j * L) scr M K L)) s
      (∀ k, ¬ (dst ≤ k ∧ k < dst + m * L) → st k = s k) ∧
      (∀ j < m, ∀ i < L, st (dst + j * L + i) = xor (s (dst + j * L + i)) (((M + u j - v j) % M).testBit i)) := by
    intro m hm; induction m with
    | zero => refine ⟨fun k _ => rfl, fun j hj => by omega⟩
    | succ m ih =>
      have hm_le : m ≤ r := Nat.le_of_lt hm
      obtain ⟨ih_out, ih_in⟩ := ih hm_le
      have hm1 : m * L + L ≤ r * L := by rw [show m * L + L = (m + 1) * L by ring]; exact Nat.mul_le_mul_right L hm
      have hLr : L ≤ r * L := Nat.le_mul_of_pos_left L (by omega)
      set st := evalOps ((List.range m).flatMap (fun j => modSubOps (List.range N) (aOff + j * L) (bOff + j * L) (dst + j * L) scr M K L)) s
      have hma : ∀ i < L, st (aOff + m * L + i) = (u m).testBit i := fun i hi => by
        rw [ih_out _ (by rcases had with h | h <;> omega)]; exact ha_val m hm i hi
      have hmb : ∀ i < L, st (bOff + m * L + i) = (v m).testBit i := fun i hi => by
        rw [ih_out _ (by rcases hbd with h | h <;> omega)]; exact hb_val m hm i hi
      have hmscr : ∀ k < 9 * L + 3, st (scr + k) = false := fun k hk => by
        rw [ih_out _ (by rcases hds with h | h <;> omega)]; exact hscr_zero k hk
      have hstep := modSubOps_eval (W := W) (aOff := aOff + m * L) (bOff := bOff + m * L) (dst := dst + m * L) (scr := scr)
        hNL hL (by omega) (by omega) (by omega) hscr
        (by rcases had with h | h <;> [left; right] <;> omega)
        (by rcases has with h | h <;> [left; right] <;> omega)
        (by rcases hbd with h | h <;> [left; right] <;> omega)
        (by rcases hbs with h | h <;> [left; right] <;> omega)
        (by rcases hds with h | h <;> [left; right] <;> omega)
        hM1 hML hK (u m) (v m) (hu m hm) (hv m hm) st hma hmb hmscr
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalOps_append]
      refine ⟨fun k hk => ?_, fun j hj i hi => ?_⟩
      · have hk1 : ¬ (dst + m * L ≤ k ∧ k < dst + m * L + L) := by
          intro h; apply hk; constructor
          · omega
          · calc k < dst + m * L + L := h.2
              _ = dst + (m + 1) * L := by ring
        have hm_eq : (m + 1) * L = m * L + L := by ring
        rw [hstep.1 k hk1, ih_out k (by intro h; apply hk; omega)]
      · by_cases hjm : j < m
        · have hj1 : j * L + i < m * L := by
            have : (j + 1) * L ≤ m * L := Nat.mul_le_mul_right L hjm
            rw [show (j + 1) * L = j * L + L by ring] at this; omega
          rw [hstep.1 _ (by omega), ih_in j hjm i hi]
        · have hje : j = m := by omega
          subst hje; rw [hstep.2 _ (by omega), show dst + j * L + i - (dst + j * L) = i by omega, ih_out _ (by omega)]
  simpa [fqSubOps, rangeFuel_eq_range hNr] using hinv r le_rfl

lemma fqScalarMulOps_valid {W N r cOff bOff dst scr K L : ℕ} (hN : max r L ≤ N) (hL : 1 ≤ L)
    (hc : cOff + L ≤ W) (hb : bOff + r * L ≤ W) (hd : dst + r * L ≤ W) (hscr : scr + modMulScrW L ≤ W)
    (hcs : cOff + L ≤ scr ∨ scr + modMulScrW L ≤ cOff)
    (hbs : bOff + r * L ≤ scr ∨ scr + modMulScrW L ≤ bOff)
    (hds : dst + r * L ≤ scr ∨ scr + modMulScrW L ≤ dst) :
    ∀ op ∈ fqScalarMulOps (List.range N) r cOff bOff dst scr K L, ValidOp W op := by
  have hNL : L ≤ N := le_trans (le_max_right _ _) hN
  have hNr : r ≤ N := le_trans (le_max_left _ _) hN
  intro op hop; simp only [fqScalarMulOps, rangeFuel_eq_range hNr, List.mem_flatMap, List.mem_range] at hop
  rcases hop with ⟨j, hj, hop'⟩
  have hj1 : j * L + L ≤ r * L := by rw [show j * L + L = (j + 1) * L by ring]; exact Nat.mul_le_mul_right L hj
  exact modMulPOps_valid hNL hL hc (by omega) (by omega) hscr hcs
    (by rcases hbs with h | h <;> [left; right] <;> omega)
    (by rcases hds with h | h <;> [left; right] <;> omega) op hop'

lemma fqScalarMulOps_wires {P : ℕ → Prop} {N r cOff bOff dst scr K L : ℕ} (hN : max r L ≤ N)
    (hc : ∀ i < L, P (cOff + i)) (hb : ∀ i < r * L, P (bOff + i))
    (hd : ∀ i < r * L, P (dst + i)) (hscr : ∀ k < modMulScrW L, P (scr + k)) :
    ∀ op ∈ fqScalarMulOps (List.range N) r cOff bOff dst scr K L, opAllWires P op := by
  have hNL : L ≤ N := le_trans (le_max_right _ _) hN
  have hNr : r ≤ N := le_trans (le_max_left _ _) hN
  intro op hop; simp only [fqScalarMulOps, rangeFuel_eq_range hNr, List.mem_flatMap, List.mem_range] at hop
  rcases hop with ⟨j, hj, hop'⟩
  have hj1 : j * L + L ≤ r * L := by rw [show j * L + L = (j + 1) * L by ring]; exact Nat.mul_le_mul_right L hj
  exact modMulPOps_wires hNL hc
    (fun i hi => by rw [show bOff + j * L + i = bOff + (j * L + i) by omega]; exact hb _ (by omega))
    (fun i hi => by rw [show dst + j * L + i = dst + (j * L + i) by omega]; exact hd _ (by omega))
    hscr op hop'

lemma fqScalarMulOps_eval {W N r cOff bOff dst scr M K L : ℕ} (hN : max r L ≤ N) (hL : 1 ≤ L)
    (hc : cOff + L ≤ W) (hb : bOff + r * L ≤ W) (hd : dst + r * L ≤ W) (hscr : scr + modMulScrW L ≤ W)
    (hcd : cOff + L ≤ dst ∨ dst + r * L ≤ cOff) (hcs : cOff + L ≤ scr ∨ scr + modMulScrW L ≤ cOff)
    (hbd : bOff + r * L ≤ dst ∨ dst + r * L ≤ bOff) (hbs : bOff + r * L ≤ scr ∨ scr + modMulScrW L ≤ bOff)
    (hds : dst + r * L ≤ scr ∨ scr + modMulScrW L ≤ dst)
    (hM1 : 1 ≤ M) (hML : 2 * M < 2 ^ L) (hK : K = 2 ^ L - M) (c : ℕ) (hc_lt : c < M) (v : ℕ → ℕ) (hv : ∀ j < r, v j < M)
    (s : ℕ → Bool) (hc_val : ∀ i < L, s (cOff + i) = c.testBit i)
    (hb_val : ∀ j < r, ∀ i < L, s (bOff + j * L + i) = (v j).testBit i)
    (hscr_zero : ∀ k < modMulScrW L, s (scr + k) = false) :
    (∀ k, ¬ (dst ≤ k ∧ k < dst + r * L) → evalOps (fqScalarMulOps (List.range N) r cOff bOff dst scr K L) s k = s k) ∧
    (∀ j < r, ∀ i < L, evalOps (fqScalarMulOps (List.range N) r cOff bOff dst scr K L) s (dst + j * L + i) =
      xor (s (dst + j * L + i)) (((c * v j) % M).testBit i)) := by
  have hNL : L ≤ N := le_trans (le_max_right _ _) hN
  have hNr : r ≤ N := le_trans (le_max_left _ _) hN
  have hinv : ∀ m ≤ r,
      let st := evalOps ((List.range m).flatMap (fun j => modMulPOps (List.range N) cOff (bOff + j * L) (dst + j * L) scr K L)) s
      (∀ k, ¬ (dst ≤ k ∧ k < dst + m * L) → st k = s k) ∧
      (∀ j < m, ∀ i < L, st (dst + j * L + i) = xor (s (dst + j * L + i)) (((c * v j) % M).testBit i)) := by
    intro m hm; induction m with
    | zero => refine ⟨fun k _ => rfl, fun j hj => by omega⟩
    | succ m ih =>
      have hm_le : m ≤ r := Nat.le_of_lt hm
      obtain ⟨ih_out, ih_in⟩ := ih hm_le
      have hm1 : m * L + L ≤ r * L := by rw [show m * L + L = (m + 1) * L by ring]; exact Nat.mul_le_mul_right L hm
      have hLr : L ≤ r * L := Nat.le_mul_of_pos_left L (by omega)
      set st := evalOps ((List.range m).flatMap (fun j => modMulPOps (List.range N) cOff (bOff + j * L) (dst + j * L) scr K L)) s
      have hmc : ∀ i < L, st (cOff + i) = c.testBit i := fun i hi => by
        rw [ih_out _ (by rcases hcd with h | h <;> omega)]; exact hc_val i hi
      have hmb : ∀ i < L, st (bOff + m * L + i) = (v m).testBit i := fun i hi => by
        rw [ih_out _ (by rcases hbd with h | h <;> omega)]; exact hb_val m hm i hi
      have hmscr : ∀ k < modMulScrW L, st (scr + k) = false := fun k hk => by
        rw [ih_out _ (by rcases hds with h | h <;> omega)]; exact hscr_zero k hk
      have hstep := modMulPOps_eval (W := W) (aOff := cOff) (bOff := bOff + m * L) (dst := dst + m * L) (scr := scr)
        hNL hL hc (by omega) (by omega) hscr
        (by rcases hcd with h | h <;> [left; right] <;> omega) hcs
        (by rcases hbd with h | h <;> [left; right] <;> omega)
        (by rcases hbs with h | h <;> [left; right] <;> omega)
        (by rcases hds with h | h <;> [left; right] <;> omega)
        hM1 hML hK c (v m) hc_lt (hv m hm) st hmc hmb hmscr
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalOps_append]
      refine ⟨fun k hk => ?_, fun j hj i hi => ?_⟩
      · have hk1 : ¬ (dst + m * L ≤ k ∧ k < dst + m * L + L) := by
          intro h; apply hk; constructor
          · omega
          · calc k < dst + m * L + L := h.2
              _ = dst + (m + 1) * L := by ring
        have hm_eq : (m + 1) * L = m * L + L := by ring
        rw [hstep.1 k hk1, ih_out k (by intro h; apply hk; omega)]
      · by_cases hjm : j < m
        · have hj1 : j * L + i < m * L := by
            have : (j + 1) * L ≤ m * L := Nat.mul_le_mul_right L hjm
            rw [show (j + 1) * L = j * L + L by ring] at this; omega
          rw [hstep.1 _ (by omega), ih_in j hjm i hi]
        · have hje : j = m := by omega
          subst hje; rw [hstep.2 _ (by omega), show dst + j * L + i - (dst + j * L) = i by omega, ih_out _ (by omega)]
  simpa [fqScalarMulOps, rangeFuel_eq_range hNr] using hinv r le_rfl

lemma fqMulXComp_valid {W N : ℕ} (negF : List ℕ) {r xOff scr K L : ℕ}
    (hN : max r L ≤ N) (hL : 1 ≤ L) (hr : 1 ≤ r)
    (hx : xOff + r * L ≤ W) (hscr : scr + fqMulXScrW r L ≤ W)
    (hxs : xOff + r * L ≤ scr ∨ scr + fqMulXScrW r L ≤ xOff) :
    ∀ op ∈ fqMulXComp (List.range N) negF r xOff scr K L, ValidOp W op := by
  have hNL : L ≤ N := le_trans (le_max_right _ _) hN
  have hNr : r ≤ N := le_trans (le_max_left _ _) hN
  have hNr1 : r - 1 ≤ N := le_trans (Nat.sub_le r 1) hNr
  have hR_le : L ≤ r * L := Nat.le_mul_of_pos_left L hr
  have hxlast : (r - 1) * L + L ≤ r * L := by
    rw [show (r - 1) * L + L = ((r - 1) + 1) * L by ring, show r - 1 + 1 = r by omega]
  have hXscrW : fqMulXScrW r L = 3 * (r * L) + modMulScrW L := rfl
  have hmodW : 5 * L + 2 ≤ modMulScrW L := by dsimp [modMulScrW]; omega
  have hL_mod : L ≤ modMulScrW L := by omega
  have h3R : 3 * (r * L) = 2 * (r * L) + r * L := by ring
  rw [hXscrW] at hscr hxs
  intro op hop
  simp only [fqMulXComp, rangeFuel_eq_range hNr, rangeFuel_eq_range hNr1, List.mem_append,
    List.mem_flatMap, List.mem_range] at hop
  rcases hop with ((⟨j, hj, h1⟩ | h2) | h3) | ⟨j, hj, h4⟩
  · have hj1 : j * L + L ≤ r * L := by rw [show j * L + L = (j + 1) * L by ring]; exact Nat.mul_le_mul_right L hj
    exact initConstOps_valid hNL (by omega) op h1
  · exact fqScalarMulOps_valid hN hL (by omega) (by omega)
      (by omega) (by omega)
      (by rcases hxs with h | h <;> [left; right] <;> omega)
      (Or.inl (by omega)) (Or.inl (by omega)) op h2
  · exact cnotCopyOps_valid hNL (by omega) (by omega) (Or.inl (by omega)) op h3
  · have hj1 : (j + 1) * L + L ≤ r * L := by
      rw [show (j + 1) * L + L = (j + 2) * L by ring]; exact Nat.mul_le_mul_right L (by omega)
    have hj0 : j * L + L ≤ r * L := by rw [show j * L + L = (j + 1) * L by ring]; exact Nat.mul_le_mul_right L (by omega)
    exact modAddOps_valid hNL hL (by omega) (by omega)
      (by omega) (by omega)
      (by rcases hxs with h | h <;> [left; right] <;> omega)
      (by rcases hxs with h | h <;> [left; right] <;> omega)
      (by rcases hxs with h | h <;> [left; right] <;> omega)
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) op h4

lemma fqMulXComp_wires {P : ℕ → Prop} {N : ℕ} (negF : List ℕ) {r xOff scr K L : ℕ}
    (hN : max r L ≤ N) (hr : 1 ≤ r)
    (hx : ∀ i < r * L, P (xOff + i)) (hscr : ∀ k < fqMulXScrW r L, P (scr + k)) :
    ∀ op ∈ fqMulXComp (List.range N) negF r xOff scr K L, opAllWires P op := by
  have hNL : L ≤ N := le_trans (le_max_right _ _) hN
  have hNr : r ≤ N := le_trans (le_max_left _ _) hN
  have hNr1 : r - 1 ≤ N := le_trans (Nat.sub_le r 1) hNr
  have hL_mod : L ≤ modMulScrW L := by dsimp [modMulScrW]; omega
  have hmem : ∀ off len, off + len ≤ fqMulXScrW r L → ∀ i < len, P (scr + off + i) := fun off len hle i hi => by
    rw [show scr + off + i = scr + (off + i) by omega]; exact hscr (off + i) (by omega)
  have hR_le : L ≤ r * L := Nat.le_mul_of_pos_left L hr
  have hxlast : (r - 1) * L + L ≤ r * L := by rw [show (r - 1) * L + L = ((r - 1) + 1) * L by ring, show r - 1 + 1 = r by omega]
  have hXscrW : fqMulXScrW r L = 3 * (r * L) + modMulScrW L := rfl
  have h3R : 3 * (r * L) = 2 * (r * L) + r * L := by ring
  have hsub_mod : 3 * (r * L) + modMulScrW L ≤ fqMulXScrW r L := by rw [hXscrW]
  intro op hop
  simp only [fqMulXComp, rangeFuel_eq_range hNr, rangeFuel_eq_range hNr1, List.mem_append,
    List.mem_flatMap, List.mem_range] at hop
  rcases hop with ((⟨j, hj, h1⟩ | h2) | h3) | ⟨j, hj, h4⟩
  · have hj1 : j * L + L ≤ r * L := by rw [show j * L + L = (j + 1) * L by ring]; exact Nat.mul_le_mul_right L hj
    exact initConstOps_wires hNL (hmem (j * L) L (by rw [hXscrW]; omega)) op h1
  · exact fqScalarMulOps_wires hN
      (fun i hi => by rw [show xOff + (r - 1) * L + i = xOff + ((r - 1) * L + i) by omega]; exact hx _ (by omega))
      (hmem 0 (r * L) (by rw [hXscrW]; omega) |> fun f i hi => by simpa using f i hi)
      (hmem (r * L) (r * L) (by rw [hXscrW]; omega))
      (hmem (3 * (r * L)) (modMulScrW L) hsub_mod) op h2
  · exact cnotCopyOps_wires hNL (fun i hi => ⟨hmem (r * L) L (by rw [hXscrW]; omega) i hi,
      hmem (2 * (r * L)) L (by rw [hXscrW]; omega) i hi⟩) op h3
  · have hj1 : (j + 1) * L + L ≤ r * L := by rw [show (j + 1) * L + L = (j + 2) * L by ring]; exact Nat.mul_le_mul_right L (by omega)
    have hj0 : j * L + L ≤ r * L := by rw [show j * L + L = (j + 1) * L by ring]; exact Nat.mul_le_mul_right L (by omega)
    exact modAddOps_wires hNL
      (fun i hi => by rw [show xOff + j * L + i = xOff + (j * L + i) by omega]; exact hx _ (by omega))
      (fun i hi => by
        rw [show scr + r * L + (j + 1) * L + i = scr + (r * L + (j + 1) * L) + i by omega]
        exact hmem (r * L + (j + 1) * L) L (by rw [hXscrW]; omega) i hi)
      (fun i hi => by
        rw [show scr + 2 * (r * L) + (j + 1) * L + i = scr + (2 * (r * L) + (j + 1) * L) + i by omega]
        exact hmem (2 * (r * L) + (j + 1) * L) L (by rw [hXscrW]; omega) i hi)
      (fun k hk => hmem (3 * (r * L)) (modMulScrW L) hsub_mod k (by dsimp [modMulScrW] at *; omega)) op h4

lemma fqMulXOps_valid {W N : ℕ} (negF : List ℕ) {r xOff dst scr K L : ℕ}
    (hN : max (r * L) (max r L) ≤ N) (hL : 1 ≤ L) (hr : 1 ≤ r)
    (hx : xOff + r * L ≤ W) (hd : dst + r * L ≤ W) (hscr : scr + fqMulXScrW r L ≤ W)
    (hxs : xOff + r * L ≤ scr ∨ scr + fqMulXScrW r L ≤ xOff)
    (hds : dst + r * L ≤ scr ∨ scr + fqMulXScrW r L ≤ dst) :
    ∀ op ∈ fqMulXOps (List.range N) negF r xOff dst scr K L, ValidOp W op := by
  have hN1 : max r L ≤ N := le_trans (le_max_right _ _) hN
  have hNR : r * L ≤ N := le_trans (le_max_left _ _) hN
  have h2R : scr + 2 * (r * L) + r * L = scr + 3 * (r * L) := by ring
  have hXscrW : fqMulXScrW r L = 3 * (r * L) + modMulScrW L := rfl
  have hL_mod : L ≤ modMulScrW L := by dsimp [modMulScrW]; omega
  intro op hop; simp only [fqMulXOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | h2) | h3
  · exact fqMulXComp_valid negF hN1 hL hr hx hscr hxs op h1
  · exact cnotCopyOps_valid hNR (by omega) hd
      (by rcases hds with h | h <;> [right; left] <;> omega) op h2
  · exact fqMulXComp_valid negF hN1 hL hr hx hscr hxs op h3

lemma fqMulXOps_wires {P : ℕ → Prop} {N : ℕ} (negF : List ℕ) {r xOff dst scr K L : ℕ}
    (hN : max (r * L) (max r L) ≤ N) (hr : 1 ≤ r)
    (hx : ∀ i < r * L, P (xOff + i)) (hd : ∀ i < r * L, P (dst + i))
    (hscr : ∀ k < fqMulXScrW r L, P (scr + k)) :
    ∀ op ∈ fqMulXOps (List.range N) negF r xOff dst scr K L, opAllWires P op := by
  have hN1 : max r L ≤ N := le_trans (le_max_right _ _) hN
  have hNR : r * L ≤ N := le_trans (le_max_left _ _) hN
  have h2R : 2 * (r * L) + r * L = 3 * (r * L) := by ring
  have hXscrW : fqMulXScrW r L = 3 * (r * L) + modMulScrW L := rfl
  intro op hop; simp only [fqMulXOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | h2) | h3
  · exact fqMulXComp_wires negF hN1 hr hx hscr op h1
  · exact cnotCopyOps_wires hNR (fun i hi => ⟨by
      rw [show scr + 2 * (r * L) + i = scr + (2 * (r * L) + i) by omega]
      exact hscr _ (by omega), hd i hi⟩) op h2
  · exact fqMulXComp_wires negF hN1 hr hx hscr op h3

lemma fqMulXOps_eval {W N : ℕ} (negF : List ℕ) {r xOff dst scr M K L : ℕ}
    (hN : max (r * L) (max r L) ≤ N) (hL : 1 ≤ L) (hr : 1 ≤ r)
    (hx : xOff + r * L ≤ W) (hd : dst + r * L ≤ W) (hscr : scr + fqMulXScrW r L ≤ W)
    (hxd : xOff + r * L ≤ dst ∨ dst + r * L ≤ xOff)
    (hxs : xOff + r * L ≤ scr ∨ scr + fqMulXScrW r L ≤ xOff)
    (hds : dst + r * L ≤ scr ∨ scr + fqMulXScrW r L ≤ dst)
    (hM1 : 1 ≤ M) (hML : 2 * M < 2 ^ L) (hK : K = 2 ^ L - M)
    (hnegF : ∀ j < r, negF[j]?.getD 0 < M) (u : ℕ → ℕ) (hu : ∀ j < r, u j < M)
    (s : ℕ → Bool)
    (hx_val : ∀ j < r, ∀ i < L, s (xOff + j * L + i) = (u j).testBit i)
    (hscr_zero : ∀ k < fqMulXScrW r L, s (scr + k) = false) :
    (∀ k, ¬ (dst ≤ k ∧ k < dst + r * L) → evalOps (fqMulXOps (List.range N) negF r xOff dst scr K L) s k = s k) ∧
    (∀ j < r, ∀ i < L, evalOps (fqMulXOps (List.range N) negF r xOff dst scr K L) s (dst + j * L + i) =
      xor (s (dst + j * L + i)) ((((if j = 0 then 0 else u (j - 1)) + u (r - 1) * (negF[j]?.getD 0)) % M).testBit i)) := by
  have hN1 : max r L ≤ N := le_trans (le_max_right _ _) hN
  have hNL : L ≤ N := le_trans (le_max_right _ _) hN1
  have hNr : r ≤ N := le_trans (le_max_left _ _) hN1
  have hNr1 : r - 1 ≤ N := le_trans (Nat.sub_le r 1) hNr
  have hNR : r * L ≤ N := le_trans (le_max_left _ _) hN
  have hXscrW : fqMulXScrW r L = 3 * (r * L) + modMulScrW L := rfl
  have hmodW : 5 * L + 2 ≤ modMulScrW L := by dsimp [modMulScrW]; omega
  have hL_mod : L ≤ modMulScrW L := by omega
  have h3R : 3 * (r * L) = 2 * (r * L) + r * L := by ring
  rw [hXscrW] at hscr hxs hds hscr_zero
  let outP := fun k => dst ≤ k ∧ k < dst + r * L
  have hcompV : ∀ op ∈ fqMulXComp (List.range N) negF r xOff scr K L, ValidOp W op :=
    fqMulXComp_valid negF hN1 hL hr hx hscr hxs
  have hcompW : ∀ op ∈ fqMulXComp (List.range N) negF r xOff scr K L, opAllWires (fun k => ¬ outP k) op :=
    fqMulXComp_wires negF hN1 hr (fun i hi => by dsimp [outP]; omega) (fun k hk => by dsimp [outP]; omega)
  have hinit_inv : ∀ m ≤ r,
      let st := evalOps ((List.range m).flatMap (fun j => initConstOps (List.range N) (scr + j * L) (negF[j]?.getD 0) L)) s
      (∀ k, k < scr ∨ scr + m * L ≤ k → st k = s k) ∧
      (∀ j < m, ∀ i < L, st (scr + j * L + i) = (negF[j]?.getD 0).testBit i) := by
    intro m hm; induction m with
    | zero => refine ⟨fun k _ => rfl, fun j hj => by omega⟩
    | succ m ih =>
      obtain ⟨ih_out, ih_in⟩ := ih (Nat.le_of_lt hm)
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalOps_append]
      have hm_eq : (m + 1) * L = m * L + L := by ring
      have hm1 : m * L + L ≤ r * L := by rw [← hm_eq]; exact Nat.mul_le_mul_right L hm
      refine ⟨fun k hk => ?_, fun j hj i hi => ?_⟩
      · rw [initConstOps_eval hNL, if_neg (by omega), ih_out k (by rcases hk with h | h <;> [left; right] <;> omega)]
      · rw [initConstOps_eval hNL]
        by_cases hjm : j < m
        · have hj1 : j * L + i < m * L := by
            have := Nat.mul_le_mul_right L (by omega : j + 1 ≤ m)
            rw [show (j + 1) * L = j * L + L by ring] at this; omega
          rw [if_neg (by omega), ih_in j hjm i hi]
        · have hje : j = m := by omega
          subst hje; rw [if_pos (by omega), ih_out _ (by omega),
            show scr + j * L + i = scr + (j * L + i) by omega, hscr_zero _ (by omega),
            Bool.false_xor, show scr + (j * L + i) - (scr + j * L) = i by omega]
  obtain ⟨s1, hs1_def⟩ : ∃ s1, evalOps ((List.range r).flatMap (fun j => initConstOps (List.range N) (scr + j * L) (negF[j]?.getD 0) L)) s = s1 := ⟨_, rfl⟩
  have hs1 := hinit_inv r le_rfl
  rw [hs1_def] at hs1
  obtain ⟨s2, hs2_def⟩ : ∃ s2, evalOps (fqScalarMulOps (List.range N) r (xOff + (r - 1) * L) scr (scr + r * L) (scr + 3 * (r * L)) K L) s1 = s2 := ⟨_, rfl⟩
  have hxlast : (r - 1) * L + L ≤ r * L := by rw [show (r - 1) * L + L = ((r - 1) + 1) * L by ring, show r - 1 + 1 = r by omega]
  have hs2 := fqScalarMulOps_eval (W := W) (N := N) (r := r) (cOff := xOff + (r - 1) * L) (bOff := scr) (dst := scr + r * L) (scr := scr + 3 * (r * L))
    hN1 hL (by omega) (by omega) (by omega) (by omega)
    (by rcases hxs with h | h <;> [left; right] <;> omega)
    (by rcases hxs with h | h <;> [left; right] <;> omega)
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    hM1 hML hK (u (r - 1)) (hu (r - 1) (by omega)) (fun j => negF[j]?.getD 0) hnegF s1
    (fun i hi => by rw [hs1.1 _ (by rcases hxs with h | h <;> [left; right] <;> omega)]; exact hx_val (r - 1) (by omega) i hi)
    hs1.2 (fun k hk => by
      rw [hs1.1 _ (by omega), show scr + 3 * (r * L) + k = scr + (3 * (r * L) + k) by omega]
      exact hscr_zero _ (by omega))
  rw [hs2_def] at hs2
  obtain ⟨s3, hs3_def⟩ : ∃ s3, evalOps (cnotCopyOps (List.range N) (scr + r * L) (scr + 2 * (r * L)) L) s2 = s3 := ⟨_, rfl⟩
  have hR_le : L ≤ r * L := Nat.le_mul_of_pos_left L hr
  have hs3 : ∀ k, s3 k = if scr + 2 * (r * L) ≤ k ∧ k < scr + 2 * (r * L) + L then xor (s2 k) (s2 (scr + r * L + (k - (scr + 2 * (r * L))))) else s2 k := by
    rw [← hs3_def]; exact cnotCopyOps_eval hNL (Or.inl (by omega)) s2
  have hadd_inv : ∀ m ≤ r - 1,
      let st := evalOps ((List.range m).flatMap (fun j =>
        modAddOps (List.range N) (xOff + j * L) (scr + r * L + (j + 1) * L) (scr + 2 * (r * L) + (j + 1) * L) (scr + 3 * (r * L)) K L)) s3
      (∀ k, ¬ (scr + 2 * (r * L) + L ≤ k ∧ k < scr + 2 * (r * L) + (m + 1) * L) → st k = s3 k) ∧
      (∀ j < m, ∀ i < L, st (scr + 2 * (r * L) + (j + 1) * L + i) = ((u j + u (r - 1) * (negF[j + 1]?.getD 0)) % M).testBit i) := by
    intro m hm; induction m with
    | zero => refine ⟨fun k hk => rfl, fun j hj => by omega⟩
    | succ m ih =>
      obtain ⟨ih_out, ih_in⟩ := ih (Nat.le_of_lt hm)
      have hm_eq : (m + 1) * L = m * L + L := by ring
      have hm2_eq : (m + 1 + 1) * L = (m + 1) * L + L := by ring
      have hL_le_m1 : L ≤ (m + 1) * L := Nat.le_mul_of_pos_left L (by omega)
      have hm1 : (m + 1) * L + L ≤ r * L := by rw [show (m + 1) * L + L = (m + 2) * L by ring]; exact Nat.mul_le_mul_right L (by omega)
      have hm0 : m * L + L ≤ r * L := by rw [← hm_eq]; exact Nat.mul_le_mul_right L (by omega)
      set st := evalOps ((List.range m).flatMap (fun j =>
        modAddOps (List.range N) (xOff + j * L) (scr + r * L + (j + 1) * L) (scr + 2 * (r * L) + (j + 1) * L) (scr + 3 * (r * L)) K L)) s3
      have hma : ∀ i < L, st (xOff + m * L + i) = (u m).testBit i := fun i hi => by
        rw [ih_out _ (by rcases hxs with h | h <;> intro hbad <;> omega),
          hs3, if_neg (by rcases hxs with h | h <;> omega),
          hs2.1 _ (by rcases hxs with h | h <;> omega),
          hs1.1 _ (by rcases hxs with h | h <;> omega)]
        exact hx_val m (by omega) i hi
      have hmb : ∀ i < L, st (scr + r * L + (m + 1) * L + i) = ((u (r - 1) * (negF[m + 1]?.getD 0)) % M).testBit i := fun i hi => by
        rw [ih_out _ (by omega), hs3, if_neg (by omega), hs2.2 (m + 1) (by omega) i hi,
          hs1.1 _ (by omega), show scr + r * L + (m + 1) * L + i = scr + (r * L + (m + 1) * L + i) by omega,
          hscr_zero _ (by omega), Bool.false_xor]
      have hmscr : ∀ k < 5 * L + 2, st (scr + 3 * (r * L) + k) = false := fun k hk => by
        rw [ih_out _ (by omega), hs3, if_neg (by omega), hs2.1 _ (by omega), hs1.1 _ (by omega),
          show scr + 3 * (r * L) + k = scr + (3 * (r * L) + k) by omega]
        exact hscr_zero _ (by omega)
      have hstep := modAddOps_eval (W := W) (aOff := xOff + m * L) (bOff := scr + r * L + (m + 1) * L)
        (dst := scr + 2 * (r * L) + (m + 1) * L) (scr := scr + 3 * (r * L))
        hNL hL (by omega) (by omega) (by omega) (by omega)
        (by rcases hxs with h | h <;> [left; right] <;> omega)
        (by rcases hxs with h | h <;> [left; right] <;> omega)
        (by rcases hxs with h | h <;> [left; right] <;> omega)
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        hM1 hML hK (u m) ((u (r - 1) * (negF[m + 1]?.getD 0)) % M) (hu m (by omega)) (Nat.mod_lt _ (by omega))
        st hma hmb hmscr
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalOps_append]
      refine ⟨fun k hk => ?_, fun j hj i hi => ?_⟩
      · have hk1 : ¬ (scr + 2 * (r * L) + (m + 1) * L ≤ k ∧ k < scr + 2 * (r * L) + (m + 1) * L + L) := by
          intro h; apply hk; constructor <;> omega
        rw [hstep.1 k hk1, ih_out k (by intro h; apply hk; omega)]
      · by_cases hjm : j < m
        · have hj1 : (j + 1) * L + i < (m + 1) * L := by
            have := Nat.mul_le_mul_right L (by omega : j + 2 ≤ m + 1)
            rw [show (j + 2) * L = (j + 1) * L + L by ring] at this; omega
          rw [hstep.1 _ (by omega), ih_in j hjm i hi]
        · have hje : j = m := by omega
          subst hje
          rw [hstep.2 _ (by omega), show scr + 2 * (r * L) + (j + 1) * L + i - (scr + 2 * (r * L) + (j + 1) * L) = i by omega,
            ih_out _ (by omega), hs3, if_neg (by omega), hs2.1 _ (by omega), hs1.1 _ (by omega),
            show scr + 2 * (r * L) + (j + 1) * L + i = scr + (2 * (r * L) + (j + 1) * L + i) by omega,
            hscr_zero _ (by omega), Bool.false_xor, Nat.add_mod_mod]
  obtain ⟨sc, hsc_def⟩ : ∃ sc, evalOps (fqMulXComp (List.range N) negF r xOff scr K L) s = sc := ⟨_, rfl⟩
  have hsc_eq : sc = evalOps ((List.range (r - 1)).flatMap (fun j =>
      modAddOps (List.range N) (xOff + j * L) (scr + r * L + (j + 1) * L) (scr + 2 * (r * L) + (j + 1) * L) (scr + 3 * (r * L)) K L)) s3 := by
    rw [← hsc_def, fqMulXComp, rangeFuel_eq_range hNr, rangeFuel_eq_range hNr1, evalOps_append, evalOps_append,
      evalOps_append, hs1_def, hs2_def, hs3_def]
  have hadd := hadd_inv (r - 1) le_rfl
  rw [← hsc_eq] at hadd
  have hrm1 : (r - 1 + 1) * L = r * L := by rw [show r - 1 + 1 = r by omega]
  have hcopy_disj : scr + 2 * (r * L) + r * L ≤ dst ∨ dst + r * L ≤ scr + 2 * (r * L) := by
    rcases hds with h | h <;> [right; left] <;> omega
  have hb := evalOps_bennett_at outP (fqMulXComp (List.range N) negF r xOff scr K L)
    (cnotCopyOps (List.range N) (scr + 2 * (r * L)) dst (r * L)) s hcompV hcompW
    (fun k hk => by rw [hsc_def, cnotCopyOps_eval hNR hcopy_disj sc k, if_neg hk])
  refine ⟨fun k hk => ?_, fun j hj i hi => ?_⟩
  · dsimp only [fqMulXOps]; exact hb.1 k hk
  · have hj1 : j * L + i < r * L := by calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
                                            _ = (j + 1) * L := by ring
                                            _ ≤ r * L := Nat.mul_le_mul_right L hj
    dsimp only [fqMulXOps]
    rw [hb.2 _ (by dsimp [outP]; omega), hsc_def, cnotCopyOps_eval hNR hcopy_disj sc _, if_pos (by omega),
      show dst + j * L + i - dst = j * L + i by omega]
    have hsc_dst : sc (dst + j * L + i) = s (dst + j * L + i) := by
      rw [hadd.1 _ (by rcases hds with h | h <;> omega),
        hs3, if_neg (by rcases hds with h | h <;> omega),
        hs2.1 _ (by rcases hds with h | h <;> omega),
        hs1.1 _ (by rcases hds with h | h <;> omega)]
    rw [hsc_dst]; congr 1
    cases j with
    | zero =>
      have hs2_0 := hs2.2 0 hr i hi
      simp only [Nat.zero_mul, Nat.add_zero] at hs2_0
      simp only [Nat.zero_mul, ↓reduceIte, zero_add]
      rw [hadd.1 _ (by omega), hs3, if_pos (by omega), show scr + 2 * (r * L) + i - (scr + 2 * (r * L)) = i by omega,
        hs2.1 _ (by omega), hs1.1 _ (by omega), show scr + 2 * (r * L) + i = scr + (2 * (r * L) + i) by omega,
        hscr_zero _ (by omega), Bool.false_xor, hs2_0,
        hs1.1 _ (by omega), show scr + r * L + i = scr + (r * L + i) by omega,
        hscr_zero _ (by omega), Bool.false_xor]
    | succ j' =>
      have hj' : j' < r - 1 := by omega
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      simpa [Nat.add_assoc] using hadd.2 j' hj' i hi

lemma fqMulComp_valid {W N : ℕ} (negF : List ℕ) {r aOff bOff scr K L : ℕ}
    (hN : max (r * L) (max r L) ≤ N) (hL : 1 ≤ L) (hr : 1 ≤ r)
    (ha : aOff + r * L ≤ W) (hb : bOff + r * L ≤ W) (hscr : scr + fqMulScrW r L ≤ W)
    (has : aOff + r * L ≤ scr ∨ scr + fqMulScrW r L ≤ aOff)
    (hbs : bOff + r * L ≤ scr ∨ scr + fqMulScrW r L ≤ bOff) :
    ∀ op ∈ fqMulComp (List.range N) negF r aOff bOff scr K L, ValidOp W op := by
  have hN1 : max r L ≤ N := le_trans (le_max_right _ _) hN
  have hNr : r ≤ N := le_trans (le_max_left _ _) hN1
  have hScrW : fqMulScrW r L = (3 * r + 1) * (r * L) + fqMulXScrW r L := rfl
  have hXscrW : fqMulXScrW r L = 3 * (r * L) + modMulScrW L := rfl
  have hmodW : 5 * L + 2 ≤ modMulScrW L := by dsimp [modMulScrW]; omega
  rw [hScrW, hXscrW] at hscr has hbs
  have h_r1 : (r + 1) * (r * L) = r * (r * L) + r * L := by ring
  have h_2r1 : (2 * r + 1) * (r * L) = 2 * r * (r * L) + r * L := by ring
  have h_3r1 : (3 * r + 1) * (r * L) = 3 * r * (r * L) + r * L := by ring
  have hR_le : r * L ≤ r * (r * L) := Nat.le_mul_of_pos_left (r * L) hr
  have h1_le_3 : (r + 1) * (r * L) ≤ (3 * r + 1) * (r * L) := Nat.mul_le_mul_right _ (by omega)
  have h2_le_3 : (2 * r + 1) * (r * L) ≤ (3 * r + 1) * (r * L) := Nat.mul_le_mul_right _ (by omega)
  intro op hop
  simp only [fqMulComp, rangeFuel_eq_range hNr, List.mem_flatMap, List.mem_range, List.mem_append] at hop
  rcases hop with ⟨k, hk, (h1 | h2) | h3⟩
  · have h_r1k : (r + 1 + k) * (r * L) = (r + 1) * (r * L) + k * (r * L) := by ring
    have hk1 : k * (r * L) + r * L ≤ (r + 1) * (r * L) := by rw [show k * (r * L) + r * L = (k + 1) * (r * L) by ring]; exact Nat.mul_le_mul_right (r * L) (by omega)
    have hsk : (r + 1 + k) * (r * L) + r * L ≤ (2 * r + 1) * (r * L) := by rw [show (r + 1 + k) * (r * L) + r * L = (r + 1 + (k + 1)) * (r * L) by ring]; exact Nat.mul_le_mul_right (r * L) (by omega)
    have hsk_ge : (r + 1) * (r * L) ≤ (r + 1 + k) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
    exact fqMulXOps_valid negF hN hL hr (by omega) (by omega) (by rw [hXscrW]; omega) (Or.inl (by omega)) (Or.inl (by omega)) op h1
  · have har : (r - 1 - k) * L + L ≤ r * L := by
      rw [show (r - 1 - k) * L + L = ((r - 1 - k) + 1) * L by ring]; exact Nat.mul_le_mul_right L (by omega)
    have h_2r1k : (2 * r + 1 + k) * (r * L) = (2 * r + 1) * (r * L) + k * (r * L) := by ring
    have htk : (2 * r + 1 + k) * (r * L) + r * L ≤ (3 * r + 1) * (r * L) := by rw [show (2 * r + 1 + k) * (r * L) + r * L = (2 * r + 1 + (k + 1)) * (r * L) by ring]; exact Nat.mul_le_mul_right (r * L) (by omega)
    have htk_ge : (2 * r + 1) * (r * L) ≤ (2 * r + 1 + k) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
    exact fqScalarMulOps_valid hN1 hL (by omega) hb (by omega) (by omega)
      (by rcases has with h | h <;> [left; right] <;> omega)
      (by rcases hbs with h | h <;> [left; right] <;> omega)
      (Or.inl (by omega)) op h2
  · have h_r1k : (r + 1 + k) * (r * L) = (r + 1) * (r * L) + k * (r * L) := by ring
    have h_2r1k : (2 * r + 1 + k) * (r * L) = (2 * r + 1) * (r * L) + k * (r * L) := by ring
    have h_k1 : (k + 1) * (r * L) = k * (r * L) + r * L := by ring
    have hsk : (r + 1 + k) * (r * L) + r * L ≤ (2 * r + 1) * (r * L) := by rw [show (r + 1 + k) * (r * L) + r * L = (r + 1 + (k + 1)) * (r * L) by ring]; exact Nat.mul_le_mul_right (r * L) (by omega)
    have hsk_ge : (r + 1) * (r * L) ≤ (r + 1 + k) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
    have htk : (2 * r + 1 + k) * (r * L) + r * L ≤ (3 * r + 1) * (r * L) := by rw [show (2 * r + 1 + k) * (r * L) + r * L = (2 * r + 1 + (k + 1)) * (r * L) by ring]; exact Nat.mul_le_mul_right (r * L) (by omega)
    have htk_ge : (2 * r + 1) * (r * L) ≤ (2 * r + 1 + k) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
    have hak1 : (k + 1) * (r * L) + r * L ≤ (r + 1) * (r * L) := by rw [show (k + 1) * (r * L) + r * L = (k + 2) * (r * L) by ring]; exact Nat.mul_le_mul_right (r * L) (by omega)
    exact fqAddOps_valid hN1 hL (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by omega)) (Or.inr (by omega)) (Or.inl (by omega))
      (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) op h3

lemma fqMulComp_wires {P : ℕ → Prop} {N : ℕ} (negF : List ℕ) {r aOff bOff scr K L : ℕ}
    (hN : max (r * L) (max r L) ≤ N) (hr : 1 ≤ r)
    (ha : ∀ i < r * L, P (aOff + i)) (hb : ∀ i < r * L, P (bOff + i))
    (hscr : ∀ k < fqMulScrW r L, P (scr + k)) :
    ∀ op ∈ fqMulComp (List.range N) negF r aOff bOff scr K L, opAllWires P op := by
  have hN1 : max r L ≤ N := le_trans (le_max_right _ _) hN
  have hNr : r ≤ N := le_trans (le_max_left _ _) hN1
  have hScrW : fqMulScrW r L = (3 * r + 1) * (r * L) + fqMulXScrW r L := rfl
  have hXscrW : fqMulXScrW r L = 3 * (r * L) + modMulScrW L := rfl
  have hmem : ∀ off len, off + len ≤ fqMulScrW r L → ∀ i < len, P (scr + off + i) := fun off len hle i hi => by
    rw [show scr + off + i = scr + (off + i) by omega]; exact hscr (off + i) (by omega)
  have hsub_le : (3 * r + 1) * (r * L) + fqMulXScrW r L ≤ fqMulScrW r L := by rw [hScrW]
  have h_r1 : (r + 1) * (r * L) = r * (r * L) + r * L := by ring
  have h_2r1 : (2 * r + 1) * (r * L) = 2 * r * (r * L) + r * L := by ring
  have h_3r1 : (3 * r + 1) * (r * L) = 3 * r * (r * L) + r * L := by ring
  have hR_le : r * L ≤ r * (r * L) := Nat.le_mul_of_pos_left (r * L) hr
  have h1_le_3 : (r + 1) * (r * L) ≤ (3 * r + 1) * (r * L) := Nat.mul_le_mul_right _ (by omega)
  have h2_le_3 : (2 * r + 1) * (r * L) ≤ (3 * r + 1) * (r * L) := Nat.mul_le_mul_right _ (by omega)
  intro op hop
  simp only [fqMulComp, rangeFuel_eq_range hNr, List.mem_flatMap, List.mem_range, List.mem_append] at hop
  rcases hop with ⟨k, hk, (h1 | h2) | h3⟩
  · have h_r1k : (r + 1 + k) * (r * L) = (r + 1) * (r * L) + k * (r * L) := by ring
    have hk1 : k * (r * L) + r * L ≤ (r + 1) * (r * L) := by rw [show k * (r * L) + r * L = (k + 1) * (r * L) by ring]; exact Nat.mul_le_mul_right (r * L) (by omega)
    have hsk : (r + 1 + k) * (r * L) + r * L ≤ (2 * r + 1) * (r * L) := by rw [show (r + 1 + k) * (r * L) + r * L = (r + 1 + (k + 1)) * (r * L) by ring]; exact Nat.mul_le_mul_right (r * L) (by omega)
    exact fqMulXOps_wires (K := K) (L := L) negF hN hr
      (fun i hi => hmem (k * (r * L)) (r * L) (by rw [hScrW]; omega) i hi)
      (fun i hi => by
        rw [show scr + (r + 1) * (r * L) + k * (r * L) + i = scr + ((r + 1) * (r * L) + k * (r * L)) + i by omega]
        exact hmem ((r + 1) * (r * L) + k * (r * L)) (r * L) (by rw [hScrW]; omega) i hi)
      (hmem ((3 * r + 1) * (r * L)) (fqMulXScrW r L) hsub_le) op h1
  · have har : (r - 1 - k) * L + L ≤ r * L := by rw [show (r - 1 - k) * L + L = ((r - 1 - k) + 1) * L by ring]; exact Nat.mul_le_mul_right L (by omega)
    have h_2r1k : (2 * r + 1 + k) * (r * L) = (2 * r + 1) * (r * L) + k * (r * L) := by ring
    have htk : (2 * r + 1 + k) * (r * L) + r * L ≤ (3 * r + 1) * (r * L) := by rw [show (2 * r + 1 + k) * (r * L) + r * L = (2 * r + 1 + (k + 1)) * (r * L) by ring]; exact Nat.mul_le_mul_right (r * L) (by omega)
    exact fqScalarMulOps_wires (K := K) (L := L) hN1
      (fun i hi => by rw [show aOff + (r - 1 - k) * L + i = aOff + ((r - 1 - k) * L + i) by omega]; exact ha _ (by omega))
      hb
      (fun i hi => by
        rw [show scr + (2 * r + 1) * (r * L) + k * (r * L) + i = scr + ((2 * r + 1) * (r * L) + k * (r * L)) + i by omega]
        exact hmem ((2 * r + 1) * (r * L) + k * (r * L)) (r * L) (by rw [hScrW]; omega) i hi)
      (fun j hj => hmem ((3 * r + 1) * (r * L)) (fqMulXScrW r L) hsub_le j (by rw [hXscrW]; omega)) op h2
  · have h_r1k : (r + 1 + k) * (r * L) = (r + 1) * (r * L) + k * (r * L) := by ring
    have h_2r1k : (2 * r + 1 + k) * (r * L) = (2 * r + 1) * (r * L) + k * (r * L) := by ring
    have h_k1 : (k + 1) * (r * L) = k * (r * L) + r * L := by ring
    have hsk : (r + 1 + k) * (r * L) + r * L ≤ (2 * r + 1) * (r * L) := by rw [show (r + 1 + k) * (r * L) + r * L = (r + 1 + (k + 1)) * (r * L) by ring]; exact Nat.mul_le_mul_right (r * L) (by omega)
    have htk : (2 * r + 1 + k) * (r * L) + r * L ≤ (3 * r + 1) * (r * L) := by rw [show (2 * r + 1 + k) * (r * L) + r * L = (2 * r + 1 + (k + 1)) * (r * L) by ring]; exact Nat.mul_le_mul_right (r * L) (by omega)
    have hak1 : (k + 1) * (r * L) + r * L ≤ (r + 1) * (r * L) := by rw [show (k + 1) * (r * L) + r * L = (k + 2) * (r * L) by ring]; exact Nat.mul_le_mul_right (r * L) (by omega)
    exact fqAddOps_wires (K := K) (L := L) hN1
      (fun i hi => by
        rw [show scr + (r + 1) * (r * L) + k * (r * L) + i = scr + ((r + 1) * (r * L) + k * (r * L)) + i by omega]
        exact hmem ((r + 1) * (r * L) + k * (r * L)) (r * L) (by rw [hScrW]; omega) i hi)
      (fun i hi => by
        rw [show scr + (2 * r + 1) * (r * L) + k * (r * L) + i = scr + ((2 * r + 1) * (r * L) + k * (r * L)) + i by omega]
        exact hmem ((2 * r + 1) * (r * L) + k * (r * L)) (r * L) (by rw [hScrW]; omega) i hi)
      (fun i hi => hmem ((k + 1) * (r * L)) (r * L) (by rw [hScrW]; omega) i hi)
      (fun j hj => hmem ((3 * r + 1) * (r * L)) (fqMulXScrW r L) hsub_le j (by rw [hXscrW]; dsimp [modMulScrW] at *; omega)) op h3

lemma fqMulOps_valid {W N : ℕ} (negF : List ℕ) {r aOff bOff dst scr K L : ℕ}
    (hN : max (r * L) (max r L) ≤ N) (hL : 1 ≤ L) (hr : 1 ≤ r)
    (ha : aOff + r * L ≤ W) (hb : bOff + r * L ≤ W) (hd : dst + r * L ≤ W) (hscr : scr + fqMulScrW r L ≤ W)
    (has : aOff + r * L ≤ scr ∨ scr + fqMulScrW r L ≤ aOff)
    (hbs : bOff + r * L ≤ scr ∨ scr + fqMulScrW r L ≤ bOff)
    (hds : dst + r * L ≤ scr ∨ scr + fqMulScrW r L ≤ dst) :
    ∀ op ∈ fqMulOps (List.range N) negF r aOff bOff dst scr K L, ValidOp W op := by
  have hNR : r * L ≤ N := le_trans (le_max_left _ _) hN
  have hacc : scr + r * (r * L) + r * L ≤ scr + fqMulScrW r L := by
    have : (r + 1) * (r * L) ≤ (3 * r + 1) * (r * L) := Nat.mul_le_mul_right _ (by omega)
    have h1 : (r + 1) * (r * L) = r * (r * L) + r * L := by ring
    dsimp [fqMulScrW]; omega
  intro op hop; simp only [fqMulOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | h2) | h3
  · exact fqMulComp_valid negF hN hL hr ha hb hscr has hbs op h1
  · exact cnotCopyOps_valid hNR (by omega) hd (by rcases hds with h | h <;> [right; left] <;> omega) op h2
  · exact fqMulComp_valid negF hN hL hr ha hb hscr has hbs op h3

lemma fqMulOps_wires {P : ℕ → Prop} {N : ℕ} (negF : List ℕ) {r aOff bOff dst scr K L : ℕ}
    (hN : max (r * L) (max r L) ≤ N) (hr : 1 ≤ r)
    (ha : ∀ i < r * L, P (aOff + i)) (hb : ∀ i < r * L, P (bOff + i)) (hd : ∀ i < r * L, P (dst + i))
    (hscr : ∀ k < fqMulScrW r L, P (scr + k)) :
    ∀ op ∈ fqMulOps (List.range N) negF r aOff bOff dst scr K L, opAllWires P op := by
  have hNR : r * L ≤ N := le_trans (le_max_left _ _) hN
  have hacc : r * (r * L) + r * L ≤ fqMulScrW r L := by
    have : (r + 1) * (r * L) ≤ (3 * r + 1) * (r * L) := Nat.mul_le_mul_right _ (by omega)
    have h1 : (r + 1) * (r * L) = r * (r * L) + r * L := by ring
    dsimp [fqMulScrW]; omega
  intro op hop; simp only [fqMulOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | h2) | h3
  · exact fqMulComp_wires negF hN hr ha hb hscr op h1
  · exact cnotCopyOps_wires hNR (fun i hi => ⟨by
      rw [show scr + r * (r * L) + i = scr + (r * (r * L) + i) by omega]; exact hscr _ (by omega), hd i hi⟩) op h2
  · exact fqMulComp_wires negF hN hr ha hb hscr op h3

def negFList (D : FieldData) : List ℕ :=
  (List.range D.r).map fun j => (D.p - (D.f.coeff j).val) % D.p

lemma negFList_lt (D : FieldData) (j : ℕ) (hj : j < D.r) :
    (negFList D)[j]?.getD 0 < D.p := by
  simp only [negFList, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]
  exact Nat.mod_lt _ D.hp.pos

lemma negFList_val (D : FieldData) (j : ℕ) (hj : j < D.r) :
    (negFList D)[j]?.getD 0 = (D.p - (D.f.coeff j).val) % D.p := by
  simp [negFList, hj]

def hornerRec (D : FieldData) (u v : ℕ → ℕ) : ℕ → D.Fq
  | 0 => 0
  | k + 1 => hornerRec D u v k * AdjoinRoot.root D.f + ((u (D.r - 1 - k) : ℕ) : D.Fq) * polyEvalFq D v

lemma hornerRec_eq (D : FieldData) (u v : ℕ → ℕ) :
    ∀ k ≤ D.r, hornerRec D u v k =
      (∑ i ∈ Finset.range k, ((u (D.r - k + i) : ℕ) : D.Fq) * (AdjoinRoot.root D.f) ^ i) * polyEvalFq D v := by
  intro k hk
  induction k with
  | zero => simp [hornerRec]
  | succ k ih =>
    have ih' := ih (Nat.le_of_lt hk)
    rw [hornerRec, ih', Finset.sum_mul, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_range_succ', add_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [show D.r - (k + 1) + (i + 1) = D.r - k + i by omega, pow_succ']
      ring
    · simp [show D.r - (k + 1) = D.r - 1 - k by omega]

lemma hornerRec_full (D : FieldData) (u v : ℕ → ℕ) :
    hornerRec D u v D.r = polyEvalFq D u * polyEvalFq D v := by
  have := hornerRec_eq D u v D.r le_rfl
  simpa [polyEvalFq] using this

lemma fqMulOps_eval (D : FieldData) {W N aOff bOff dst scr K L : ℕ}
    (hN : max (D.r * L) (max D.r L) ≤ N) (hL : 1 ≤ L)
    (ha : aOff + D.r * L ≤ W) (hb : bOff + D.r * L ≤ W) (hd : dst + D.r * L ≤ W) (hscr : scr + fqMulScrW D.r L ≤ W)
    (had : aOff + D.r * L ≤ dst ∨ dst + D.r * L ≤ aOff)
    (has : aOff + D.r * L ≤ scr ∨ scr + fqMulScrW D.r L ≤ aOff)
    (hbd : bOff + D.r * L ≤ dst ∨ dst + D.r * L ≤ bOff)
    (hbs : bOff + D.r * L ≤ scr ∨ scr + fqMulScrW D.r L ≤ bOff)
    (hds : dst + D.r * L ≤ scr ∨ scr + fqMulScrW D.r L ≤ dst)
    (hML : 2 * D.p < 2 ^ L) (hK : K = 2 ^ L - D.p) (u v : ℕ → ℕ)
    (hu : ∀ j < D.r, u j < D.p) (hv : ∀ j < D.r, v j < D.p)
    (s : ℕ → Bool)
    (ha_val : ∀ j < D.r, ∀ i < L, s (aOff + j * L + i) = (u j).testBit i)
    (hb_val : ∀ j < D.r, ∀ i < L, s (bOff + j * L + i) = (v j).testBit i)
    (hscr_zero : ∀ k < fqMulScrW D.r L, s (scr + k) = false) :
    let st := evalOps (fqMulOps (List.range N) (negFList D) D.r aOff bOff dst scr K L) s
    (∀ k, ¬ (dst ≤ k ∧ k < dst + D.r * L) → st k = s k) ∧
    ∃ w : ℕ → ℕ, (∀ j < D.r, w j < D.p) ∧
      polyEvalFq D w = polyEvalFq D u * polyEvalFq D v ∧
      ∀ j < D.r, ∀ i < L, st (dst + j * L + i) = xor (s (dst + j * L + i)) ((w j).testBit i) := by
  have hr : 1 ≤ D.r := D.hr
  have hM1 : 1 ≤ D.p := D.hp.pos
  have hN1 : max D.r L ≤ N := le_trans (le_max_right _ _) hN
  have hNr : D.r ≤ N := le_trans (le_max_left _ _) hN1
  have hNR : D.r * L ≤ N := le_trans (le_max_left _ _) hN
  let outP := fun k => dst ≤ k ∧ k < dst + D.r * L
  have hcompV : ∀ op ∈ fqMulComp (List.range N) (negFList D) D.r aOff bOff scr K L, ValidOp W op :=
    fqMulComp_valid (negFList D) hN hL hr ha hb hscr has hbs
  have hcompW : ∀ op ∈ fqMulComp (List.range N) (negFList D) D.r aOff bOff scr K L, opAllWires (fun k => ¬ outP k) op :=
    fqMulComp_wires (negFList D) hN hr (fun i hi => by dsimp [outP]; omega) (fun i hi => by dsimp [outP]; omega)
      (fun k hk => by dsimp [outP]; omega)
  let stepFn (k : ℕ) (w : ℕ → ℕ) : ℕ → ℕ :=
    fun j => ((((if j = 0 then 0 else w (j - 1)) + w (D.r - 1) * (negFList D)[j]?.getD 0) % D.p +
      (u (D.r - 1 - k) * v j) % D.p) % D.p)
  let wSeq : ℕ → (ℕ → ℕ) := Nat.rec (fun _ => 0) stepFn
  have hw_lt : ∀ m, ∀ j < D.r, wSeq m j < D.p := fun m j hj => by
    cases m with
    | zero => exact hM1
    | succ m => exact Nat.mod_lt _ D.hp.pos
  have hw_poly : ∀ m ≤ D.r, polyEvalFq D (wSeq m) = hornerRec D u v m := fun m hm => by
    induction m with
    | zero => simp [wSeq, polyEvalFq_zero, hornerRec]
    | succ m ih =>
      rw [hornerRec, ← ih (Nat.le_of_lt hm)]
      change polyEvalFq D (stepFn m (wSeq m)) = _
      have heq1 : polyEvalFq D (stepFn m (wSeq m)) =
          polyEvalFq D (fun j => ((if j = 0 then 0 else wSeq m (j - 1)) + wSeq m (D.r - 1) * (negFList D)[j]?.getD 0) % D.p) +
          polyEvalFq D (fun j => (u (D.r - 1 - m) * v j) % D.p) := by
        rw [polyEvalFq_add]
      rw [heq1]
      congr 1
      · rw [polyEvalFq_mulX]; apply polyEvalFq_congr; intro j hj; rw [negFList_val D j hj]
      · rw [polyEvalFq_smul]
  have hScrW_eq : fqMulScrW D.r L = (3 * D.r + 1) * (D.r * L) + fqMulXScrW D.r L := rfl
  have hXscrW_eq : fqMulXScrW D.r L = 3 * (D.r * L) + modMulScrW L := rfl
  have hmodW : 5 * L + 2 ≤ modMulScrW L := by dsimp [modMulScrW]; omega
  have h1_le_3 : (D.r + 1) * (D.r * L) ≤ (3 * D.r + 1) * (D.r * L) := Nat.mul_le_mul_right (D.r * L) (by omega)
  have h2_le_3 : (2 * D.r + 1) * (D.r * L) ≤ (3 * D.r + 1) * (D.r * L) := Nat.mul_le_mul_right (D.r * L) (by omega)
  have hR1_eq : (D.r + 1) * (D.r * L) = D.r * (D.r * L) + D.r * L := by ring
  have hR_le : D.r * L ≤ D.r * (D.r * L) := Nat.le_mul_of_pos_left (D.r * L) hr
  have hinv : ∀ m ≤ D.r,
      let st := evalOps ((List.range m).flatMap fun k =>
        fqMulXOps (List.range N) (negFList D) D.r (scr + k * (D.r * L)) (scr + (D.r + 1) * (D.r * L) + k * (D.r * L)) (scr + (3 * D.r + 1) * (D.r * L)) K L ++
        fqScalarMulOps (List.range N) D.r (aOff + (D.r - 1 - k) * L) bOff (scr + (2 * D.r + 1) * (D.r * L) + k * (D.r * L)) (scr + (3 * D.r + 1) * (D.r * L)) K L ++
        fqAddOps (List.range N) D.r (scr + (D.r + 1) * (D.r * L) + k * (D.r * L)) (scr + (2 * D.r + 1) * (D.r * L) + k * (D.r * L)) (scr + (k + 1) * (D.r * L)) (scr + (3 * D.r + 1) * (D.r * L)) K L) s
      (∀ k, k < scr ∨ scr + fqMulScrW D.r L ≤ k → st k = s k) ∧
      (∀ j < D.r, ∀ i < L, st (scr + m * (D.r * L) + j * L + i) = (wSeq m j).testBit i) ∧
      (∀ t, m * (D.r * L) + D.r * L ≤ t → t < (D.r + 1) * (D.r * L) → st (scr + t) = false) ∧
      (∀ t, (D.r + 1) * (D.r * L) + m * (D.r * L) ≤ t → t < (2 * D.r + 1) * (D.r * L) → st (scr + t) = false) ∧
      (∀ t, (2 * D.r + 1) * (D.r * L) + m * (D.r * L) ≤ t → t < (3 * D.r + 1) * (D.r * L) → st (scr + t) = false) ∧
      (∀ t, (3 * D.r + 1) * (D.r * L) ≤ t → t < fqMulScrW D.r L → st (scr + t) = false) := by
    intro m hm; induction m with
    | zero =>
      refine ⟨fun k _ => rfl, fun j hj i hi => ?_, fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_⟩
      · have hj1 : j * L + i < D.r * L := by
          calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
               _ = (j + 1) * L := by ring
               _ ≤ D.r * L := Nat.mul_le_mul_right L hj
        simp [wSeq]
        rw [show scr + j * L + i = scr + (j * L + i) by omega, hscr_zero]
        rw [hScrW_eq]; omega
      · simp only [List.range_zero, List.flatMap_nil, evalOps_nil]; exact hscr_zero t (by rw [hScrW_eq]; omega)
      · simp only [List.range_zero, List.flatMap_nil, evalOps_nil]; exact hscr_zero t (by rw [hScrW_eq]; omega)
      · simp only [List.range_zero, List.flatMap_nil, evalOps_nil]; exact hscr_zero t (by rw [hScrW_eq]; omega)
      · simp only [List.range_zero, List.flatMap_nil, evalOps_nil]; exact hscr_zero t ht2
    | succ m ih =>
      obtain ⟨ih_out, ih_acc, ih_a, ih_s, ih_t, ih_sub⟩ := ih (Nat.le_of_lt hm)
      obtain ⟨st0, hst0_def⟩ : ∃ st0, evalOps ((List.range m).flatMap fun k =>
        fqMulXOps (List.range N) (negFList D) D.r (scr + k * (D.r * L)) (scr + (D.r + 1) * (D.r * L) + k * (D.r * L)) (scr + (3 * D.r + 1) * (D.r * L)) K L ++
        fqScalarMulOps (List.range N) D.r (aOff + (D.r - 1 - k) * L) bOff (scr + (2 * D.r + 1) * (D.r * L) + k * (D.r * L)) (scr + (3 * D.r + 1) * (D.r * L)) K L ++
        fqAddOps (List.range N) D.r (scr + (D.r + 1) * (D.r * L) + k * (D.r * L)) (scr + (2 * D.r + 1) * (D.r * L) + k * (D.r * L)) (scr + (k + 1) * (D.r * L)) (scr + (3 * D.r + 1) * (D.r * L)) K L) s = st0 := ⟨_, rfl⟩
      rw [hst0_def] at ih_out ih_acc ih_a ih_s ih_t ih_sub
      have hm1_eq : (m + 1) * (D.r * L) = m * (D.r * L) + D.r * L := by ring
      have hm_s1_eq : (D.r + 1) * (D.r * L) + (m + 1) * (D.r * L) =
          (D.r + 1) * (D.r * L) + m * (D.r * L) + D.r * L := by ring
      have hm_t1_eq : (2 * D.r + 1) * (D.r * L) + (m + 1) * (D.r * L) =
          (2 * D.r + 1) * (D.r * L) + m * (D.r * L) + D.r * L := by ring
      have hm_mul : m * (D.r * L) + D.r * L ≤ (D.r + 1) * (D.r * L) := by
        calc m * (D.r * L) + D.r * L = (m + 1) * (D.r * L) := by ring
             _ ≤ (D.r + 1) * (D.r * L) := Nat.mul_le_mul_right (D.r * L) (by omega)
      have hm_s : (D.r + 1) * (D.r * L) + m * (D.r * L) + D.r * L ≤ (2 * D.r + 1) * (D.r * L) := by
        calc (D.r + 1) * (D.r * L) + m * (D.r * L) + D.r * L = (D.r + 1 + (m + 1)) * (D.r * L) := by ring
             _ ≤ (2 * D.r + 1) * (D.r * L) := Nat.mul_le_mul_right (D.r * L) (by omega)
      have hm_t : (2 * D.r + 1) * (D.r * L) + m * (D.r * L) + D.r * L ≤ (3 * D.r + 1) * (D.r * L) := by
        calc (2 * D.r + 1) * (D.r * L) + m * (D.r * L) + D.r * L = (2 * D.r + 1 + (m + 1)) * (D.r * L) := by ring
             _ ≤ (3 * D.r + 1) * (D.r * L) := Nat.mul_le_mul_right (D.r * L) (by omega)
      have hscr_le : scr + (3 * D.r + 1) * (D.r * L) ≤ W := by
        have hscr' := hscr; rw [hScrW_eq] at hscr'; omega
      have hsub_x_w : scr + (3 * D.r + 1) * (D.r * L) + fqMulXScrW D.r L ≤ W := by
        have := hscr; rw [hScrW_eq] at this; omega
      have hsub_mul_w : scr + (3 * D.r + 1) * (D.r * L) + modMulScrW L ≤ W := by
        have := hscr; rw [hScrW_eq, hXscrW_eq] at this; omega
      have hsub_add_w : scr + (3 * D.r + 1) * (D.r * L) + (5 * L + 2) ≤ W := by
        have := hscr; rw [hScrW_eq, hXscrW_eq] at this; omega
      have hstep1 := fqMulXOps_eval (W := W) (negFList D)
        (xOff := scr + m * (D.r * L)) (dst := scr + (D.r + 1) * (D.r * L) + m * (D.r * L))
        (scr := scr + (3 * D.r + 1) * (D.r * L))
        hN hL hr (by omega) (by omega) hsub_x_w
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        hM1 hML hK (fun j hj => negFList_lt D j hj) (wSeq m) (hw_lt m) st0
        (fun j hj i hi => by simpa [Nat.add_assoc] using ih_acc j hj i hi)
        (fun k hk => by rw [show scr + (3 * D.r + 1) * (D.r * L) + k = scr + ((3 * D.r + 1) * (D.r * L) + k) by omega]; exact ih_sub _ (by omega) (by rw [hScrW_eq]; omega))
      obtain ⟨st1, hst1_def⟩ : ∃ st1, evalOps (fqMulXOps (List.range N) (negFList D) D.r (scr + m * (D.r * L)) (scr + (D.r + 1) * (D.r * L) + m * (D.r * L)) (scr + (3 * D.r + 1) * (D.r * L)) K L) st0 = st1 := ⟨_, rfl⟩
      rw [hst1_def] at hstep1
      have ha_m : (D.r - 1 - m) * L + L ≤ D.r * L := by
        rw [show (D.r - 1 - m) * L + L = ((D.r - 1 - m) + 1) * L by ring]; exact Nat.mul_le_mul_right L (by omega)
      have hstep2 := fqScalarMulOps_eval (W := W)
        (cOff := aOff + (D.r - 1 - m) * L) (bOff := bOff)
        (dst := scr + (2 * D.r + 1) * (D.r * L) + m * (D.r * L))
        (scr := scr + (3 * D.r + 1) * (D.r * L))
        hN1 hL (by omega) hb (by omega) hsub_mul_w
        (by rcases has with h | h
            · left; omega
            · right; rw [hScrW_eq, hXscrW_eq] at h; omega)
        (by rcases has with h | h <;> first | (left; omega) | (right; rw [hScrW_eq, hXscrW_eq] at h; omega))
        (by rcases hbs with h | h <;> first | (left; omega) | (right; rw [hScrW_eq, hXscrW_eq] at h; omega))
        (by rcases hbs with h | h <;> first | (left; omega) | (right; rw [hScrW_eq, hXscrW_eq] at h; omega))
        (Or.inl (by omega)) hM1 hML hK (u (D.r - 1 - m)) (hu _ (by omega)) v hv st1
        (fun i hi => by
          rw [hstep1.1 _ (by omega),
            ih_out _ (by rcases has with h | h <;> first | (left; omega) | (right; rw [hScrW_eq] at h; omega))]
          exact ha_val _ (by omega) i hi)
        (fun j hj i hi => by
          have hj1 : j * L + i < D.r * L := by
            calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
                 _ = (j + 1) * L := by ring
                 _ ≤ D.r * L := Nat.mul_le_mul_right L hj
          rw [hstep1.1 _ (by intro h1; rcases hbs with h | h; omega; rw [hScrW_eq, hXscrW_eq] at h; omega),
            ih_out _ (by rcases hbs with h | h <;> first | (left; omega) | (right; rw [hScrW_eq] at h; omega))]
          exact hb_val j hj i hi)
        (fun k hk => by
          rw [hstep1.1 _ (by omega), show scr + (3 * D.r + 1) * (D.r * L) + k = scr + ((3 * D.r + 1) * (D.r * L) + k) by omega]
          exact ih_sub _ (by omega) (by rw [hScrW_eq, hXscrW_eq]; omega))
      obtain ⟨st2, hst2_def⟩ : ∃ st2, evalOps (fqScalarMulOps (List.range N) D.r (aOff + (D.r - 1 - m) * L) bOff (scr + (2 * D.r + 1) * (D.r * L) + m * (D.r * L)) (scr + (3 * D.r + 1) * (D.r * L)) K L) st1 = st2 := ⟨_, rfl⟩
      rw [hst2_def] at hstep2
      have hm1_acc : (m + 1) * (D.r * L) + D.r * L ≤ (D.r + 1) * (D.r * L) := by
        rw [show (m + 1) * (D.r * L) + D.r * L = (m + 2) * (D.r * L) by ring]; exact Nat.mul_le_mul_right (D.r * L) (by omega)
      let dShift := fun j => ((if j = 0 then 0 else wSeq m (j - 1)) + wSeq m (D.r - 1) * (negFList D)[j]?.getD 0) % D.p
      let dTerm := fun j => (u (D.r - 1 - m) * v j) % D.p
      have hstep3 := fqAddOps_eval (W := W)
        (aOff := scr + (D.r + 1) * (D.r * L) + m * (D.r * L))
        (bOff := scr + (2 * D.r + 1) * (D.r * L) + m * (D.r * L))
        (dst := scr + (m + 1) * (D.r * L))
        (scr := scr + (3 * D.r + 1) * (D.r * L))
        hN1 hL (by omega) (by omega) (by omega) hsub_add_w
        (Or.inl (by omega)) (Or.inr (by omega)) (Or.inl (by omega))
        (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        hM1 hML hK dShift dTerm (fun j _ => Nat.mod_lt _ D.hp.pos) (fun j _ => Nat.mod_lt _ D.hp.pos) st2
        (fun j hj i hi => by
          have hj1 : j * L + i < D.r * L := by
            calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
                 _ = (j + 1) * L := by ring
                 _ ≤ D.r * L := Nat.mul_le_mul_right L hj
          rw [hstep2.1 _ (by omega), hstep1.2 j hj i hi,
            show scr + (D.r + 1) * (D.r * L) + m * (D.r * L) + j * L + i = scr + ((D.r + 1) * (D.r * L) + m * (D.r * L) + j * L + i) by omega,
            ih_s _ (by omega) (by omega), Bool.false_xor])
        (fun j hj i hi => by
          have hj1 : j * L + i < D.r * L := by
            calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
                 _ = (j + 1) * L := by ring
                 _ ≤ D.r * L := Nat.mul_le_mul_right L hj
          rw [hstep2.2 j hj i hi,
            show scr + (2 * D.r + 1) * (D.r * L) + m * (D.r * L) + j * L + i = scr + ((2 * D.r + 1) * (D.r * L) + m * (D.r * L) + j * L + i) by omega,
            hstep1.1 _ (by omega), ih_t _ (by omega) (by omega), Bool.false_xor])
        (fun k hk => by
          rw [hstep2.1 _ (by omega), hstep1.1 _ (by omega),
            show scr + (3 * D.r + 1) * (D.r * L) + k = scr + ((3 * D.r + 1) * (D.r * L) + k) by omega]
          exact ih_sub _ (by omega) (by rw [hScrW_eq, hXscrW_eq]; omega))
      obtain ⟨st3, hst3_def⟩ : ∃ st3, evalOps (fqAddOps (List.range N) D.r (scr + (D.r + 1) * (D.r * L) + m * (D.r * L)) (scr + (2 * D.r + 1) * (D.r * L) + m * (D.r * L)) (scr + (m + 1) * (D.r * L)) (scr + (3 * D.r + 1) * (D.r * L)) K L) st2 = st3 := ⟨_, rfl⟩
      rw [hst3_def] at hstep3
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalOps_append, hst0_def,
        evalOps_append, evalOps_append, hst1_def, hst2_def, hst3_def]
      refine ⟨fun k hk => ?_, fun j hj i hi => ?_, fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_⟩
      · rw [hstep3.1 k (by omega), hstep2.1 k (by omega), hstep1.1 k (by omega), ih_out k hk]
      · have hj1 : j * L + i < D.r * L := by
          calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
            _ = (j + 1) * L := by ring
            _ ≤ D.r * L := Nat.mul_le_mul_right L hj
        rw [hstep3.2 j hj i hi, show scr + (m + 1) * (D.r * L) + j * L + i = scr + ((m + 1) * (D.r * L) + j * L + i) by omega,
          hstep2.1 _ (by omega), hstep1.1 _ (by omega), ih_a _ (by omega) (by omega), Bool.false_xor]
      · rw [hstep3.1 _ (by omega), hstep2.1 _ (by omega), hstep1.1 _ (by omega)]
        exact ih_a t (by omega) ht2
      · rw [hstep3.1 _ (by omega), hstep2.1 _ (by omega), hstep1.1 _ (by omega)]
        exact ih_s t (by omega) ht2
      · rw [hstep3.1 _ (by omega), hstep2.1 _ (by omega), hstep1.1 _ (by omega)]
        exact ih_t t (by omega) ht2
      · rw [hScrW_eq, hXscrW_eq] at ht2
        rw [hstep3.1 _ (by omega), hstep2.1 _ (by omega), hstep1.1 _ (by omega)]
        exact ih_sub t ht1 ht2
  have hcomp_eval := hinv D.r le_rfl
  obtain ⟨sc, hsc_def⟩ : ∃ sc, evalOps (fqMulComp (List.range N) (negFList D) D.r aOff bOff scr K L) s = sc := ⟨_, rfl⟩
  have hsc_eq : sc = evalOps ((List.range D.r).flatMap fun k =>
      fqMulXOps (List.range N) (negFList D) D.r (scr + k * (D.r * L)) (scr + (D.r + 1) * (D.r * L) + k * (D.r * L)) (scr + (3 * D.r + 1) * (D.r * L)) K L ++
      fqScalarMulOps (List.range N) D.r (aOff + (D.r - 1 - k) * L) bOff (scr + (2 * D.r + 1) * (D.r * L) + k * (D.r * L)) (scr + (3 * D.r + 1) * (D.r * L)) K L ++
      fqAddOps (List.range N) D.r (scr + (D.r + 1) * (D.r * L) + k * (D.r * L)) (scr + (2 * D.r + 1) * (D.r * L) + k * (D.r * L)) (scr + (k + 1) * (D.r * L)) (scr + (3 * D.r + 1) * (D.r * L)) K L) s := by
    rw [← hsc_def, fqMulComp, rangeFuel_eq_range hNr]
  have hrl_le : D.r * (D.r * L) + D.r * L ≤ (3 * D.r + 1) * (D.r * L) := by
    calc D.r * (D.r * L) + D.r * L = (D.r + 1) * (D.r * L) := by ring
         _ ≤ (3 * D.r + 1) * (D.r * L) := Nat.mul_le_mul_right _ (by omega)
  have hcopy_disj : scr + D.r * (D.r * L) + D.r * L ≤ dst ∨ dst + D.r * L ≤ scr + D.r * (D.r * L) := by
    rcases hds with h | h
    · right; omega
    · left; rw [hScrW_eq] at h; omega
  have hb := evalOps_bennett_at outP (fqMulComp (List.range N) (negFList D) D.r aOff bOff scr K L)
    (cnotCopyOps (List.range N) (scr + D.r * (D.r * L)) dst (D.r * L)) s hcompV hcompW
    (fun k hk => by rw [hsc_def, cnotCopyOps_eval hNR hcopy_disj sc k, if_neg hk])
  refine ⟨fun k hk => ?_, wSeq D.r, hw_lt D.r, ?_, fun j hj i hi => ?_⟩
  · dsimp only [fqMulOps]; exact hb.1 k hk
  · rw [hw_poly D.r le_rfl, hornerRec_full]
  · have hj1 : j * L + i < D.r * L := by
      calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
           _ = (j + 1) * L := by ring
           _ ≤ D.r * L := Nat.mul_le_mul_right L hj
    dsimp only [fqMulOps]
    rw [hb.2 _ (by dsimp [outP]; omega), hsc_def, cnotCopyOps_eval hNR hcopy_disj sc _, if_pos (by omega),
      show dst + j * L + i - dst = j * L + i by omega, hsc_eq,
      hcomp_eval.1 _ (by rcases hds with h | h <;> [left; right] <;> omega)]
    simpa [Nat.add_assoc] using congrArg (xor (s (dst + j * L + i))) (hcomp_eval.2.1 j hj i hi)

lemma fqPowComp_valid {W N : ℕ} (negF : List ℕ) (expBits : List Bool) {r xOff scr K L : ℕ}
    (hN : max (r * L) (max (max r L) expBits.length) ≤ N) (hL : 1 ≤ L) (hr : 1 ≤ r)
    (hx : xOff + r * L ≤ W) (hscr : scr + fqPowScrW expBits.length r L ≤ W)
    (hxs : xOff + r * L ≤ scr ∨ scr + fqPowScrW expBits.length r L ≤ xOff) :
    ∀ op ∈ fqPowComp (List.range N) negF expBits r xOff scr K L, ValidOp W op := by
  have hN1 : max (r * L) (max r L) ≤ N := max_le (le_trans (le_max_left _ _) hN) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN))
  have hNR : r * L ≤ N := le_trans (le_max_left _ _) hN1
  have hNE : expBits.length ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hR_pos : 0 < r * L := Nat.mul_pos hr hL
  have hPowW : fqPowScrW expBits.length r L = 2 * (expBits.length + 1) * (r * L) + fqMulScrW r L := rfl
  have hMulW : fqMulScrW r L = (3 * r + 1) * (r * L) + fqMulXScrW r L := rfl
  have hMul_ge : r * L ≤ fqMulScrW r L := by
    rw [hMulW]
    have : r * L ≤ (3 * r + 1) * (r * L) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have h2e_eq : 2 * (expBits.length + 1) * (r * L) = (expBits.length + 1) * (r * L) + (expBits.length + 1) * (r * L) := by ring
  have he1 : (expBits.length + 1) * (r * L) ≤ 2 * (expBits.length + 1) * (r * L) := by rw [h2e_eq]; omega
  have he_pos : r * L ≤ (expBits.length + 1) * (r * L) := Nat.le_mul_of_pos_left _ (by omega)
  rw [hPowW] at hscr hxs
  intro op hop
  simp only [fqPowComp, rangeFuel_eq_range hNE, List.mem_append, List.mem_singleton, List.mem_flatMap,
    List.mem_range] at hop
  rcases hop with ((h1 | rfl) | ⟨t, ht, h3 | h4⟩)
  · exact cnotCopyOps_valid hNR hx (by omega)
      (by rcases hxs with h | h <;> [left; right] <;> omega) op h1
  · exact Or.inl ⟨rfl, by dsimp [opX]; omega⟩
  · have ht1 : t * (r * L) + r * L ≤ (expBits.length + 1) * (r * L) := by
      calc t * (r * L) + r * L = (t + 1) * (r * L) := by ring
           _ ≤ (expBits.length + 1) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
    have ht2 : (t + 1) * (r * L) + r * L ≤ (expBits.length + 1) * (r * L) := by
      calc (t + 1) * (r * L) + r * L = (t + 2) * (r * L) := by ring
           _ ≤ (expBits.length + 1) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
    exact fqMulOps_valid (K := K) (L := L) negF hN1 hL hr (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) op h3
  · split_ifs at h4
    · have ht1 : t * (r * L) + r * L ≤ (expBits.length + 1) * (r * L) := by
        calc t * (r * L) + r * L = (t + 1) * (r * L) := by ring
             _ ≤ (expBits.length + 1) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
      have ht2 : (t + 1) * (r * L) + r * L ≤ (expBits.length + 1) * (r * L) := by
        calc (t + 1) * (r * L) + r * L = (t + 2) * (r * L) := by ring
             _ ≤ (expBits.length + 1) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
      have hm_mul : (t + 1) * (r * L) = t * (r * L) + r * L := by ring
      exact fqMulOps_valid (K := K) (L := L) negF hN1 hL hr (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) op h4
    · have ht1 : t * (r * L) + r * L ≤ (expBits.length + 1) * (r * L) := by
        calc t * (r * L) + r * L = (t + 1) * (r * L) := by ring
             _ ≤ (expBits.length + 1) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
      have ht2 : (t + 1) * (r * L) + r * L ≤ (expBits.length + 1) * (r * L) := by
        calc (t + 1) * (r * L) + r * L = (t + 2) * (r * L) := by ring
             _ ≤ (expBits.length + 1) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
      have hm_mul : (t + 1) * (r * L) = t * (r * L) + r * L := by ring
      exact cnotCopyOps_valid hNR (by omega) (by omega) (Or.inl (by omega)) op h4

lemma fqPowComp_wires {P : ℕ → Prop} {N : ℕ} (negF : List ℕ) (expBits : List Bool) {r xOff scr K L : ℕ}
    (hN : max (r * L) (max (max r L) expBits.length) ≤ N) (hL : 1 ≤ L) (hr : 1 ≤ r)
    (hx : ∀ i < r * L, P (xOff + i)) (hscr : ∀ k < fqPowScrW expBits.length r L, P (scr + k)) :
    ∀ op ∈ fqPowComp (List.range N) negF expBits r xOff scr K L, opAllWires P op := by
  have hN1 : max (r * L) (max r L) ≤ N := max_le (le_trans (le_max_left _ _) hN) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN))
  have hNR : r * L ≤ N := le_trans (le_max_left _ _) hN1
  have hNE : expBits.length ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hmem : ∀ off len, off + len ≤ fqPowScrW expBits.length r L → ∀ i < len, P (scr + off + i) := fun off len hle i hi => by
    rw [show scr + off + i = scr + (off + i) by omega]; exact hscr (off + i) (by omega)
  have hR_pos : 0 < r * L := Nat.mul_pos hr hL
  have hPowW : fqPowScrW expBits.length r L = 2 * (expBits.length + 1) * (r * L) + fqMulScrW r L := rfl
  have hMulW : fqMulScrW r L = (3 * r + 1) * (r * L) + fqMulXScrW r L := rfl
  have hMul_ge : r * L ≤ fqMulScrW r L := by
    rw [hMulW]
    have : r * L ≤ (3 * r + 1) * (r * L) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have h2e_eq : 2 * (expBits.length + 1) * (r * L) = (expBits.length + 1) * (r * L) + (expBits.length + 1) * (r * L) := by ring
  have he1 : (expBits.length + 1) * (r * L) ≤ 2 * (expBits.length + 1) * (r * L) := by rw [h2e_eq]; omega
  have he_pos : r * L ≤ (expBits.length + 1) * (r * L) := Nat.le_mul_of_pos_left _ (by omega)
  have hsub_le : 2 * (expBits.length + 1) * (r * L) + fqMulScrW r L ≤ fqPowScrW expBits.length r L := by rw [hPowW]
  intro op hop
  simp only [fqPowComp, rangeFuel_eq_range hNE, List.mem_append, List.mem_singleton, List.mem_flatMap,
    List.mem_range] at hop
  rcases hop with ((h1 | rfl) | ⟨t, ht, h3 | h4⟩)
  · exact cnotCopyOps_wires hNR (fun i hi => ⟨hx i hi, hmem 0 (r * L) (by rw [hPowW]; omega) i hi⟩) op h1
  · exact Or.inl ⟨rfl, hmem ((expBits.length + 1) * (r * L)) (r * L) (by rw [hPowW]; omega) 0 hR_pos⟩
  · have ht1 : t * (r * L) + r * L ≤ (expBits.length + 1) * (r * L) := by
      calc t * (r * L) + r * L = (t + 1) * (r * L) := by ring
           _ ≤ (expBits.length + 1) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
    have ht2 : (t + 1) * (r * L) + r * L ≤ (expBits.length + 1) * (r * L) := by
      calc (t + 1) * (r * L) + r * L = (t + 2) * (r * L) := by ring
           _ ≤ (expBits.length + 1) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
    exact fqMulOps_wires (K := K) (L := L) negF hN1 hr (hmem (t * (r * L)) (r * L) (by rw [hPowW]; omega))
      (hmem (t * (r * L)) (r * L) (by rw [hPowW]; omega)) (hmem ((t + 1) * (r * L)) (r * L) (by rw [hPowW]; omega))
      (hmem (2 * (expBits.length + 1) * (r * L)) (fqMulScrW r L) hsub_le) op h3
  · split_ifs at h4
    · have ht1 : t * (r * L) + r * L ≤ (expBits.length + 1) * (r * L) := by
        calc t * (r * L) + r * L = (t + 1) * (r * L) := by ring
             _ ≤ (expBits.length + 1) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
      have ht2 : (t + 1) * (r * L) + r * L ≤ (expBits.length + 1) * (r * L) := by
        calc (t + 1) * (r * L) + r * L = (t + 2) * (r * L) := by ring
             _ ≤ (expBits.length + 1) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
      exact fqMulOps_wires (K := K) (L := L) negF hN1 hr
        (fun i hi => by
          rw [show scr + (expBits.length + 1) * (r * L) + t * (r * L) + i = scr + ((expBits.length + 1) * (r * L) + t * (r * L)) + i by omega]
          exact hmem ((expBits.length + 1) * (r * L) + t * (r * L)) (r * L) (by rw [hPowW]; omega) i hi)
        (hmem (t * (r * L)) (r * L) (by rw [hPowW]; omega))
        (fun i hi => by
          rw [show scr + (expBits.length + 1) * (r * L) + (t + 1) * (r * L) + i = scr + ((expBits.length + 1) * (r * L) + (t + 1) * (r * L)) + i by omega]
          exact hmem ((expBits.length + 1) * (r * L) + (t + 1) * (r * L)) (r * L) (by rw [hPowW]; omega) i hi)
        (hmem (2 * (expBits.length + 1) * (r * L)) (fqMulScrW r L) hsub_le) op h4
    · have ht1 : t * (r * L) + r * L ≤ (expBits.length + 1) * (r * L) := by
        calc t * (r * L) + r * L = (t + 1) * (r * L) := by ring
             _ ≤ (expBits.length + 1) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
      have ht2 : (t + 1) * (r * L) + r * L ≤ (expBits.length + 1) * (r * L) := by
        calc (t + 1) * (r * L) + r * L = (t + 2) * (r * L) := by ring
             _ ≤ (expBits.length + 1) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
      exact cnotCopyOps_wires hNR (fun i hi =>
        ⟨by
          rw [show scr + (expBits.length + 1) * (r * L) + t * (r * L) + i = scr + ((expBits.length + 1) * (r * L) + t * (r * L)) + i by omega]
          exact hmem ((expBits.length + 1) * (r * L) + t * (r * L)) (r * L) (by rw [hPowW]; omega) i hi,
        by
          rw [show scr + (expBits.length + 1) * (r * L) + (t + 1) * (r * L) + i = scr + ((expBits.length + 1) * (r * L) + (t + 1) * (r * L)) + i by omega]
          exact hmem ((expBits.length + 1) * (r * L) + (t + 1) * (r * L)) (r * L) (by rw [hPowW]; omega) i hi⟩) op h4

lemma fqPowOps_valid {W N : ℕ} (negF : List ℕ) (expBits : List Bool) {r xOff dst scr K L : ℕ}
    (hN : max (r * L) (max (max r L) expBits.length) ≤ N) (hL : 1 ≤ L) (hr : 1 ≤ r)
    (hx : xOff + r * L ≤ W) (hd : dst + r * L ≤ W) (hscr : scr + fqPowScrW expBits.length r L ≤ W)
    (hxs : xOff + r * L ≤ scr ∨ scr + fqPowScrW expBits.length r L ≤ xOff)
    (hds : dst + r * L ≤ scr ∨ scr + fqPowScrW expBits.length r L ≤ dst) :
    ∀ op ∈ fqPowOps (List.range N) negF expBits r xOff dst scr K L, ValidOp W op := by
  have hNR : r * L ≤ N := le_trans (le_max_left _ _) hN
  have hPowW : fqPowScrW expBits.length r L = 2 * (expBits.length + 1) * (r * L) + fqMulScrW r L := rfl
  have hMulW : fqMulScrW r L = (3 * r + 1) * (r * L) + fqMulXScrW r L := rfl
  have hMul_ge : r * L ≤ fqMulScrW r L := by
    rw [hMulW]
    have : r * L ≤ (3 * r + 1) * (r * L) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hres_eq : (expBits.length + 1 + expBits.length) * (r * L) + r * L = 2 * (expBits.length + 1) * (r * L) := by ring
  have hres : scr + (expBits.length + 1 + expBits.length) * (r * L) + r * L ≤ scr + fqPowScrW expBits.length r L := by
    rw [hPowW]; omega
  intro op hop; simp only [fqPowOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | h2) | h3
  · exact fqPowComp_valid negF expBits hN hL hr hx hscr hxs op h1
  · exact cnotCopyOps_valid hNR (by omega) hd (by rcases hds with h | h <;> [right; left] <;> rw [hPowW] at * <;> omega) op h2
  · exact fqPowComp_valid negF expBits hN hL hr hx hscr hxs op h3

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

lemma fqPowOps_eval (D : FieldData) (expBits : List Bool) {W N xOff dst scr K L : ℕ}
    (hN : max (D.r * L) (max (max D.r L) expBits.length) ≤ N) (hL : 1 ≤ L)
    (hx : xOff + D.r * L ≤ W) (hd : dst + D.r * L ≤ W) (hscr : scr + fqPowScrW expBits.length D.r L ≤ W)
    (hxd : xOff + D.r * L ≤ dst ∨ dst + D.r * L ≤ xOff)
    (hxs : xOff + D.r * L ≤ scr ∨ scr + fqPowScrW expBits.length D.r L ≤ xOff)
    (hds : dst + D.r * L ≤ scr ∨ scr + fqPowScrW expBits.length D.r L ≤ dst)
    (hML : 2 * D.p < 2 ^ L) (hK : K = 2 ^ L - D.p) (u : ℕ → ℕ)
    (hu : ∀ j < D.r, u j < D.p) (s : ℕ → Bool)
    (hx_val : ∀ j < D.r, ∀ i < L, s (xOff + j * L + i) = (u j).testBit i)
    (hscr_zero : ∀ k < fqPowScrW expBits.length D.r L, s (scr + k) = false) :
    let st := evalOps (fqPowOps (List.range N) (negFList D) expBits D.r xOff dst scr K L) s
    (∀ k, ¬ (dst ≤ k ∧ k < dst + D.r * L) → st k = s k) ∧
    ∃ w : ℕ → ℕ, (∀ j < D.r, w j < D.p) ∧
      polyEvalFq D w = (polyEvalFq D u) ^ (decodeBits expBits) ∧
      ∀ j < D.r, ∀ i < L, st (dst + j * L + i) = xor (s (dst + j * L + i)) ((w j).testBit i) := by
  have hr : 1 ≤ D.r := D.hr
  have hN1 : max (D.r * L) (max D.r L) ≤ N :=
    max_le (le_trans (le_max_left _ _) hN) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN))
  have hNR : D.r * L ≤ N := le_trans (le_max_left _ _) hN1
  have hNE : expBits.length ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  let outP := fun k => dst ≤ k ∧ k < dst + D.r * L
  have hR_pos : 0 < D.r * L := Nat.mul_pos hr hL
  have hPowW : fqPowScrW expBits.length D.r L = 2 * (expBits.length + 1) * (D.r * L) + fqMulScrW D.r L := rfl
  have hMulW : fqMulScrW D.r L = (3 * D.r + 1) * (D.r * L) + fqMulXScrW D.r L := rfl
  have hMul_ge : D.r * L ≤ fqMulScrW D.r L := by
    rw [hMulW]
    have : D.r * L ≤ (3 * D.r + 1) * (D.r * L) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have h2e_eq : 2 * (expBits.length + 1) * (D.r * L) =
      (expBits.length + 1) * (D.r * L) + (expBits.length + 1) * (D.r * L) := by ring
  have he1 : (expBits.length + 1) * (D.r * L) ≤ 2 * (expBits.length + 1) * (D.r * L) := by rw [h2e_eq]; omega
  have he_pos : D.r * L ≤ (expBits.length + 1) * (D.r * L) := Nat.le_mul_of_pos_left _ (by omega)
  have hcompV : ∀ op ∈ fqPowComp (List.range N) (negFList D) expBits D.r xOff scr K L, ValidOp W op :=
    fqPowComp_valid (negFList D) expBits hN hL hr hx hscr hxs
  have hcompW : ∀ op ∈ fqPowComp (List.range N) (negFList D) expBits D.r xOff scr K L,
      opAllWires (fun k => ¬ outP k) op :=
    fqPowComp_wires (negFList D) expBits hN hL hr (fun i hi => by dsimp [outP]; omega)
      (fun k hk => by dsimp [outP]; omega)
  rw [hPowW] at hscr hxs hds hscr_zero
  obtain ⟨s1, hs1_def⟩ : ∃ s1, evalOps (cnotCopyOps (List.range N) xOff scr (D.r * L)) s = s1 := ⟨_, rfl⟩
  have hs1 : ∀ k, s1 k = if scr ≤ k ∧ k < scr + D.r * L then xor (s k) (s (xOff + (k - scr))) else s k := by
    rw [← hs1_def]
    exact cnotCopyOps_eval hNR (by rcases hxs with h | h <;> [left; right] <;> omega) s
  obtain ⟨s2, hs2_def⟩ : ∃ s2, evalOp (opX (scr + (expBits.length + 1) * (D.r * L))) s1 = s2 := ⟨_, rfl⟩
  have hs2 : ∀ k, s2 k = if k = scr + (expBits.length + 1) * (D.r * L) then !(s1 (scr + (expBits.length + 1) * (D.r * L))) else s1 k := fun k => by
    rw [← hs2_def]; simp [evalOp, Function.update_apply]
  have hinv : ∀ t ≤ expBits.length,
      let st := evalOps ((List.range t).flatMap fun m =>
        fqMulOps (List.range N) (negFList D) D.r (scr + m * (D.r * L)) (scr + m * (D.r * L)) (scr + (m + 1) * (D.r * L)) (scr + 2 * (expBits.length + 1) * (D.r * L)) K L ++
        (if expBits[m]?.getD false then
          fqMulOps (List.range N) (negFList D) D.r (scr + (expBits.length + 1) * (D.r * L) + m * (D.r * L)) (scr + m * (D.r * L)) (scr + (expBits.length + 1) * (D.r * L) + (m + 1) * (D.r * L)) (scr + 2 * (expBits.length + 1) * (D.r * L)) K L
         else cnotCopyOps (List.range N) (scr + (expBits.length + 1) * (D.r * L) + m * (D.r * L)) (scr + (expBits.length + 1) * (D.r * L) + (m + 1) * (D.r * L)) (D.r * L))) s2
      (∀ k, k < scr ∨ scr + fqPowScrW expBits.length D.r L ≤ k → st k = s k) ∧
      (∃ sq : ℕ → ℕ, (∀ j < D.r, sq j < D.p) ∧ polyEvalFq D sq = (polyEvalFq D u) ^ (2 ^ t) ∧
        ∀ j < D.r, ∀ i < L, st (scr + t * (D.r * L) + j * L + i) = (sq j).testBit i) ∧
      (∃ rv : ℕ → ℕ, (∀ j < D.r, rv j < D.p) ∧ polyEvalFq D rv = (polyEvalFq D u) ^ (decodeBits (expBits.take t)) ∧
        ∀ j < D.r, ∀ i < L, st (scr + (expBits.length + 1) * (D.r * L) + t * (D.r * L) + j * L + i) = (rv j).testBit i) ∧
      (∀ k, t * (D.r * L) + D.r * L ≤ k → k < (expBits.length + 1) * (D.r * L) → st (scr + k) = false) ∧
      (∀ k, (expBits.length + 1) * (D.r * L) + t * (D.r * L) + D.r * L ≤ k → k < fqPowScrW expBits.length D.r L → st (scr + k) = false) := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨fun k hk => ?_, ⟨u, hu, by simp, fun j hj i hi => ?_⟩,
        ⟨fun j => if j = 0 then 1 else 0, fun j hj => by by_cases hj0 : j = 0 <;> simp [hj0, D.hp.one_lt, D.hp.pos],
          by simp [decodeBits, polyEvalFq_one], fun j hj i hi => ?_⟩,
        fun k hk1 hk2 => ?_, fun k hk1 hk2 => ?_⟩
      · simp only [List.range_zero, List.flatMap_nil, evalOps_nil]
        rw [hPowW] at hk
        rw [hs2, if_neg (by omega), hs1, if_neg (by omega)]
      · have hj1 : j * L + i < D.r * L := by
          calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
               _ = (j + 1) * L := by ring
               _ ≤ D.r * L := Nat.mul_le_mul_right L hj
        simp only [List.range_zero, List.flatMap_nil, evalOps_nil, Nat.zero_mul, Nat.add_zero]
        rw [hs2, if_neg (by omega), hs1, if_pos (by omega),
          show scr + j * L + i - scr = j * L + i by omega,
          show scr + j * L + i = scr + (j * L + i) by omega,
          hscr_zero _ (by omega), Bool.false_xor]
        simpa [Nat.add_assoc] using hx_val j hj i hi
      · have hj1 : j * L + i < D.r * L := by
          calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
               _ = (j + 1) * L := by ring
               _ ≤ D.r * L := Nat.mul_le_mul_right L hj
        simp only [List.range_zero, List.flatMap_nil, evalOps_nil, Nat.zero_mul, Nat.add_zero]
        by_cases hj0 : j = 0 ∧ i = 0
        · rcases hj0 with ⟨rfl, rfl⟩
          simp only [Nat.zero_mul, Nat.add_zero, ↓reduceIte, Nat.testBit_zero, Nat.one_mod, Nat.mod_self]
          rw [hs2, if_pos rfl, hs1, if_neg (by omega), hscr_zero _ (by omega)]
          rfl
        · have hji_pos : 0 < j * L + i := by
            by_cases hjz : j = 0
            · subst hjz; omega
            · have := Nat.le_mul_of_pos_left L (Nat.pos_of_ne_zero hjz); omega
          rw [hs2, if_neg (by omega), hs1, if_neg (by omega),
            show scr + (expBits.length + 1) * (D.r * L) + j * L + i = scr + ((expBits.length + 1) * (D.r * L) + j * L + i) by omega,
            hscr_zero _ (by omega)]
          cases j with
          | zero =>
            simp only [↓reduceIte]
            have hi0 : i ≠ 0 := fun h => hj0 ⟨rfl, h⟩
            simp [Nat.testBit_eq_false_of_lt (Nat.one_lt_two_pow hi0)]
          | succ j' => simp
      · simp only [List.range_zero, List.flatMap_nil, evalOps_nil]
        rw [hs2, if_neg (by omega), hs1, if_neg (by omega)]; exact hscr_zero k (by omega)
      · simp only [List.range_zero, List.flatMap_nil, evalOps_nil]
        rw [hPowW] at hk2
        rw [hs2, if_neg (by omega), hs1, if_neg (by omega)]; exact hscr_zero k hk2
    | succ t ih =>
      obtain ⟨ih_out, ⟨sq, hsq_lt, hsq_poly, ih_sq⟩, ⟨rv, hrv_lt, hrv_poly, ih_rv⟩, ih_hi1, ih_hi2⟩ := ih (Nat.le_of_lt ht)
      obtain ⟨st0, hst0_def⟩ : ∃ st0, evalOps ((List.range t).flatMap fun m =>
        fqMulOps (List.range N) (negFList D) D.r (scr + m * (D.r * L)) (scr + m * (D.r * L)) (scr + (m + 1) * (D.r * L)) (scr + 2 * (expBits.length + 1) * (D.r * L)) K L ++
        (if expBits[m]?.getD false then
          fqMulOps (List.range N) (negFList D) D.r (scr + (expBits.length + 1) * (D.r * L) + m * (D.r * L)) (scr + m * (D.r * L)) (scr + (expBits.length + 1) * (D.r * L) + (m + 1) * (D.r * L)) (scr + 2 * (expBits.length + 1) * (D.r * L)) K L
         else cnotCopyOps (List.range N) (scr + (expBits.length + 1) * (D.r * L) + m * (D.r * L)) (scr + (expBits.length + 1) * (D.r * L) + (m + 1) * (D.r * L)) (D.r * L))) s2 = st0 := ⟨_, rfl⟩
      rw [hst0_def] at ih_out ih_sq ih_rv ih_hi1 ih_hi2
      have hm_mul : (t + 1) * (D.r * L) = t * (D.r * L) + D.r * L := by ring
      have ht1 : t * (D.r * L) + D.r * L ≤ (expBits.length + 1) * (D.r * L) := by
        calc t * (D.r * L) + D.r * L = (t + 1) * (D.r * L) := by ring
             _ ≤ (expBits.length + 1) * (D.r * L) := Nat.mul_le_mul_right (D.r * L) (by omega)
      have ht2 : (t + 1) * (D.r * L) + D.r * L ≤ (expBits.length + 1) * (D.r * L) := by
        calc (t + 1) * (D.r * L) + D.r * L = (t + 2) * (D.r * L) := by ring
             _ ≤ (expBits.length + 1) * (D.r * L) := Nat.mul_le_mul_right (D.r * L) (by omega)
      have hsub_le : scr + 2 * (expBits.length + 1) * (D.r * L) + fqMulScrW D.r L ≤ W := by omega
      have hmul1 := fqMulOps_eval D (W := W) (aOff := scr + t * (D.r * L)) (bOff := scr + t * (D.r * L))
        (dst := scr + (t + 1) * (D.r * L)) (scr := scr + 2 * (expBits.length + 1) * (D.r * L)) hN1 hL
        (by omega) (by omega) (by omega) hsub_le
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        hML hK sq sq hsq_lt hsq_lt st0
        (fun j hj i hi => by simpa [Nat.add_assoc] using ih_sq j hj i hi)
        (fun j hj i hi => by simpa [Nat.add_assoc] using ih_sq j hj i hi)
        (fun k hk => by
          rw [show scr + 2 * (expBits.length + 1) * (D.r * L) + k = scr + (2 * (expBits.length + 1) * (D.r * L) + k) by omega]
          exact ih_hi2 _ (by omega) (by rw [hPowW]; omega))
      obtain ⟨st1, hst1_def⟩ : ∃ st1, evalOps (fqMulOps (List.range N) (negFList D) D.r (scr + t * (D.r * L)) (scr + t * (D.r * L)) (scr + (t + 1) * (D.r * L)) (scr + 2 * (expBits.length + 1) * (D.r * L)) K L) st0 = st1 := ⟨_, rfl⟩
      rw [hst1_def] at hmul1
      rcases hmul1 with ⟨hst1_out, sq', hsq'_lt, hsq'_poly, hst1_in⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalOps_append, hst0_def,
        evalOps_append, hst1_def]
      by_cases hbit : expBits[t]?.getD false = true
      · rw [if_pos hbit]
        have hmul2 := fqMulOps_eval D (W := W)
          (aOff := scr + (expBits.length + 1) * (D.r * L) + t * (D.r * L))
          (bOff := scr + t * (D.r * L))
          (dst := scr + (expBits.length + 1) * (D.r * L) + (t + 1) * (D.r * L))
          (scr := scr + 2 * (expBits.length + 1) * (D.r * L)) hN1 hL
          (by omega) (by omega) (by omega) hsub_le
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          hML hK rv sq hrv_lt hsq_lt st1
          (fun j hj i hi => by
            have hj1 : j * L + i < D.r * L := by
              calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
                   _ = (j + 1) * L := by ring
                   _ ≤ D.r * L := Nat.mul_le_mul_right L hj
            rw [hst1_out _ (by omega)]; simpa [Nat.add_assoc] using ih_rv j hj i hi)
          (fun j hj i hi => by
            have hj1 : j * L + i < D.r * L := by
              calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
                   _ = (j + 1) * L := by ring
                   _ ≤ D.r * L := Nat.mul_le_mul_right L hj
            rw [hst1_out _ (by omega)]; simpa [Nat.add_assoc] using ih_sq j hj i hi)
          (fun k hk => by
            rw [hst1_out _ (by omega), show scr + 2 * (expBits.length + 1) * (D.r * L) + k = scr + (2 * (expBits.length + 1) * (D.r * L) + k) by omega]
            exact ih_hi2 _ (by omega) (by rw [hPowW]; omega))
        obtain ⟨st2, hst2_def⟩ : ∃ st2, evalOps (fqMulOps (List.range N) (negFList D) D.r (scr + (expBits.length + 1) * (D.r * L) + t * (D.r * L)) (scr + t * (D.r * L)) (scr + (expBits.length + 1) * (D.r * L) + (t + 1) * (D.r * L)) (scr + 2 * (expBits.length + 1) * (D.r * L)) K L) st1 = st2 := ⟨_, rfl⟩
        rw [hst2_def] at hmul2
        rw [hst2_def]
        rcases hmul2 with ⟨hst2_out, rv', hrv'_lt, hrv'_poly, hst2_in⟩
        refine ⟨fun k hk => by rw [hPowW] at hk; rw [hst2_out k (by omega), hst1_out k (by omega), ih_out k (by rw [hPowW]; omega)],
          ⟨sq', hsq'_lt, by rw [hsq'_poly, hsq_poly, Nat.pow_succ', pow_mul]; ring, fun j hj i hi => ?_⟩,
          ⟨rv', hrv'_lt, by rw [hrv'_poly, hrv_poly, hsq_poly, decodeBits_take_succ expBits t ht, if_pos hbit, pow_add], fun j hj i hi => ?_⟩,
          fun k hk1 hk2 => ?_, fun k hk1 hk2 => ?_⟩
        · have hj1 : j * L + i < D.r * L := by
            calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
                 _ = (j + 1) * L := by ring
                 _ ≤ D.r * L := Nat.mul_le_mul_right L hj
          rw [hst2_out _ (by omega),
            hst1_in j hj i hi, show scr + (t + 1) * (D.r * L) + j * L + i = scr + ((t + 1) * (D.r * L) + j * L + i) by omega,
            ih_hi1 _ (by omega) (by omega), Bool.false_xor]
        · have hj1 : j * L + i < D.r * L := by
            calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
                 _ = (j + 1) * L := by ring
                 _ ≤ D.r * L := Nat.mul_le_mul_right L hj
          rw [hst2_in j hj i hi, show scr + (expBits.length + 1) * (D.r * L) + (t + 1) * (D.r * L) + j * L + i = scr + ((expBits.length + 1) * (D.r * L) + (t + 1) * (D.r * L) + j * L + i) by omega,
            hst1_out _ (by omega), ih_hi2 _ (by omega) (by rw [hPowW]; omega), Bool.false_xor]
        · rw [hst2_out _ (by omega), hst1_out _ (by omega)]; exact ih_hi1 k (by omega) hk2
        · rw [hst2_out _ (by omega), hst1_out _ (by omega)]; exact ih_hi2 k (by omega) hk2
      · rw [if_neg hbit]
        have hdisj_c : scr + (expBits.length + 1) * (D.r * L) + t * (D.r * L) + D.r * L ≤ scr + (expBits.length + 1) * (D.r * L) + (t + 1) * (D.r * L) ∨
            scr + (expBits.length + 1) * (D.r * L) + (t + 1) * (D.r * L) + D.r * L ≤ scr + (expBits.length + 1) * (D.r * L) + t * (D.r * L) := Or.inl (by omega)
        have hc := cnotCopyOps_eval hNR hdisj_c st1
        refine ⟨fun k hk => by rw [hPowW] at hk; rw [hc k, if_neg (by omega), hst1_out k (by omega), ih_out k (by rw [hPowW]; omega)],
          ⟨sq', hsq'_lt, by rw [hsq'_poly, hsq_poly, Nat.pow_succ', pow_mul]; ring, fun j hj i hi => ?_⟩,
          ⟨rv, hrv_lt, by rw [hrv_poly, decodeBits_take_succ expBits t ht, if_neg hbit, add_zero], fun j hj i hi => ?_⟩,
          fun k hk1 hk2 => ?_, fun k hk1 hk2 => ?_⟩
        · have hj1 : j * L + i < D.r * L := by
            calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
                 _ = (j + 1) * L := by ring
                 _ ≤ D.r * L := Nat.mul_le_mul_right L hj
          rw [hc _, if_neg (by omega),
            hst1_in j hj i hi, show scr + (t + 1) * (D.r * L) + j * L + i = scr + ((t + 1) * (D.r * L) + j * L + i) by omega,
            ih_hi1 _ (by omega) (by omega), Bool.false_xor]
        · have hj1 : j * L + i < D.r * L := by
            calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
                 _ = (j + 1) * L := by ring
                 _ ≤ D.r * L := Nat.mul_le_mul_right L hj
          rw [hc _, if_pos (by omega),
            show scr + (expBits.length + 1) * (D.r * L) + (t + 1) * (D.r * L) + j * L + i - (scr + (expBits.length + 1) * (D.r * L) + (t + 1) * (D.r * L)) = j * L + i by omega]
          have hzero : st1 (scr + (expBits.length + 1) * (D.r * L) + (t + 1) * (D.r * L) + j * L + i) = false := by
            rw [hst1_out _ (by omega), show scr + (expBits.length + 1) * (D.r * L) + (t + 1) * (D.r * L) + j * L + i = scr + ((expBits.length + 1) * (D.r * L) + (t + 1) * (D.r * L) + j * L + i) by omega]
            exact ih_hi2 _ (by omega) (by rw [hPowW]; omega)
          have hprev : st1 (scr + (expBits.length + 1) * (D.r * L) + t * (D.r * L) + (j * L + i)) = (rv j).testBit i := by
            rw [hst1_out _ (by omega)]
            simpa [Nat.add_assoc] using ih_rv j hj i hi
          rw [hzero, hprev, Bool.false_xor]
        · rw [hc _, if_neg (by omega), hst1_out _ (by omega)]; exact ih_hi1 k (by omega) hk2
        · rw [hc _, if_neg (by omega), hst1_out _ (by omega)]; exact ih_hi2 k (by omega) hk2
  have hcomp_eval := hinv expBits.length le_rfl
  obtain ⟨sc, hsc_def⟩ : ∃ sc, evalOps (fqPowComp (List.range N) (negFList D) expBits D.r xOff scr K L) s = sc := ⟨_, rfl⟩
  have hsc_eq : sc = evalOps ((List.range expBits.length).flatMap fun m =>
      fqMulOps (List.range N) (negFList D) D.r (scr + m * (D.r * L)) (scr + m * (D.r * L)) (scr + (m + 1) * (D.r * L)) (scr + 2 * (expBits.length + 1) * (D.r * L)) K L ++
      (if expBits[m]?.getD false then
        fqMulOps (List.range N) (negFList D) D.r (scr + (expBits.length + 1) * (D.r * L) + m * (D.r * L)) (scr + m * (D.r * L)) (scr + (expBits.length + 1) * (D.r * L) + (m + 1) * (D.r * L)) (scr + 2 * (expBits.length + 1) * (D.r * L)) K L
       else cnotCopyOps (List.range N) (scr + (expBits.length + 1) * (D.r * L) + m * (D.r * L)) (scr + (expBits.length + 1) * (D.r * L) + (m + 1) * (D.r * L)) (D.r * L))) s2 := by
    rw [← hsc_def, fqPowComp, rangeFuel_eq_range hNE, evalOps_append, evalOps_append, evalOps_cons, evalOps_nil,
      hs1_def, hs2_def]
  have hres_end : (expBits.length + 1 + expBits.length) * (D.r * L) + D.r * L = 2 * (expBits.length + 1) * (D.r * L) := by ring
  have hres_add : (expBits.length + 1 + expBits.length) * (D.r * L) = (expBits.length + 1) * (D.r * L) + expBits.length * (D.r * L) := by ring
  have hres_disj : scr + (expBits.length + 1 + expBits.length) * (D.r * L) + D.r * L ≤ dst ∨
      dst + D.r * L ≤ scr + (expBits.length + 1 + expBits.length) * (D.r * L) := by
    rcases hds with h | h <;> [right; left] <;> omega
  have hb := evalOps_bennett_at outP (fqPowComp (List.range N) (negFList D) expBits D.r xOff scr K L)
    (cnotCopyOps (List.range N) (scr + (expBits.length + 1 + expBits.length) * (D.r * L)) dst (D.r * L)) s hcompV hcompW
    (fun k hk => by rw [hsc_def, cnotCopyOps_eval hNR hres_disj sc k, if_neg hk])
  rcases hcomp_eval with ⟨hcomp_out, _, ⟨rv, hrv_lt, hrv_poly, hcomp_rv⟩, _⟩
  rw [List.take_length] at hrv_poly
  refine ⟨fun k hk => ?_, rv, hrv_lt, hrv_poly, fun j hj i hi => ?_⟩
  · dsimp only [fqPowOps]; exact hb.1 k hk
  · have hj1 : j * L + i < D.r * L := by
      calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
           _ = (j + 1) * L := by ring
           _ ≤ D.r * L := Nat.mul_le_mul_right L hj
    dsimp only [fqPowOps]
    have hdst_out : dst + j * L + i < scr ∨ scr + fqPowScrW expBits.length D.r L ≤ dst + j * L + i := by
      rw [hPowW]; rcases hds with h | h <;> [left; right] <;> omega
    rw [hb.2 _ (by dsimp [outP]; omega), hsc_def, cnotCopyOps_eval hNR hres_disj sc _, if_pos (by omega),
      show dst + j * L + i - dst = j * L + i by omega, hsc_eq, hcomp_out _ hdst_out]
    have hcomp_rv' : evalOps ((List.range expBits.length).flatMap fun m =>
        fqMulOps (List.range N) (negFList D) D.r (scr + m * (D.r * L)) (scr + m * (D.r * L)) (scr + (m + 1) * (D.r * L)) (scr + 2 * (expBits.length + 1) * (D.r * L)) K L ++
        (if expBits[m]?.getD false then
          fqMulOps (List.range N) (negFList D) D.r (scr + (expBits.length + 1) * (D.r * L) + m * (D.r * L)) (scr + m * (D.r * L)) (scr + (expBits.length + 1) * (D.r * L) + (m + 1) * (D.r * L)) (scr + 2 * (expBits.length + 1) * (D.r * L)) K L
         else cnotCopyOps (List.range N) (scr + (expBits.length + 1) * (D.r * L) + m * (D.r * L)) (scr + (expBits.length + 1) * (D.r * L) + (m + 1) * (D.r * L)) (D.r * L))) s2
        (scr + (expBits.length + 1 + expBits.length) * (D.r * L) + (j * L + i)) = (rv j).testBit i := by
      rw [hres_add]
      simpa [Nat.add_assoc] using hcomp_rv j hj i hi
    exact congrArg (xor (s (dst + j * L + i))) hcomp_rv'

lemma fqPowOps_wires {P : ℕ → Prop} {N : ℕ} (negF : List ℕ) (expBits : List Bool) {r xOff dst scr K L : ℕ}
    (hN : max (r * L) (max (max r L) expBits.length) ≤ N) (hL : 1 ≤ L) (hr : 1 ≤ r)
    (hx : ∀ i < r * L, P (xOff + i)) (hd : ∀ i < r * L, P (dst + i))
    (hscr : ∀ k < fqPowScrW expBits.length r L, P (scr + k)) :
    ∀ op ∈ fqPowOps (List.range N) negF expBits r xOff dst scr K L, opAllWires P op := by
  have hNR : r * L ≤ N := le_trans (le_max_left _ _) hN
  have hPowW : fqPowScrW expBits.length r L = 2 * (expBits.length + 1) * (r * L) + fqMulScrW r L := rfl
  have hres : (expBits.length + 1 + expBits.length) * (r * L) + r * L ≤ fqPowScrW expBits.length r L := by
    have : (expBits.length + 1 + expBits.length) * (r * L) + r * L = 2 * (expBits.length + 1) * (r * L) := by ring
    rw [hPowW]; omega
  intro op hop; simp only [fqPowOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | h2) | h3
  · exact fqPowComp_wires negF expBits hN hL hr hx hscr op h1
  · exact cnotCopyOps_wires hNR (fun i hi => ⟨by
      rw [show scr + (expBits.length + 1 + expBits.length) * (r * L) + i =
        scr + ((expBits.length + 1 + expBits.length) * (r * L) + i) by omega]
      exact hscr _ (by omega), hd i hi⟩) op h2
  · exact fqPowComp_wires negF expBits hN hL hr hx hscr op h3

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

lemma digit_lt_p (D : FieldData) (x : D.Fq) (j : ℕ) : D.digit x j < D.p :=
  ZMod.val_lt _

lemma digit_zero (D : FieldData) (j : ℕ) : D.digit 0 j = 0 := by
  simp [FieldData.digit]

lemma fqMulScrW_ge_nine_add_three (r L : ℕ) (hr : 1 ≤ r) (hL : 1 ≤ L) :
    9 * L + 3 ≤ fqMulScrW r L := by
  have hL_le_R : L ≤ r * L := Nat.le_mul_of_pos_left L hr
  have h1_le_LL : L ≤ L * L := Nat.le_mul_of_pos_left L hL
  have h3r1 : r * L ≤ (3 * r + 1) * (r * L) := Nat.le_mul_of_pos_left _ (by omega)
  dsimp [fqMulScrW, fqMulXScrW, modMulScrW]
  omega

lemma fqMulScrW_le_fqPowScrW (E r L : ℕ) : fqMulScrW r L ≤ fqPowScrW E r L := by
  dsimp [fqPowScrW]; omega

lemma fqAddOps_length_le {N r aOff bOff dst scr K L : ℕ} (hN : max r L ≤ N) :
    (fqAddOps (List.range N) r aOff bOff dst scr K L).length ≤ r * (25 * L + 2) := by
  have hrN : r ≤ N := le_trans (le_max_left _ _) hN
  have hLN : L ≤ N := le_trans (le_max_right _ _) hN
  dsimp [fqAddOps]; rw [rangeFuel_eq_range hrN, List.length_flatMap]
  have hs : ∀ l : List ℕ, (l.map fun j => (modAddOps (List.range N) (aOff + j * L) (bOff + j * L) (dst + j * L) scr K L).length).sum ≤
      (l.map fun _ => 25 * L + 2).sum := fun l => by
    induction l with | nil => simp | cons hd tl ih => simp only [List.map_cons, List.sum_cons]; have := modAddOps_length_le (N := N) (aOff := aOff + hd * L) (bOff := bOff + hd * L) (dst := dst + hd * L) (scr := scr) (K := K) hLN; omega
  calc _ ≤ (List.map (fun _ => 25 * L + 2) (List.range r)).sum := hs (List.range r)
    _ = r * (25 * L + 2) := by rw [list_sum_map_const, List.length_range]

lemma fqSubOps_length_le {N r aOff bOff dst scr M K L : ℕ} (hN : max r L ≤ N) :
    (fqSubOps (List.range N) r aOff bOff dst scr M K L).length ≤ r * (41 * L + 4) := by
  have hrN : r ≤ N := le_trans (le_max_left _ _) hN
  have hLN : L ≤ N := le_trans (le_max_right _ _) hN
  dsimp [fqSubOps]; rw [rangeFuel_eq_range hrN, List.length_flatMap]
  have hs : ∀ l : List ℕ, (l.map fun j => (modSubOps (List.range N) (aOff + j * L) (bOff + j * L) (dst + j * L) scr M K L).length).sum ≤
      (l.map fun _ => 41 * L + 4).sum := fun l => by
    induction l with | nil => simp | cons hd tl ih => simp only [List.map_cons, List.sum_cons]; have := modSubOps_length_le (N := N) (aOff := aOff + hd * L) (bOff := bOff + hd * L) (dst := dst + hd * L) (scr := scr) (M := M) (K := K) hLN; omega
  calc _ ≤ (List.map (fun _ => 41 * L + 4) (List.range r)).sum := hs (List.range r)
    _ = r * (41 * L + 4) := by rw [list_sum_map_const, List.length_range]

lemma fqScalarMulOps_length_le {N r cOff bOff dst scr K L : ℕ} (hN : max r L ≤ N) :
    (fqScalarMulOps (List.range N) r cOff bOff dst scr K L).length ≤ r * (112 * L * L + 15 * L) := by
  have hrN : r ≤ N := le_trans (le_max_left _ _) hN
  have hLN : L ≤ N := le_trans (le_max_right _ _) hN
  dsimp [fqScalarMulOps]; rw [rangeFuel_eq_range hrN, List.length_flatMap]
  have hs : ∀ l : List ℕ, (l.map fun j => (modMulPOps (List.range N) cOff (bOff + j * L) (dst + j * L) scr K L).length).sum ≤
      (l.map fun _ => 112 * L * L + 15 * L).sum := fun l => by
    induction l with | nil => simp | cons hd tl ih => simp only [List.map_cons, List.sum_cons]; have := modMulPOps_length_le (N := N) (aOff := cOff) (bOff := bOff + hd * L) (dst := dst + hd * L) (scr := scr) (K := K) hLN; omega
  calc _ ≤ (List.map (fun _ => 112 * L * L + 15 * L) (List.range r)).sum := hs (List.range r)
    _ = r * (112 * L * L + 15 * L) := by rw [list_sum_map_const, List.length_range]

lemma fqMulXOps_length_le {N : ℕ} (negF : List ℕ) {r xOff dst scr K L : ℕ}
    (hN : max (r * L) (max r L) ≤ N) (hL : 1 ≤ L) (hr : 1 ≤ r) :
    (fqMulXOps (List.range N) negF r xOff dst scr K L).length ≤ 320 * r * L * L := by
  have hNr : r ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hNL : L ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hNR : r * L ≤ N := le_trans (le_max_left _ _) hN
  have hNr1 : r - 1 ≤ N := le_trans (Nat.sub_le r 1) hNr
  have hi_len : ((List.range r).flatMap fun j => initConstOps (List.range N) (scr + j * L) (negF[j]?.getD 0) L).length ≤ r * L := by
    rw [List.length_flatMap]
    have hs : ∀ l : List ℕ, (l.map fun j => (initConstOps (List.range N) (scr + j * L) (negF[j]?.getD 0) L).length).sum ≤
        (l.map fun _ => L).sum := fun l => by
      induction l with | nil => simp | cons j js ih =>
        simp only [List.map_cons, List.sum_cons]
        have hhd : (initConstOps (List.range N) (scr + j * L) (negF[j]?.getD 0) L).length ≤ L := by
          simp only [initConstOps, rangeFuel_eq_range hNL, List.length_map]
          exact (List.length_filter_le _ _).trans (by simp)
        omega
    calc _ ≤ (List.map (fun _ => L) (List.range r)).sum := hs (List.range r)
      _ = r * L := by rw [list_sum_map_const, List.length_range]
  have ha_len : ((List.range (r - 1)).flatMap fun j =>
      modAddOps (List.range N) (xOff + j * L) (scr + r * L + (j + 1) * L) (scr + 2 * (r * L) + (j + 1) * L) (scr + 3 * (r * L)) K L).length ≤
      r * (25 * L + 2) := by
    rw [List.length_flatMap]
    have hs : ∀ l : List ℕ, (l.map fun j =>
        (modAddOps (List.range N) (xOff + j * L) (scr + r * L + (j + 1) * L) (scr + 2 * (r * L) + (j + 1) * L) (scr + 3 * (r * L)) K L).length).sum ≤
        (l.map fun _ => 25 * L + 2).sum := fun l => by
      induction l with | nil => simp | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        have := modAddOps_length_le (N := N) (aOff := xOff + hd * L) (bOff := scr + r * L + (hd + 1) * L) (dst := scr + 2 * (r * L) + (hd + 1) * L) (scr := scr + 3 * (r * L)) (K := K) hNL; omega
    calc _ ≤ (List.map (fun _ => 25 * L + 2) (List.range (r - 1))).sum := hs (List.range (r - 1))
      _ = (r - 1) * (25 * L + 2) := by rw [list_sum_map_const, List.length_range]
      _ ≤ r * (25 * L + 2) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hsc_len := fqScalarMulOps_length_le (N := N) (r := r) (cOff := xOff + (r - 1) * L) (bOff := scr) (dst := scr + r * L) (scr := scr + 3 * (r * L)) (K := K) (le_trans (le_max_right _ _) hN)
  have hcomp_len : (fqMulXComp (List.range N) negF r xOff scr K L).length ≤
      r * L + r * (112 * L * L + 15 * L) + L + r * (25 * L + 2) := by
    simp only [fqMulXComp, rangeFuel_eq_range hNr, rangeFuel_eq_range hNr1, List.length_append]
    have hc1 : (cnotCopyOps (List.range N) (scr + r * L) (scr + 2 * (r * L)) L).length = L := by
      simp [cnotCopyOps, rangeFuel_eq_range hNL]
    omega
  have hc2 : (cnotCopyOps (List.range N) (scr + 2 * (r * L)) dst (r * L)).length = r * L := by
    simp [cnotCopyOps, rangeFuel_eq_range hNR]
  have h_num : 2 * (r * L + r * (112 * L * L + 15 * L) + L + r * (25 * L + 2)) + r * L ≤ 320 * r * L * L := by
    have hrL : L ≤ r * L := Nat.le_mul_of_pos_left L hr
    have hrLL : r * L ≤ r * L * L := Nat.le_mul_of_pos_right (r * L) hL
    have : r * L + r * (112 * L * L + 15 * L) + L + r * (25 * L + 2) =
        112 * (r * L * L) + 41 * (r * L) + L + 2 * r := by ring
    have h2r : r ≤ r * L * L := by
      have : r ≤ r * L := Nat.le_mul_of_pos_right r hL; exact le_trans this hrLL
    have h320 : 320 * r * L * L = 320 * (r * L * L) := by ring
    omega
  simp only [fqMulXOps, List.length_append, List.length_reverse]; omega

lemma fqMulOps_length_le {N : ℕ} (negF : List ℕ) {r aOff bOff dst scr K L : ℕ}
    (hN : max (r * L) (max r L) ≤ N) (hL : 1 ≤ L) (hr : 1 ≤ r) :
    (fqMulOps (List.range N) negF r aOff bOff dst scr K L).length ≤ 950 * r * r * L * L := by
  have hNr : r ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hNR : r * L ≤ N := le_trans (le_max_left _ _) hN
  have hNrL : max r L ≤ N := le_trans (le_max_right _ _) hN
  have hstep : ∀ k, (fqMulXOps (List.range N) negF r (scr + k * (r * L)) (scr + (r + 1) * (r * L) + k * (r * L)) (scr + (3 * r + 1) * (r * L)) K L ++
      fqScalarMulOps (List.range N) r (aOff + (r - 1 - k) * L) bOff (scr + (2 * r + 1) * (r * L) + k * (r * L)) (scr + (3 * r + 1) * (r * L)) K L ++
      fqAddOps (List.range N) r (scr + (r + 1) * (r * L) + k * (r * L)) (scr + (2 * r + 1) * (r * L) + k * (r * L)) (scr + (k + 1) * (r * L)) (scr + (3 * r + 1) * (r * L)) K L).length ≤
      320 * r * L * L + r * (112 * L * L + 15 * L) + r * (25 * L + 2) := fun k => by
    have h1 := fqMulXOps_length_le negF (xOff := scr + k * (r * L)) (dst := scr + (r + 1) * (r * L) + k * (r * L)) (scr := scr + (3 * r + 1) * (r * L)) (K := K) hN hL hr
    have h2 := fqScalarMulOps_length_le (N := N) (r := r) (cOff := aOff + (r - 1 - k) * L) (bOff := bOff) (dst := scr + (2 * r + 1) * (r * L) + k * (r * L)) (scr := scr + (3 * r + 1) * (r * L)) (K := K) hNrL
    have h3 := fqAddOps_length_le (N := N) (r := r) (aOff := scr + (r + 1) * (r * L) + k * (r * L)) (bOff := scr + (2 * r + 1) * (r * L) + k * (r * L)) (dst := scr + (k + 1) * (r * L)) (scr := scr + (3 * r + 1) * (r * L)) (K := K) hNrL
    simp only [List.length_append]; omega
  have hcomp : (fqMulComp (List.range N) negF r aOff bOff scr K L).length ≤
      r * (320 * r * L * L + r * (112 * L * L + 15 * L) + r * (25 * L + 2)) := by
    dsimp [fqMulComp]; rw [rangeFuel_eq_range hNr, List.length_flatMap]
    have hs : ∀ l : List ℕ, (l.map fun k =>
        (fqMulXOps (List.range N) negF r (scr + k * (r * L)) (scr + (r + 1) * (r * L) + k * (r * L)) (scr + (3 * r + 1) * (r * L)) K L ++
          fqScalarMulOps (List.range N) r (aOff + (r - 1 - k) * L) bOff (scr + (2 * r + 1) * (r * L) + k * (r * L)) (scr + (3 * r + 1) * (r * L)) K L ++
          fqAddOps (List.range N) r (scr + (r + 1) * (r * L) + k * (r * L)) (scr + (2 * r + 1) * (r * L) + k * (r * L)) (scr + (k + 1) * (r * L)) (scr + (3 * r + 1) * (r * L)) K L).length).sum ≤
        (l.map fun _ => 320 * r * L * L + r * (112 * L * L + 15 * L) + r * (25 * L + 2)).sum := fun l => by
      induction l with | nil => simp | cons hd tl ih => simp only [List.map_cons, List.sum_cons]; have := hstep hd; omega
    calc _ ≤ (List.map (fun _ => 320 * r * L * L + r * (112 * L * L + 15 * L) + r * (25 * L + 2)) (List.range r)).sum := hs (List.range r)
      _ = r * (320 * r * L * L + r * (112 * L * L + 15 * L) + r * (25 * L + 2)) := by rw [list_sum_map_const, List.length_range]
  have hc : (cnotCopyOps (List.range N) (scr + r * (r * L)) dst (r * L)).length = r * L := by
    simp [cnotCopyOps, rangeFuel_eq_range hNR]
  have hrL2 : r * L ≤ r * r * L * L := by
    have h1 : r ≤ r * r := Nat.le_mul_of_pos_right r hr
    have h2 : L ≤ L * L := Nat.le_mul_of_pos_right L hL
    calc r * L ≤ (r * r) * (L * L) := Nat.mul_le_mul h1 h2
      _ = r * r * L * L := by ring
  have hbound : 2 * (r * (320 * r * L * L + r * (112 * L * L + 15 * L) + r * (25 * L + 2))) + r * L ≤ 950 * r * r * L * L := by
    have hrr : r * r ≤ r * r * L * L := by
      have : 1 ≤ L * L := Nat.mul_pos hL hL
      calc r * r = (r * r) * 1 := by ring
           _ ≤ (r * r) * (L * L) := Nat.mul_le_mul_left _ this
           _ = r * r * L * L := by ring
    have hrrL : r * r * L ≤ r * r * L * L := Nat.le_mul_of_pos_right _ hL
    have : 2 * (r * (320 * r * L * L + r * (112 * L * L + 15 * L) + r * (25 * L + 2))) =
        864 * (r * r * L * L) + 80 * (r * r * L) + 4 * (r * r) := by ring
    have h950 : 950 * r * r * L * L = 950 * (r * r * L * L) := by ring
    omega
  simp only [fqMulOps, List.length_append, List.length_reverse]; omega

lemma fqPowOps_length_le {N : ℕ} (negF : List ℕ) (expBits : List Bool) {r xOff dst scr K L : ℕ}
    (hN : max (r * L) (max (max r L) expBits.length) ≤ N) (hL : 1 ≤ L) (hr : 1 ≤ r) :
    (fqPowOps (List.range N) negF expBits r xOff dst scr K L).length ≤ 3810 * (expBits.length + 1) * r * r * L * L := by
  have hNR : r * L ≤ N := le_trans (le_max_left _ _) hN
  have hNE : expBits.length ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hNmul : max (r * L) (max r L) ≤ N := max_le hNR (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN))
  let E := expBits.length
  let R := r * L
  have hrrLL : R ≤ r * r * L * L := by
    calc R = r * L := rfl
      _ ≤ (r * r) * (L * L) := Nat.mul_le_mul (Nat.le_mul_of_pos_right r hr) (Nat.le_mul_of_pos_right L hL)
      _ = r * r * L * L := by ring
  have h1_rrLL : 1 ≤ r * r * L * L := le_trans (Nat.mul_pos hr hL) hrrLL
  have hstep : ∀ t, (fqMulOps (List.range N) negF r (scr + t * R) (scr + t * R) (scr + (t + 1) * R) (scr + 2 * (E + 1) * R) K L ++
      (if expBits[t]?.getD false then fqMulOps (List.range N) negF r (scr + (E + 1) * R + t * R) (scr + t * R) (scr + (E + 1) * R + (t + 1) * R) (scr + 2 * (E + 1) * R) K L
       else cnotCopyOps (List.range N) (scr + (E + 1) * R + t * R) (scr + (E + 1) * R + (t + 1) * R) R)).length ≤ 1900 * r * r * L * L := fun t => by
    have hm1 := fqMulOps_length_le negF (aOff := scr + t * R) (bOff := scr + t * R) (dst := scr + (t + 1) * R) (scr := scr + 2 * (E + 1) * R) (K := K) hNmul hL hr
    have hm2 := fqMulOps_length_le negF (aOff := scr + (E + 1) * R + t * R) (bOff := scr + t * R) (dst := scr + (E + 1) * R + (t + 1) * R) (scr := scr + 2 * (E + 1) * R) (K := K) hNmul hL hr
    have hc : (cnotCopyOps (List.range N) (scr + (E + 1) * R + t * R) (scr + (E + 1) * R + (t + 1) * R) R).length = R := by
      dsimp only [R]; simp [cnotCopyOps, rangeFuel_eq_range hNR]
    have h1900 : 1900 * r * r * L * L = 1900 * (r * r * L * L) := by ring
    have h950 : 950 * r * r * L * L = 950 * (r * r * L * L) := by ring
    rw [List.length_append]
    split_ifs <;> omega
  have hflat : ((List.range E).flatMap fun t =>
      fqMulOps (List.range N) negF r (scr + t * R) (scr + t * R) (scr + (t + 1) * R) (scr + 2 * (E + 1) * R) K L ++
      (if expBits[t]?.getD false then fqMulOps (List.range N) negF r (scr + (E + 1) * R + t * R) (scr + t * R) (scr + (E + 1) * R + (t + 1) * R) (scr + 2 * (E + 1) * R) K L
       else cnotCopyOps (List.range N) (scr + (E + 1) * R + t * R) (scr + (E + 1) * R + (t + 1) * R) R)).length ≤ E * (1900 * r * r * L * L) := by
    rw [List.length_flatMap]
    have hs : ∀ l : List ℕ, (l.map fun t =>
        (fqMulOps (List.range N) negF r (scr + t * R) (scr + t * R) (scr + (t + 1) * R) (scr + 2 * (E + 1) * R) K L ++
        (if expBits[t]?.getD false then fqMulOps (List.range N) negF r (scr + (E + 1) * R + t * R) (scr + t * R) (scr + (E + 1) * R + (t + 1) * R) (scr + 2 * (E + 1) * R) K L
         else cnotCopyOps (List.range N) (scr + (E + 1) * R + t * R) (scr + (E + 1) * R + (t + 1) * R) R)).length).sum ≤
        (l.map fun _ => 1900 * r * r * L * L).sum := fun l => by
      induction l with | nil => simp | cons hd tl ih => simp only [List.map_cons, List.sum_cons]; have := hstep hd; omega
    calc _ ≤ (List.map (fun _ => 1900 * r * r * L * L) (List.range E)).sum := hs (List.range E)
      _ = E * (1900 * r * r * L * L) := by rw [list_sum_map_const, List.length_range]
  have hc0 : (cnotCopyOps (List.range N) xOff scr R).length = R := by dsimp only [R]; simp [cnotCopyOps, rangeFuel_eq_range hNR]
  have hc1 : (cnotCopyOps (List.range N) (scr + (E + 1 + E) * R) dst R).length = R := by dsimp only [R]; simp [cnotCopyOps, rangeFuel_eq_range hNR]
  have hcomp : (fqPowComp (List.range N) negF expBits r xOff scr K L).length ≤ R + 1 + E * (1900 * r * r * L * L) := by
    simp only [fqPowComp, rangeFuel_eq_range hNE, List.length_append, List.length_singleton]
    dsimp only [R, E] at hc0 hflat ⊢
    omega
  simp only [fqPowOps, List.length_append, List.length_reverse]
  have h_final : 2 * (R + 1 + E * (1900 * r * r * L * L)) + R ≤ 3810 * (E + 1) * r * r * L * L := by
    have : 2 * (R + 1 + E * (1900 * r * r * L * L)) + R = 3800 * (E * (r * r * L * L)) + 3 * R + 2 := by ring
    have : E * (1900 * r * r * L * L) = 1900 * (E * (r * r * L * L)) := by ring
    have : 3810 * (E + 1) * r * r * L * L = 3810 * (E * (r * r * L * L)) + 3810 * (r * r * L * L) := by ring
    omega
  dsimp only [R, E] at hc1 hcomp h_final ⊢
  omega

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

def labWRaw (xs : List Bool) : ℕ := (qRaw xs * qRaw xs - 1).bits.length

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

lemma poly_labWRaw : Automatic.Poly labWRaw := by
  unfold labWRaw
  exact Automatic.Poly.comp Automatic.Poly.list_length
    (poly_natBits_comp (poly_natSub_comp (poly_natMul_comp poly_qRaw poly_qRaw) (Automatic.Poly.const 1)))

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

lemma negFRaw_encData (D : FieldData) (k : ℕ) : negFRaw (D.encData ++ encNat k) = negFList D := by
  unfold negFRaw negFList
  rw [rRaw_encData, pRaw_encData, filter_range_lt_eq ((encData_length_ge_r D).trans (by simp))]
  obtain ⟨suf, hsuf⟩ := encData_eq_encBinList D
  have hstr : D.encData ++ encNat k =
      encBinList ([D.p, D.r] ++ (List.range (D.r + 1)).map fun j => (D.f.coeff j).val) ++ (suf ++ encNat k) := by
    rw [hsuf, List.append_assoc]
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    simp only [List.length_map, List.length_range] at hj1
    simp only [List.getElem_map, List.getElem_range]
    rw [hstr]
    have hj_lt : 2 + j < ([D.p, D.r] ++ (List.range (D.r + 1)).map fun i => (D.f.coeff i).val).length := by
      simp; omega
    have hget := parseBinFrom_tokenStarts ([D.p, D.r] ++ (List.range (D.r + 1)).map fun i => (D.f.coeff i).val)
      (suf ++ encNat k) (2 + j) hj_lt
    have hms : ([D.p, D.r] ++ (List.range (D.r + 1)).map fun i => (D.f.coeff i).val)[2 + j] = (D.f.coeff j).val := by
      rw [List.getElem_append_right (by simp)]
      simp [show j < D.r + 1 by omega]
    rw [hms] at hget
    rw [hget]
    have hc_lt : (D.f.coeff j).val < D.p := ZMod.val_lt _
    by_cases hc0 : (D.f.coeff j).val = 0
    · simp [hc0]
    · rw [if_neg hc0, Nat.mod_eq_of_lt (by omega)]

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

lemma poly_fuelTake : Automatic.Poly (fun p : List ℕ × ℕ => fuelTake p.1 p.2) := by
  unfold fuelTake
  exact Automatic.Poly.list_filter
    (Automatic.Poly.nat_lt_comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst))
    Automatic.Poly.fst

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

lemma poly_initConstOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {dst val len : α → ℕ}
    (hf : Automatic.Poly fuel) (hd : Automatic.Poly dst) (hv : Automatic.Poly val) (hl : Automatic.Poly len) :
    Automatic.Poly (fun x => initConstOps (fuel x) (dst x) (val x) (len x)) :=
  Automatic.Poly.list_map
    (poly_opX_comp (poly_natAdd_comp (poly_comp_fst hd) Automatic.Poly.snd))
    (Automatic.Poly.list_filter (f := fun x i => (val x).bits[i]?.getD false)
      (Automatic.Poly.list_getD_comp false (poly_natBits_comp (poly_comp_fst hv)) Automatic.Poly.snd)
      (poly_rangeFuel_comp hf hl))

lemma poly_flipRangeOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {dst len : α → ℕ}
    (hf : Automatic.Poly fuel) (hd : Automatic.Poly dst) (hl : Automatic.Poly len) :
    Automatic.Poly (fun x => flipRangeOps (fuel x) (dst x) (len x)) :=
  Automatic.Poly.list_map
    (poly_opX_comp (poly_natAdd_comp (poly_comp_fst hd) Automatic.Poly.snd))
    (poly_rangeFuel_comp hf hl)

lemma poly_rippleAddOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {a b d c len : α → ℕ}
    (hf : Automatic.Poly fuel) (ha : Automatic.Poly a) (hb : Automatic.Poly b)
    (hd : Automatic.Poly d) (hc : Automatic.Poly c) (hl : Automatic.Poly len) :
    Automatic.Poly (fun x => rippleAddOps (fuel x) (a x) (b x) (d x) (c x) (len x)) := by
  have hai : Automatic.Poly (fun p : α × ℕ => a p.1 + p.2) := poly_natAdd_comp (poly_comp_fst ha) Automatic.Poly.snd
  have hbi : Automatic.Poly (fun p : α × ℕ => b p.1 + p.2) := poly_natAdd_comp (poly_comp_fst hb) Automatic.Poly.snd
  have hdi : Automatic.Poly (fun p : α × ℕ => d p.1 + p.2) := poly_natAdd_comp (poly_comp_fst hd) Automatic.Poly.snd
  have hci : Automatic.Poly (fun p : α × ℕ => c p.1 + p.2) := poly_natAdd_comp (poly_comp_fst hc) Automatic.Poly.snd
  have hci1 : Automatic.Poly (fun p : α × ℕ => c p.1 + p.2 + 1) := poly_natAdd_comp hci (Automatic.Poly.const 1)
  exact Automatic.Poly.list_flatMap
    (poly_cons_comp (poly_opCnot_comp hai hdi)
      (poly_cons_comp (poly_opCnot_comp hbi hdi)
        (poly_cons_comp (poly_opCcx_comp hai hbi hci1)
          (poly_cons_comp (poly_opCcx_comp hdi hci hci1)
            (poly_cons_comp (poly_opCnot_comp hci hdi) (Automatic.Poly.const []))))))
    (poly_rangeFuel_comp hf hl)

lemma poly_modReduceOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {xDst sOff scr K L : α → ℕ}
    (hf : Automatic.Poly fuel) (hx : Automatic.Poly xDst) (hs : Automatic.Poly sOff)
    (hscr : Automatic.Poly scr) (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => modReduceOps (fuel x) (xDst x) (sOff x) (scr x) (K x) (L x)) := by
  have hcomp : Automatic.Poly (fun x => modReduceComp (fuel x) (sOff x) (scr x) (K x) (L x)) :=
    poly_append_comp (poly_initConstOps_comp hf hscr hK hL)
      (poly_rippleAddOps_comp hf hs hscr (poly_natAdd_comp hscr hL) (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 2) hL)) hL)
  have hcopy : Automatic.Poly (fun x => modReduceCopy (fuel x) (xDst x) (sOff x) (scr x) (L x)) :=
    poly_append_comp
      (poly_ctrlCopyOps_comp hf (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 3) hL)) (poly_natAdd_comp hscr hL) hx hL)
      (poly_ctrlCopyInvOps_comp hf (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 3) hL)) hs hx hL)
  exact poly_append_comp (poly_append_comp hcomp hcopy) (poly_listReverse_comp hcomp)

lemma poly_modAddOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {aOff bOff dst scr K L : α → ℕ}
    (hf : Automatic.Poly fuel) (ha : Automatic.Poly aOff) (hb : Automatic.Poly bOff)
    (hd : Automatic.Poly dst) (hscr : Automatic.Poly scr) (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => modAddOps (fuel x) (aOff x) (bOff x) (dst x) (scr x) (K x) (L x)) := by
  have hcomp := poly_rippleAddOps_comp hf ha hb hscr (poly_natAdd_comp hscr hL) hL
  have hcopy := poly_modReduceOps_comp hf hd hscr
    (poly_natAdd_comp hscr (poly_natAdd_comp (poly_natMul_comp (Automatic.Poly.const 2) hL) (Automatic.Poly.const 1))) hK hL
  exact poly_append_comp (poly_append_comp hcomp hcopy) (poly_listReverse_comp hcomp)

lemma poly_modSubOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {aOff bOff dst scr M K L : α → ℕ}
    (hf : Automatic.Poly fuel) (ha : Automatic.Poly aOff) (hb : Automatic.Poly bOff)
    (hd : Automatic.Poly dst) (hscr : Automatic.Poly scr) (hM : Automatic.Poly M) (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => modSubOps (fuel x) (aOff x) (bOff x) (dst x) (scr x) (M x) (K x) (L x)) := by
  have hs31 : Automatic.Poly (fun x => scr x + 3 * L x + 1) :=
    poly_natAdd_comp (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 3) hL)) (Automatic.Poly.const 1)
  have hs51 : Automatic.Poly (fun x => scr x + 5 * L x + 1) :=
    poly_natAdd_comp (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 5) hL)) (Automatic.Poly.const 1)
  have hcomp := poly_append_comp
    (poly_append_comp
      (poly_append_comp
        (poly_append_comp
          (poly_append_comp (poly_initConstOps_comp hf hscr hM hL)
            (poly_rippleAddOps_comp hf hscr ha (poly_natAdd_comp hscr hL) (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 2) hL)) hL))
          (poly_cnotCopyOps_comp hf hb hs31 hL))
        (poly_flipRangeOps_comp hf hs31 hL))
      (poly_cons_comp (poly_opX_comp hs51) (Automatic.Poly.const [])))
    (poly_rippleAddOps_comp hf (poly_natAdd_comp hscr hL) hs31
      (poly_natAdd_comp (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 4) hL)) (Automatic.Poly.const 1)) hs51 hL)
  have hred := poly_modReduceOps_comp hf hd
    (poly_natAdd_comp (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 4) hL)) (Automatic.Poly.const 1))
    (poly_natAdd_comp (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 6) hL)) (Automatic.Poly.const 2)) hK hL
  exact poly_append_comp (poly_append_comp hcomp hred) (poly_listReverse_comp hcomp)

lemma poly_muxCopyOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {ctrl aOff bOff dst len : α → ℕ}
    (hf : Automatic.Poly fuel) (hc : Automatic.Poly ctrl) (ha : Automatic.Poly aOff)
    (hb : Automatic.Poly bOff) (hd : Automatic.Poly dst) (hl : Automatic.Poly len) :
    Automatic.Poly (fun x => muxCopyOps (fuel x) (ctrl x) (aOff x) (bOff x) (dst x) (len x)) :=
  poly_append_comp
    (poly_append_comp
      (poly_append_comp (poly_ctrlCopyOps_comp hf hc ha hd hl) (poly_cons_comp (poly_opX_comp hc) (Automatic.Poly.const [])))
      (poly_ctrlCopyOps_comp hf hc hb hd hl))
    (poly_cons_comp (poly_opX_comp hc) (Automatic.Poly.const []))

lemma poly_modMulPOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {aOff bOff dst scr K L : α → ℕ}
    (hf : Automatic.Poly fuel) (ha : Automatic.Poly aOff) (hb : Automatic.Poly bOff)
    (hd : Automatic.Poly dst) (hscr : Automatic.Poly scr) (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => modMulPOps (fuel x) (aOff x) (bOff x) (dst x) (scr x) (K x) (L x)) := by
  have hf' : Automatic.Poly (fun p : α × ℕ => fuel p.1) := poly_comp_fst hf
  have ha' : Automatic.Poly (fun p : α × ℕ => aOff p.1) := poly_comp_fst ha
  have hs' : Automatic.Poly (fun p : α × ℕ => scr p.1) := poly_comp_fst hscr
  have hK' : Automatic.Poly (fun p : α × ℕ => K p.1) := poly_comp_fst hK
  have hL' : Automatic.Poly (fun p : α × ℕ => L p.1) := poly_comp_fst hL
  have hj : Automatic.Poly (fun p : α × ℕ => p.2) := Automatic.Poly.snd
  have hjL := poly_natMul_comp hj hL'
  have hj1L := poly_natMul_comp (poly_natAdd_comp hj (Automatic.Poly.const 1)) hL'
  have hacc := poly_natAdd_comp hs' hjL
  have hacc1 := poly_natAdd_comp hs' hj1L
  have hdblBase := poly_natAdd_comp hs' (poly_natMul_comp (poly_natAdd_comp hL' (Automatic.Poly.const 1)) hL')
  have hdbl := poly_natAdd_comp hdblBase hjL
  have hdbl1 := poly_natAdd_comp hdblBase hj1L
  have hsum := poly_natAdd_comp (poly_natAdd_comp hs' (poly_natMul_comp (poly_natMul_comp (Automatic.Poly.const 2) (poly_natAdd_comp hL' (Automatic.Poly.const 1))) hL')) hjL
  have htmp := poly_natAdd_comp hs' (poly_natMul_comp (poly_natAdd_comp (poly_natMul_comp (Automatic.Poly.const 3) hL') (Automatic.Poly.const 2)) hL')
  have hmScr := poly_natAdd_comp hs' (poly_natMul_comp (poly_natAdd_comp (poly_natMul_comp (Automatic.Poly.const 3) hL') (Automatic.Poly.const 3)) hL')
  have hstep : Automatic.Poly (fun p : α × ℕ => modMulStepOps (fuel p.1) (aOff p.1) (scr p.1) (K p.1) (L p.1) p.2) :=
    poly_append_comp
      (poly_append_comp
        (poly_append_comp
          (poly_append_comp (poly_modAddOps_comp hf' hacc hdbl hsum hmScr hK' hL')
            (poly_muxCopyOps_comp hf' (poly_natAdd_comp ha' hj) hsum hacc hacc1 hL'))
          (poly_cnotCopyOps_comp hf' hdbl htmp hL'))
        (poly_modAddOps_comp hf' hdbl htmp hdbl1 hmScr hK' hL'))
      (poly_cnotCopyOps_comp hf' hdbl htmp hL')
  have hcomp : Automatic.Poly (fun x => modMulPComp (fuel x) (aOff x) (bOff x) (scr x) (K x) (L x)) :=
    poly_append_comp
      (poly_cnotCopyOps_comp hf hb (poly_natAdd_comp hscr (poly_natMul_comp (poly_natAdd_comp hL (Automatic.Poly.const 1)) hL)) hL)
      (Automatic.Poly.list_flatMap hstep (poly_rangeFuel_comp hf hL))
  exact poly_append_comp
    (poly_append_comp hcomp (poly_cnotCopyOps_comp hf (poly_natAdd_comp hscr (poly_natMul_comp hL hL)) hd hL))
    (poly_listReverse_comp hcomp)

lemma poly_fqAddOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {r aOff bOff dst scr K L : α → ℕ}
    (hf : Automatic.Poly fuel) (hr : Automatic.Poly r) (ha : Automatic.Poly aOff) (hb : Automatic.Poly bOff)
    (hd : Automatic.Poly dst) (hscr : Automatic.Poly scr) (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => fqAddOps (fuel x) (r x) (aOff x) (bOff x) (dst x) (scr x) (K x) (L x)) :=
  Automatic.Poly.list_flatMap
    (poly_modAddOps_comp (poly_comp_fst hf)
      (poly_natAdd_comp (poly_comp_fst ha) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hL)))
      (poly_natAdd_comp (poly_comp_fst hb) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hL)))
      (poly_natAdd_comp (poly_comp_fst hd) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hL)))
      (poly_comp_fst hscr) (poly_comp_fst hK) (poly_comp_fst hL))
    (poly_rangeFuel_comp hf hr)

lemma poly_fqSubOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {r aOff bOff dst scr M K L : α → ℕ}
    (hf : Automatic.Poly fuel) (hr : Automatic.Poly r) (ha : Automatic.Poly aOff) (hb : Automatic.Poly bOff)
    (hd : Automatic.Poly dst) (hscr : Automatic.Poly scr) (hM : Automatic.Poly M) (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => fqSubOps (fuel x) (r x) (aOff x) (bOff x) (dst x) (scr x) (M x) (K x) (L x)) :=
  Automatic.Poly.list_flatMap
    (poly_modSubOps_comp (poly_comp_fst hf)
      (poly_natAdd_comp (poly_comp_fst ha) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hL)))
      (poly_natAdd_comp (poly_comp_fst hb) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hL)))
      (poly_natAdd_comp (poly_comp_fst hd) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hL)))
      (poly_comp_fst hscr) (poly_comp_fst hM) (poly_comp_fst hK) (poly_comp_fst hL))
    (poly_rangeFuel_comp hf hr)

lemma poly_fqScalarMulOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {r cOff bOff dst scr K L : α → ℕ}
    (hf : Automatic.Poly fuel) (hr : Automatic.Poly r) (hc : Automatic.Poly cOff) (hb : Automatic.Poly bOff)
    (hd : Automatic.Poly dst) (hscr : Automatic.Poly scr) (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => fqScalarMulOps (fuel x) (r x) (cOff x) (bOff x) (dst x) (scr x) (K x) (L x)) :=
  Automatic.Poly.list_flatMap
    (poly_modMulPOps_comp (poly_comp_fst hf) (poly_comp_fst hc)
      (poly_natAdd_comp (poly_comp_fst hb) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hL)))
      (poly_natAdd_comp (poly_comp_fst hd) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hL)))
      (poly_comp_fst hscr) (poly_comp_fst hK) (poly_comp_fst hL))
    (poly_rangeFuel_comp hf hr)

lemma poly_fqMulXOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {negF : α → List ℕ}
    {r xOff dst scr K L : α → ℕ}
    (hf : Automatic.Poly fuel) (hnf : Automatic.Poly negF) (hr : Automatic.Poly r) (hx : Automatic.Poly xOff)
    (hd : Automatic.Poly dst) (hscr : Automatic.Poly scr) (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => fqMulXOps (fuel x) (negF x) (r x) (xOff x) (dst x) (scr x) (K x) (L x)) := by
  have hR := poly_natMul_comp hr hL
  have hp1 := Automatic.Poly.list_flatMap
    (f := fun x j => initConstOps (fuel x) (scr x + j * L x) ((negF x)[j]?.getD 0) (L x))
    (poly_initConstOps_comp (poly_comp_fst hf)
      (poly_natAdd_comp (poly_comp_fst hscr) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hL)))
      (Automatic.Poly.list_getD_comp 0 (poly_comp_fst hnf) Automatic.Poly.snd)
      (poly_comp_fst hL))
    (poly_rangeFuel_comp hf hr)
  have hp2 := poly_fqScalarMulOps_comp hf hr
    (poly_natAdd_comp hx (poly_natMul_comp (poly_natSub_comp hr (Automatic.Poly.const 1)) hL))
    hscr (poly_natAdd_comp hscr hR) (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 3) hR)) hK hL
  have hp3 := poly_cnotCopyOps_comp hf (poly_natAdd_comp hscr hR) (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 2) hR)) hL
  have hp4 := Automatic.Poly.list_flatMap
    (f := fun x j => modAddOps (fuel x) (xOff x + j * L x) (scr x + (r x * L x) + (j + 1) * L x)
      (scr x + 2 * (r x * L x) + (j + 1) * L x) (scr x + 3 * (r x * L x)) (K x) (L x))
    (poly_modAddOps_comp (poly_comp_fst hf)
      (poly_natAdd_comp (poly_comp_fst hx) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hL)))
      (poly_natAdd_comp (poly_natAdd_comp (poly_comp_fst hscr) (poly_comp_fst hR))
        (poly_natMul_comp (poly_natAdd_comp Automatic.Poly.snd (Automatic.Poly.const 1)) (poly_comp_fst hL)))
      (poly_natAdd_comp (poly_natAdd_comp (poly_comp_fst hscr) (poly_natMul_comp (Automatic.Poly.const 2) (poly_comp_fst hR)))
        (poly_natMul_comp (poly_natAdd_comp Automatic.Poly.snd (Automatic.Poly.const 1)) (poly_comp_fst hL)))
      (poly_natAdd_comp (poly_comp_fst hscr) (poly_natMul_comp (Automatic.Poly.const 3) (poly_comp_fst hR)))
      (poly_comp_fst hK) (poly_comp_fst hL))
    (poly_rangeFuel_comp hf (poly_natSub_comp hr (Automatic.Poly.const 1)))
  have hcomp := poly_append_comp (poly_append_comp (poly_append_comp hp1 hp2) hp3) hp4
  exact poly_append_comp
    (poly_append_comp hcomp (poly_cnotCopyOps_comp hf (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 2) hR)) hd hR))
    (poly_listReverse_comp hcomp)

lemma poly_fqMulOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {negF : α → List ℕ}
    {r aOff bOff dst scr K L : α → ℕ}
    (hf : Automatic.Poly fuel) (hnf : Automatic.Poly negF) (hr : Automatic.Poly r) (ha : Automatic.Poly aOff)
    (hb : Automatic.Poly bOff) (hd : Automatic.Poly dst) (hscr : Automatic.Poly scr) (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => fqMulOps (fuel x) (negF x) (r x) (aOff x) (bOff x) (dst x) (scr x) (K x) (L x)) := by
  have hR := poly_natMul_comp hr hL
  have hR' := poly_comp_fst (β := ℕ) hR
  have hs' := poly_comp_fst (β := ℕ) hscr
  have hacc := poly_natAdd_comp hs' (poly_natMul_comp Automatic.Poly.snd hR')
  have hacc1 := poly_natAdd_comp hs' (poly_natMul_comp (poly_natAdd_comp Automatic.Poly.snd (Automatic.Poly.const 1)) hR')
  have hshift := poly_natAdd_comp
    (poly_natAdd_comp hs' (poly_natMul_comp (poly_natAdd_comp (poly_comp_fst hr) (Automatic.Poly.const 1)) hR'))
    (poly_natMul_comp Automatic.Poly.snd hR')
  have hterm := poly_natAdd_comp
    (poly_natAdd_comp hs' (poly_natMul_comp (poly_natAdd_comp (poly_natMul_comp (Automatic.Poly.const 2) (poly_comp_fst hr)) (Automatic.Poly.const 1)) hR'))
    (poly_natMul_comp Automatic.Poly.snd hR')
  have hsub := poly_natAdd_comp hs'
    (poly_natMul_comp (poly_natAdd_comp (poly_natMul_comp (Automatic.Poly.const 3) (poly_comp_fst hr)) (Automatic.Poly.const 1)) hR')
  have hstep := poly_append_comp
    (poly_append_comp
      (poly_fqMulXOps_comp (poly_comp_fst hf) (poly_comp_fst hnf) (poly_comp_fst hr) hacc hshift hsub (poly_comp_fst hK) (poly_comp_fst hL))
      (poly_fqScalarMulOps_comp (poly_comp_fst hf) (poly_comp_fst hr)
        (poly_natAdd_comp (poly_comp_fst ha)
          (poly_natMul_comp (poly_natSub_comp (poly_natSub_comp (poly_comp_fst hr) (Automatic.Poly.const 1)) Automatic.Poly.snd) (poly_comp_fst hL)))
        (poly_comp_fst hb) hterm hsub (poly_comp_fst hK) (poly_comp_fst hL)))
    (poly_fqAddOps_comp (poly_comp_fst hf) (poly_comp_fst hr) hshift hterm hacc1 hsub (poly_comp_fst hK) (poly_comp_fst hL))
  have hcomp := Automatic.Poly.list_flatMap
    (f := fun x k =>
      fqMulXOps (fuel x) (negF x) (r x) (scr x + k * (r x * L x)) (scr x + (r x + 1) * (r x * L x) + k * (r x * L x))
        (scr x + (3 * r x + 1) * (r x * L x)) (K x) (L x) ++
      fqScalarMulOps (fuel x) (r x) (aOff x + (r x - 1 - k) * L x) (bOff x)
        (scr x + (2 * r x + 1) * (r x * L x) + k * (r x * L x)) (scr x + (3 * r x + 1) * (r x * L x)) (K x) (L x) ++
      fqAddOps (fuel x) (r x) (scr x + (r x + 1) * (r x * L x) + k * (r x * L x))
        (scr x + (2 * r x + 1) * (r x * L x) + k * (r x * L x)) (scr x + (k + 1) * (r x * L x))
        (scr x + (3 * r x + 1) * (r x * L x)) (K x) (L x))
    hstep (poly_rangeFuel_comp hf hr)
  exact poly_append_comp (poly_append_comp hcomp (poly_cnotCopyOps_comp hf (poly_natAdd_comp hscr (poly_natMul_comp hr hR)) hd hR))
    (poly_listReverse_comp hcomp)

lemma poly_fqPowOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {negF : α → List ℕ}
    {expBits : α → List Bool} {r xOff dst scr K L : α → ℕ}
    (hf : Automatic.Poly fuel) (hnf : Automatic.Poly negF) (he : Automatic.Poly expBits)
    (hr : Automatic.Poly r) (hx : Automatic.Poly xOff) (hd : Automatic.Poly dst)
    (hscr : Automatic.Poly scr) (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => fqPowOps (fuel x) (negF x) (expBits x) (r x) (xOff x) (dst x) (scr x) (K x) (L x)) := by
  have hR := poly_natMul_comp hr hL
  have hE : Automatic.Poly (fun x => (expBits x).length) := Automatic.Poly.comp Automatic.Poly.list_length he
  have hR' := poly_comp_fst (β := ℕ) hR
  have hE' := poly_comp_fst (β := ℕ) hE
  have hs' := poly_comp_fst (β := ℕ) hscr
  have hsq := poly_natAdd_comp hs' (poly_natMul_comp Automatic.Poly.snd hR')
  have hsq1 := poly_natAdd_comp hs' (poly_natMul_comp (poly_natAdd_comp Automatic.Poly.snd (Automatic.Poly.const 1)) hR')
  have hres := poly_natAdd_comp (poly_natAdd_comp hs' (poly_natMul_comp (poly_natAdd_comp hE' (Automatic.Poly.const 1)) hR')) (poly_natMul_comp Automatic.Poly.snd hR')
  have hres1 := poly_natAdd_comp (poly_natAdd_comp hs' (poly_natMul_comp (poly_natAdd_comp hE' (Automatic.Poly.const 1)) hR')) (poly_natMul_comp (poly_natAdd_comp Automatic.Poly.snd (Automatic.Poly.const 1)) hR')
  have hsub := poly_natAdd_comp hs' (poly_natMul_comp (poly_natMul_comp (Automatic.Poly.const 2) (poly_natAdd_comp hE' (Automatic.Poly.const 1))) hR')
  have hbit := Automatic.Poly.list_getD_comp false (poly_comp_fst he) Automatic.Poly.snd
  have hstep := poly_append_comp
    (poly_fqMulOps_comp (poly_comp_fst hf) (poly_comp_fst hnf) (poly_comp_fst hr) hsq hsq hsq1 hsub (poly_comp_fst hK) (poly_comp_fst hL))
    (Automatic.Poly.ite hbit
      (poly_fqMulOps_comp (poly_comp_fst hf) (poly_comp_fst hnf) (poly_comp_fst hr) hres hsq hres1 hsub (poly_comp_fst hK) (poly_comp_fst hL))
      (poly_cnotCopyOps_comp (poly_comp_fst hf) hres hres1 hR'))
  have hcomp : Automatic.Poly (fun x => fqPowComp (fuel x) (negF x) (expBits x) (r x) (xOff x) (scr x) (K x) (L x)) := poly_append_comp
    (poly_append_comp (poly_cnotCopyOps_comp hf hx hscr hR)
      (poly_cons_comp (poly_opX_comp (poly_natAdd_comp hscr (poly_natMul_comp (poly_natAdd_comp hE (Automatic.Poly.const 1)) hR))) (Automatic.Poly.const [])))
    (Automatic.Poly.list_flatMap
      (f := fun x t =>
        fqMulOps (fuel x) (negF x) (r x) (scr x + t * (r x * L x)) (scr x + t * (r x * L x)) (scr x + (t + 1) * (r x * L x)) (scr x + 2 * ((expBits x).length + 1) * (r x * L x)) (K x) (L x) ++
        (if (expBits x)[t]?.getD false then
          fqMulOps (fuel x) (negF x) (r x) (scr x + ((expBits x).length + 1) * (r x * L x) + t * (r x * L x)) (scr x + t * (r x * L x)) (scr x + ((expBits x).length + 1) * (r x * L x) + (t + 1) * (r x * L x)) (scr x + 2 * ((expBits x).length + 1) * (r x * L x)) (K x) (L x)
         else cnotCopyOps (fuel x) (scr x + ((expBits x).length + 1) * (r x * L x) + t * (r x * L x)) (scr x + ((expBits x).length + 1) * (r x * L x) + (t + 1) * (r x * L x)) (r x * L x)))
      hstep (poly_rangeFuel_comp hf hE))
  exact poly_append_comp
    (poly_append_comp hcomp
      (poly_cnotCopyOps_comp hf (poly_natAdd_comp hscr (poly_natMul_comp (poly_natAdd_comp (poly_natAdd_comp hE (Automatic.Poly.const 1)) hE) hR)) hd hR))
    (poly_listReverse_comp hcomp)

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

end PolyTimeBuilders

lemma slot_lt {r L j i : ℕ} (hj : j < r) (hi : i < L) : j * L + i < r * L :=
  calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
    _ = (j + 1) * L := by ring
    _ ≤ r * L := Nat.mul_le_mul_right L hj

/-- The register at `off` (`r` words of `L` bits) holds the digit vector `u`. -/
@[reducible] def Holds (s : ℕ → Bool) (off r L : ℕ) (u : ℕ → ℕ) : Prop :=
  ∀ j < r, ∀ i < L, s (off + j * L + i) = (u j).testBit i

lemma Holds.of_agree {s s' : ℕ → Bool} {off r L : ℕ} {u : ℕ → ℕ} (h : Holds s off r L u)
    (hag : ∀ k, off ≤ k → k < off + r * L → s' k = s k) : Holds s' off r L u := by
  intro j hj i hi
  have := slot_lt hj hi
  rw [hag _ (by omega) (by omega)]
  exact h j hj i hi

/-- Load a vector of classical digits into a zero register. -/
def loadOps (fuel : List ℕ) (digs : List ℕ) (r dst L : ℕ) : List Op :=
  (rangeFuel fuel r).flatMap (fun j => initConstOps fuel (dst + j * L) (digs[j]?.getD 0) L)

lemma loadOps_valid {W N r dst L : ℕ} (digs : List ℕ) (hN : max r L ≤ N) (hd : dst + r * L ≤ W) :
    ∀ op ∈ loadOps (List.range N) digs r dst L, ValidOp W op := by
  have hNr : r ≤ N := le_trans (le_max_left _ _) hN
  have hNL : L ≤ N := le_trans (le_max_right _ _) hN
  intro op hop
  simp only [loadOps, rangeFuel_eq_range hNr, List.mem_flatMap, List.mem_range] at hop
  obtain ⟨j, hj, h⟩ := hop
  have : j * L + L ≤ r * L := by
    calc j * L + L = (j + 1) * L := by ring
      _ ≤ r * L := Nat.mul_le_mul_right _ hj
  exact initConstOps_valid hNL (by omega) op h

lemma loadOps_wires {P : ℕ → Prop} {N r dst L : ℕ} (digs : List ℕ) (hN : max r L ≤ N)
    (hd : ∀ i < r * L, P (dst + i)) :
    ∀ op ∈ loadOps (List.range N) digs r dst L, opAllWires P op := by
  have hNr : r ≤ N := le_trans (le_max_left _ _) hN
  have hNL : L ≤ N := le_trans (le_max_right _ _) hN
  intro op hop
  simp only [loadOps, rangeFuel_eq_range hNr, List.mem_flatMap, List.mem_range] at hop
  obtain ⟨j, hj, h⟩ := hop
  exact initConstOps_wires hNL (fun i hi => by
    have := hd (j * L + i) (slot_lt hj hi)
    simpa [Nat.add_assoc] using this) op h

lemma loadOps_eval {N r dst L : ℕ} (digs : List ℕ) (hN : max r L ≤ N) (s : ℕ → Bool) :
    (∀ k, ¬ (dst ≤ k ∧ k < dst + r * L) → evalOps (loadOps (List.range N) digs r dst L) s k = s k) ∧
    (∀ j < r, ∀ i < L, evalOps (loadOps (List.range N) digs r dst L) s (dst + j * L + i) =
      xor (s (dst + j * L + i)) ((digs[j]?.getD 0).testBit i)) := by
  have hNr : r ≤ N := le_trans (le_max_left _ _) hN
  have hNL : L ≤ N := le_trans (le_max_right _ _) hN
  have haux : ∀ m ≤ r,
      (∀ k, ¬ (dst ≤ k ∧ k < dst + m * L) →
        evalOps ((List.range m).flatMap fun j =>
          initConstOps (List.range N) (dst + j * L) (digs[j]?.getD 0) L) s k = s k) ∧
      (∀ j < m, ∀ i < L,
        evalOps ((List.range m).flatMap fun j =>
          initConstOps (List.range N) (dst + j * L) (digs[j]?.getD 0) L) s (dst + j * L + i) =
          xor (s (dst + j * L + i)) ((digs[j]?.getD 0).testBit i)) := by
    intro m hm
    induction m with
    | zero => exact ⟨fun k _ => by simp, fun j hj => absurd hj (by omega)⟩
    | succ m ih =>
      obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_lt hm)
      have hsucc : (m + 1) * L = m * L + L := by ring
      refine ⟨fun k hk => ?_, fun j hj i hi => ?_⟩
      · rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalOps_append,
          initConstOps_eval hNL, if_neg (by omega)]
        exact ih1 k (by omega)
      · rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalOps_append,
          initConstOps_eval hNL]
        by_cases hjm : j < m
        · have := slot_lt hjm hi
          rw [if_neg (by omega)]
          exact ih2 j hjm i hi
        · have hjm' : j = m := by omega
          subst hjm'
          rw [if_pos (by omega), ih1 _ (by omega),
            show dst + j * L + i - (dst + j * L) = i by omega]
  have h := haux r le_rfl
  rw [loadOps, rangeFuel_eq_range hNr]
  exact h

lemma loadOps_length_le {N r dst L : ℕ} (digs : List ℕ) (hN : max r L ≤ N) :
    (loadOps (List.range N) digs r dst L).length ≤ r * L := by
  have hNr : r ≤ N := le_trans (le_max_left _ _) hN
  have hNL : L ≤ N := le_trans (le_max_right _ _) hN
  rw [loadOps, rangeFuel_eq_range hNr, List.length_flatMap]
  have hs : ∀ l : List ℕ, (l.map fun j =>
      (initConstOps (List.range N) (dst + j * L) (digs[j]?.getD 0) L).length).sum ≤
      (l.map fun _ => L).sum := fun l => by
    induction l with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons]
      have : (initConstOps (List.range N) (dst + hd * L) (digs[hd]?.getD 0) L).length ≤ L := by
        simp only [initConstOps, rangeFuel_eq_range hNL, List.length_map]
        exact (List.length_filter_le _ _).trans (by simp)
      omega
  calc _ ≤ (List.map (fun _ => L) (List.range r)).sum := hs (List.range r)
    _ = r * L := by rw [list_sum_map_const, List.length_range]

/-- Work registers `B + i·R` hold the listed digit vectors; everything above them is zero and
everything below `B` is as in the reference state. -/
structure RegInv (D : FieldData) (B L : ℕ) (s0 s : ℕ → Bool) (vals : List (ℕ → ℕ)) : Prop where
  low : ∀ k < B, s k = s0 k
  reg : ∀ i (hi : i < vals.length),
    (∀ j < D.r, vals[i] j < D.p) ∧ Holds s (B + i * (D.r * L)) D.r L vals[i]
  high : ∀ k, B + vals.length * (D.r * L) ≤ k → s k = false

lemma RegInv.init {D : FieldData} {B L : ℕ} {s0 : ℕ → Bool} (h0 : ∀ k, B ≤ k → s0 k = false) :
    RegInv D B L s0 s0 [] :=
  ⟨fun _ _ => rfl, fun i hi => absurd hi (by simp), fun k hk => h0 k (by simpa using hk)⟩

lemma RegInv.step {D : FieldData} {B L : ℕ} {s0 s s' : ℕ → Bool} {vals : List (ℕ → ℕ)}
    (h : RegInv D B L s0 s vals) (n : ℕ) (hn : vals.length = n) (w : ℕ → ℕ)
    (hw : ∀ j < D.r, w j < D.p)
    (hout : ∀ k, ¬ (B + n * (D.r * L) ≤ k ∧ k < B + n * (D.r * L) + D.r * L) → s' k = s k)
    (hval : ∀ j < D.r, ∀ i < L, s' (B + n * (D.r * L) + j * L + i) =
      xor (s (B + n * (D.r * L) + j * L + i)) ((w j).testBit i)) :
    RegInv D B L s0 s' (vals ++ [w]) := by
  subst hn
  refine ⟨fun k hk => ?_, fun i hi => ?_, fun k hk => ?_⟩
  · rw [hout k (by omega)]; exact h.low k hk
  · rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < vals.length
    · have hmul : i * (D.r * L) + D.r * L ≤ vals.length * (D.r * L) := by
        calc i * (D.r * L) + D.r * L = (i + 1) * (D.r * L) := by ring
          _ ≤ vals.length * (D.r * L) := Nat.mul_le_mul_right _ hlt
      rw [List.getElem_append_left hlt]
      exact ⟨(h.reg i hlt).1, (h.reg i hlt).2.of_agree (fun k hk1 hk2 => hout k (by omega))⟩
    · have hi' : i = vals.length := by omega
      subst hi'
      rw [List.getElem_concat_length rfl]
      refine ⟨hw, fun j hj t ht => ?_⟩
      have := slot_lt hj ht
      rw [hval j hj t ht, h.high _ (by omega), Bool.false_xor]
  · rw [List.length_append, List.length_singleton] at hk
    have : (vals.length + 1) * (D.r * L) = vals.length * (D.r * L) + D.r * L := by ring
    rw [hout k (by omega)]; exact h.high k (by omega)

lemma RegInv.last {D : FieldData} {B L : ℕ} {s0 s : ℕ → Bool} {vals : List (ℕ → ℕ)} {w : ℕ → ℕ}
    (h : RegInv D B L s0 s (vals ++ [w])) :
    (∀ j < D.r, w j < D.p) ∧ Holds s (B + vals.length * (D.r * L)) D.r L w := by
  have := h.reg vals.length (by simp)
  rwa [List.getElem_concat_length rfl] at this

lemma RegInv.load {D : FieldData} {N B L : ℕ} {s0 s : ℕ → Bool} {vals : List (ℕ → ℕ)}
    (h : RegInv D B L s0 s vals) (n : ℕ) (hn : vals.length = n) (digs : List ℕ)
    (hN : max D.r L ≤ N) (hdig : ∀ j < D.r, digs[j]?.getD 0 < D.p) :
    RegInv D B L s0 (evalOps (loadOps (List.range N) digs D.r (B + n * (D.r * L)) L) s)
      (vals ++ [fun j => digs[j]?.getD 0]) := by
  obtain ⟨hout, hval⟩ := loadOps_eval (dst := B + n * (D.r * L)) digs hN s
  exact h.step n hn _ hdig hout hval

lemma RegInv.mul {D : FieldData} {W N B L K : ℕ} {s0 s : ℕ → Bool} {vals : List (ℕ → ℕ)}
    (h : RegInv D B L s0 s vals) (n nreg a b : ℕ) (hn : vals.length = n)
    (ha : a < vals.length) (hb : b < vals.length) (hnreg : n < nreg)
    (hN : max (D.r * L) (max D.r L) ≤ N) (hL : 1 ≤ L)
    (hW : B + nreg * (D.r * L) + fqMulScrW D.r L ≤ W)
    (hML : 2 * D.p < 2 ^ L) (hK : K = 2 ^ L - D.p) :
    ∃ w : ℕ → ℕ, polyEvalFq D w = polyEvalFq D vals[a] * polyEvalFq D vals[b] ∧
      RegInv D B L s0 (evalOps (fqMulOps (List.range N) (negFList D) D.r (B + a * (D.r * L))
        (B + b * (D.r * L)) (B + n * (D.r * L)) (B + nreg * (D.r * L)) K L) s) (vals ++ [w]) := by
  subst hn
  have ha' : a * (D.r * L) + D.r * L ≤ vals.length * (D.r * L) := by
    calc a * (D.r * L) + D.r * L = (a + 1) * (D.r * L) := by ring
      _ ≤ vals.length * (D.r * L) := Nat.mul_le_mul_right _ ha
  have hb' : b * (D.r * L) + D.r * L ≤ vals.length * (D.r * L) := by
    calc b * (D.r * L) + D.r * L = (b + 1) * (D.r * L) := by ring
      _ ≤ vals.length * (D.r * L) := Nat.mul_le_mul_right _ hb
  have hn' : vals.length * (D.r * L) + D.r * L ≤ nreg * (D.r * L) := by
    calc vals.length * (D.r * L) + D.r * L = (vals.length + 1) * (D.r * L) := by ring
      _ ≤ nreg * (D.r * L) := Nat.mul_le_mul_right _ hnreg
  have hev := fqMulOps_eval D (W := W) (N := N) (aOff := B + a * (D.r * L))
    (bOff := B + b * (D.r * L)) (dst := B + vals.length * (D.r * L))
    (scr := B + nreg * (D.r * L)) (K := K) (L := L) hN hL
    (by omega) (by omega) (by omega) hW
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    hML hK vals[a] vals[b] (h.reg a ha).1 (h.reg b hb).1 s (h.reg a ha).2 (h.reg b hb).2
    (fun k hk => h.high _ (by omega))
  dsimp only at hev
  obtain ⟨hout, w, hw, hpoly, hval⟩ := hev
  exact ⟨w, hpoly, h.step _ rfl w hw hout hval⟩

lemma RegInv.add {D : FieldData} {W N B L K : ℕ} {s0 s : ℕ → Bool} {vals : List (ℕ → ℕ)}
    (h : RegInv D B L s0 s vals) (n nreg a b : ℕ) (hn : vals.length = n)
    (hab : a < b) (hb : b < vals.length) (hnreg : n < nreg)
    (hN : max D.r L ≤ N) (hL : 1 ≤ L)
    (hW : B + nreg * (D.r * L) + fqMulScrW D.r L ≤ W)
    (hML : 2 * D.p < 2 ^ L) (hK : K = 2 ^ L - D.p) :
    ∃ w : ℕ → ℕ, polyEvalFq D w = polyEvalFq D (vals[a]'(by omega)) + polyEvalFq D vals[b] ∧
      RegInv D B L s0 (evalOps (fqAddOps (List.range N) D.r (B + a * (D.r * L))
        (B + b * (D.r * L)) (B + n * (D.r * L)) (B + nreg * (D.r * L)) K L) s) (vals ++ [w]) := by
  subst hn
  have ha : a < vals.length := by omega
  have hscr9 := fqMulScrW_ge_nine_add_three D.r L D.hr hL
  have hab' : a * (D.r * L) + D.r * L ≤ b * (D.r * L) := by
    calc a * (D.r * L) + D.r * L = (a + 1) * (D.r * L) := by ring
      _ ≤ b * (D.r * L) := Nat.mul_le_mul_right _ hab
  have hb' : b * (D.r * L) + D.r * L ≤ vals.length * (D.r * L) := by
    calc b * (D.r * L) + D.r * L = (b + 1) * (D.r * L) := by ring
      _ ≤ vals.length * (D.r * L) := Nat.mul_le_mul_right _ hb
  have hn' : vals.length * (D.r * L) + D.r * L ≤ nreg * (D.r * L) := by
    calc vals.length * (D.r * L) + D.r * L = (vals.length + 1) * (D.r * L) := by ring
      _ ≤ nreg * (D.r * L) := Nat.mul_le_mul_right _ hnreg
  obtain ⟨hout, hval⟩ := fqAddOps_eval (W := W) (N := N) (r := D.r) (aOff := B + a * (D.r * L))
    (bOff := B + b * (D.r * L)) (dst := B + vals.length * (D.r * L))
    (scr := B + nreg * (D.r * L)) (M := D.p) (K := K) (L := L) hN hL
    (by omega) (by omega) (by omega) (by omega)
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    (Or.inl (by omega)) D.hp.pos hML hK vals[a] vals[b] (h.reg a ha).1 (h.reg b hb).1 s
    (h.reg a ha).2 (h.reg b hb).2 (fun k hk => h.high _ (by omega))
  exact ⟨fun j => (vals[a] j + vals[b] j) % D.p, (polyEvalFq_add D _ _).symm,
    h.step _ rfl _ (fun j _ => Nat.mod_lt _ D.hp.pos) hout hval⟩

lemma RegInv.sub {D : FieldData} {W N B L K : ℕ} {s0 s : ℕ → Bool} {vals : List (ℕ → ℕ)}
    (h : RegInv D B L s0 s vals) (n nreg a b : ℕ) (hn : vals.length = n)
    (ha : a < vals.length) (hb : b < vals.length) (hnreg : n < nreg)
    (hN : max D.r L ≤ N) (hL : 1 ≤ L)
    (hW : B + nreg * (D.r * L) + fqMulScrW D.r L ≤ W)
    (hML : 2 * D.p < 2 ^ L) (hK : K = 2 ^ L - D.p) :
    ∃ w : ℕ → ℕ, polyEvalFq D w = polyEvalFq D vals[a] - polyEvalFq D vals[b] ∧
      RegInv D B L s0 (evalOps (fqSubOps (List.range N) D.r (B + a * (D.r * L))
        (B + b * (D.r * L)) (B + n * (D.r * L)) (B + nreg * (D.r * L)) D.p K L) s) (vals ++ [w]) := by
  subst hn
  have hscr9 := fqMulScrW_ge_nine_add_three D.r L D.hr hL
  have ha' : a * (D.r * L) + D.r * L ≤ vals.length * (D.r * L) := by
    calc a * (D.r * L) + D.r * L = (a + 1) * (D.r * L) := by ring
      _ ≤ vals.length * (D.r * L) := Nat.mul_le_mul_right _ ha
  have hb' : b * (D.r * L) + D.r * L ≤ vals.length * (D.r * L) := by
    calc b * (D.r * L) + D.r * L = (b + 1) * (D.r * L) := by ring
      _ ≤ vals.length * (D.r * L) := Nat.mul_le_mul_right _ hb
  have hn' : vals.length * (D.r * L) + D.r * L ≤ nreg * (D.r * L) := by
    calc vals.length * (D.r * L) + D.r * L = (vals.length + 1) * (D.r * L) := by ring
      _ ≤ nreg * (D.r * L) := Nat.mul_le_mul_right _ hnreg
  obtain ⟨hout, hval⟩ := fqSubOps_eval (W := W) (N := N) (r := D.r) (aOff := B + a * (D.r * L))
    (bOff := B + b * (D.r * L)) (dst := B + vals.length * (D.r * L))
    (scr := B + nreg * (D.r * L)) (M := D.p) (K := K) (L := L) hN hL
    (by omega) (by omega) (by omega) (by omega)
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    D.hp.pos hML hK vals[a] vals[b] (h.reg a ha).1 (h.reg b hb).1 s
    (h.reg a ha).2 (h.reg b hb).2 (fun k hk => h.high _ (by omega))
  exact ⟨fun j => (D.p + vals[a] j - vals[b] j) % D.p,
    (polyEvalFq_sub D _ _ (h.reg a ha).1 (h.reg b hb).1).symm,
    h.step _ rfl _ (fun j _ => Nat.mod_lt _ D.hp.pos) hout hval⟩

/-- The polynomial-basis digits of a field element, as a list. -/
def digL (D : FieldData) (x : D.Fq) : List ℕ := (List.range D.r).map fun l => D.digit x l

lemma digL_getD (D : FieldData) (x : D.Fq) (j : ℕ) (hj : j < D.r) :
    (digL D x)[j]?.getD 0 = D.digit x j := by
  simp [digL, hj]

lemma digL_lt (D : FieldData) (x : D.Fq) (j : ℕ) (hj : j < D.r) : (digL D x)[j]?.getD 0 < D.p := by
  rw [digL_getD D x j hj]; exact digit_lt_p D x j

lemma polyEval_digL (D : FieldData) (x : D.Fq) :
    polyEvalFq D (fun j => (digL D x)[j]?.getD 0) = x := by
  rw [polyEvalFq_congr D (fun j hj => digL_getD D x j hj)]
  exact polyEvalFq_digits D x

section Raw
open QAlgorithms.LocalHamiltonian OAI.MetricKMedian.Binary
open Automatic

/-- All numbers of the field-data code, in order. -/
def tokens (D : FieldData) : List ℕ :=
  [D.p, D.r] ++ ((List.range (D.r + 1)).map fun j => (D.f.coeff j).val) ++
    ((List.range 3).flatMap fun j => (List.range D.r).map fun l => D.digit (D.F.coeff j) l) ++
    ((List.range 2).flatMap fun j => (List.range D.r).map fun l =>
      D.digit ((AdjoinRoot.modByMonicHom D.F_monic D.h).coeff j) l)

lemma encData_eq_tokens (D : FieldData) : D.encData = encBinList (tokens D) := by
  unfold FieldData.encData encBinList tokens
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.flatMap_map, List.append_assoc, List.flatMap_assoc]

lemma rows_length (a b : ℕ) (f : ℕ → ℕ → ℕ) :
    ((List.range a).flatMap fun j => (List.range b).map (f j)).length = a * b := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp; ring

lemma rows_getElem? (a b : ℕ) (f : ℕ → ℕ → ℕ) (c l : ℕ) (hc : c < a) (hl : l < b) :
    ((List.range a).flatMap fun j => (List.range b).map (f j))[c * b + l]? = some (f c l) := by
  induction a with
  | zero => omega
  | succ a ih =>
    rw [List.range_succ, List.flatMap_append]
    by_cases hca : c < a
    · have hlt : c * b + l < a * b := by
        calc c * b + l < c * b + b := by omega
          _ = (c + 1) * b := by ring
          _ ≤ a * b := Nat.mul_le_mul_right _ hca
      rw [List.getElem?_append_left (by rw [rows_length]; exact hlt)]
      exact ih hca
    · have hca' : c = a := by omega
      subst hca'
      rw [List.getElem?_append_right (by rw [rows_length]; omega), rows_length]
      simp [hl]

lemma tokens_F (D : FieldData) (c l : ℕ) (hc : c < 3) (hl : l < D.r) :
    (tokens D)[D.r + 3 + c * D.r + l]? = some (D.digit (D.F.coeff c) l) := by
  have hlt : c * D.r + l < 3 * D.r := by
    calc c * D.r + l < c * D.r + D.r := by omega
      _ = (c + 1) * D.r := by ring
      _ ≤ 3 * D.r := Nat.mul_le_mul_right _ hc
  unfold tokens
  rw [List.getElem?_append_left (by simp [rows_length]; omega),
    List.getElem?_append_right (by simp; omega)]
  have hidx : D.r + 3 + c * D.r + l -
      ([D.p, D.r] ++ (List.range (D.r + 1)).map fun j => (D.f.coeff j).val).length = c * D.r + l := by
    simp; omega
  rw [hidx]
  exact rows_getElem? 3 D.r (fun j l => D.digit (D.F.coeff j) l) c l hc hl

/-- The `c`-th block of `r` digits after the coefficients of `f`. -/
def constRaw (xs : List Bool) (c : ℕ) : List ℕ :=
  ((List.range xs.length).filter (fun i => decide (i < rRaw xs))).map fun l =>
    parseBinFrom xs ((tokenStarts xs)[rRaw xs + 3 + c * rRaw xs + l]?.getD 0)

lemma poly_constRaw (c : ℕ) : Automatic.Poly (fun xs => constRaw xs c) := by
  unfold constRaw
  have hfilt : Automatic.Poly (fun xs : List Bool =>
      (List.range xs.length).filter (fun i => decide (i < rRaw xs))) :=
    Automatic.Poly.list_filter (f := fun xs i => decide (i < rRaw xs))
      (Automatic.Poly.nat_lt_comp Automatic.Poly.snd (Automatic.Poly.comp poly_rRaw Automatic.Poly.fst))
      (poly_list_indices_comp Automatic.Poly.identity)
  have hxs : Automatic.Poly (fun x : List Bool × ℕ => x.1) := Automatic.Poly.fst
  have hj : Automatic.Poly (fun x : List Bool × ℕ => x.2) := Automatic.Poly.snd
  have hr : Automatic.Poly (fun x : List Bool × ℕ => rRaw x.1) := Automatic.Poly.comp poly_rRaw hxs
  have hidx : Automatic.Poly (fun x : List Bool × ℕ => rRaw x.1 + 3 + c * rRaw x.1 + x.2) :=
    poly_natAdd_comp (poly_natAdd_comp (poly_natAdd_comp hr (Automatic.Poly.const 3))
      (poly_natMul_comp (Automatic.Poly.const c) hr)) hj
  have htok : Automatic.Poly (fun x : List Bool × ℕ =>
      (tokenStarts x.1)[rRaw x.1 + 3 + c * rRaw x.1 + x.2]?.getD 0) :=
    Automatic.Poly.list_getD_comp 0 (Automatic.Poly.comp poly_tokenStarts hxs) hidx
  exact Automatic.Poly.list_map (poly_parseBinFrom_comp hxs htok) hfilt

lemma constRaw_eq (D : FieldData) (k c : ℕ) (x : D.Fq)
    (htok : ∀ l < D.r, (tokens D)[D.r + 3 + c * D.r + l]? = some (D.digit x l)) :
    constRaw (D.encData ++ encNat k) c = digL D x := by
  unfold constRaw digL
  rw [rRaw_encData, filter_range_lt_eq ((encData_length_ge_r D).trans (by simp))]
  apply List.map_congr_left
  intro l hl
  rw [List.mem_range] at hl
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp (htok l hl)
  rw [encData_eq_tokens, parseBinFrom_tokenStarts (tokens D) (encNat k) _ hlt, heq]

lemma constRaw_F (D : FieldData) (k c : ℕ) (hc : c < 3) :
    constRaw (D.encData ++ encNat k) c = digL D (D.F.coeff c) :=
  constRaw_eq D k c _ (fun l hl => tokens_F D c l hc hl)

lemma poly_loadOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel digs : α → List ℕ}
    {r dst L : α → ℕ} (hf : Automatic.Poly fuel) (hdg : Automatic.Poly digs) (hr : Automatic.Poly r)
    (hd : Automatic.Poly dst) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => loadOps (fuel x) (digs x) (r x) (dst x) (L x)) :=
  Automatic.Poly.list_flatMap
    (f := fun x j => initConstOps (fuel x) (dst x + j * L x) ((digs x)[j]?.getD 0) (L x))
    (poly_initConstOps_comp (poly_comp_fst hf)
      (poly_natAdd_comp (poly_comp_fst hd) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hL)))
      (Automatic.Poly.list_getD_comp 0 (poly_comp_fst hdg) Automatic.Poly.snd) (poly_comp_fst hL))
    (poly_rangeFuel_comp hf hr)

end Raw

section Top
open QAlgorithms.LocalHamiltonian OAI.MetricKMedian.Binary
open Automatic

def fa (xs : List Bool) : List Bool := true :: true :: xs
def fb (xs : List Bool) : List Bool := (fa xs).flatMap fun _ => fa xs
def fc (xs : List Bool) : List Bool := (fb xs).flatMap fun _ => fb xs
def fd (xs : List Bool) : List Bool := (fc xs).flatMap fun _ => fc xs
def fe (xs : List Bool) : List Bool := (fd xs).flatMap fun _ => fd xs
def cube64 : List ℕ :=
  (List.range 64).flatMap fun _ => (List.range 64).flatMap fun _ => List.range 64
def fuelBig (xs : List Bool) : List ℕ := (fe xs).flatMap fun _ => cube64
def fuelI (xs : List Bool) : List ℕ := List.range (fuelBig xs).length

lemma fuelBig_length (xs : List Bool) : (fuelBig xs).length = 262144 * (xs.length + 2) ^ 16 := by
  unfold fuelBig fe fd fc fb fa cube64
  simp only [flatMap_const_length, List.length_range, List.length_cons]
  ring

lemma poly_fuelI : Automatic.Poly fuelI := by
  have ha : Automatic.Poly fa :=
    poly_cons_comp (Automatic.Poly.const true)
      (poly_cons_comp (Automatic.Poly.const true) Automatic.Poly.identity)
  have hb : Automatic.Poly fb :=
    Automatic.Poly.list_flatMap (f := fun xs (_ : Bool) => fa xs) (poly_comp_fst ha) ha
  have hc : Automatic.Poly fc :=
    Automatic.Poly.list_flatMap (f := fun xs (_ : Bool) => fb xs) (poly_comp_fst hb) hb
  have hd : Automatic.Poly fd :=
    Automatic.Poly.list_flatMap (f := fun xs (_ : Bool) => fc xs) (poly_comp_fst hc) hc
  have he : Automatic.Poly fe :=
    Automatic.Poly.list_flatMap (f := fun xs (_ : Bool) => fd xs) (poly_comp_fst hd) hd
  have hbig : Automatic.Poly fuelBig :=
    Automatic.Poly.list_flatMap (f := fun (_ : List Bool) (_ : Bool) => cube64)
      (Automatic.Poly.const cube64) he
  exact poly_list_indices_comp hbig

/-- A polynomial-time printable family of valid reversible networks whose action on the padded
input code is the padded output code yields a uniform exact implementation. -/
theorem ops_uniform {P : FieldData → Prop} {X Y : FieldData → Type} [∀ D, Fintype (X D)]
    [∀ D, Fintype (Y D)] [∀ D, DecidableEq (Y D)] {inW outW : FieldData → ℕ}
    (cin : ∀ D, X D → Qubits (inW D)) (cout : ∀ D, Y D → Qubits (outW D))
    (F : ∀ D, X D → Y D) (W : FieldData → ℕ) (opsRaw : List Bool → List Op)
    (WRaw : List Bool → ℕ) (hopsP : Automatic.Poly opsRaw) (hWP : Automatic.Poly WRaw) (c : ℕ)
    (hWeq : ∀ D, P D → ∀ k, WRaw (D.encData ++ encNat k) = W D)
    (hWle : ∀ D, P D → ∀ k, W D ≤ (fuelBig (D.encData ++ encNat k)).length)
    (hin : ∀ D, P D → inW D ≤ W D) (hout : ∀ D, P D → outW D ≤ W D)
    (hvalid : ∀ D, P D → ∀ k, ∀ op ∈ opsRaw (D.encData ++ encNat k), ValidOp (W D) op)
    (hlenF : ∀ D, P D → ∀ k, 24 * (opsRaw (D.encData ++ encNat k)).length ≤
      (fuelBig (D.encData ++ encNat k)).length)
    (hlenC : ∀ D, P D → ∀ k, 24 * (opsRaw (D.encData ++ encNat k)).length ≤
      c * (Nat.log 2 D.q + k + 2) ^ c)
    (heval : ∀ D, P D → ∀ k x i, evalOps (opsRaw (D.encData ++ encNat k)) (toInf (cin D x)) i =
      toInf (cout D (F D x)) i) :
    UniformlyImplementsOn P cin cout (fun D => permMat (F D)) := by
  refine ⟨fun D _ => W D, fun D k => compileOps (W D) (opsRaw (D.encData ++ encNat k)),
    fun xs => encNatFuel (fuelI xs) (WRaw xs) ++ encRawLayerFuel (fuelI xs) (rawCompileOps (opsRaw xs)),
    c, polyTime_of_automatic_str (poly_append_comp (poly_encNatFuel_comp poly_fuelI hWP)
      (poly_encRawLayerFuel_comp poly_fuelI (poly_rawCompileOps_comp hopsP))),
    fun D hD k => ?_, fun D hD k => ?_, fun D hD k => ?_⟩
  · have hW := hWle D hD k
    have h4 : 4 ≤ (fuelBig (D.encData ++ encNat k)).length := by
      rw [fuelBig_length]
      have : 1 ≤ ((D.encData ++ encNat k).length + 2) ^ 16 := Nat.one_le_pow _ _ (by omega)
      omega
    dsimp only [fuelI]
    rw [hWeq D hD k, encNatFuel_eq hW, ← compileOps_toRawInstr _ (hvalid D hD k),
      encRawLayerFuel_eq h4 hW _ (le_trans (compileOps_length_le _ _) (hlenF D hD k))]
  · exact le_trans (compileOps_length_le _ _) (hlenC D hD k)
  · refine ⟨hin D hD, hout D hD, implements_of_act_ket_perm _ _ _ _ _ (by positivity) fun x => ?_⟩
    rw [circUnitary_compileOps _ (hvalid D hD k), act_permMat]
    refine congrArg ket ?_
    funext i
    have hl : ofInf (evalOps (opsRaw (D.encData ++ encNat k))
        (toInf (padTo (W D) (cin D x)))) i =
        evalOps (opsRaw (D.encData ++ encNat k)) (toInf (padTo (W D) (cin D x))) i.val := rfl
    have hr : padTo (W D) (cout D (F D x)) i = toInf (padTo (W D) (cout D (F D x))) i.val := by
      simp only [toInf, dif_pos i.isLt]
    rw [hl, hr]
    have hp1 : toInf (padTo (W D) (cin D x)) = toInf (cin D x) := by
      funext k'
      by_cases hk : k' < inW D
      · simp [toInf, padTo, hk, hk.trans_le (hin D hD)]
      · by_cases hi : k' < W D <;> simp [toInf, padTo, hk, hi]
    have hp2 : toInf (padTo (W D) (cout D (F D x))) = toInf (cout D (F D x)) := by
      funext k'
      by_cases hk : k' < outW D
      · simp [toInf, padTo, hk, hk.trans_le (hout D hD)]
      · by_cases hi : k' < W D <;> simp [toInf, padTo, hk, hi]
    rw [hp1, hp2]
    exact heval D hD k x i.val

theorem stream_append {m n : ℕ} (u : Qubits m) (v : Qubits n) (k : ℕ) :
    toInf (Fin.append u v) k = if k < m then toInf u k else toInf v (k - m) := by
  by_cases ha : k < m
  · rw [if_pos ha]
    have hbig : k < m + n := by omega
    simp only [toInf, dif_pos ha, dif_pos hbig]
    exact Fin.append_left _ _ ⟨k, ha⟩
  · rw [if_neg ha]
    by_cases hb : k < m + n
    · have hsm : k - m < n := by omega
      simp only [toInf, dif_pos hb, dif_pos hsm]
      have he : (⟨k, hb⟩ : Fin (m + n)) = Fin.natAdd m ⟨k - m, hsm⟩ := Fin.ext (by dsimp; omega)
      rw [he, Fin.append_right]
    · have hsm : ¬ k - m < n := by omega
      simp [toInf, hb, hsm]

lemma labW_pos (D : FieldData) : 0 < D.labW := Nat.lt_of_lt_of_le (digitW_pos D) (digitW_le_labW D)

lemma tag_flag (D : FieldData) (x : D.Fq) (k : ℕ) (hk : k < D.labW) :
    toInf (D.tagCode (.inl x)) k = false := by
  have hm : (D.r + 1) * D.labW = D.labW + D.r * D.labW := by ring
  have hk' : k < (D.r + 1) * D.labW := by omega
  simp only [toInf, dif_pos hk', tagCode_inl_bit D x k hk', if_pos hk]

lemma tag_digit (D : FieldData) (x : D.Fq) (j i : ℕ) (hj : j < D.r) (hi : i < D.labW) :
    toInf (D.tagCode (.inl x)) (D.labW + j * D.labW + i) = (D.digit x j).testBit i := by
  have hm : (D.r + 1) * D.labW = D.labW + D.r * D.labW := by ring
  have hs := slot_lt hj hi
  have hk' : D.labW + j * D.labW + i < (D.r + 1) * D.labW := by omega
  have hdiv : (D.labW + j * D.labW + i) / D.labW = j + 1 := by
    rw [show D.labW + j * D.labW + i = i + (j + 1) * D.labW by ring,
      Nat.add_mul_div_right _ _ (labW_pos D), Nat.div_eq_of_lt hi]; omega
  have hmod : (D.labW + j * D.labW + i) % D.labW = i := by
    rw [show D.labW + j * D.labW + i = i + (j + 1) * D.labW by ring, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hi]
  simp only [toInf, dif_pos hk', tagCode_inl_bit D x _ hk', if_neg (by omega : ¬ D.labW + j * D.labW + i < D.labW),
    hdiv, hmod, Nat.add_sub_cancel]

lemma tag_high (D : FieldData) (x : D.Fq) (k : ℕ) (hk : D.labW + D.r * D.labW ≤ k) :
    toInf (D.tagCode (.inl x)) k = false := by
  have hm : (D.r + 1) * D.labW = D.labW + D.r * D.labW := by ring
  simp only [toInf, dif_neg (by omega : ¬ k < (D.r + 1) * D.labW)]

lemma two_p_lt (D : FieldData) (hq : 2 < D.q) : 2 * D.p < 2 ^ D.labW := by
  have hpow : D.q ^ 2 ≤ 2 ^ D.labW := Nat.le_pow_clog (by decide) _
  have hpq : D.p ≤ D.q := by change D.p ≤ D.p ^ D.r; exact Nat.le_self_pow D.hr.ne' D.p
  have h3 : 3 * D.p ≤ D.q * D.q := Nat.mul_le_mul hq hpq
  have hp := D.hp.pos
  rw [sq] at hpow
  omega

/-- Decompose a position inside a block of `r` words of `L` bits. -/
lemma slot_decomp {r L k off : ℕ} (hL : 0 < L) (h1 : off ≤ k) (h2 : k < off + r * L) :
    ∃ j i, j < r ∧ i < L ∧ k = off + j * L + i := by
  refine ⟨(k - off) / L, (k - off) % L, ?_, Nat.mod_lt _ hL, ?_⟩
  · exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  · have := Nat.div_add_mod (k - off) L
    rw [Nat.mul_comm] at this; omega

end Top

end FA

-- Polynomial-time glue (thread, fanout, suffix stripping) adapted from the accepted proof of
-- GL2QFT.Circuits.qftModN_phaseMul_uniform (Prove2Me, Apache-2.0).

open scoped BigOperators

namespace IntervalPTGlue

open GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open OAI.MetricKMedian.Binary

/-! ### Part 1: PolyTimeComputable combinators (`thread`, `fanout`) -/

def tStore {K : Type} {Γ : K → Type} (s : ∀ k, List (Γ k)) (xs ys : List Bool) :
    ∀ k : K ⊕ Bool, List (Sum.elim Γ (fun _ => Bool) k)
  | .inl k => s k
  | .inr false => xs
  | .inr true => ys

lemma tStore_update_inl {K : Type} [DecidableEq K] {Γ : K → Type}
    (s : ∀ k, List (Γ k)) (xs ys : List Bool) (k : K) (w : List (Γ k)) :
    Function.update (tStore s xs ys) (.inl k) w = tStore (Function.update s k w) xs ys := by
  funext j
  rcases j with j | b
  · by_cases h : j = k
    · subst h; simp [Function.update, tStore]
    · simp [Function.update, tStore, h]
  · cases b <;> simp [Function.update, tStore]

lemma tStore_update_source {K : Type} [DecidableEq K] {Γ : K → Type}
    (s : ∀ k, List (Γ k)) (xs ys w : List Bool) :
    Function.update (tStore s xs ys) (.inr false) w = tStore s w ys := by
  funext j
  rcases j with j | (_ | _) <;> simp [Function.update, tStore]

lemma tStore_update_buffer {K : Type} [DecidableEq K] {Γ : K → Type}
    (s : ∀ k, List (Γ k)) (xs ys w : List Bool) :
    Function.update (tStore s xs ys) (.inr true) w = tStore s xs w := by
  funext j
  rcases j with j | (_ | _) <;> simp [Function.update, tStore]

def tEmbedStmt (tm : Turing.FinTM2) :
    Turing.TM2.Stmt tm.Γ tm.Λ tm.σ →
      Turing.TM2.Stmt (@Sum.elim tm.K Bool Type tm.Γ (fun _ => Bool)) (tm.Λ ⊕ Fin 4)
        (tm.σ × Option Bool)
  | .push k f q => .push (.inl k) (fun v => f v.1) (tEmbedStmt tm q)
  | .peek k f q => .peek (.inl k) (fun v x => (f v.1 x, v.2)) (tEmbedStmt tm q)
  | .pop k f q => .pop (.inl k) (fun v x => (f v.1 x, v.2)) (tEmbedStmt tm q)
  | .load f q => .load (fun v => (f v.1, v.2)) (tEmbedStmt tm q)
  | .branch f q r => .branch (fun v => f v.1) (tEmbedStmt tm q) (tEmbedStmt tm r)
  | .goto f => .goto (fun v => .inl (f v.1))
  | .halt => .goto (fun _ => .inr 2)

def tEmbedCfg (tm : Turing.FinTM2) (tail : List Bool) (a : tm.Cfg) :
    Turing.TM2.Cfg (@Sum.elim tm.K Bool Type tm.Γ (fun _ => Bool)) (tm.Λ ⊕ Fin 4)
      (tm.σ × Option Bool) :=
  ⟨a.l.elim (some (.inr 2)) (fun l => some (.inl l)), (a.var, none), tStore a.stk tail []⟩

lemma tStepAux_embed (tm : Turing.FinTM2) (tail : List Bool)
    (q : Turing.TM2.Stmt tm.Γ tm.Λ tm.σ) (v : tm.σ) (s : ∀ k, List (tm.Γ k)) :
    let _ := tm.kDecidableEq
    Turing.TM2.stepAux (tEmbedStmt tm q) (v, none) (tStore s tail []) =
      tEmbedCfg tm tail (Turing.TM2.stepAux q v s) := by
  let _ := tm.kDecidableEq
  induction q generalizing v s with
  | push k f q ih =>
      simp only [tEmbedStmt, Turing.TM2.stepAux]
      convert ih v (Function.update s k (f v :: s k)) using 2
      exact tStore_update_inl s tail [] k (f v :: s k)
  | peek k f q ih =>
      simp only [tEmbedStmt, Turing.TM2.stepAux]
      exact ih _ _
  | pop k f q ih =>
      simp only [tEmbedStmt, Turing.TM2.stepAux]
      change Turing.TM2.stepAux (tEmbedStmt tm q) (f v (s k).head?, none)
          (Function.update (tStore s tail []) (.inl k) (s k).tail) = _
      rw [tStore_update_inl]
      exact ih _ _
  | load f q ih =>
      simp only [tEmbedStmt, Turing.TM2.stepAux]
      exact ih _ _
  | branch f q r ihq ihr =>
      cases h : f v <;> simp only [tEmbedStmt, Turing.TM2.stepAux, h, Bool.cond_false, Bool.cond_true]
      · exact ihr _ _
      · exact ihq _ _
  | goto f => simp [tEmbedStmt, Turing.TM2.stepAux, tEmbedCfg]
  | halt => simp [tEmbedStmt, Turing.TM2.stepAux, tEmbedCfg]

def tCode {g : Str → Str}
    (M : Turing.TM2ComputableInPolyTime (id : Str → Str) (id : Str → Str) g) :
    M.tm.Λ ⊕ Fin 4 →
      Turing.TM2.Stmt (@Sum.elim M.tm.K Bool Type M.tm.Γ (fun _ => Bool)) (M.tm.Λ ⊕ Fin 4)
        (M.tm.σ × Option Bool)
  | .inl l => tEmbedStmt M.tm (M.tm.m l)
  | .inr 0 =>
      .pop (.inr false) (fun v b => (v.1, b))
        (.branch (fun v => v.2.getD false)
          (.pop (.inr false) (fun v b => (v.1, b))
            (.push (.inr true) (fun v => v.2.getD false)
              (.load (fun v => (v.1, none)) (.goto (fun _ => .inr 0)))))
          (.load (fun v => (v.1, none)) (.goto (fun _ => .inr 1))))
  | .inr 1 =>
      .pop (.inr true) (fun v b => (v.1, b))
        (.branch (fun v => v.2.isSome)
          (.push (.inl M.tm.k₀) (fun v => M.inputAlphabet.invFun (v.2.getD false))
            (.load (fun v => (v.1, none)) (.goto (fun _ => .inr 1))))
          (.load (fun v => (v.1, none)) (.goto (fun _ => .inl M.tm.main))))
  | .inr 2 =>
      .pop (.inl M.tm.k₁) (fun v x => (v.1, x.map M.outputAlphabet.toFun))
        (.branch (fun v => v.2.isSome)
          (.push (.inr true) (fun _ => true)
            (.push (.inr true) (fun v => v.2.getD false)
              (.load (fun v => (v.1, none)) (.goto (fun _ => .inr 2)))))
          (.push (.inr true) (fun _ => false)
            (.load (fun v => (v.1, none)) (.goto (fun _ => .inr 3)))))
  | .inr 3 =>
      .pop (.inr true) (fun v b => (v.1, b))
        (.branch (fun v => v.2.isSome)
          (.push (.inr false) (fun v => v.2.getD false)
            (.load (fun v => (v.1, none)) (.goto (fun _ => .inr 3))))
          (.load (fun v => (v.1, none)) .halt))

lemma tRead_run {g : Str → Str}
    (M : Turing.TM2ComputableInPolyTime (id : Str → Str) (id : Str → Str) g)
    (xs tail buf : List Bool) :
    let _ := M.tm.kDecidableEq
    Trace (Turing.TM2.step (tCode M)) (xs.length + 1)
      ⟨some (.inr 0), (M.tm.initialState, none), tStore (fun _ => []) (quote xs ++ tail) buf⟩
      ⟨some (.inr 1), (M.tm.initialState, none), tStore (fun _ => []) tail (xs.reverse ++ buf)⟩ := by
  let _ := M.tm.kDecidableEq
  induction xs generalizing buf with
  | nil =>
      refine Trace.cons ?_ (Trace.refl _)
      simp [Turing.TM2.step, tCode, Turing.TM2.stepAux, quote, tStore, tStore_update_source]
  | cons b xs ih =>
      have hstep :
          Turing.TM2.step (tCode M)
            ⟨some (.inr 0), (M.tm.initialState, none),
              tStore (fun _ => []) (quote (b :: xs) ++ tail) buf⟩ =
          some ⟨some (.inr 0), (M.tm.initialState, none),
              tStore (fun _ => []) (quote xs ++ tail) (b :: buf)⟩ := by
        simp [Turing.TM2.step, tCode, Turing.TM2.stepAux, quote, tStore, tStore_update_source,
          tStore_update_buffer]
      simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append] using
        Trace.cons hstep (ih (b :: buf))

lemma tLoad_run {g : Str → Str}
    (M : Turing.TM2ComputableInPolyTime (id : Str → Str) (id : Str → Str) g)
    (tail buf : List Bool) (ys : List (M.tm.Γ M.tm.k₀)) :
    let _ := M.tm.kDecidableEq
    Trace (Turing.TM2.step (tCode M)) (buf.length + 1)
      ⟨some (.inr 1), (M.tm.initialState, none),
        tStore (Function.update (fun _ => []) M.tm.k₀ ys) tail buf⟩
      ⟨some (.inl M.tm.main), (M.tm.initialState, none),
        tStore (Function.update (fun _ => []) M.tm.k₀ (buf.reverse.map M.inputAlphabet.invFun ++ ys)) tail []⟩ := by
  let _ := M.tm.kDecidableEq
  induction buf generalizing ys with
  | nil =>
      refine Trace.cons ?_ (Trace.refl _)
      simp [Turing.TM2.step, tCode, Turing.TM2.stepAux, tStore, tStore_update_buffer]
  | cons b buf ih =>
      have hstep :
          Turing.TM2.step (tCode M)
            ⟨some (.inr 1), (M.tm.initialState, none),
              tStore (Function.update (fun _ => []) M.tm.k₀ ys) tail (b :: buf)⟩ =
          some ⟨some (.inr 1), (M.tm.initialState, none),
              tStore (Function.update (fun _ => []) M.tm.k₀ (M.inputAlphabet.invFun b :: ys)) tail buf⟩ := by
        simp [Turing.TM2.step, tCode, Turing.TM2.stepAux, tStore, tStore_update_buffer,
          tStore_update_inl, Function.update_idem]
      simpa only [List.length_cons, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.singleton_append] using Trace.cons hstep (ih (M.inputAlphabet.invFun b :: ys))

lemma tBody_trace {g : Str → Str}
    (M : Turing.TM2ComputableInPolyTime (id : Str → Str) (id : Str → Str) g)
    (tail : List Bool) {n : ℕ} {a b : M.tm.Cfg}
    (h : Trace M.tm.step n a b) :
    let _ := M.tm.kDecidableEq
    Trace (Turing.TM2.step (tCode M)) n (tEmbedCfg M.tm tail a) (tEmbedCfg M.tm tail b) := by
  let _ := M.tm.kDecidableEq
  refine h.map (tEmbedCfg M.tm tail) ?_
  intro x y hxy
  rcases x with ⟨lx, vx, sx⟩
  cases lx with
  | none => cases hxy
  | some l =>
      have hy : y = Turing.TM2.stepAux (M.tm.m l) vx sx := (Option.some.inj hxy).symm
      subst hy
      simp only [tEmbedCfg, Option.elim_some, Turing.TM2.step, tCode]
      exact congrArg some (tStepAux_embed M.tm tail (M.tm.m l) vx sx)

lemma tEmit_run {g : Str → Str}
    (M : Turing.TM2ComputableInPolyTime (id : Str → Str) (id : Str → Str) g)
    (tail : List Bool) (s : ∀ k, List (M.tm.Γ k)) (zs buf : List Bool)
    (hs : s M.tm.k₁ = zs.map M.outputAlphabet.invFun) :
    let _ := M.tm.kDecidableEq
    ∃ s' : ∀ k, List (M.tm.Γ k),
      Trace (Turing.TM2.step (tCode M)) (zs.length + 1)
        ⟨some (.inr 2), (M.tm.initialState, none), tStore s tail buf⟩
        ⟨some (.inr 3), (M.tm.initialState, none), tStore s' tail ((quote zs).reverse ++ buf)⟩ := by
  let _ := M.tm.kDecidableEq
  induction zs generalizing s buf with
  | nil =>
      refine ⟨s, Trace.cons ?_ (Trace.refl _)⟩
      simp only [List.map_nil] at hs
      have hupd : Function.update s M.tm.k₁ [] = s := by
        funext k
        by_cases hk : k = M.tm.k₁
        · subst hk; simp [hs]
        · simp [Function.update, hk]
      simp [Turing.TM2.step, tCode, Turing.TM2.stepAux, quote, tStore, hs,
        tStore_update_buffer, tStore_update_inl, hupd]
  | cons b zs ih =>
      simp only [List.map_cons] at hs
      let s1 := Function.update s M.tm.k₁ (zs.map M.outputAlphabet.invFun)
      have hs1 : s1 M.tm.k₁ = zs.map M.outputAlphabet.invFun := by simp [s1]
      have hstep :
          Turing.TM2.step (tCode M)
            ⟨some (.inr 2), (M.tm.initialState, none), tStore s tail buf⟩ =
          some ⟨some (.inr 2), (M.tm.initialState, none), tStore s1 tail (b :: true :: buf)⟩ := by
        simp [Turing.TM2.step, tCode, Turing.TM2.stepAux, tStore, hs, s1,
          tStore_update_inl, tStore_update_buffer]
      obtain ⟨s', htr⟩ := ih s1 (b :: true :: buf) hs1
      refine ⟨s', ?_⟩
      simpa only [List.length_cons, quote, List.reverse_cons, List.append_assoc,
        List.singleton_append, List.cons_append, List.nil_append] using Trace.cons hstep htr

lemma tDrain_run {g : Str → Str}
    (M : Turing.TM2ComputableInPolyTime (id : Str → Str) (id : Str → Str) g)
    (s : ∀ k, List (M.tm.Γ k)) (tail buf : List Bool) :
    let _ := M.tm.kDecidableEq
    Trace (Turing.TM2.step (tCode M)) (buf.length + 1)
      ⟨some (.inr 3), (M.tm.initialState, none), tStore s tail buf⟩
      ⟨none, (M.tm.initialState, none), tStore s (buf.reverse ++ tail) []⟩ := by
  let _ := M.tm.kDecidableEq
  induction buf generalizing tail with
  | nil =>
      refine Trace.cons ?_ (Trace.refl _)
      simp [Turing.TM2.step, tCode, Turing.TM2.stepAux, tStore, tStore_update_buffer]
  | cons b buf ih =>
      have hstep :
          Turing.TM2.step (tCode M)
            ⟨some (.inr 3), (M.tm.initialState, none), tStore s tail (b :: buf)⟩ =
          some ⟨some (.inr 3), (M.tm.initialState, none), tStore s (b :: tail) buf⟩ := by
        simp [Turing.TM2.step, tCode, Turing.TM2.stepAux, tStore, tStore_update_buffer,
          tStore_update_source]
      simpa only [List.length_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append] using Trace.cons hstep (ih (b :: tail))

def pushes1 {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (k₁ : K) :
    Turing.TM2.Stmt Γ Λ σ → ℕ
  | .push k _ q => (if k = k₁ then 1 else 0) + pushes1 k₁ q
  | .peek _ _ q => pushes1 k₁ q
  | .pop _ _ q => pushes1 k₁ q
  | .load _ q => pushes1 k₁ q
  | .branch _ q r => max (pushes1 k₁ q) (pushes1 k₁ r)
  | .goto _ => 0
  | .halt => 0

lemma stepAux_stk_length {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k₁ : K) (q : Turing.TM2.Stmt Γ Λ σ) (v : σ) (s : ∀ k, List (Γ k)) :
    ((Turing.TM2.stepAux q v s).stk k₁).length ≤ (s k₁).length + pushes1 k₁ q := by
  induction q generalizing v s with
  | push k f q ih =>
      have h := ih v (Function.update s k (f v :: s k))
      by_cases hk : k = k₁
      · subst hk
        simp only [Function.update_self, List.length_cons] at h
        simp only [Turing.TM2.stepAux, pushes1, ↓reduceIte]
        omega
      · simp only [Function.update_of_ne (Ne.symm hk)] at h
        simp only [Turing.TM2.stepAux, pushes1, if_neg hk, zero_add]
        exact h
  | peek _ _ q ih => exact ih _ _
  | pop k f q ih =>
      have h := ih (f v (s k).head?) (Function.update s k (s k).tail)
      by_cases hk : k = k₁
      · subst hk
        simp only [Function.update_self, List.length_tail] at h
        simp only [Turing.TM2.stepAux, pushes1]
        omega
      · simp only [Function.update_of_ne (Ne.symm hk)] at h
        exact h
  | load _ q ih => exact ih _ _
  | branch f q r ihq ihr =>
      cases h : f v
      · simp only [Turing.TM2.stepAux, h, Bool.cond_false, pushes1]
        exact (ihr v s).trans (Nat.add_le_add_left (le_max_right _ _) _)
      · simp only [Turing.TM2.stepAux, h, Bool.cond_true, pushes1]
        exact (ihq v s).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto _ => simp [Turing.TM2.stepAux, pushes1]
  | halt => simp [Turing.TM2.stepAux, pushes1]

lemma trace_stk_length (tm : Turing.FinTM2) :
    letI := tm.kDecidableEq
    letI := tm.ΛFin
    ∀ {n : ℕ} {a b : tm.Cfg}, Trace tm.step n a b →
      (b.stk tm.k₁).length ≤ (a.stk tm.k₁).length + n * (∑ l : tm.Λ, pushes1 tm.k₁ (tm.m l)) := by
  let _ := tm.kDecidableEq
  let _ := tm.ΛFin
  intro n a b htr
  induction htr with
  | refl => simp
  | @cons n a b c hab hbc ih =>
      rcases a with ⟨la, va, sa⟩
      cases la with
      | none => cases hab
      | some l =>
          have hb : b = Turing.TM2.stepAux (tm.m l) va sa := (Option.some.inj hab).symm
          have hstep : (b.stk tm.k₁).length ≤ (sa tm.k₁).length + pushes1 tm.k₁ (tm.m l) := by
            rw [hb]; exact stepAux_stk_length tm.k₁ (tm.m l) va sa
          have hle : pushes1 tm.k₁ (tm.m l) ≤ ∑ l' : tm.Λ, pushes1 tm.k₁ (tm.m l') :=
            Finset.single_le_sum (f := fun l' => pushes1 tm.k₁ (tm.m l'))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
          have hbc' : (c.stk tm.k₁).length ≤
              (b.stk tm.k₁).length + n * ∑ l' : tm.Λ, pushes1 tm.k₁ (tm.m l') := ih
          have h1 : (c.stk tm.k₁).length ≤
              (sa tm.k₁).length + (n + 1) * ∑ l' : tm.Λ, pushes1 tm.k₁ (tm.m l') := by
            rw [Nat.add_mul, one_mul]
            omega
          exact h1

lemma poly_le_pow (P : Polynomial ℕ) :
    ∃ c d : ℕ, ∀ m : ℕ, P.eval m ≤ (m + c) ^ d := by
  let S : ℕ := 1 + P.sum (fun _ a => a)
  refine ⟨S, P.natDegree + 1, fun m => ?_⟩
  have hsum : P.eval m ≤ P.sum (fun _ a => a) * (m + 1) ^ P.natDegree := by
    rw [Polynomial.eval_eq_sum]
    calc
      P.sum (fun i a => a * m ^ i)
          ≤ P.sum (fun _ a => a * (m + 1) ^ P.natDegree) := by
            refine Finset.sum_le_sum fun i hi => ?_
            refine Nat.mul_le_mul_left _ ?_
            have hdeg : i ≤ P.natDegree := Polynomial.le_natDegree_of_mem_supp i hi
            exact (Nat.pow_le_pow_left (Nat.le_succ m) i).trans
              (Nat.pow_le_pow_right (Nat.succ_pos m) hdeg)
      _ = P.sum (fun _ a => a) * (m + 1) ^ P.natDegree := by
            simp only [Polynomial.sum, ← Finset.sum_mul]
  have h1 : P.sum (fun _ a => a) ≤ m + S := by omega
  have h2 : m + 1 ≤ m + S := by omega
  calc
    P.eval m ≤ P.sum (fun _ a => a) * (m + 1) ^ P.natDegree := hsum
    _ ≤ (m + S) * (m + S) ^ P.natDegree :=
        Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 P.natDegree)
    _ = (m + S) ^ (P.natDegree + 1) := by rw [pow_succ']

lemma initList_stk_length (tm : Turing.FinTM2) (s : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((Turing.initList tm s).stk k).length ≤ s.length := by
  simp only [Turing.initList]
  split_ifs with hk
  · subst hk; simp
  · simp

lemma thread_polytime {g : Str → Str} (hg : PolyTimeComputable g) :
    ∃ u : Str → Str, PolyTimeComputable u ∧
      ∀ a b : Str, u (quote a ++ b) = quote (g a) ++ b := by
  obtain ⟨M⟩ := hg
  let _ := M.tm.kDecidableEq
  let _ := M.tm.kFin
  let _ := M.tm.ΛFin
  let _ := M.tm.σFin
  let _ : Inhabited (@Sum.elim M.tm.K Bool Type M.tm.Γ (fun _ => Bool) (.inr false)) := ⟨false⟩
  let _ : Fintype (@Sum.elim M.tm.K Bool Type M.tm.Γ (fun _ => Bool) (.inr false)) :=
    inferInstanceAs (Fintype Bool)
  let G : ℕ := ∑ l : M.tm.Λ, pushes1 M.tm.k₁ (M.tm.m l)
  let Q : Polynomial ℕ :=
    5 * Polynomial.X + Polynomial.C (3 * G + 1) * M.time + 5
  obtain ⟨c, d, hQ⟩ := poly_le_pow Q
  have hmain := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := M.tm.K ⊕ Bool) (Γ := @Sum.elim M.tm.K Bool Type M.tm.Γ (fun _ => Bool))
    (.inr false) (.inr false)
    (tCode M) (.inr 0) c d (M.tm.initialState, none)
    (Equiv.refl Bool) (Equiv.refl Bool)
    (I := Str × Str) (fun p => quote p.1 ++ p.2) (fun p => quote (g p.1) ++ p.2)
    (fun p => by
      rcases p with ⟨xs, tail⟩
      have hm := M.outputsFun xs
      have htr : Trace M.tm.step hm.steps
          (Turing.initList M.tm (xs.map M.inputAlphabet.invFun))
          (Turing.haltList M.tm ((g xs).map M.outputAlphabet.invFun)) :=
        Trace.of_iterate hm.evals_in_steps
      have hstk : ((Turing.haltList M.tm ((g xs).map M.outputAlphabet.invFun)).stk M.tm.k₁).length ≤
          ((Turing.initList M.tm (xs.map M.inputAlphabet.invFun)).stk M.tm.k₁).length +
            hm.steps * G :=
        trace_stk_length M.tm htr
      have hinit_len :
          ((Turing.initList M.tm (xs.map M.inputAlphabet.invFun)).stk M.tm.k₁).length ≤
            xs.length := by
        have h := initList_stk_length M.tm (xs.map M.inputAlphabet.invFun) M.tm.k₁
        simpa using h
      have hhalt_len :
          ((Turing.haltList M.tm ((g xs).map M.outputAlphabet.invFun)).stk M.tm.k₁).length =
            (g xs).length := by
        simp [Turing.haltList]
      have hglen : (g xs).length ≤ xs.length + M.time.eval xs.length * G := by
        have h1 : hm.steps * G ≤ M.time.eval xs.length * G :=
          Nat.mul_le_mul_right G hm.steps_le_m
        omega
      have hread := tRead_run M xs tail []
      simp only [List.append_nil] at hread
      have hload := tLoad_run M tail xs.reverse []
      simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at hload
      have hupd_nil : Function.update (fun k : M.tm.K => ([] : List (M.tm.Γ k))) M.tm.k₀ [] =
          fun k : M.tm.K => ([] : List (M.tm.Γ k)) := by
        funext k
        by_cases hk : k = M.tm.k₀
        · subst hk; simp [Function.update]
        · simp [Function.update, hk]
      rw [hupd_nil] at hload
      have hinit_eq :
          (⟨some (.inl M.tm.main), (M.tm.initialState, none),
            tStore (Function.update (fun _ => []) M.tm.k₀ (xs.map M.inputAlphabet.invFun)) tail []⟩ :
            Turing.TM2.Cfg (@Sum.elim M.tm.K Bool Type M.tm.Γ (fun _ => Bool)) (M.tm.Λ ⊕ Fin 4)
              (M.tm.σ × Option Bool)) =
          tEmbedCfg M.tm tail (Turing.initList M.tm (xs.map M.inputAlphabet.invFun)) := by
        simp only [tEmbedCfg, Turing.initList, Option.elim_some]
        congr 1
        funext k
        rcases k with k | (_ | _)
        · simp only [tStore, Function.update]
          by_cases hk : k = M.tm.k₀
          · subst hk; simp
          · simp [hk]
        · rfl
        · rfl
      rw [hinit_eq] at hload
      have hbody := tBody_trace M tail htr
      have hhalt_eq :
          tEmbedCfg M.tm tail (Turing.haltList M.tm ((g xs).map M.outputAlphabet.invFun)) =
          ⟨some (.inr 2), (M.tm.initialState, none),
            tStore (Turing.haltList M.tm ((g xs).map M.outputAlphabet.invFun)).stk tail []⟩ := rfl
      rw [hhalt_eq] at hbody
      obtain ⟨s', hemit⟩ := tEmit_run M tail
        (Turing.haltList M.tm ((g xs).map M.outputAlphabet.invFun)).stk (g xs) []
        (by simp [Turing.haltList])
      simp only [List.append_nil] at hemit
      have hdrain := tDrain_run M s' tail (quote (g xs)).reverse
      simp only [List.length_reverse, quote_length, List.reverse_reverse] at hdrain
      have hfull := (((hread.trans hload).trans hbody).trans hemit).trans hdrain
      let N := xs.length + 1 + (xs.length + 1) + hm.steps + ((g xs).length + 1) +
          (2 * (g xs).length + 1 + 1)
      have hN_pos : 1 ≤ N := by dsimp [N]; omega
      refine ⟨N - 1, ?_,
        ⟨⟨none, (M.tm.initialState, none), tStore s' (quote (g xs) ++ tail) []⟩, ?_, rfl, ?_⟩⟩
      · have hmlen : xs.length ≤ (quote xs ++ tail).length := by
          simp only [List.length_append, quote_length]; omega
        have htime_mono : M.time.eval xs.length ≤ M.time.eval (quote xs ++ tail).length :=
          polynomial_eval_mono M.time hmlen
        have hN_le : N ≤ Q.eval (quote xs ++ tail).length := by
          simp only [N, Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, Polynomial.eval_ofNat]
          have hsteps := hm.steps_le_m.trans htime_mono
          have hg2 : (g xs).length ≤ (quote xs ++ tail).length + M.time.eval (quote xs ++ tail).length * G :=
            hglen.trans (Nat.add_le_add hmlen (Nat.mul_le_mul_right G htime_mono))
          nlinarith
        exact (Nat.sub_le N 1).trans (hN_le.trans (hQ _))
      · rw [Nat.sub_add_cancel hN_pos]
        dsimp only
        convert hfull.iterate_eq using 3
        congr 1
        funext k
        rcases k with k | (_ | _)
        · simp [Function.update, tStore]
        · simp only [Function.update, tStore, ↓reduceDIte]
          change List.map (⇑(Equiv.refl Bool).symm) (quote xs ++ tail) = quote xs ++ tail
          induction (quote xs ++ tail) with
          | nil => rfl
          | cons b l ih => exact congrArg (b :: ·) ih
        · simp [Function.update, tStore]
      · dsimp only
        change tStore s' (quote (g xs) ++ tail) [] (.inr false) =
          List.map (⇑(Equiv.refl Bool).symm) (quote (g xs) ++ tail)
        have hmap_refl : ∀ l : List Bool,
            l = List.map (⇑(Equiv.refl Bool).symm) l := fun l => by
          induction l with
          | nil => rfl
          | cons b l ih => exact congrArg (b :: ·) ih
        exact hmap_refl (quote (g xs) ++ tail))
  obtain ⟨u, hu, hu_eq⟩ := hmain
  exact ⟨u, hu, fun a b => hu_eq (a, b)⟩

lemma tm2_thread {g : Str → Str}
    (hg : Nonempty (Turing.TM2ComputableInPolyTime (id : Str → Str) (id : Str → Str) g)) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodePair (id : Str → Str) (id : Str → Str))
      (encodePair (id : Str → Str) (id : Str → Str))
      (fun p : Str × Str => (g p.1, p.2))) := by
  obtain ⟨u, ⟨mu⟩, hu_eq⟩ := thread_polytime hg
  exact ⟨{
    tm := mu.tm
    inputAlphabet := mu.inputAlphabet
    outputAlphabet := mu.outputAlphabet
    time := mu.time
    outputsFun := fun p => by
      have h := mu.outputsFun (encodePair id id p)
      simpa only [id_eq, encodePair, hu_eq p.1 p.2] using h
  }⟩

lemma polyTimeComputable_fanout {g₁ g₂ : Str → Str}
    (h₁ : PolyTimeComputable g₁) (h₂ : PolyTimeComputable g₂) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (id : Str → Str) (encodePair (id : Str → Str) (id : Str → Str))
      (fun x : Str => (g₁ x, g₂ x))) := by
  obtain ⟨m1⟩ := tm2_thread h₁
  obtain ⟨m2⟩ := tm2_thread h₂
  obtain ⟨mc1⟩ := Turing.TM2ComputableInPolyTime.comp_of_polytime
    (PolyProgram.duplicate id).stock m1
  obtain ⟨mc2⟩ := Turing.TM2ComputableInPolyTime.comp_of_polytime
    mc1 (PolyProgram.exchange id id).stock
  obtain ⟨mc3⟩ := Turing.TM2ComputableInPolyTime.comp_of_polytime mc2 m2
  obtain ⟨mc4⟩ := Turing.TM2ComputableInPolyTime.comp_of_polytime
    mc3 (PolyProgram.exchange id id).stock
  exact ⟨{
    tm := mc4.tm
    inputAlphabet := mc4.inputAlphabet
    outputAlphabet := mc4.outputAlphabet
    time := mc4.time
    outputsFun := fun x => by
      have h := mc4.outputsFun x
      simpa [Function.comp_apply, Prod.swap] using h
  }⟩

/-! ### Part 2: Pure PolyPrograms for extracting `D.encData`, extracting `ones`, and right-shifting `encLayer` -/

def dropTrueT : Transducer where
  Q := Bool
  initial := false
  next q b := (q || !b, if q || !b then [b] else [])
  finish _ := []

lemma dropTrueT_true (xs : List Bool) : dropTrueT.run true xs = xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
      change [b] ++ dropTrueT.run true xs = b :: xs
      rw [ih]; rfl

lemma dropTrueT_run (xs : List Bool) : dropTrueT.run false xs = xs.dropWhile id := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
      cases b
      · change [false] ++ dropTrueT.run true xs = (false :: xs).dropWhile id
        rw [dropTrueT_true]
        simp
      · change [] ++ dropTrueT.run false xs = (true :: xs).dropWhile id
        rw [ih]
        simp

def extractData (xs : Str) : Str :=
  (xs.reverse.tail.dropWhile id).reverse

noncomputable def extractDataProgram : PolyProgram id id extractData :=
  let dp : PolyProgram id id (List.dropWhile id) :=
    dropTrueT.program.of_word (eb := id) (f := List.dropWhile id) dropTrueT_run
  ((PolyProgram.reverse.comp PolyProgram.tail).comp dp).comp PolyProgram.reverse

lemma encBin_getLast (m : ℕ) : ∃ p, LocalHamiltonian.encBin m = p ++ [false] := by
  refine ⟨(Nat.bits m).flatMap (fun β => [true, β]) ++ [false], ?_⟩
  simp [LocalHamiltonian.encBin, List.append_assoc]

lemma dropWhile_replicate_true (k : ℕ) (ys : List Bool) :
    (List.replicate k true ++ false :: ys).dropWhile id = false :: ys := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

lemma encData_ends_false (D : FieldData) : ∃ p, D.encData = p ++ [false] := by
  obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero D.hr.ne'
  let f := fun j => (List.range D.r).flatMap fun l =>
    LocalHamiltonian.encBin (D.digit ((AdjoinRoot.modByMonicHom D.F_monic D.h).coeff j) l)
  have hrange2 : List.range 2 = [0, 1] := by decide
  have hrangeR : List.range D.r = List.range r' ++ [r'] := by
    rw [hr', List.range_succ]
  obtain ⟨p0, hp0⟩ := encBin_getLast (D.digit ((AdjoinRoot.modByMonicHom D.F_monic D.h).coeff 1) r')
  have hlast : f 1 = ((List.range r').flatMap fun l =>
      LocalHamiltonian.encBin (D.digit ((AdjoinRoot.modByMonicHom D.F_monic D.h).coeff 1) l)) ++ p0 ++ [false] := by
    dsimp [f]
    rw [hrangeR, List.flatMap_append, List.flatMap_singleton, hp0, List.append_assoc]
  refine ⟨LocalHamiltonian.encBin D.p ++ LocalHamiltonian.encBin D.r ++
      ((List.range (D.r + 1)).flatMap fun j => LocalHamiltonian.encBin (D.f.coeff j).val) ++
      ((List.range 3).flatMap fun j =>
        (List.range D.r).flatMap fun l => LocalHamiltonian.encBin (D.digit (D.F.coeff j) l)) ++
      f 0 ++ ((List.range r').flatMap fun l =>
        LocalHamiltonian.encBin (D.digit ((AdjoinRoot.modByMonicHom D.F_monic D.h).coeff 1) l)) ++ p0, ?_⟩
  change LocalHamiltonian.encBin D.p ++ LocalHamiltonian.encBin D.r ++
      ((List.range (D.r + 1)).flatMap fun j => LocalHamiltonian.encBin (D.f.coeff j).val) ++
      ((List.range 3).flatMap fun j =>
        (List.range D.r).flatMap fun l => LocalHamiltonian.encBin (D.digit (D.F.coeff j) l)) ++
      ((List.range 2).flatMap f) = _
  rw [hrange2, List.flatMap_cons, List.flatMap_singleton, hlast]
  simp only [List.append_assoc]

lemma extractData_encData (D : FieldData) (k : ℕ) :
    extractData (D.encData ++ encNat k) = D.encData := by
  obtain ⟨p, hp⟩ := encData_ends_false D
  rw [hp]
  simp only [extractData, encNat, List.append_assoc, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.reverse_replicate, List.cons_append, List.tail_cons]
  rw [dropWhile_replicate_true k p.reverse]
  simp

open OAI.MetricKMedian.Binary.Automatic
lemma pairPost {f g : Str → Str} (hf : PolyTimeComputable f) (hg : PolyTimeComputable g)
    {t : Str × Str → Str} (ht : Poly t) : PolyTimeComputable (fun x => t (f x,g x)) := by
  obtain ⟨m⟩ := polyTimeComputable_fanout hf hg
  let px := (PolyProgram.fst (id : Str → Str) (id : Str → Str)).comp BooleanLists.packProgram
  let py := (PolyProgram.snd (id : Str → Str) (id : Str → Str)).comp BooleanLists.packProgram
  let both := px.fanout py
  let p := (both.comp ht.program).comp BooleanLists.unpackProgram
  exact Turing.TM2ComputableInPolyTime.comp_of_polytime m p.stock
lemma onData {f : Str → Str} (hf : PolyTimeComputable f) : PolyTimeComputable (f ∘ extractData) := by
  obtain ⟨m⟩ := hf
  exact Turing.TM2ComputableInPolyTime.comp_of_polytime extractDataProgram.stock m

end IntervalPTGlue

namespace GR

open GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity FA

section Compare
open QAlgorithms.LocalHamiltonian OAI.MetricKMedian.Binary
open Automatic

/-! ### Single gates and small list facts -/

lemma evalOp_cnot (c t : ℕ) (s : ℕ → Bool) (k : ℕ) :
    evalOp (opCnot c t) s k = if k = t then xor (s t) (s c) else s k := by
  simp only [evalOp, opCnot, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, Function.update_apply]

lemma evalOp_x (i : ℕ) (s : ℕ → Bool) (k : ℕ) :
    evalOp (opX i) s k = if k = i then !s i else s k := by
  simp only [evalOp, opX, ↓reduceIte, Function.update_apply]

lemma cnot_valid {W c t : ℕ} (hc : c < W) (ht : t < W) (hne : c ≠ t) : ValidOp W (opCnot c t) :=
  Or.inr (Or.inl ⟨rfl, hc, ht, hne⟩)

lemma cnot_wires {P : ℕ → Prop} {c t : ℕ} (hc : P c) (ht : P t) : opAllWires P (opCnot c t) :=
  Or.inr (Or.inl ⟨rfl, hc, ht⟩)

lemma valid_append {W : ℕ} {l1 l2 : List Op} (h1 : ∀ op ∈ l1, ValidOp W op)
    (h2 : ∀ op ∈ l2, ValidOp W op) : ∀ op ∈ l1 ++ l2, ValidOp W op :=
  fun op hop => (List.mem_append.mp hop).elim (h1 op) (h2 op)

lemma valid_reverse {W : ℕ} {l : List Op} (h : ∀ op ∈ l, ValidOp W op) :
    ∀ op ∈ l.reverse, ValidOp W op :=
  fun op hop => h op (List.mem_reverse.mp hop)

lemma valid_cons {W : ℕ} {a : Op} {l : List Op} (ha : ValidOp W a)
    (h : ∀ op ∈ l, ValidOp W op) : ∀ op ∈ a :: l, ValidOp W op := by
  intro op hop
  rcases List.mem_cons.mp hop with rfl | hop
  · exact ha
  · exact h op hop

lemma valid_nil {W : ℕ} : ∀ op ∈ ([] : List Op), ValidOp W op :=
  fun _ hop => absurd hop List.not_mem_nil

lemma wires_append {P : ℕ → Prop} {l1 l2 : List Op} (h1 : ∀ op ∈ l1, opAllWires P op)
    (h2 : ∀ op ∈ l2, opAllWires P op) : ∀ op ∈ l1 ++ l2, opAllWires P op :=
  fun op hop => (List.mem_append.mp hop).elim (h1 op) (h2 op)

lemma wires_reverse {P : ℕ → Prop} {l : List Op} (h : ∀ op ∈ l, opAllWires P op) :
    ∀ op ∈ l.reverse, opAllWires P op :=
  fun op hop => h op (List.mem_reverse.mp hop)

lemma wires_cons {P : ℕ → Prop} {a : Op} {l : List Op} (ha : opAllWires P a)
    (h : ∀ op ∈ l, opAllWires P op) : ∀ op ∈ a :: l, opAllWires P op := by
  intro op hop
  rcases List.mem_cons.mp hop with rfl | hop
  · exact ha
  · exact h op hop

lemma wires_nil {P : ℕ → Prop} : ∀ op ∈ ([] : List Op), opAllWires P op :=
  fun _ hop => absurd hop List.not_mem_nil

lemma cnotCopyOps_length {N src dst len : ℕ} (hN : len ≤ N) :
    (cnotCopyOps (List.range N) src dst len).length = len := by
  simp [cnotCopyOps, rangeFuel_eq_range hN]

/-! ### Comparison of two registers

Scratch layout at `scr`: a copy of `y` (complemented), the sum `x + ¬y + 1`, and `len + 1`
carry wires; the last carry is `[y ≤ x]`. -/

def cmpComp (fuel : List ℕ) (xOff yOff scr len : ℕ) : List Op :=
  cnotCopyOps fuel yOff scr len ++ flipRangeOps fuel scr len ++ [opX (scr + 2 * len)] ++
  rippleAddOps fuel xOff scr (scr + len) (scr + 2 * len) len

lemma cmpComp_valid {W N xOff yOff scr len : ℕ} (hN : len ≤ N)
    (hx : xOff + len ≤ W) (hy : yOff + len ≤ W) (hscr : scr + 3 * len + 1 ≤ W)
    (hxs : xOff + len ≤ scr ∨ scr + 3 * len + 1 ≤ xOff)
    (hys : yOff + len ≤ scr ∨ scr + 3 * len + 1 ≤ yOff) :
    ∀ op ∈ cmpComp (List.range N) xOff yOff scr len, ValidOp W op := by
  intro op hop
  simp only [cmpComp, List.mem_append, List.mem_singleton] at hop
  rcases hop with ((h1 | h2) | rfl) | h4
  · exact cnotCopyOps_valid hN hy (by omega) (by omega) op h1
  · exact flipRangeOps_valid hN (by omega) op h2
  · exact Or.inl ⟨rfl, (by omega : scr + 2 * len < W)⟩
  · exact rippleAddOps_valid hN hx (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) op h4

lemma cmpComp_wires {P : ℕ → Prop} {N xOff yOff scr len : ℕ} (hN : len ≤ N)
    (hx : ∀ i < len, P (xOff + i)) (hy : ∀ i < len, P (yOff + i))
    (hscr : ∀ j < 3 * len + 1, P (scr + j)) :
    ∀ op ∈ cmpComp (List.range N) xOff yOff scr len, opAllWires P op := by
  intro op hop
  simp only [cmpComp, List.mem_append, List.mem_singleton] at hop
  rcases hop with ((h1 | h2) | rfl) | h4
  · exact cnotCopyOps_wires hN (fun i hi => ⟨hy i hi, hscr i (by omega)⟩) op h1
  · exact flipRangeOps_wires hN (fun i hi => hscr i (by omega)) op h2
  · exact Or.inl ⟨rfl, hscr (2 * len) (by omega)⟩
  · exact rippleAddOps_wires hN (fun i hi => ⟨hx i hi, hscr i (by omega),
      by rw [show scr + len + i = scr + (len + i) by omega]; exact hscr (len + i) (by omega),
      by rw [show scr + 2 * len + i = scr + (2 * len + i) by omega]
         exact hscr (2 * len + i) (by omega),
      by rw [show scr + 2 * len + i + 1 = scr + (2 * len + i + 1) by omega]
         exact hscr (2 * len + i + 1) (by omega)⟩) op h4

lemma cmpComp_length {N xOff yOff scr len : ℕ} (hN : len ≤ N) :
    (cmpComp (List.range N) xOff yOff scr len).length = 7 * len + 1 := by
  simp [cmpComp, cnotCopyOps, flipRangeOps, rippleAddOps, rangeFuel_eq_range hN,
    List.length_flatMap]
  omega

lemma cmpComp_eval {N xOff yOff scr len : ℕ} (hN : len ≤ N) (hlen : 1 ≤ len)
    (hxs : xOff + len ≤ scr ∨ scr + 3 * len + 1 ≤ xOff)
    (hys : yOff + len ≤ scr ∨ scr + 3 * len + 1 ≤ yOff)
    (x y : ℕ) (hx : x < 2 ^ len) (hy : y < 2 ^ len) (s : ℕ → Bool)
    (hx_val : ∀ i < len, s (xOff + i) = x.testBit i)
    (hy_val : ∀ i < len, s (yOff + i) = y.testBit i)
    (hscr : ∀ j < 3 * len + 1, s (scr + j) = false) :
    (∀ k, ¬ (scr ≤ k ∧ k < scr + 3 * len + 1) →
      evalOps (cmpComp (List.range N) xOff yOff scr len) s k = s k) ∧
    (∀ i < len, evalOps (cmpComp (List.range N) xOff yOff scr len) s (scr + len + i) =
      (x + (2 ^ len - 1 - y) + 1).testBit i) ∧
    evalOps (cmpComp (List.range N) xOff yOff scr len) s (scr + 3 * len) = decide (y ≤ x) := by
  obtain ⟨s1, hs1d⟩ : ∃ s1, evalOps (cnotCopyOps (List.range N) yOff scr len) s = s1 := ⟨_, rfl⟩
  have hs1 : ∀ k, s1 k =
      if scr ≤ k ∧ k < scr + len then xor (s k) (s (yOff + (k - scr))) else s k := by
    rw [← hs1d]; exact cnotCopyOps_eval hN (by omega) s
  obtain ⟨s2, hs2d⟩ : ∃ s2, evalOps (flipRangeOps (List.range N) scr len) s1 = s2 := ⟨_, rfl⟩
  have hs2 : ∀ k, s2 k = if scr ≤ k ∧ k < scr + len then !s1 k else s1 k := by
    rw [← hs2d]; exact flipRangeOps_eval hN s1
  obtain ⟨s3, hs3d⟩ : ∃ s3, evalOp (opX (scr + 2 * len)) s2 = s3 := ⟨_, rfl⟩
  have hs3 : ∀ k, s3 k = if k = scr + 2 * len then !s2 (scr + 2 * len) else s2 k := by
    intro k; rw [← hs3d]; exact evalOp_x _ _ _
  have hs3out : ∀ k, ¬ (scr ≤ k ∧ k < scr + 3 * len + 1) → s3 k = s k := fun k hk => by
    rw [hs3, if_neg (by omega), hs2, if_neg (by omega), hs1, if_neg (by omega)]
  have hs3x : ∀ i < len, s3 (xOff + i) = x.testBit i := fun i hi => by
    rw [hs3out _ (by omega)]; exact hx_val i hi
  have hs3y : ∀ i < len, s3 (scr + i) = (2 ^ len - 1 - y).testBit i := fun i hi => by
    rw [hs3, if_neg (by omega), hs2, if_pos (by omega), hs1, if_pos (by omega),
      hscr i (by omega), Bool.false_xor, show scr + i - scr = i by omega, hy_val i hi,
      testBit_two_pow_sub_one_sub len y i hy hi]
  have hs3d0 : ∀ i < len, s3 (scr + len + i) = false := fun i hi => by
    rw [hs3, if_neg (by omega), hs2, if_neg (by omega), hs1, if_neg (by omega)]
    have := hscr (len + i) (by omega)
    rwa [← Nat.add_assoc] at this
  have hs3c : s3 (scr + 2 * len) = true ∧ ∀ i < len, s3 (scr + 2 * len + i + 1) = false := by
    refine ⟨?_, fun i hi => ?_⟩
    · rw [hs3, if_pos rfl, hs2, if_neg (by omega), hs1, if_neg (by omega),
        hscr (2 * len) (by omega)]
      rfl
    · rw [hs3, if_neg (by omega), hs2, if_neg (by omega), hs1, if_neg (by omega)]
      have := hscr (2 * len + i + 1) (by omega)
      simpa [Nat.add_assoc] using this
  have hrip := rippleAddOps_eval (a := xOff) (b := scr) (d := scr + len) (c := scr + 2 * len)
    hN (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    x (2 ^ len - 1 - y) true s3 hs3x hs3y hs3d0 hs3c
  have hall : ∀ k, evalOps (cmpComp (List.range N) xOff yOff scr len) s k =
      evalOps (rippleAddOps (List.range N) xOff scr (scr + len) (scr + 2 * len) len) s3 k := by
    intro k
    rw [cmpComp, evalOps_append, evalOps_append, evalOps_append, hs1d, hs2d, evalOps_cons,
      evalOps_nil, hs3d]
  refine ⟨fun k hk => ?_, fun i hi => ?_, ?_⟩
  · rw [hall, hrip, if_neg (by omega), if_neg (by omega)]
    exact hs3out k hk
  · rw [hall, hrip, if_pos (by omega), show scr + len + i - (scr + len) = i by omega]
    rfl
  · have hpow : 0 < 2 ^ len := Nat.two_pow_pos len
    rw [hall, hrip, if_neg (by omega), if_pos (by omega),
      show scr + 3 * len - (scr + 2 * len) = len by omega,
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (by omega : 2 ^ len - 1 - y < 2 ^ len)]
    by_cases hle : y ≤ x
    · rw [decide_eq_true hle, decide_eq_true]
      simp only [Bool.toNat_true]; omega
    · rw [decide_eq_false hle, decide_eq_false]
      simp only [Bool.toNat_true]; omega

/-- Add the bit `[y ≤ x]` onto the wire `dst`. -/
def geOps (fuel : List ℕ) (xOff yOff dst scr len : ℕ) : List Op :=
  cmpComp fuel xOff yOff scr len ++ [opCnot (scr + 3 * len) dst] ++
  (cmpComp fuel xOff yOff scr len).reverse

lemma geOps_valid {W N xOff yOff dst scr len : ℕ} (hN : len ≤ N)
    (hx : xOff + len ≤ W) (hy : yOff + len ≤ W) (hscr : scr + 3 * len + 1 ≤ W) (hd : dst < W)
    (hxs : xOff + len ≤ scr ∨ scr + 3 * len + 1 ≤ xOff)
    (hys : yOff + len ≤ scr ∨ scr + 3 * len + 1 ≤ yOff)
    (hds : dst < scr ∨ scr + 3 * len + 1 ≤ dst) :
    ∀ op ∈ geOps (List.range N) xOff yOff dst scr len, ValidOp W op := by
  have hc := cmpComp_valid hN hx hy hscr hxs hys
  unfold geOps
  exact valid_append (valid_append hc
    (valid_cons (cnot_valid (by omega) hd (by omega)) valid_nil)) (valid_reverse hc)

lemma geOps_wires {P : ℕ → Prop} {N xOff yOff dst scr len : ℕ} (hN : len ≤ N)
    (hx : ∀ i < len, P (xOff + i)) (hy : ∀ i < len, P (yOff + i))
    (hscr : ∀ j < 3 * len + 1, P (scr + j)) (hd : P dst) :
    ∀ op ∈ geOps (List.range N) xOff yOff dst scr len, opAllWires P op := by
  have hc := cmpComp_wires hN hx hy hscr
  unfold geOps
  exact wires_append (wires_append hc
    (wires_cons (cnot_wires (hscr (3 * len) (by omega)) hd) wires_nil)) (wires_reverse hc)

lemma geOps_length {N xOff yOff dst scr len : ℕ} (hN : len ≤ N) :
    (geOps (List.range N) xOff yOff dst scr len).length = 14 * len + 3 := by
  simp only [geOps, List.length_append, List.length_reverse, List.length_cons, List.length_nil,
    cmpComp_length hN]
  omega

lemma geOps_eval {W N xOff yOff dst scr len : ℕ} (hN : len ≤ N) (hlen : 1 ≤ len)
    (hxW : xOff + len ≤ W) (hyW : yOff + len ≤ W) (hsW : scr + 3 * len + 1 ≤ W)
    (hxs : xOff + len ≤ scr ∨ scr + 3 * len + 1 ≤ xOff)
    (hys : yOff + len ≤ scr ∨ scr + 3 * len + 1 ≤ yOff)
    (hdx : dst < xOff ∨ xOff + len ≤ dst) (hdy : dst < yOff ∨ yOff + len ≤ dst)
    (hds : dst < scr ∨ scr + 3 * len + 1 ≤ dst)
    (x y : ℕ) (hx : x < 2 ^ len) (hy : y < 2 ^ len) (s : ℕ → Bool)
    (hx_val : ∀ i < len, s (xOff + i) = x.testBit i)
    (hy_val : ∀ i < len, s (yOff + i) = y.testBit i)
    (hscr : ∀ j < 3 * len + 1, s (scr + j) = false) :
    (∀ k, k ≠ dst → evalOps (geOps (List.range N) xOff yOff dst scr len) s k = s k) ∧
    evalOps (geOps (List.range N) xOff yOff dst scr len) s dst =
      xor (s dst) (decide (y ≤ x)) := by
  have hc := cmpComp_eval hN hlen hxs hys x y hx hy s hx_val hy_val hscr
  have hb := evalOps_bennett_at (W := W) (fun k => k = dst)
    (cmpComp (List.range N) xOff yOff scr len) [opCnot (scr + 3 * len) dst] s
    (cmpComp_valid hN hxW hyW hsW hxs hys)
    (cmpComp_wires (P := fun k => ¬ k = dst) hN
      (fun i hi => (by omega : ¬ xOff + i = dst))
      (fun i hi => (by omega : ¬ yOff + i = dst))
      (fun j hj => (by omega : ¬ scr + j = dst)))
    (fun k hk => by rw [evalOps_cons, evalOps_nil, evalOp_cnot, if_neg hk])
  unfold geOps
  refine ⟨fun k hk => hb.1 k hk, ?_⟩
  rw [hb.2 dst rfl, evalOps_cons, evalOps_nil, evalOp_cnot, if_pos rfl, hc.2.2,
    hc.1 dst (by omega)]

/-- Add `if y ≤ x then x − y else x` onto the register `dst`. -/
def csubOps (fuel : List ℕ) (xOff yOff dst scr len : ℕ) : List Op :=
  cmpComp fuel xOff yOff scr len ++
  (ctrlCopyOps fuel (scr + 3 * len) (scr + len) dst len ++
    ctrlCopyInvOps fuel (scr + 3 * len) xOff dst len) ++
  (cmpComp fuel xOff yOff scr len).reverse

lemma csubOps_valid {W N xOff yOff dst scr len : ℕ} (hN : len ≤ N)
    (hx : xOff + len ≤ W) (hy : yOff + len ≤ W) (hscr : scr + 3 * len + 1 ≤ W)
    (hd : dst + len ≤ W)
    (hxs : xOff + len ≤ scr ∨ scr + 3 * len + 1 ≤ xOff)
    (hys : yOff + len ≤ scr ∨ scr + 3 * len + 1 ≤ yOff)
    (hdx : dst + len ≤ xOff ∨ xOff + len ≤ dst)
    (hds : dst + len ≤ scr ∨ scr + 3 * len + 1 ≤ dst) :
    ∀ op ∈ csubOps (List.range N) xOff yOff dst scr len, ValidOp W op := by
  have hc := cmpComp_valid hN hx hy hscr hxs hys
  unfold csubOps
  exact valid_append (valid_append hc (valid_append
    (ctrlCopyOps_valid hN (by omega) (by omega) hd (by omega) (by omega) (by omega))
    (ctrlCopyInvOps_valid hN (by omega) hx hd (by omega) (by omega) (by omega))))
    (valid_reverse hc)

lemma csubOps_wires {P : ℕ → Prop} {N xOff yOff dst scr len : ℕ} (hN : len ≤ N)
    (hx : ∀ i < len, P (xOff + i)) (hy : ∀ i < len, P (yOff + i))
    (hscr : ∀ j < 3 * len + 1, P (scr + j)) (hd : ∀ i < len, P (dst + i)) :
    ∀ op ∈ csubOps (List.range N) xOff yOff dst scr len, opAllWires P op := by
  have hc := cmpComp_wires hN hx hy hscr
  unfold csubOps
  exact wires_append (wires_append hc (wires_append
    (ctrlCopyOps_wires hN (hscr (3 * len) (by omega)) (fun i hi =>
      ⟨by rw [show scr + len + i = scr + (len + i) by omega]; exact hscr (len + i) (by omega),
        hd i hi⟩))
    (ctrlCopyInvOps_wires hN (hscr (3 * len) (by omega)) (fun i hi => ⟨hx i hi, hd i hi⟩))))
    (wires_reverse hc)

lemma csubOps_length {N xOff yOff dst scr len : ℕ} (hN : len ≤ N) :
    (csubOps (List.range N) xOff yOff dst scr len).length = 16 * len + 4 := by
  simp only [csubOps, ctrlCopyInvOps, ctrlCopyOps, List.length_append, List.length_reverse,
    List.length_cons, List.length_nil, List.length_map, rangeFuel_eq_range hN,
    List.length_range, cmpComp_length hN]
  omega

lemma csubOps_eval {W N xOff yOff dst scr len : ℕ} (hN : len ≤ N) (hlen : 1 ≤ len)
    (hxW : xOff + len ≤ W) (hyW : yOff + len ≤ W) (hsW : scr + 3 * len + 1 ≤ W)
    (hxs : xOff + len ≤ scr ∨ scr + 3 * len + 1 ≤ xOff)
    (hys : yOff + len ≤ scr ∨ scr + 3 * len + 1 ≤ yOff)
    (hdx : dst + len ≤ xOff ∨ xOff + len ≤ dst) (hdy : dst + len ≤ yOff ∨ yOff + len ≤ dst)
    (hds : dst + len ≤ scr ∨ scr + 3 * len + 1 ≤ dst)
    (x y : ℕ) (hx : x < 2 ^ len) (hy : y < 2 ^ len) (s : ℕ → Bool)
    (hx_val : ∀ i < len, s (xOff + i) = x.testBit i)
    (hy_val : ∀ i < len, s (yOff + i) = y.testBit i)
    (hscr : ∀ j < 3 * len + 1, s (scr + j) = false) :
    (∀ k, ¬ (dst ≤ k ∧ k < dst + len) →
      evalOps (csubOps (List.range N) xOff yOff dst scr len) s k = s k) ∧
    (∀ k, dst ≤ k ∧ k < dst + len →
      evalOps (csubOps (List.range N) xOff yOff dst scr len) s k =
        xor (s k) ((if y ≤ x then x - y else x).testBit (k - dst))) := by
  have hc := cmpComp_eval hN hlen hxs hys x y hx hy s hx_val hy_val hscr
  obtain ⟨s', hs'd⟩ : ∃ s', evalOps (cmpComp (List.range N) xOff yOff scr len) s = s' :=
    ⟨_, rfl⟩
  rw [hs'd] at hc
  have hcopy : ∀ k, evalOps (ctrlCopyOps (List.range N) (scr + 3 * len) (scr + len) dst len ++
      ctrlCopyInvOps (List.range N) (scr + 3 * len) xOff dst len) s' k =
      if dst ≤ k ∧ k < dst + len then
        xor (xor (s' k) (s' (scr + 3 * len) && s' (scr + len + (k - dst))))
          (!(s' (scr + 3 * len)) && s' (xOff + (k - dst)))
      else s' k := by
    intro k
    have h1 := ctrlCopyOps_eval (ctrl := scr + 3 * len) (src := scr + len) (dst := dst)
      (len := len) hN (by omega) (by omega) (by omega) s'
    rw [evalOps_append, ctrlCopyInvOps_eval hN (by omega) (by omega) (by omega) _ k]
    by_cases hk : dst ≤ k ∧ k < dst + len
    · rw [if_pos hk, if_pos hk, h1 k, if_pos hk, h1 (scr + 3 * len),
        if_neg (by omega), h1 (xOff + (k - dst)), if_neg (by omega)]
    · rw [if_neg hk, if_neg hk, h1 k, if_neg hk]
  have hb := evalOps_bennett_at (W := W) (fun k => dst ≤ k ∧ k < dst + len)
    (cmpComp (List.range N) xOff yOff scr len)
    (ctrlCopyOps (List.range N) (scr + 3 * len) (scr + len) dst len ++
      ctrlCopyInvOps (List.range N) (scr + 3 * len) xOff dst len) s
    (cmpComp_valid hN hxW hyW hsW hxs hys)
    (cmpComp_wires (P := fun k => ¬ (dst ≤ k ∧ k < dst + len)) hN
      (fun i hi => (by omega : ¬ (dst ≤ xOff + i ∧ xOff + i < dst + len)))
      (fun i hi => (by omega : ¬ (dst ≤ yOff + i ∧ yOff + i < dst + len)))
      (fun j hj => (by omega : ¬ (dst ≤ scr + j ∧ scr + j < dst + len))))
    (fun k hk => by rw [hs'd, hcopy, if_neg hk])
  unfold csubOps
  refine ⟨fun k hk => hb.1 k hk, fun k hk => ?_⟩
  have hpow : 0 < 2 ^ len := Nat.two_pow_pos len
  rw [hb.2 k hk, hs'd, hcopy, if_pos hk, hc.2.2, hc.2.1 (k - dst) (by omega),
    hc.1 k (by omega), hc.1 (xOff + (k - dst)) (by omega), hx_val (k - dst) (by omega)]
  by_cases hle : y ≤ x
  · rw [if_pos hle, decide_eq_true hle,
      show x + (2 ^ len - 1 - y) + 1 = 2 ^ len + (x - y) by omega,
      testBit_two_pow_add (x - y) len (k - dst) (by omega)]
    simp
  · rw [if_neg hle, decide_eq_false hle]
    simp

/-! ### Printers -/

lemma poly_cmpComp_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ}
    {xOff yOff scr len : α → ℕ} (hf : Automatic.Poly fuel) (hx : Automatic.Poly xOff)
    (hy : Automatic.Poly yOff) (hs : Automatic.Poly scr) (hl : Automatic.Poly len) :
    Automatic.Poly (fun a => cmpComp (fuel a) (xOff a) (yOff a) (scr a) (len a)) := by
  have c2l := poly_natAdd_comp hs (poly_natMul_comp (Automatic.Poly.const 2) hl)
  unfold cmpComp
  exact poly_append_comp (poly_append_comp (poly_append_comp
    (poly_cnotCopyOps_comp hf hy hs hl) (poly_flipRangeOps_comp hf hs hl))
    (poly_cons_comp (poly_opX_comp c2l) (Automatic.Poly.const ([] : List Op))))
    (poly_rippleAddOps_comp hf hx hs (poly_natAdd_comp hs hl) c2l hl)

lemma poly_geOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ}
    {xOff yOff dst scr len : α → ℕ} (hf : Automatic.Poly fuel) (hx : Automatic.Poly xOff)
    (hy : Automatic.Poly yOff) (hd : Automatic.Poly dst) (hs : Automatic.Poly scr)
    (hl : Automatic.Poly len) :
    Automatic.Poly (fun a => geOps (fuel a) (xOff a) (yOff a) (dst a) (scr a) (len a)) := by
  have hc := poly_cmpComp_comp hf hx hy hs hl
  have c3l := poly_natAdd_comp hs (poly_natMul_comp (Automatic.Poly.const 3) hl)
  unfold geOps
  exact poly_append_comp (poly_append_comp hc
    (poly_cons_comp (poly_opCnot_comp c3l hd) (Automatic.Poly.const ([] : List Op))))
    (poly_listReverse_comp hc)

lemma poly_csubOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ}
    {xOff yOff dst scr len : α → ℕ} (hf : Automatic.Poly fuel) (hx : Automatic.Poly xOff)
    (hy : Automatic.Poly yOff) (hd : Automatic.Poly dst) (hs : Automatic.Poly scr)
    (hl : Automatic.Poly len) :
    Automatic.Poly (fun a => csubOps (fuel a) (xOff a) (yOff a) (dst a) (scr a) (len a)) := by
  have hc := poly_cmpComp_comp hf hx hy hs hl
  have c3l := poly_natAdd_comp hs (poly_natMul_comp (Automatic.Poly.const 3) hl)
  unfold csubOps
  exact poly_append_comp (poly_append_comp hc (poly_append_comp
    (poly_ctrlCopyOps_comp hf c3l (poly_natAdd_comp hs hl) hd hl)
    (poly_ctrlCopyInvOps_comp hf c3l hx hd hl))) (poly_listReverse_comp hc)

end Compare

end GR

namespace GR

open GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity FA

section Machine
open QAlgorithms.LocalHamiltonian OAI.MetricKMedian.Binary
open Automatic

/-! ### A register machine in static single assignment form

Work register `i` occupies `2 L` wires at `regOff B L i`: `L` value wires and `L` zero wires.
Instruction `n` writes register `n`. An instruction is `(opcode, a, b, c)`:
`0` nothing, `1` the constant `N`, `2` input word `a`, `3` copy of `a`, `4` bitwise xor,
`5` sum mod `N`, `6` difference mod `N`, `7` the bit `[b 2^c ≤ a]`,
`8` `a − b 2^c` if that is nonnegative and `a` otherwise, `9` selection of `b` or `c` by the
lowest bit of `a`. -/

abbrev Ins := ℕ × ℕ × ℕ × ℕ

def regOff (B L i : ℕ) : ℕ := B + i * (2 * L)

lemma regOff_succ (B L i : ℕ) : regOff B L (i + 1) = regOff B L i + 2 * L := by
  unfold regOff; rw [Nat.add_mul]; omega

lemma regOff_lt (B L : ℕ) {a n : ℕ} (h : a < n) : regOff B L a + 2 * L ≤ regOff B L n := by
  have h1 : (a + 1) * (2 * L) ≤ n * (2 * L) := Nat.mul_le_mul_right _ h
  unfold regOff; rw [Nat.add_mul] at h1; omega

lemma regOff_ge (B L i : ℕ) : B ≤ regOff B L i := by unfold regOff; omega

def insOps (fuel : List ℕ) (W L B S Nm K n : ℕ) (ins : Ins) : List Op :=
  if ins.1 = 1 then initConstOps fuel (regOff B L n) Nm L
  else if ins.1 = 2 then cnotCopyOps fuel (ins.2.1 * W) (regOff B L n) W
  else if ins.1 = 3 then cnotCopyOps fuel (regOff B L ins.2.1) (regOff B L n) L
  else if ins.1 = 4 then cnotCopyOps fuel (regOff B L ins.2.1) (regOff B L n) L ++
    cnotCopyOps fuel (regOff B L ins.2.2.1) (regOff B L n) L
  else if ins.1 = 5 then
    modAddOps fuel (regOff B L ins.2.1) (regOff B L ins.2.2.1) (regOff B L n) S K L
  else if ins.1 = 6 then
    modSubOps fuel (regOff B L ins.2.1) (regOff B L ins.2.2.1) (regOff B L n) S Nm K L
  else if ins.1 = 7 then
    geOps fuel (regOff B L ins.2.1) (regOff B L ins.2.2.1 - ins.2.2.2) (regOff B L n) S (2 * L)
  else if ins.1 = 8 then
    csubOps fuel (regOff B L ins.2.1) (regOff B L ins.2.2.1 - ins.2.2.2) (regOff B L n) S
      (2 * L)
  else if ins.1 = 9 then
    muxCopyOps fuel (regOff B L ins.2.1) (regOff B L ins.2.2.1) (regOff B L ins.2.2.2)
      (regOff B L n) L
  else []

def insVal (Nm : ℕ) (inp : ℕ → ℕ) (vs : List ℕ) (ins : Ins) : ℕ :=
  if ins.1 = 1 then Nm
  else if ins.1 = 2 then inp ins.2.1
  else if ins.1 = 3 then vs[ins.2.1]?.getD 0
  else if ins.1 = 4 then vs[ins.2.1]?.getD 0 ^^^ vs[ins.2.2.1]?.getD 0
  else if ins.1 = 5 then (vs[ins.2.1]?.getD 0 + vs[ins.2.2.1]?.getD 0) % Nm
  else if ins.1 = 6 then (Nm + vs[ins.2.1]?.getD 0 - vs[ins.2.2.1]?.getD 0) % Nm
  else if ins.1 = 7 then
    (if vs[ins.2.2.1]?.getD 0 * 2 ^ ins.2.2.2 ≤ vs[ins.2.1]?.getD 0 then 1 else 0)
  else if ins.1 = 8 then
    (if vs[ins.2.2.1]?.getD 0 * 2 ^ ins.2.2.2 ≤ vs[ins.2.1]?.getD 0 then
      vs[ins.2.1]?.getD 0 - vs[ins.2.2.1]?.getD 0 * 2 ^ ins.2.2.2
    else vs[ins.2.1]?.getD 0)
  else if ins.1 = 9 then
    (if (vs[ins.2.1]?.getD 0).testBit 0 then vs[ins.2.2.1]?.getD 0
    else vs[ins.2.2.2]?.getD 0)
  else 0

/-- Syntactic side conditions of instruction number `n`. -/
def InsWF (L nin n : ℕ) (ins : Ins) : Prop :=
  if ins.1 = 2 then ins.2.1 < nin
  else if ins.1 = 3 then ins.2.1 < n
  else if ins.1 = 4 then ins.2.1 < n ∧ ins.2.2.1 < n
  else if ins.1 = 5 then ins.2.1 < n ∧ ins.2.2.1 < n ∧ ins.2.1 ≠ ins.2.2.1
  else if ins.1 = 6 then ins.2.1 < n ∧ ins.2.2.1 < n
  else if ins.1 = 7 then ins.2.1 < n ∧ ins.2.2.1 < n ∧ ins.2.2.2 ≤ L
  else if ins.1 = 8 then ins.2.1 < n ∧ ins.2.2.1 < n ∧ ins.2.2.2 ≤ L
  else if ins.1 = 9 then ins.2.1 < n ∧ ins.2.2.1 < n ∧ ins.2.2.2 < n ∧
    ins.2.1 ≠ ins.2.2.1 ∧ ins.2.1 ≠ ins.2.2.2
  else True

/-- The operands of the modular instructions are reduced. -/
def InsSafe (Nm : ℕ) (vs : List ℕ) (ins : Ins) : Prop :=
  if ins.1 = 5 ∨ ins.1 = 6 then vs[ins.2.1]?.getD 0 < Nm ∧ vs[ins.2.2.1]?.getD 0 < Nm
  else True

/-- The side conditions under which instruction `ins` may be run on the values `vs`. -/
def InsOk (Nm L nin : ℕ) (vs : List ℕ) (ins : Ins) : Prop :=
  InsWF L nin vs.length ins ∧ InsSafe Nm vs ins

/-- The work registers hold the listed values; the wires above them are zero and the wires
below `B` are as in the reference state. -/
structure MInv (L B : ℕ) (s0 s : ℕ → Bool) (vs : List ℕ) : Prop where
  low : ∀ k < B, s k = s0 k
  reg : ∀ i (hi : i < vs.length),
    vs[i] < 2 ^ L ∧ ∀ t < 2 * L, s (regOff B L i + t) = (vs[i]).testBit t
  high : ∀ k, regOff B L vs.length ≤ k → s k = false

lemma MInv.init {L B : ℕ} {s0 : ℕ → Bool} (h0 : ∀ k, B ≤ k → s0 k = false) :
    MInv L B s0 s0 [] :=
  ⟨fun _ _ => rfl, fun i hi => absurd hi (by simp), fun k hk => h0 k (by
    have : regOff B L 0 = B := by simp [regOff]
    simp only [List.length_nil] at hk; omega)⟩

lemma MInv.val {L B : ℕ} {s0 s : ℕ → Bool} {vs : List ℕ} (h : MInv L B s0 s vs) {i : ℕ}
    (hi : i < vs.length) :
    vs[i]?.getD 0 < 2 ^ L ∧
      ∀ t < 2 * L, s (regOff B L i + t) = (vs[i]?.getD 0).testBit t := by
  have := h.reg i hi
  simpa only [List.getElem?_eq_getElem hi, Option.getD_some] using this

lemma MInv.step {L B : ℕ} {s0 s s' : ℕ → Bool} {vs : List ℕ} (h : MInv L B s0 s vs) (w : ℕ)
    (hw : w < 2 ^ L)
    (hout : ∀ k, ¬ (regOff B L vs.length ≤ k ∧ k < regOff B L vs.length + 2 * L) →
      s' k = s k)
    (hval : ∀ t < 2 * L, s' (regOff B L vs.length + t) = w.testBit t) :
    MInv L B s0 s' (vs ++ [w]) := by
  have hge := regOff_ge B L vs.length
  refine ⟨fun k hk => ?_, fun i hi => ?_, fun k hk => ?_⟩
  · rw [hout k (by omega)]; exact h.low k hk
  · rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < vs.length
    · have hr := regOff_lt B L hlt
      rw [List.getElem_append_left hlt]
      refine ⟨(h.reg i hlt).1, fun t ht => ?_⟩
      rw [hout _ (by omega)]
      exact (h.reg i hlt).2 t ht
    · have hi' : i = vs.length := by omega
      subst hi'
      rw [List.getElem_concat_length rfl]
      exact ⟨hw, hval⟩
  · rw [List.length_append, List.length_singleton, regOff_succ] at hk
    rw [hout k (by omega)]
    exact h.high k (by omega)

/-- The usual shape of a step: the gates add the bits of `w` onto the first `len'` wires of
the new register and change nothing else. -/
lemma MInv.step_xor {L B : ℕ} {s0 s s' : ℕ → Bool} {vs : List ℕ} (h : MInv L B s0 s vs)
    (w len' : ℕ) (hlen : len' ≤ 2 * L) (hw : w < 2 ^ len') (hwL : w < 2 ^ L)
    (hout : ∀ k, ¬ (regOff B L vs.length ≤ k ∧ k < regOff B L vs.length + len') → s' k = s k)
    (hval : ∀ k, regOff B L vs.length ≤ k ∧ k < regOff B L vs.length + len' →
      s' k = xor (s k) (w.testBit (k - regOff B L vs.length))) :
    MInv L B s0 s' (vs ++ [w]) := by
  refine h.step w hwL (fun k hk => hout k (by omega)) (fun t ht => ?_)
  by_cases htl : t < len'
  · rw [hval _ (by omega), h.high _ (by omega), Bool.false_xor,
      show regOff B L vs.length + t - regOff B L vs.length = t by omega]
  · rw [hout _ (by omega), h.high _ (by omega)]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by norm_num)
      (by omega)))).symm

/-- The register `b` read `j` wires lower is the number `b 2^j`. -/
lemma MInv.window {L B : ℕ} {s0 s : ℕ → Bool} {vs : List ℕ} (h : MInv L B s0 s vs)
    (hBL : L ≤ B) (hpad : ∀ k, B - L ≤ k → k < B → s0 k = false) {b j : ℕ}
    (hb : b < vs.length) (hj : j ≤ L) :
    ∀ t < 2 * L, s (regOff B L b - j + t) = (vs[b]?.getD 0 * 2 ^ j).testBit t := by
  intro t ht
  have hge := regOff_ge B L b
  rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
  by_cases htj : j ≤ t
  · rw [decide_eq_true htj, Bool.true_and,
      show regOff B L b - j + t = regOff B L b + (t - j) by omega]
    exact (h.val hb).2 (t - j) (by omega)
  · rw [decide_eq_false htj, Bool.false_and]
    rcases Nat.eq_zero_or_pos b with hb0 | hb0
    · subst hb0
      have h0 : regOff B L 0 = B := by simp [regOff]
      rw [h.low _ (by omega)]
      exact hpad _ (by omega) (by omega)
    · have hb1 : b - 1 < vs.length := by omega
      have hs : regOff B L b = regOff B L (b - 1) + 2 * L := by
        rw [← regOff_succ]; congr 1; omega
      rw [show regOff B L b - j + t = regOff B L (b - 1) + (2 * L - (j - t)) by omega,
        (h.val hb1).2 _ (by omega)]
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (h.val hb1).1
        (Nat.pow_le_pow_right (by norm_num) (by omega)))

/-- The fixed data of a run. -/
structure Env (Wt N W L B S Nm K nin : ℕ) (inp : ℕ → ℕ) (s0 : ℕ → Bool) : Prop where
  hN : max (2 * L) W ≤ N
  hL : 1 ≤ L
  hWL : W ≤ L
  hNm : 1 ≤ Nm
  hNmL : 2 * Nm < 2 ^ L
  hK : K = 2 ^ L - Nm
  hBL : L ≤ B
  hpad : ∀ k, B - L ≤ k → k < B → s0 k = false
  hinB : nin * W ≤ B - L
  hin : ∀ i < nin, inp i < 2 ^ W ∧ ∀ t < W, s0 (i * W + t) = (inp i).testBit t
  hS : S + (9 * L + 3) ≤ Wt

set_option maxHeartbeats 2000000 in
theorem ins_step {Wt N W L B S Nm K nin : ℕ} {inp : ℕ → ℕ} {s0 s : ℕ → Bool} {vs : List ℕ}
    (E : Env Wt N W L B S Nm K nin inp s0) (h : MInv L B s0 s vs) (ins : Ins)
    (hok : InsOk Nm L nin vs ins) (hSreg : regOff B L (vs.length + 1) ≤ S) :
    MInv L B s0 (evalOps (insOps (List.range N) W L B S Nm K vs.length ins) s)
      (vs ++ [insVal Nm inp vs ins]) := by
  have hNL : L ≤ N := by have := E.hN; omega
  have hN2 : 2 * L ≤ N := le_trans (le_max_left _ _) E.hN
  have hNW : W ≤ N := le_trans (le_max_right _ _) E.hN
  have hL := E.hL
  have hpowL : 2 ^ L ≤ 2 ^ (2 * L) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsucc := regOff_succ B L vs.length
  have hBn := regOff_ge B L vs.length
  have hscr : ∀ j, s (S + j) = false := fun j => h.high _ (by omega)
  obtain ⟨o, a, b, c⟩ := ins
  rcases o with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | o
  · -- nothing
    change MInv L B s0 (evalOps [] s) (vs ++ [0])
    rw [evalOps_nil]
    exact h.step_xor 0 0 (by omega) (by norm_num) (Nat.two_pow_pos L) (fun _ _ => rfl)
      (fun k hk => by omega)
  · -- the constant `N`
    change MInv L B s0 (evalOps (initConstOps (List.range N) (regOff B L vs.length) Nm L) s)
      (vs ++ [Nm])
    have he := initConstOps_eval (dst := regOff B L vs.length) (val := Nm) hNL s
    have hNm : Nm < 2 ^ L := by have := E.hNmL; omega
    exact h.step_xor Nm L (by omega) hNm hNm (fun k hk => by rw [he, if_neg hk])
      (fun k hk => by rw [he, if_pos hk])
  · -- an input word
    have hok' : a < nin := hok.1
    change MInv L B s0 (evalOps (cnotCopyOps (List.range N) (a * W) (regOff B L vs.length) W) s)
      (vs ++ [inp a])
    have haW : a * W + W ≤ nin * W := by
      have := Nat.mul_le_mul_right W hok'
      rw [Nat.succ_mul] at this; exact this
    have hinB := E.hinB
    have he := cnotCopyOps_eval (src := a * W) (dst := regOff B L vs.length) (len := W) hNW
      (Or.inl (by omega)) s
    obtain ⟨hia, hib⟩ := E.hin a hok'
    exact h.step_xor (inp a) W (by have := E.hWL; omega) hia
      (lt_of_lt_of_le hia (Nat.pow_le_pow_right (by norm_num) E.hWL))
      (fun k hk => by rw [he, if_neg hk])
      (fun k hk => by
        rw [he, if_pos hk, h.low (a * W + (k - regOff B L vs.length)) (by omega)]
        exact congrArg _ (hib _ (by omega)))
  · -- a copy
    have hok' : a < vs.length := hok.1
    change MInv L B s0 (evalOps (cnotCopyOps (List.range N) (regOff B L a)
      (regOff B L vs.length) L) s) (vs ++ [vs[a]?.getD 0])
    have hra := regOff_lt B L hok'
    have he := cnotCopyOps_eval (src := regOff B L a) (dst := regOff B L vs.length) (len := L)
      hNL (Or.inl (by omega)) s
    obtain ⟨hva, hba⟩ := h.val hok'
    exact h.step_xor _ L (by omega) hva hva (fun k hk => by rw [he, if_neg hk])
      (fun k hk => by
        rw [he, if_pos hk]
        exact congrArg _ (hba _ (by omega)))
  · -- bitwise xor
    have hok' : a < vs.length ∧ b < vs.length := hok.1
    change MInv L B s0 (evalOps (cnotCopyOps (List.range N) (regOff B L a)
        (regOff B L vs.length) L ++
      cnotCopyOps (List.range N) (regOff B L b) (regOff B L vs.length) L) s)
      (vs ++ [vs[a]?.getD 0 ^^^ vs[b]?.getD 0])
    have hra := regOff_lt B L hok'.1
    have hrb := regOff_lt B L hok'.2
    obtain ⟨hva, hba⟩ := h.val hok'.1
    obtain ⟨hvb, hbb⟩ := h.val hok'.2
    obtain ⟨s1, hs1d⟩ : ∃ s1, evalOps (cnotCopyOps (List.range N) (regOff B L a)
      (regOff B L vs.length) L) s = s1 := ⟨_, rfl⟩
    have he1 : ∀ k, s1 k = if regOff B L vs.length ≤ k ∧ k < regOff B L vs.length + L then
        xor (s k) (s (regOff B L a + (k - regOff B L vs.length))) else s k := by
      rw [← hs1d]
      exact cnotCopyOps_eval hNL (Or.inl (by omega)) s
    have he2 := cnotCopyOps_eval (src := regOff B L b) (dst := regOff B L vs.length) (len := L)
      hNL (Or.inl (by omega)) s1
    rw [evalOps_append, hs1d]
    have hx := Nat.xor_lt_two_pow hva hvb
    exact h.step_xor _ L (by omega) hx hx
      (fun k hk => by rw [he2, if_neg hk, he1, if_neg hk])
      (fun k hk => by
        rw [he2, if_pos hk, he1 k, if_pos hk, he1 (regOff B L b + (k - regOff B L vs.length)),
          if_neg (by omega), hba _ (by omega), hbb _ (by omega), Nat.testBit_xor,
          Bool.xor_assoc])
  · -- sum mod `N`
    have hok' : a < vs.length ∧ b < vs.length ∧ a ≠ b := hok.1
    have hok2 : vs[a]?.getD 0 < Nm ∧ vs[b]?.getD 0 < Nm := hok.2
    obtain ⟨ha, hb, hab⟩ := hok'
    obtain ⟨hxa, hxb⟩ := hok2
    change MInv L B s0 (evalOps (modAddOps (List.range N) (regOff B L a) (regOff B L b)
      (regOff B L vs.length) S K L) s) (vs ++ [(vs[a]?.getD 0 + vs[b]?.getD 0) % Nm])
    have hra := regOff_lt B L ha
    have hrb := regOff_lt B L hb
    have hSW := E.hS
    have hdisj : regOff B L a + L ≤ regOff B L b ∨ regOff B L b + L ≤ regOff B L a := by
      rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
      · have := regOff_lt B L hlt; left; omega
      · have := regOff_lt B L hlt; right; omega
    have he := modAddOps_eval (W := Wt) (aOff := regOff B L a) (bOff := regOff B L b)
      (dst := regOff B L vs.length) (scr := S) (M := Nm) (K := K) hNL hL
      (by omega) (by omega) (by omega) (by omega) hdisj (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) E.hNm E.hNmL E.hK
      (vs[a]?.getD 0) (vs[b]?.getD 0) hxa hxb s
      (fun i hi => (h.val ha).2 i (by omega)) (fun i hi => (h.val hb).2 i (by omega))
      (fun j _ => hscr j)
    have hlt : (vs[a]?.getD 0 + vs[b]?.getD 0) % Nm < 2 ^ L := by
      have := Nat.mod_lt (vs[a]?.getD 0 + vs[b]?.getD 0) E.hNm
      have := E.hNmL
      omega
    exact h.step_xor _ L (by omega) hlt hlt he.1 he.2
  · -- difference mod `N`
    have hok' : a < vs.length ∧ b < vs.length := hok.1
    have hok2 : vs[a]?.getD 0 < Nm ∧ vs[b]?.getD 0 < Nm := hok.2
    obtain ⟨ha, hb⟩ := hok'
    obtain ⟨hxa, hxb⟩ := hok2
    change MInv L B s0 (evalOps (modSubOps (List.range N) (regOff B L a) (regOff B L b)
      (regOff B L vs.length) S Nm K L) s) (vs ++ [(Nm + vs[a]?.getD 0 - vs[b]?.getD 0) % Nm])
    have hra := regOff_lt B L ha
    have hrb := regOff_lt B L hb
    have hSW := E.hS
    have he := modSubOps_eval (W := Wt) (aOff := regOff B L a) (bOff := regOff B L b)
      (dst := regOff B L vs.length) (scr := S) (M := Nm) (K := K) hNL hL
      (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) E.hNm E.hNmL E.hK
      (vs[a]?.getD 0) (vs[b]?.getD 0) hxa hxb s
      (fun i hi => (h.val ha).2 i (by omega)) (fun i hi => (h.val hb).2 i (by omega))
      (fun j _ => hscr j)
    have hlt : (Nm + vs[a]?.getD 0 - vs[b]?.getD 0) % Nm < 2 ^ L := by
      have := Nat.mod_lt (Nm + vs[a]?.getD 0 - vs[b]?.getD 0) E.hNm
      have := E.hNmL
      omega
    exact h.step_xor _ L (by omega) hlt hlt he.1 he.2
  · -- comparison with a shifted register
    have hok' : a < vs.length ∧ b < vs.length ∧ c ≤ L := hok.1
    obtain ⟨ha, hb, hc⟩ := hok'
    change MInv L B s0 (evalOps (geOps (List.range N) (regOff B L a) (regOff B L b - c)
      (regOff B L vs.length) S (2 * L)) s)
      (vs ++ [if vs[b]?.getD 0 * 2 ^ c ≤ vs[a]?.getD 0 then 1 else 0])
    have hra := regOff_lt B L ha
    have hrb := regOff_lt B L hb
    have hBb := regOff_ge B L b
    have hBa := regOff_ge B L a
    have hBL := E.hBL
    have hSW := E.hS
    obtain ⟨hva, hba⟩ := h.val ha
    have hvb := (h.val hb).1
    have hy : vs[b]?.getD 0 * 2 ^ c < 2 ^ (2 * L) := by
      calc vs[b]?.getD 0 * 2 ^ c < 2 ^ L * 2 ^ c :=
            Nat.mul_lt_mul_of_pos_right hvb (Nat.two_pow_pos c)
        _ = 2 ^ (L + c) := (pow_add 2 L c).symm
        _ ≤ 2 ^ (2 * L) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have he := geOps_eval (W := Wt) (xOff := regOff B L a) (yOff := regOff B L b - c)
      (dst := regOff B L vs.length) (scr := S) (len := 2 * L) hN2 (by omega)
      (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega))
      (vs[a]?.getD 0) (vs[b]?.getD 0 * 2 ^ c) (lt_of_lt_of_le hva hpowL) hy s hba
      (h.window E.hBL E.hpad hb hc) (fun j _ => hscr j)
    have hw1 : (if vs[b]?.getD 0 * 2 ^ c ≤ vs[a]?.getD 0 then 1 else 0) < 2 ^ 1 := by
      split_ifs <;> norm_num
    refine h.step_xor _ 1 (by omega) hw1 (lt_of_lt_of_le hw1
      (Nat.pow_le_pow_right (by norm_num) hL)) (fun k hk => he.1 k (by omega)) (fun k hk => ?_)
    have hk' : k = regOff B L vs.length := by omega
    subst hk'
    rw [he.2, Nat.sub_self]
    by_cases hle : vs[b]?.getD 0 * 2 ^ c ≤ vs[a]?.getD 0
    · rw [if_pos hle, decide_eq_true hle]; rfl
    · rw [if_neg hle, decide_eq_false hle]; rfl
  · -- conditional subtraction of a shifted register
    have hok' : a < vs.length ∧ b < vs.length ∧ c ≤ L := hok.1
    obtain ⟨ha, hb, hc⟩ := hok'
    change MInv L B s0 (evalOps (csubOps (List.range N) (regOff B L a) (regOff B L b - c)
      (regOff B L vs.length) S (2 * L)) s)
      (vs ++ [if vs[b]?.getD 0 * 2 ^ c ≤ vs[a]?.getD 0 then
        vs[a]?.getD 0 - vs[b]?.getD 0 * 2 ^ c else vs[a]?.getD 0])
    have hra := regOff_lt B L ha
    have hrb := regOff_lt B L hb
    have hBb := regOff_ge B L b
    have hBa := regOff_ge B L a
    have hBL := E.hBL
    have hSW := E.hS
    obtain ⟨hva, hba⟩ := h.val ha
    have hvb := (h.val hb).1
    have hy : vs[b]?.getD 0 * 2 ^ c < 2 ^ (2 * L) := by
      calc vs[b]?.getD 0 * 2 ^ c < 2 ^ L * 2 ^ c :=
            Nat.mul_lt_mul_of_pos_right hvb (Nat.two_pow_pos c)
        _ = 2 ^ (L + c) := (pow_add 2 L c).symm
        _ ≤ 2 ^ (2 * L) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have he := csubOps_eval (W := Wt) (xOff := regOff B L a) (yOff := regOff B L b - c)
      (dst := regOff B L vs.length) (scr := S) (len := 2 * L) hN2 (by omega)
      (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega))
      (vs[a]?.getD 0) (vs[b]?.getD 0 * 2 ^ c) (lt_of_lt_of_le hva hpowL) hy s hba
      (h.window E.hBL E.hpad hb hc) (fun j _ => hscr j)
    have hw : (if vs[b]?.getD 0 * 2 ^ c ≤ vs[a]?.getD 0 then
        vs[a]?.getD 0 - vs[b]?.getD 0 * 2 ^ c else vs[a]?.getD 0) < 2 ^ L := by
      split_ifs <;> omega
    exact h.step_xor _ (2 * L) (le_refl _) (lt_of_lt_of_le hw hpowL) hw he.1 he.2
  · -- selection
    have hok' : a < vs.length ∧ b < vs.length ∧ c < vs.length ∧ a ≠ b ∧ a ≠ c := hok.1
    obtain ⟨ha, hb, hc, hab, hac⟩ := hok'
    change MInv L B s0 (evalOps (muxCopyOps (List.range N) (regOff B L a) (regOff B L b)
      (regOff B L c) (regOff B L vs.length) L) s)
      (vs ++ [if (vs[a]?.getD 0).testBit 0 then vs[b]?.getD 0 else vs[c]?.getD 0])
    have hra := regOff_lt B L ha
    have hrb := regOff_lt B L hb
    have hrc := regOff_lt B L hc
    have hdab : regOff B L a < regOff B L b ∨ regOff B L b + L ≤ regOff B L a := by
      rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
      · have := regOff_lt B L hlt; left; omega
      · have := regOff_lt B L hlt; right; omega
    have hdac : regOff B L a < regOff B L c ∨ regOff B L c + L ≤ regOff B L a := by
      rcases Nat.lt_or_gt_of_ne hac with hlt | hlt
      · have := regOff_lt B L hlt; left; omega
      · have := regOff_lt B L hlt; right; omega
    have he := muxCopyOps_eval (ctrl := regOff B L a) (aOff := regOff B L b)
      (bOff := regOff B L c) (dst := regOff B L vs.length) (len := L) hNL hdab hdac
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) s
    obtain ⟨hvb, hbb⟩ := h.val hb
    obtain ⟨hvc, hbc⟩ := h.val hc
    have hctrl : s (regOff B L a) = (vs[a]?.getD 0).testBit 0 := by
      have := (h.val ha).2 0 (by omega)
      rwa [Nat.add_zero] at this
    have hw : (if (vs[a]?.getD 0).testBit 0 then vs[b]?.getD 0 else vs[c]?.getD 0) < 2 ^ L := by
      split_ifs <;> assumption
    refine h.step_xor _ L (by omega) hw hw (fun k hk => by rw [he, if_neg hk]) (fun k hk => ?_)
    rw [he, if_pos hk, hctrl, hbb _ (by omega), hbc _ (by omega)]
    cases (vs[a]?.getD 0).testBit 0 <;> rfl
  · -- any other opcode does nothing
    change MInv L B s0 (evalOps [] s) (vs ++ [0])
    rw [evalOps_nil]
    exact h.step_xor 0 0 (by omega) (by norm_num) (Nat.two_pow_pos L) (fun _ _ => rfl)
      (fun k hk => by omega)

/-! ### Programs -/

/-- The gates of a program whose first instruction has number `n`. -/
def machRec (fuel : List ℕ) (W L B S Nm K : ℕ) : ℕ → List Ins → List Op
  | _, [] => []
  | n, ins :: rest => insOps fuel W L B S Nm K n ins ++ machRec fuel W L B S Nm K (n + 1) rest

/-- `Run vs prog vs'`: the program can be run on the values `vs`, and yields `vs'`. -/
inductive Run (Nm L nin : ℕ) (inp : ℕ → ℕ) : List ℕ → List Ins → List ℕ → Prop
  | nil (vs : List ℕ) : Run Nm L nin inp vs [] vs
  | cons {vs vs' : List ℕ} {ins : Ins} {rest : List Ins} :
      InsOk Nm L nin vs ins → Run Nm L nin inp (vs ++ [insVal Nm inp vs ins]) rest vs' →
      Run Nm L nin inp vs (ins :: rest) vs'

lemma Run.length_eq {Nm L nin : ℕ} {inp : ℕ → ℕ} {vs vs' : List ℕ} {prog : List Ins}
    (h : Run Nm L nin inp vs prog vs') : vs'.length = vs.length + prog.length := by
  induction h with
  | nil vs => simp
  | cons _ _ ih =>
    rw [ih, List.length_append, List.length_singleton, List.length_cons]; omega

lemma Run.append {Nm L nin : ℕ} {inp : ℕ → ℕ} {vs vs1 vs2 : List ℕ} {p1 p2 : List Ins}
    (h1 : Run Nm L nin inp vs p1 vs1) (h2 : Run Nm L nin inp vs1 p2 vs2) :
    Run Nm L nin inp vs (p1 ++ p2) vs2 := by
  induction h1 with
  | nil vs => exact h2
  | cons hok _ ih => exact Run.cons hok (ih h2)

lemma regOff_mono (B L : ℕ) {a b : ℕ} (h : a ≤ b) : regOff B L a ≤ regOff B L b := by
  have := Nat.mul_le_mul_right (2 * L) h
  unfold regOff; omega

theorem mach_eval {Wt N W L B S Nm K nin : ℕ} {inp : ℕ → ℕ} {s0 : ℕ → Bool}
    (E : Env Wt N W L B S Nm K nin inp s0) {vs vs' : List ℕ} {prog : List Ins}
    (hrun : Run Nm L nin inp vs prog vs') :
    ∀ s, MInv L B s0 s vs → regOff B L (vs.length + prog.length) ≤ S →
      MInv L B s0 (evalOps (machRec (List.range N) W L B S Nm K vs.length prog) s) vs' := by
  induction hrun with
  | nil vs =>
    intro s h _
    rw [machRec, evalOps_nil]; exact h
  | @cons vs vs' ins rest hok _ ih =>
    intro s h hS
    rw [machRec, evalOps_append]
    have h1 := ins_step E h ins hok (le_trans (regOff_mono B L (by
      rw [List.length_cons]; omega)) hS)
    have hlen : (vs ++ [insVal Nm inp vs ins]).length = vs.length + 1 := by simp
    have h2 := ih _ h1 (by
      rw [hlen]
      refine le_trans (regOff_mono B L ?_) hS
      rw [List.length_cons]; omega)
    rw [hlen] at h2
    exact h2

/-- Syntactic well-formedness of a program starting at instruction number `n`. -/
def ProgWF (L nin : ℕ) : ℕ → List Ins → Prop
  | _, [] => True
  | n, ins :: rest => InsWF L nin n ins ∧ ProgWF L nin (n + 1) rest

lemma Run.wf {Nm L nin : ℕ} {inp : ℕ → ℕ} {vs vs' : List ℕ} {prog : List Ins}
    (h : Run Nm L nin inp vs prog vs') : ProgWF L nin vs.length prog := by
  induction h with
  | nil vs => trivial
  | @cons vs vs' ins rest hok _ ih =>
    refine ⟨hok.1, ?_⟩
    have hlen : (vs ++ [insVal Nm inp vs ins]).length = vs.length + 1 := by simp
    rw [hlen] at ih
    exact ih

lemma initConstOps_length_le {N dst val len : ℕ} (hN : len ≤ N) :
    (initConstOps (List.range N) dst val len).length ≤ len := by
  simp only [initConstOps, rangeFuel_eq_range hN, List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

lemma insOps_valid {Wt N W L B S Nm K nin n : ℕ} (hN : max (2 * L) W ≤ N) (hL : 1 ≤ L)
    (hWL : W ≤ L) (hBL : L ≤ B) (hinB : nin * W ≤ B - L) (hSreg : regOff B L (n + 1) ≤ S)
    (hS : S + (9 * L + 3) ≤ Wt) (ins : Ins) (hwf : InsWF L nin n ins) :
    ∀ op ∈ insOps (List.range N) W L B S Nm K n ins, ValidOp Wt op := by
  have hNL : L ≤ N := by omega
  have hN2 : 2 * L ≤ N := le_trans (le_max_left _ _) hN
  have hNW : W ≤ N := le_trans (le_max_right _ _) hN
  have hsucc := regOff_succ B L n
  have hBn := regOff_ge B L n
  obtain ⟨o, a, b, c⟩ := ins
  rcases o with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | o
  · exact valid_nil
  · change ∀ op ∈ initConstOps (List.range N) (regOff B L n) Nm L, ValidOp Wt op
    exact initConstOps_valid hNL (by omega)
  · have hok' : a < nin := hwf
    change ∀ op ∈ cnotCopyOps (List.range N) (a * W) (regOff B L n) W, ValidOp Wt op
    have haW : a * W + W ≤ nin * W := by
      have := Nat.mul_le_mul_right W hok'
      rw [Nat.succ_mul] at this; exact this
    exact cnotCopyOps_valid hNW (by omega) (by omega) (Or.inl (by omega))
  · have hok' : a < n := hwf
    change ∀ op ∈ cnotCopyOps (List.range N) (regOff B L a) (regOff B L n) L, ValidOp Wt op
    have hra := regOff_lt B L hok'
    exact cnotCopyOps_valid hNL (by omega) (by omega) (Or.inl (by omega))
  · have hok' : a < n ∧ b < n := hwf
    change ∀ op ∈ cnotCopyOps (List.range N) (regOff B L a) (regOff B L n) L ++
      cnotCopyOps (List.range N) (regOff B L b) (regOff B L n) L, ValidOp Wt op
    have hra := regOff_lt B L hok'.1
    have hrb := regOff_lt B L hok'.2
    exact valid_append (cnotCopyOps_valid hNL (by omega) (by omega) (Or.inl (by omega)))
      (cnotCopyOps_valid hNL (by omega) (by omega) (Or.inl (by omega)))
  · have hok' : a < n ∧ b < n ∧ a ≠ b := hwf
    obtain ⟨ha, hb, hab⟩ := hok'
    change ∀ op ∈ modAddOps (List.range N) (regOff B L a) (regOff B L b) (regOff B L n) S K L,
      ValidOp Wt op
    have hra := regOff_lt B L ha
    have hrb := regOff_lt B L hb
    have hdisj : regOff B L a + L ≤ regOff B L b ∨ regOff B L b + L ≤ regOff B L a := by
      rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
      · have := regOff_lt B L hlt; left; omega
      · have := regOff_lt B L hlt; right; omega
    exact modAddOps_valid hNL hL (by omega) (by omega) (by omega) (by omega) hdisj
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega))
  · have hok' : a < n ∧ b < n := hwf
    change ∀ op ∈ modSubOps (List.range N) (regOff B L a) (regOff B L b) (regOff B L n) S Nm K L,
      ValidOp Wt op
    have hra := regOff_lt B L hok'.1
    have hrb := regOff_lt B L hok'.2
    exact modSubOps_valid hNL hL (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  · have hok' : a < n ∧ b < n ∧ c ≤ L := hwf
    change ∀ op ∈ geOps (List.range N) (regOff B L a) (regOff B L b - c) (regOff B L n) S
      (2 * L), ValidOp Wt op
    have hra := regOff_lt B L hok'.1
    have hrb := regOff_lt B L hok'.2.1
    exact geOps_valid hN2 (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega))
  · have hok' : a < n ∧ b < n ∧ c ≤ L := hwf
    change ∀ op ∈ csubOps (List.range N) (regOff B L a) (regOff B L b - c) (regOff B L n) S
      (2 * L), ValidOp Wt op
    have hra := regOff_lt B L hok'.1
    have hrb := regOff_lt B L hok'.2.1
    exact csubOps_valid hN2 (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inr (by omega)) (Or.inl (by omega))
  · have hok' : a < n ∧ b < n ∧ c < n ∧ a ≠ b ∧ a ≠ c := hwf
    obtain ⟨ha, hb, hc, hab, hac⟩ := hok'
    change ∀ op ∈ muxCopyOps (List.range N) (regOff B L a) (regOff B L b) (regOff B L c)
      (regOff B L n) L, ValidOp Wt op
    have hra := regOff_lt B L ha
    have hrb := regOff_lt B L hb
    have hrc := regOff_lt B L hc
    have hdab : regOff B L a < regOff B L b ∨ regOff B L b + L ≤ regOff B L a := by
      rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
      · have := regOff_lt B L hlt; left; omega
      · have := regOff_lt B L hlt; right; omega
    have hdac : regOff B L a < regOff B L c ∨ regOff B L c + L ≤ regOff B L a := by
      rcases Nat.lt_or_gt_of_ne hac with hlt | hlt
      · have := regOff_lt B L hlt; left; omega
      · have := regOff_lt B L hlt; right; omega
    exact muxCopyOps_valid hNL (by omega) (by omega) (by omega) (by omega) hdab hdac
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  · exact valid_nil

lemma insOps_wires {P : ℕ → Prop} {N W L B S Nm K nin n : ℕ} (hN : max (2 * L) W ≤ N)
    (hL : 1 ≤ L) (hWL : W ≤ L) (hBL : L ≤ B) (hSreg : regOff B L (n + 1) ≤ S)
    (hP1 : ∀ k < nin * W, P k) (hP2 : ∀ k, B - L ≤ k → k < regOff B L (n + 1) → P k)
    (hP3 : ∀ j < 9 * L + 3, P (S + j)) (ins : Ins) (hwf : InsWF L nin n ins) :
    ∀ op ∈ insOps (List.range N) W L B S Nm K n ins, opAllWires P op := by
  have hNL : L ≤ N := by omega
  have hN2 : 2 * L ≤ N := le_trans (le_max_left _ _) hN
  have hNW : W ≤ N := le_trans (le_max_right _ _) hN
  have hsucc := regOff_succ B L n
  have hBn := regOff_ge B L n
  have hreg : ∀ i ≤ n, ∀ t < 2 * L, P (regOff B L i + t) := fun i hi t ht => by
    have h1 := regOff_ge B L i
    have h2 := regOff_mono B L hi
    exact hP2 _ (by omega) (by omega)
  obtain ⟨o, a, b, c⟩ := ins
  rcases o with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | o
  · exact wires_nil
  · change ∀ op ∈ initConstOps (List.range N) (regOff B L n) Nm L, opAllWires P op
    exact initConstOps_wires hNL (fun i hi => hreg n le_rfl i (by omega))
  · have hok' : a < nin := hwf
    change ∀ op ∈ cnotCopyOps (List.range N) (a * W) (regOff B L n) W, opAllWires P op
    have haW : a * W + W ≤ nin * W := by
      have := Nat.mul_le_mul_right W hok'
      rw [Nat.succ_mul] at this; exact this
    exact cnotCopyOps_wires hNW (fun i hi => ⟨hP1 _ (by omega), hP2 _ (by omega) (by omega)⟩)
  · have hok' : a < n := hwf
    change ∀ op ∈ cnotCopyOps (List.range N) (regOff B L a) (regOff B L n) L, opAllWires P op
    exact cnotCopyOps_wires hNL (fun i hi =>
      ⟨hreg a (by omega) i (by omega), hreg n le_rfl i (by omega)⟩)
  · have hok' : a < n ∧ b < n := hwf
    change ∀ op ∈ cnotCopyOps (List.range N) (regOff B L a) (regOff B L n) L ++
      cnotCopyOps (List.range N) (regOff B L b) (regOff B L n) L, opAllWires P op
    exact wires_append
      (cnotCopyOps_wires hNL (fun i hi =>
        ⟨hreg a (by omega) i (by omega), hreg n le_rfl i (by omega)⟩))
      (cnotCopyOps_wires hNL (fun i hi =>
        ⟨hreg b (by omega) i (by omega), hreg n le_rfl i (by omega)⟩))
  · have hok' : a < n ∧ b < n ∧ a ≠ b := hwf
    change ∀ op ∈ modAddOps (List.range N) (regOff B L a) (regOff B L b) (regOff B L n) S K L,
      opAllWires P op
    exact modAddOps_wires hNL (fun i hi => hreg a (by omega) i (by omega))
      (fun i hi => hreg b (by omega) i (by omega)) (fun i hi => hreg n le_rfl i (by omega))
      (fun j hj => hP3 j (by omega))
  · have hok' : a < n ∧ b < n := hwf
    change ∀ op ∈ modSubOps (List.range N) (regOff B L a) (regOff B L b) (regOff B L n) S Nm K L,
      opAllWires P op
    exact modSubOps_wires hNL (fun i hi => hreg a (by omega) i (by omega))
      (fun i hi => hreg b (by omega) i (by omega)) (fun i hi => hreg n le_rfl i (by omega))
      (fun j hj => hP3 j hj)
  · have hok' : a < n ∧ b < n ∧ c ≤ L := hwf
    change ∀ op ∈ geOps (List.range N) (regOff B L a) (regOff B L b - c) (regOff B L n) S
      (2 * L), opAllWires P op
    have hrb := regOff_lt B L hok'.2.1
    have hBb := regOff_ge B L b
    exact geOps_wires hN2 (fun i hi => hreg a (by omega) i hi)
      (fun i hi => hP2 _ (by omega) (by omega)) (fun j hj => hP3 j (by omega))
      (by have := hreg n le_rfl 0 (by omega); rwa [Nat.add_zero] at this)
  · have hok' : a < n ∧ b < n ∧ c ≤ L := hwf
    change ∀ op ∈ csubOps (List.range N) (regOff B L a) (regOff B L b - c) (regOff B L n) S
      (2 * L), opAllWires P op
    have hrb := regOff_lt B L hok'.2.1
    have hBb := regOff_ge B L b
    exact csubOps_wires hN2 (fun i hi => hreg a (by omega) i hi)
      (fun i hi => hP2 _ (by omega) (by omega)) (fun j hj => hP3 j (by omega))
      (fun i hi => hreg n le_rfl i hi)
  · have hok' : a < n ∧ b < n ∧ c < n ∧ a ≠ b ∧ a ≠ c := hwf
    change ∀ op ∈ muxCopyOps (List.range N) (regOff B L a) (regOff B L b) (regOff B L c)
      (regOff B L n) L, opAllWires P op
    exact muxCopyOps_wires hNL
      (by have := hreg a (by omega) 0 (by omega); rwa [Nat.add_zero] at this)
      (fun i hi => hreg b (by omega) i (by omega)) (fun i hi => hreg c (by omega) i (by omega))
      (fun i hi => hreg n le_rfl i (by omega))
  · exact wires_nil

lemma insOps_length_le {N W L B S Nm K n : ℕ} (hN : max (2 * L) W ≤ N) (hWL : W ≤ L)
    (ins : Ins) : (insOps (List.range N) W L B S Nm K n ins).length ≤ 41 * L + 4 := by
  have hNL : L ≤ N := by omega
  have hN2 : 2 * L ≤ N := le_trans (le_max_left _ _) hN
  have hNW : W ≤ N := le_trans (le_max_right _ _) hN
  obtain ⟨o, a, b, c⟩ := ins
  rcases o with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | o
  · change ([] : List Op).length ≤ _
    simp
  · change (initConstOps (List.range N) (regOff B L n) Nm L).length ≤ _
    have := initConstOps_length_le (dst := regOff B L n) (val := Nm) hNL
    omega
  · change (cnotCopyOps (List.range N) (a * W) (regOff B L n) W).length ≤ _
    rw [cnotCopyOps_length hNW]; omega
  · change (cnotCopyOps (List.range N) (regOff B L a) (regOff B L n) L).length ≤ _
    rw [cnotCopyOps_length hNL]; omega
  · change (cnotCopyOps (List.range N) (regOff B L a) (regOff B L n) L ++
      cnotCopyOps (List.range N) (regOff B L b) (regOff B L n) L).length ≤ _
    rw [List.length_append, cnotCopyOps_length hNL, cnotCopyOps_length hNL]; omega
  · change (modAddOps (List.range N) (regOff B L a) (regOff B L b) (regOff B L n) S K L).length
      ≤ _
    have := modAddOps_length_le (aOff := regOff B L a) (bOff := regOff B L b)
      (dst := regOff B L n) (scr := S) (K := K) hNL
    omega
  · change (modSubOps (List.range N) (regOff B L a) (regOff B L b) (regOff B L n) S Nm K
      L).length ≤ _
    exact modSubOps_length_le hNL
  · change (geOps (List.range N) (regOff B L a) (regOff B L b - c) (regOff B L n) S
      (2 * L)).length ≤ _
    rw [geOps_length hN2]; omega
  · change (csubOps (List.range N) (regOff B L a) (regOff B L b - c) (regOff B L n) S
      (2 * L)).length ≤ _
    rw [csubOps_length hN2]; omega
  · change (muxCopyOps (List.range N) (regOff B L a) (regOff B L b) (regOff B L c)
      (regOff B L n) L).length ≤ _
    have := muxCopyOps_length N (regOff B L a) (regOff B L b) (regOff B L c) (regOff B L n) L
    omega
  · change ([] : List Op).length ≤ _
    simp

lemma mach_valid {Wt N W L B S Nm K nin : ℕ} (hN : max (2 * L) W ≤ N) (hL : 1 ≤ L)
    (hWL : W ≤ L) (hBL : L ≤ B) (hinB : nin * W ≤ B - L) (hS : S + (9 * L + 3) ≤ Wt) :
    ∀ (prog : List Ins) (n : ℕ), ProgWF L nin n prog → regOff B L (n + prog.length) ≤ S →
      ∀ op ∈ machRec (List.range N) W L B S Nm K n prog, ValidOp Wt op := by
  intro prog
  induction prog with
  | nil => intro n _ _; exact valid_nil
  | cons ins rest ih =>
    intro n hwf hSr
    rw [List.length_cons] at hSr
    rw [machRec]
    exact valid_append
      (insOps_valid hN hL hWL hBL hinB (le_trans (regOff_mono B L (by omega)) hSr) hS ins hwf.1)
      (ih (n + 1) hwf.2 (le_trans (regOff_mono B L (by omega)) hSr))

lemma mach_wires {P : ℕ → Prop} {N W L B S Nm K nin : ℕ} (hN : max (2 * L) W ≤ N)
    (hL : 1 ≤ L) (hWL : W ≤ L) (hBL : L ≤ B) (hP1 : ∀ k < nin * W, P k) (hP2 : ∀ k, B - L ≤ k → k < S → P k)
    (hP3 : ∀ j < 9 * L + 3, P (S + j)) :
    ∀ (prog : List Ins) (n : ℕ), ProgWF L nin n prog → regOff B L (n + prog.length) ≤ S →
      ∀ op ∈ machRec (List.range N) W L B S Nm K n prog, opAllWires P op := by
  intro prog
  induction prog with
  | nil => intro n _ _; exact wires_nil
  | cons ins rest ih =>
    intro n hwf hSr
    rw [List.length_cons] at hSr
    rw [machRec]
    have hS1 : regOff B L (n + 1) ≤ S := le_trans (regOff_mono B L (by omega)) hSr
    exact wires_append
      (insOps_wires hN hL hWL hBL hS1 hP1 (fun k h1 h2 => hP2 k h1 (by omega)) hP3 ins hwf.1)
      (ih (n + 1) hwf.2 (le_trans (regOff_mono B L (by omega)) hSr))

lemma mach_length {N W L B S Nm K : ℕ} (hN : max (2 * L) W ≤ N) (hWL : W ≤ L) :
    ∀ (prog : List Ins) (n : ℕ),
      (machRec (List.range N) W L B S Nm K n prog).length ≤ prog.length * (41 * L + 4) := by
  intro prog
  induction prog with
  | nil => intro n; simp [machRec]
  | cons ins rest ih =>
    intro n
    have h1 := insOps_length_le (B := B) (S := S) (Nm := Nm) (K := K) (n := n) hN hWL ins
    have h2 := ih (n + 1)
    rw [machRec, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-! ### Printers -/

lemma poly_regOff {α : Type} [Automatic.Coding α] {B L i : α → ℕ} (hB : Automatic.Poly B)
    (hL : Automatic.Poly L) (hi : Automatic.Poly i) :
    Automatic.Poly (fun x => regOff (B x) (L x) (i x)) := by
  unfold regOff
  exact poly_natAdd_comp hB (poly_natMul_comp hi (poly_natMul_comp (Automatic.Poly.const 2) hL))

lemma poly_insOps {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ}
    {W L B S Nm K n : α → ℕ} {ins : α → Ins} (hf : Automatic.Poly fuel)
    (hW : Automatic.Poly W) (hL : Automatic.Poly L) (hB : Automatic.Poly B)
    (hS : Automatic.Poly S) (hNm : Automatic.Poly Nm) (hK : Automatic.Poly K)
    (hn : Automatic.Poly n) (hi : Automatic.Poly ins) :
    Automatic.Poly (fun x =>
      insOps (fuel x) (W x) (L x) (B x) (S x) (Nm x) (K x) (n x) (ins x)) := by
  have ho : Automatic.Poly (fun x => (ins x).1) := Automatic.Poly.comp Automatic.Poly.fst hi
  have ha : Automatic.Poly (fun x => (ins x).2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd hi)
  have hb : Automatic.Poly (fun x => (ins x).2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst
      (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd hi))
  have hc : Automatic.Poly (fun x => (ins x).2.2.2) :=
    Automatic.Poly.comp Automatic.Poly.snd
      (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd hi))
  have c : ∀ m : ℕ, Automatic.Poly (fun _ : α => m) := fun m => Automatic.Poly.const m
  have rn := poly_regOff hB hL hn
  have ra := poly_regOff hB hL ha
  have rb := poly_regOff hB hL hb
  have rc := poly_regOff hB hL hc
  have h2L := poly_natMul_comp (c 2) hL
  unfold insOps
  exact Automatic.Poly.ite_prop (p := fun x => (ins x).1 = 1)
    (Automatic.Poly.nat_eq_comp ho (c 1)) (poly_initConstOps_comp hf rn hNm hL)
    (Automatic.Poly.ite_prop (p := fun x => (ins x).1 = 2)
      (Automatic.Poly.nat_eq_comp ho (c 2))
      (poly_cnotCopyOps_comp hf (poly_natMul_comp ha hW) rn hW)
    (Automatic.Poly.ite_prop (p := fun x => (ins x).1 = 3)
      (Automatic.Poly.nat_eq_comp ho (c 3)) (poly_cnotCopyOps_comp hf ra rn hL)
    (Automatic.Poly.ite_prop (p := fun x => (ins x).1 = 4)
      (Automatic.Poly.nat_eq_comp ho (c 4))
      (poly_append_comp (poly_cnotCopyOps_comp hf ra rn hL) (poly_cnotCopyOps_comp hf rb rn hL))
    (Automatic.Poly.ite_prop (p := fun x => (ins x).1 = 5)
      (Automatic.Poly.nat_eq_comp ho (c 5)) (poly_modAddOps_comp hf ra rb rn hS hK hL)
    (Automatic.Poly.ite_prop (p := fun x => (ins x).1 = 6)
      (Automatic.Poly.nat_eq_comp ho (c 6)) (poly_modSubOps_comp hf ra rb rn hS hNm hK hL)
    (Automatic.Poly.ite_prop (p := fun x => (ins x).1 = 7)
      (Automatic.Poly.nat_eq_comp ho (c 7))
      (poly_geOps_comp hf ra (poly_natSub_comp rb hc) rn hS h2L)
    (Automatic.Poly.ite_prop (p := fun x => (ins x).1 = 8)
      (Automatic.Poly.nat_eq_comp ho (c 8))
      (poly_csubOps_comp hf ra (poly_natSub_comp rb hc) rn hS h2L)
    (Automatic.Poly.ite_prop (p := fun x => (ins x).1 = 9)
      (Automatic.Poly.nat_eq_comp ho (c 9)) (poly_muxCopyOps_comp hf ra rb rc rn hL)
      (Automatic.Poly.const ([] : List Op))))))))))

/-- The gates of a program, in a form suited to printing. -/
def machOps (fuel : List ℕ) (W L B S Nm K : ℕ) (prog : List Ins) : List Op :=
  (rangeFuel fuel prog.length).flatMap
    (fun i => insOps fuel W L B S Nm K i (prog[i]?.getD (0, 0, 0, 0)))

lemma machRec_eq_flatMap (fuel : List ℕ) (W L B S Nm K : ℕ) :
    ∀ (prog : List Ins) (n : ℕ), machRec fuel W L B S Nm K n prog =
      (List.range prog.length).flatMap
        (fun i => insOps fuel W L B S Nm K (n + i) (prog[i]?.getD (0, 0, 0, 0))) := by
  intro prog
  induction prog with
  | nil => intro n; rfl
  | cons ins rest ih =>
    intro n
    rw [machRec, ih (n + 1), List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map]
    simp only [List.getElem?_cons_zero, Option.getD_some, Nat.add_zero,
      List.getElem?_cons_succ, Nat.succ_eq_add_one]
    congr 1
    refine List.flatMap_congr (fun i _ => ?_)
    rw [show n + 1 + i = n + (i + 1) by omega]

lemma machOps_eq {N W L B S Nm K : ℕ} (prog : List Ins) (hN : prog.length ≤ N) :
    machOps (List.range N) W L B S Nm K prog = machRec (List.range N) W L B S Nm K 0 prog := by
  rw [machOps, rangeFuel_eq_range hN, machRec_eq_flatMap]
  simp

lemma poly_machOps {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ}
    {W L B S Nm K : α → ℕ} {prog : α → List Ins} (hf : Automatic.Poly fuel)
    (hW : Automatic.Poly W) (hL : Automatic.Poly L) (hB : Automatic.Poly B)
    (hS : Automatic.Poly S) (hNm : Automatic.Poly Nm) (hK : Automatic.Poly K)
    (hp : Automatic.Poly prog) :
    Automatic.Poly (fun x =>
      machOps (fuel x) (W x) (L x) (B x) (S x) (Nm x) (K x) (prog x)) := by
  unfold machOps
  exact Automatic.Poly.list_flatMap
    (f := fun x i => insOps (fuel x) (W x) (L x) (B x) (S x) (Nm x) (K x) i
      ((prog x)[i]?.getD (0, 0, 0, 0)))
    (poly_insOps (poly_comp_fst hf) (poly_comp_fst hW) (poly_comp_fst hL) (poly_comp_fst hB)
      (poly_comp_fst hS) (poly_comp_fst hNm) (poly_comp_fst hK) Automatic.Poly.snd
      (Automatic.Poly.list_getD_comp (0, 0, 0, 0) (poly_comp_fst hp) Automatic.Poly.snd))
    (poly_rangeFuel_comp hf (Automatic.Poly.comp Automatic.Poly.list_length hp))

end Machine

end GR

namespace GR

section Euclid

/-! ### The Euclid step with companions

A state is `(a, b, ha, hb)`: two numbers and two residues mod `N` with `ha = a d` and
`hb = b d`. One step divides `a` by `b` by `L` compare-and-subtract rounds and applies the same
quotient to the residues. -/

/-- `2^j h mod N` by repeated doubling. -/
def dbl (Nm h : ℕ) : ℕ → ℕ
  | 0 => h
  | j + 1 => (dbl Nm h j + dbl Nm h j) % Nm

/-- One round at shift `j` on `(remainder, residue)`. -/
def micro (Nm b hb j : ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
  if b * 2 ^ j ≤ s.1 then (s.1 - b * 2 ^ j, (Nm + s.2 - dbl Nm hb j) % Nm) else s

/-- The first `t` rounds, at shifts `L − 1, L − 2, …`. -/
def divPart (Nm b hb L : ℕ) (s0 : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => s0
  | t + 1 => micro Nm b hb (L - 1 - t) (divPart Nm b hb L s0 t)

def estep (Nm L : ℕ) (s : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (s.2.1, (divPart Nm s.2.1 s.2.2.2 L (s.1, s.2.2.1) L).1, s.2.2.2,
    (divPart Nm s.2.1 s.2.2.2 L (s.1, s.2.2.1) L).2)

/-- Fold one sample `(u, v)` into the state. -/
def emerge (Nm : ℕ) (s : ℕ × ℕ × ℕ × ℕ) (u v : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (s.1 ^^^ s.2.1, u, (s.2.2.1 + s.2.2.2) % Nm, v)

/-- Process one sample: merge, then `T` Euclid steps. -/
def epair (Nm L T : ℕ) (s : ℕ × ℕ × ℕ × ℕ) (p : ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (estep Nm L)^[T] (emerge Nm s p.1 p.2)

/-- The recovered value. -/
def recVal (Nm L T : ℕ) (uvs : List (ℕ × ℕ)) : ℕ :=
  ((uvs.foldl (epair Nm L T) (Nm, 0, 0, 0)).2.2.1 +
    (uvs.foldl (epair Nm L T) (Nm, 0, 0, 0)).2.2.2) % Nm

def gcdRec (N W : ℕ) (uvs : List (ℕ × ℕ)) : ℕ :=
  recVal N (W + 1) (4 * (W + 1)) uvs % 2 ^ W

lemma gcdRec_lt (N W : ℕ) (uvs : List (ℕ × ℕ)) : gcdRec N W uvs < 2 ^ W :=
  Nat.mod_lt _ (Nat.two_pow_pos W)

/-! ### Residues -/

lemma dbl_lt {Nm h : ℕ} (hN : 1 ≤ Nm) (hh : h < Nm) (j : ℕ) : dbl Nm h j < Nm := by
  cases j with
  | zero => exact hh
  | succ j => exact Nat.mod_lt _ hN

lemma dbl_cast (Nm h j : ℕ) : ((dbl Nm h j : ℕ) : ZMod Nm) = 2 ^ j * (h : ZMod Nm) := by
  induction j with
  | zero => simp [dbl]
  | succ j ih =>
    rw [dbl, ZMod.natCast_mod, Nat.cast_add, ih, pow_succ]
    ring

lemma cast_sub_mod {Nm x y : ℕ} (hy : y ≤ Nm + x) :
    (((Nm + x - y) % Nm : ℕ) : ZMod Nm) = (x : ZMod Nm) - (y : ZMod Nm) := by
  rw [ZMod.natCast_mod, Nat.cast_sub hy, Nat.cast_add, ZMod.natCast_self, zero_add]

/-! ### The division -/

lemma divPart_spec {Nm b hb L a ha : ℕ} (hN : 1 ≤ Nm) (hhb : hb < Nm) (hha : ha < Nm) :
    ∀ t, t ≤ L → ∃ Q : ℕ,
      a = Q * b + (divPart Nm b hb L (a, ha) t).1 ∧
      (((divPart Nm b hb L (a, ha) t).2 : ℕ) : ZMod Nm) =
        (ha : ZMod Nm) - (Q : ZMod Nm) * (hb : ZMod Nm) ∧
      (divPart Nm b hb L (a, ha) t).2 < Nm ∧
      (a < b * 2 ^ L → (divPart Nm b hb L (a, ha) t).1 < b * 2 ^ (L - t)) := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨0, by simp [divPart], by simp [divPart], hha, fun h => by simpa [divPart] using h⟩
  | succ t ih =>
    intro htL
    obtain ⟨Q, hQ, hc, hlt, hr⟩ := ih (by omega)
    obtain ⟨r, acc⟩ : ∃ r acc, divPart Nm b hb L (a, ha) t = (r, acc) := ⟨_, _, rfl⟩
    have hstep : divPart Nm b hb L (a, ha) (t + 1) =
        micro Nm b hb (L - 1 - t) (divPart Nm b hb L (a, ha) t) := rfl
    rw [hstep]
    obtain ⟨r, acc, hra⟩ : ∃ r acc, divPart Nm b hb L (a, ha) t = (r, acc) := ⟨_, _, rfl⟩
    rw [hra] at hQ hc hlt hr ⊢
    simp only at hQ hc hlt hr
    have hpow : 2 ^ (L - t) = 2 * 2 ^ (L - 1 - t) := by
      rw [show L - t = (L - 1 - t) + 1 by omega, pow_succ]; ring
    unfold micro
    by_cases hle : b * 2 ^ (L - 1 - t) ≤ r
    · rw [if_pos hle]
      refine ⟨Q + 2 ^ (L - 1 - t), ?_, ?_, Nat.mod_lt _ hN, fun h => ?_⟩
      · simp only
        rw [Nat.add_mul, hQ]
        have : 2 ^ (L - 1 - t) * b = b * 2 ^ (L - 1 - t) := Nat.mul_comm _ _
        omega
      · simp only
        rw [cast_sub_mod (by have := dbl_lt hN hhb (L - 1 - t); omega), hc, dbl_cast]
        push_cast
        ring
      · simp only
        have h1 := hr h
        rw [hpow] at h1
        rw [show L - (t + 1) = L - 1 - t by omega]
        have : b * (2 * 2 ^ (L - 1 - t)) = 2 * (b * 2 ^ (L - 1 - t)) := by ring
        omega
    · rw [if_neg hle]
      refine ⟨Q, hQ, hc, hlt, fun _ => ?_⟩
      simp only
      rw [show L - (t + 1) = L - 1 - t by omega]
      omega

lemma divPart_fst_le {Nm b hb L a ha : ℕ} :
    ∀ t, (divPart Nm b hb L (a, ha) t).1 ≤ a := by
  intro t
  induction t with
  | zero => simp [divPart]
  | succ t ih =>
    have hstep : divPart Nm b hb L (a, ha) (t + 1) =
        micro Nm b hb (L - 1 - t) (divPart Nm b hb L (a, ha) t) := rfl
    rw [hstep]
    unfold micro
    split_ifs
    · simp only; omega
    · exact ih

/-- The facts about one Euclid step. -/
lemma estep_spec {Nm L a b ha hb : ℕ} (hN : 1 ≤ Nm) (hha : ha < Nm) (hhb : hb < Nm)
    (ha2 : a < 2 ^ L) :
    ∃ Q r acc : ℕ, estep Nm L (a, b, ha, hb) = (b, r, hb, acc) ∧ a = Q * b + r ∧ r ≤ a ∧
      (1 ≤ b → r < b) ∧ acc < Nm ∧
      ((acc : ℕ) : ZMod Nm) = (ha : ZMod Nm) - (Q : ZMod Nm) * (hb : ZMod Nm) := by
  obtain ⟨Q, hQ, hc, hlt, hr⟩ := divPart_spec (b := b) (L := L) (a := a) hN hhb hha L le_rfl
  refine ⟨Q, (divPart Nm b hb L (a, ha) L).1, (divPart Nm b hb L (a, ha) L).2, rfl, hQ,
    divPart_fst_le L, fun hb1 => ?_, hlt, hc⟩
  have h := hr (lt_of_lt_of_le ha2 (Nat.le_mul_of_pos_left _ hb1))
  simpa using h

/-! ### Invariants of a run of Euclid steps -/

/-- The invariant of a state with respect to the hidden multiplier `d`. -/
structure EInv (Nm L : ℕ) (d : ZMod Nm) (G : ℕ) (s : ℕ × ℕ × ℕ × ℕ) : Prop where
  ha2 : s.1 < 2 ^ L
  hb2 : s.2.1 < 2 ^ L
  hha : s.2.2.1 < Nm
  hhb : s.2.2.2 < Nm
  hgcd : Nat.gcd s.1 s.2.1 = G
  hca : ((s.2.2.1 : ℕ) : ZMod Nm) = (s.1 : ZMod Nm) * d
  hcb : ((s.2.2.2 : ℕ) : ZMod Nm) = (s.2.1 : ZMod Nm) * d

lemma EInv.step {Nm L G : ℕ} {d : ZMod Nm} {s : ℕ × ℕ × ℕ × ℕ} (hN : 1 ≤ Nm)
    (h : EInv Nm L d G s) : EInv Nm L d G (estep Nm L s) := by
  obtain ⟨a, b, ha, hb⟩ := s
  obtain ⟨Q, r, acc, he, hQ, hra, _, hacc, hc⟩ :=
    estep_spec (a := a) (b := b) (ha := ha) (hb := hb) hN h.hha h.hhb h.ha2
  rw [he]
  have hgcd := h.hgcd
  have hca := h.hca
  have hcb := h.hcb
  have h1 := h.ha2
  simp only at hgcd hca hcb h1
  refine ⟨h.hb2, by simp only; omega, h.hhb, hacc, ?_, hcb, ?_⟩
  · simp only
    rw [← hgcd, hQ, Nat.gcd_comm (Q * b + r) b, Nat.gcd_mul_right_add_right]
  · simp only
    rw [hc, hca, hcb]
    have : (a : ZMod Nm) = (Q : ZMod Nm) * (b : ZMod Nm) + (r : ZMod Nm) := by
      conv_lhs => rw [hQ]
      push_cast; ring
    rw [this]; ring

lemma EInv.iterate {Nm L G : ℕ} {d : ZMod Nm} (hN : 1 ≤ Nm) :
    ∀ (n : ℕ) (s : ℕ × ℕ × ℕ × ℕ), EInv Nm L d G s → EInv Nm L d G ((estep Nm L)^[n] s) := by
  intro n
  induction n with
  | zero => intro s h; exact h
  | succ n ih =>
    intro s h
    rw [Function.iterate_succ, Function.comp_apply]
    exact ih _ (h.step hN)

/-- Two steps at least halve the product of the two numbers. -/
lemma two_steps_halve {Nm L G : ℕ} {d : ZMod Nm} {s : ℕ × ℕ × ℕ × ℕ} (hN : 1 ≤ Nm)
    (h : EInv Nm L d G s) :
    2 * ((estep Nm L (estep Nm L s)).1 * (estep Nm L (estep Nm L s)).2.1) ≤ s.1 * s.2.1 := by
  obtain ⟨a, b, ha, hb⟩ := s
  obtain ⟨Q, r, acc, he, hQ, hra, hrb, hacc, hc⟩ :=
    estep_spec (a := a) (b := b) (ha := ha) (hb := hb) hN h.hha h.hhb h.ha2
  have h' := h.step hN
  rw [he] at h' ⊢
  obtain ⟨Q2, r2, acc2, he2, hQ2, hra2, hrb2, _, _⟩ :=
    estep_spec (a := b) (b := r) (ha := hb) (hb := acc) hN h'.hha h'.hhb h'.ha2
  rw [he2]
  simp only
  rcases Nat.eq_zero_or_pos r with hr0 | hr0
  · subst hr0; simp
  · rcases Nat.eq_zero_or_pos b with hb0 | hb0
    · subst hb0
      have hr2 : r2 = 0 := by
        have : Q2 * r + r2 = 0 := hQ2.symm
        omega
      subst hr2; simp
    · have hrlt := hrb hb0
      have hr2lt := hrb2 hr0
      -- the second division has a positive quotient, so twice its remainder is below `b`
      have hQ2pos : 1 ≤ Q2 := by
        rcases Nat.eq_zero_or_pos Q2 with h0 | h0
        · subst h0; omega
        · exact h0
      have hb2 : 2 * r2 < b := by
        have : r ≤ Q2 * r := Nat.le_mul_of_pos_left r hQ2pos
        omega
      calc 2 * (r * r2) = r * (2 * r2) := by ring
        _ ≤ r * b := Nat.mul_le_mul_left r hb2.le
        _ ≤ a * b := Nat.mul_le_mul_right b hra

lemma iterate_two_halve {Nm L G : ℕ} {d : ZMod Nm} (hN : 1 ≤ Nm) :
    ∀ (n : ℕ) (s : ℕ × ℕ × ℕ × ℕ), EInv Nm L d G s →
      2 ^ n * (((estep Nm L)^[2 * n] s).1 * ((estep Nm L)^[2 * n] s).2.1) ≤ s.1 * s.2.1 := by
  intro n
  induction n with
  | zero => intro s _; simp
  | succ n ih =>
    intro s h
    have h2 := (h.step hN).step hN
    have ih' := ih _ h2
    have hh := two_steps_halve hN h
    have hit : (estep Nm L)^[2 * (n + 1)] s = (estep Nm L)^[2 * n] (estep Nm L (estep Nm L s)) := by
      rw [show 2 * (n + 1) = 2 * n + 2 by ring, Function.iterate_add_apply]
      rfl
    rw [hit, pow_succ]
    calc 2 ^ n * 2 * (((estep Nm L)^[2 * n] (estep Nm L (estep Nm L s))).1 *
          ((estep Nm L)^[2 * n] (estep Nm L (estep Nm L s))).2.1)
        = 2 * (2 ^ n * (((estep Nm L)^[2 * n] (estep Nm L (estep Nm L s))).1 *
          ((estep Nm L)^[2 * n] (estep Nm L (estep Nm L s))).2.1)) := by ring
      _ ≤ 2 * ((estep Nm L (estep Nm L s)).1 * (estep Nm L (estep Nm L s)).2.1) :=
          Nat.mul_le_mul_left 2 ih'
      _ ≤ s.1 * s.2.1 := hh

/-- After `4 L` steps one of the two numbers is zero and the other is the gcd. -/
lemma euclid_done {Nm L G : ℕ} {d : ZMod Nm} {s : ℕ × ℕ × ℕ × ℕ} (hN : 1 ≤ Nm)
    (h : EInv Nm L d G s) :
    ((estep Nm L)^[4 * L] s).1 * ((estep Nm L)^[4 * L] s).2.1 = 0 ∧
    ((estep Nm L)^[4 * L] s).1 ^^^ ((estep Nm L)^[4 * L] s).2.1 = G ∧
    ((estep Nm L)^[4 * L] s).1 + ((estep Nm L)^[4 * L] s).2.1 = G := by
  have hI := EInv.iterate (d := d) (G := G) hN (4 * L) s h
  have hh := iterate_two_halve hN (2 * L) s h
  rw [show 2 * (2 * L) = 4 * L by ring] at hh
  obtain ⟨a, b, ha, hb, hst⟩ : ∃ a b ha hb, (estep Nm L)^[4 * L] s = (a, b, ha, hb) :=
    ⟨_, _, _, _, rfl⟩
  rw [hst] at hI hh ⊢
  have hprod : s.1 * s.2.1 < 2 ^ (2 * L) := by
    calc s.1 * s.2.1 < 2 ^ L * 2 ^ L := Nat.mul_lt_mul'' h.ha2 h.hb2
      _ = 2 ^ (2 * L) := by rw [← pow_add]; ring_nf
  simp only at hh ⊢
  have hzero : a * b = 0 := by
    by_contra hne
    have hpos : 1 ≤ a * b := Nat.one_le_iff_ne_zero.mpr hne
    have : 2 ^ (2 * L) ≤ 2 ^ (2 * L) * (a * b) := Nat.le_mul_of_pos_right _ hpos
    omega
  have hg := hI.hgcd
  simp only at hg
  rcases Nat.eq_zero_or_pos a with ha0 | ha0
  · subst ha0
    rw [Nat.gcd_zero_left] at hg
    exact ⟨hzero, by simpa using hg, by simpa using hg⟩
  · have hb0 : b = 0 := by
      rcases Nat.mul_eq_zero.mp hzero with h0 | h0
      · omega
      · exact h0
    subst hb0
    rw [Nat.gcd_zero_right] at hg
    exact ⟨hzero, by simpa using hg, by simpa using hg⟩

/-! ### Correctness of the recovered value -/

/-- The state after a whole number of samples: one of the two numbers is zero, their sum is
the gcd so far, and the residues are the multiples of `d`. -/
structure PInv (Nm L : ℕ) (d : ZMod Nm) (g : ℕ) (s : ℕ × ℕ × ℕ × ℕ) : Prop where
  hsum : s.1 + s.2.1 = g
  hxor : s.1 ^^^ s.2.1 = g
  hha : s.2.2.1 < Nm
  hhb : s.2.2.2 < Nm
  hca : ((s.2.2.1 : ℕ) : ZMod Nm) = (s.1 : ZMod Nm) * d
  hcb : ((s.2.2.2 : ℕ) : ZMod Nm) = (s.2.1 : ZMod Nm) * d

lemma PInv.pair {Nm L g : ℕ} {d : ZMod Nm} {s : ℕ × ℕ × ℕ × ℕ} (hN : 1 ≤ Nm)
    (hNL : Nm < 2 ^ L) (h : PInv Nm L d g s) (hg : g ≤ Nm) (p : ℕ × ℕ) (hu : p.1 < Nm)
    (hv : p.2 < Nm) (hc : ((p.2 : ℕ) : ZMod Nm) = (p.1 : ZMod Nm) * d) :
    PInv Nm L d (Nat.gcd g p.1) (epair Nm L (4 * L) s p) := by
  have hE : EInv Nm L d (Nat.gcd g p.1) (emerge Nm s p.1 p.2) := by
    refine ⟨?_, ?_, Nat.mod_lt _ hN, hv, ?_, ?_, hc⟩
    · show s.1 ^^^ s.2.1 < 2 ^ L
      rw [h.hxor]; omega
    · show p.1 < 2 ^ L
      omega
    · show Nat.gcd (s.1 ^^^ s.2.1) p.1 = Nat.gcd g p.1
      rw [h.hxor]
    · show (((s.2.2.1 + s.2.2.2) % Nm : ℕ) : ZMod Nm) = ((s.1 ^^^ s.2.1 : ℕ) : ZMod Nm) * d
      rw [ZMod.natCast_mod, Nat.cast_add, h.hca, h.hcb, h.hxor, ← h.hsum]
      push_cast; ring
  obtain ⟨_, hx, hs⟩ := euclid_done hN hE
  have hI := EInv.iterate (d := d) (G := Nat.gcd g p.1) hN (4 * L) _ hE
  exact ⟨hs, hx, hI.hha, hI.hhb, hI.hca, hI.hcb⟩

lemma PInv.foldl {Nm L : ℕ} {d : ZMod Nm} (hN : 1 ≤ Nm) (hNL : Nm < 2 ^ L) :
    ∀ (uvs : List (ℕ × ℕ)) (g : ℕ) (s : ℕ × ℕ × ℕ × ℕ), PInv Nm L d g s → g ≤ Nm →
      (∀ p ∈ uvs, p.1 < Nm ∧ p.2 < Nm ∧ ((p.2 : ℕ) : ZMod Nm) = (p.1 : ZMod Nm) * d) →
      PInv Nm L d ((uvs.map Prod.fst).foldl Nat.gcd g) (uvs.foldl (epair Nm L (4 * L)) s) := by
  intro uvs
  induction uvs with
  | nil => intro g s h _ _; exact h
  | cons p rest ih =>
    intro g s h hg hall
    obtain ⟨hu, hv, hc⟩ := hall p List.mem_cons_self
    rw [List.map_cons, List.foldl_cons, List.foldl_cons]
    refine ih _ _ (h.pair hN hNL hg p hu hv hc) ?_ (fun q hq => hall q (List.mem_cons_of_mem p hq))
    rcases Nat.eq_zero_or_pos g with h0 | h0
    · subst h0; rw [Nat.gcd_zero_left]; omega
    · exact le_trans (Nat.gcd_le_left _ h0) hg

/-- The recovered value is the multiplier whenever the samples are consistent and their first
components, together with `N`, are coprime. -/
theorem gcdRec_correct (N W : ℕ) [NeZero N] (hN : 1 ≤ N) (hNW : N < 2 ^ W) (d : ZMod N)
    (uvs : List (ℕ × ℕ))
    (hall : ∀ p ∈ uvs, p.1 < N ∧ p.2 < N ∧ ((p.2 : ℕ) : ZMod N) = (p.1 : ZMod N) * d)
    (hg : List.foldl Nat.gcd N (uvs.map Prod.fst) = 1) :
    gcdRec N W uvs = ZMod.val d := by
  have hNL : N < 2 ^ (W + 1) := lt_of_lt_of_le hNW (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h0 : PInv N (W + 1) d N (N, 0, 0, 0) :=
    ⟨by simp, by simp, hN, hN, by simp, by simp⟩
  have h := PInv.foldl (L := W + 1) hN hNL uvs N (N, 0, 0, 0) h0 le_rfl hall
  rw [hg] at h
  obtain ⟨a, b, ha, hb, hst⟩ : ∃ a b ha hb,
      uvs.foldl (epair N (W + 1) (4 * (W + 1))) (N, 0, 0, 0) = (a, b, ha, hb) :=
    ⟨_, _, _, _, rfl⟩
  rw [hst] at h
  have hsum := h.hsum
  have hca := h.hca
  have hcb := h.hcb
  simp only at hsum hca hcb
  have hcast : (((ha + hb) % N : ℕ) : ZMod N) = d := by
    rw [ZMod.natCast_mod, Nat.cast_add, hca, hcb, ← add_mul, ← Nat.cast_add, hsum]
    simp
  have hval : (ha + hb) % N = ZMod.val d := by
    rw [← hcast, ZMod.val_natCast, Nat.mod_mod]
  unfold gcdRec recVal
  rw [hst]
  simp only
  rw [hval, Nat.mod_eq_of_lt (lt_trans (ZMod.val_lt d) hNW)]

end Euclid

end GR

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace GR

open GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity FA

section Program

/-! ### Values of registers and single steps -/

/-- The value of register `i`. -/
def V (vs : List ℕ) (i : ℕ) : ℕ := vs[i]?.getD 0

lemma V_snoc_lt {vs : List ℕ} {w i : ℕ} (h : i < vs.length) : V (vs ++ [w]) i = V vs i := by
  unfold V; rw [List.getElem?_append_left h]

lemma V_append_lt {vs l : List ℕ} {i : ℕ} (h : i < vs.length) : V (vs ++ l) i = V vs i := by
  unfold V; rw [List.getElem?_append_left h]

lemma V_append_right (vs l : List ℕ) (k : ℕ) : V (vs ++ l) (vs.length + k) = V l k := by
  unfold V; rw [List.getElem?_append_right (by omega)]; simp

lemma Run.V_lt {Nm L nin : ℕ} {inp : ℕ → ℕ} {vs vs' : List ℕ} {prog : List Ins}
    (h : Run Nm L nin inp vs prog vs') {i : ℕ} (hi : i < vs.length) : V vs' i = V vs i := by
  induction h with
  | nil vs => rfl
  | @cons vs vs' ins rest _ _ ih =>
    rw [ih (by rw [List.length_append, List.length_singleton]; omega), V_snoc_lt hi]

lemma Run.snoc {Nm L nin : ℕ} {inp : ℕ → ℕ} {vs vs' : List ℕ} {prog : List Ins}
    (h : Run Nm L nin inp vs prog vs') {ins : Ins} (hok : InsOk Nm L nin vs' ins) :
    Run Nm L nin inp vs (prog ++ [ins]) (vs' ++ [insVal Nm inp vs' ins]) :=
  h.append (Run.cons hok (Run.nil _))

/-! ### Side conditions of the instructions -/

lemma ok_nop {Nm L nin : ℕ} {vs : List ℕ} (a b c : ℕ) : InsOk Nm L nin vs (0, a, b, c) :=
  ⟨trivial, trivial⟩

lemma ok_const {Nm L nin : ℕ} {vs : List ℕ} (a b c : ℕ) : InsOk Nm L nin vs (1, a, b, c) :=
  ⟨trivial, trivial⟩

lemma ok_inp {Nm L nin : ℕ} {vs : List ℕ} {a : ℕ} (b c : ℕ) (h : a < nin) :
    InsOk Nm L nin vs (2, a, b, c) :=
  ⟨(show a < nin from h), trivial⟩

lemma ok_mov {Nm L nin : ℕ} {vs : List ℕ} {a : ℕ} (b c : ℕ) (h : a < vs.length) :
    InsOk Nm L nin vs (3, a, b, c) :=
  ⟨(show a < vs.length from h), trivial⟩

lemma ok_xor {Nm L nin : ℕ} {vs : List ℕ} {a b : ℕ} (c : ℕ) (ha : a < vs.length)
    (hb : b < vs.length) : InsOk Nm L nin vs (4, a, b, c) :=
  ⟨(show a < vs.length ∧ b < vs.length from ⟨ha, hb⟩), trivial⟩

lemma ok_modadd {Nm L nin : ℕ} {vs : List ℕ} {a b : ℕ} (c : ℕ) (ha : a < vs.length)
    (hb : b < vs.length) (hab : a ≠ b) (hxa : V vs a < Nm) (hxb : V vs b < Nm) :
    InsOk Nm L nin vs (5, a, b, c) :=
  ⟨(show a < vs.length ∧ b < vs.length ∧ a ≠ b from ⟨ha, hb, hab⟩),
    (show vs[a]?.getD 0 < Nm ∧ vs[b]?.getD 0 < Nm from ⟨hxa, hxb⟩)⟩

lemma ok_modsub {Nm L nin : ℕ} {vs : List ℕ} {a b : ℕ} (c : ℕ) (ha : a < vs.length)
    (hb : b < vs.length) (hxa : V vs a < Nm) (hxb : V vs b < Nm) :
    InsOk Nm L nin vs (6, a, b, c) :=
  ⟨(show a < vs.length ∧ b < vs.length from ⟨ha, hb⟩),
    (show vs[a]?.getD 0 < Nm ∧ vs[b]?.getD 0 < Nm from ⟨hxa, hxb⟩)⟩

lemma ok_ge {Nm L nin : ℕ} {vs : List ℕ} {a b c : ℕ} (ha : a < vs.length)
    (hb : b < vs.length) (hc : c ≤ L) : InsOk Nm L nin vs (7, a, b, c) :=
  ⟨(show a < vs.length ∧ b < vs.length ∧ c ≤ L from ⟨ha, hb, hc⟩), trivial⟩

lemma ok_csub {Nm L nin : ℕ} {vs : List ℕ} {a b c : ℕ} (ha : a < vs.length)
    (hb : b < vs.length) (hc : c ≤ L) : InsOk Nm L nin vs (8, a, b, c) :=
  ⟨(show a < vs.length ∧ b < vs.length ∧ c ≤ L from ⟨ha, hb, hc⟩), trivial⟩

lemma ok_mux {Nm L nin : ℕ} {vs : List ℕ} {a b c : ℕ} (ha : a < vs.length)
    (hb : b < vs.length) (hc : c < vs.length) (hab : a ≠ b) (hac : a ≠ c) :
    InsOk Nm L nin vs (9, a, b, c) :=
  ⟨(show a < vs.length ∧ b < vs.length ∧ c < vs.length ∧ a ≠ b ∧ a ≠ c from
    ⟨ha, hb, hc, hab, hac⟩), trivial⟩

lemma val_mov (Nm : ℕ) (inp : ℕ → ℕ) (vs : List ℕ) (a b c : ℕ) :
    insVal Nm inp vs (3, a, b, c) = V vs a := rfl

lemma val_modadd (Nm : ℕ) (inp : ℕ → ℕ) (vs : List ℕ) (a b c : ℕ) :
    insVal Nm inp vs (5, a, b, c) = (V vs a + V vs b) % Nm := rfl

/-! ### The doubling chain -/

def dblProg (fuel : List ℕ) (n m : ℕ) : List Ins :=
  (3, n - 1, 0, 0) ::
    (rangeFuel fuel m).flatMap (fun j => [(3, n + 2 * j, 0, 0), (5, n + 2 * j, n + 2 * j + 1, 0)])

lemma dblProg_succ {N n m : ℕ} (hm : m + 1 ≤ N) :
    dblProg (List.range N) n (m + 1) =
      dblProg (List.range N) n m ++ [(3, n + 2 * m, 0, 0), (5, n + 2 * m, n + 2 * m + 1, 0)] := by
  unfold dblProg
  rw [rangeFuel_eq_range hm, rangeFuel_eq_range (by omega : m ≤ N), List.range_succ,
    List.flatMap_append, List.flatMap_singleton, List.cons_append]

lemma dbl_run {Nm L nin N : ℕ} {inp : ℕ → ℕ} (hNm : 1 ≤ Nm) {vs : List ℕ} {hb : ℕ}
    (hn : 1 ≤ vs.length) (hV : V vs (vs.length - 1) = hb) (hhb : hb < Nm) :
    ∀ m, m ≤ N → ∃ vs' : List ℕ, vs'.length = vs.length + 2 * m + 1 ∧
      Run Nm L nin inp vs (dblProg (List.range N) vs.length m) vs' ∧
      ∀ j ≤ m, V vs' (vs.length + 2 * j) = dbl Nm hb j := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨vs ++ [hb], by simp, ?_, fun j hj => ?_⟩
    · have h0 : dblProg (List.range N) vs.length 0 = [(3, vs.length - 1, 0, 0)] := by
        unfold dblProg; rw [rangeFuel_eq_range (Nat.zero_le N)]; rfl
      rw [h0, ← hV, ← val_mov Nm inp vs (vs.length - 1) 0 0]
      exact Run.cons (ok_mov 0 0 (by omega)) (Run.nil _)
    · have hj0 : j = 0 := by omega
      subst hj0
      have := V_append_right vs [hb] 0
      simpa [V, dbl] using this
  | succ m ih =>
    intro hm
    obtain ⟨vs1, hlen1, hrun1, hval1⟩ := ih (by omega)
    have hd : V vs1 (vs.length + 2 * m) = dbl Nm hb m := hval1 m le_rfl
    have hlt := dbl_lt hNm hhb m
    -- copy of the last entry, then its double
    have hrun2 := hrun1.snoc (ins := (3, vs.length + 2 * m, 0, 0)) (ok_mov 0 0 (by omega))
    rw [val_mov, hd] at hrun2
    have hlen2 : (vs1 ++ [dbl Nm hb m]).length = vs.length + 2 * m + 2 := by
      rw [List.length_append, List.length_singleton, hlen1]
    have hv2a : V (vs1 ++ [dbl Nm hb m]) (vs.length + 2 * m) = dbl Nm hb m := by
      rw [V_snoc_lt (by omega), hd]
    have hv2b : V (vs1 ++ [dbl Nm hb m]) (vs.length + 2 * m + 1) = dbl Nm hb m := by
      have := V_append_right vs1 [dbl Nm hb m] 0
      rw [hlen1] at this
      simpa [V] using this
    have hrun3 := hrun2.snoc (ins := (5, vs.length + 2 * m, vs.length + 2 * m + 1, 0))
      (ok_modadd 0 (by omega) (by omega) (by omega) (by rw [hv2a]; exact hlt)
        (by rw [hv2b]; exact hlt))
    rw [val_modadd, hv2a, hv2b] at hrun3
    refine ⟨vs1 ++ [dbl Nm hb m] ++ [(dbl Nm hb m + dbl Nm hb m) % Nm], ?_, ?_, fun j hj => ?_⟩
    · rw [List.length_append, List.length_singleton, hlen2]; omega
    · rw [dblProg_succ hm]
      have : dblProg (List.range N) vs.length m ++
          [(3, vs.length + 2 * m, 0, 0), (5, vs.length + 2 * m, vs.length + 2 * m + 1, 0)] =
          dblProg (List.range N) vs.length m ++ [(3, vs.length + 2 * m, 0, 0)] ++
            [(5, vs.length + 2 * m, vs.length + 2 * m + 1, 0)] := by simp
      rw [this]
      exact hrun3
    · by_cases hjm : j ≤ m
      · rw [V_snoc_lt (by omega), V_snoc_lt (by omega)]
        exact hval1 j hjm
      · have hj1 : j = m + 1 := by omega
        subst hj1
        have := V_append_right (vs1 ++ [dbl Nm hb m]) [(dbl Nm hb m + dbl Nm hb m) % Nm] 0
        rw [hlen2] at this
        rw [show vs.length + 2 * (m + 1) = vs.length + 2 * m + 2 + 0 by omega, this]
        simp [V, dbl]

/-! ### The division rounds -/

lemma V_snoc_eq {vs : List ℕ} {w i : ℕ} (h : i = vs.length) : V (vs ++ [w]) i = w := by
  subst h; unfold V; simp

lemma val_nop (Nm : ℕ) (inp : ℕ → ℕ) (vs : List ℕ) (a b c : ℕ) :
    insVal Nm inp vs (0, a, b, c) = 0 := rfl

lemma val_const (Nm : ℕ) (inp : ℕ → ℕ) (vs : List ℕ) (a b c : ℕ) :
    insVal Nm inp vs (1, a, b, c) = Nm := rfl

lemma val_inp (Nm : ℕ) (inp : ℕ → ℕ) (vs : List ℕ) (a b c : ℕ) :
    insVal Nm inp vs (2, a, b, c) = inp a := rfl

lemma val_xor (Nm : ℕ) (inp : ℕ → ℕ) (vs : List ℕ) (a b c : ℕ) :
    insVal Nm inp vs (4, a, b, c) = V vs a ^^^ V vs b := rfl

lemma val_modsub (Nm : ℕ) (inp : ℕ → ℕ) (vs : List ℕ) (a b c : ℕ) :
    insVal Nm inp vs (6, a, b, c) = (Nm + V vs a - V vs b) % Nm := rfl

lemma val_ge (Nm : ℕ) (inp : ℕ → ℕ) (vs : List ℕ) (a b c : ℕ) :
    insVal Nm inp vs (7, a, b, c) = if V vs b * 2 ^ c ≤ V vs a then 1 else 0 := rfl

lemma val_csub (Nm : ℕ) (inp : ℕ → ℕ) (vs : List ℕ) (a b c : ℕ) :
    insVal Nm inp vs (8, a, b, c) =
      if V vs b * 2 ^ c ≤ V vs a then V vs a - V vs b * 2 ^ c else V vs a := rfl

lemma val_mux (Nm : ℕ) (inp : ℕ → ℕ) (vs : List ℕ) (a b c : ℕ) :
    insVal Nm inp vs (9, a, b, c) = if (V vs a).testBit 0 then V vs b else V vs c := rfl

def microProg (fuel : List ℕ) (L n n3 m : ℕ) : List Ins :=
  (rangeFuel fuel m).flatMap (fun t =>
    [(7, n3 + 4 * t - 3, n - 3, L - 1 - t), (8, n3 + 4 * t - 3, n - 3, L - 1 - t),
     (6, n3 + 4 * t - 1, n + 2 * (L - 1 - t), 0),
     (9, n3 + 4 * t, n3 + 4 * t + 2, n3 + 4 * t - 1)])

lemma microProg_succ {N L n n3 m : ℕ} (hm : m + 1 ≤ N) :
    microProg (List.range N) L n n3 (m + 1) =
      microProg (List.range N) L n n3 m ++
        [(7, n3 + 4 * m - 3, n - 3, L - 1 - m)] ++ [(8, n3 + 4 * m - 3, n - 3, L - 1 - m)] ++
        [(6, n3 + 4 * m - 1, n + 2 * (L - 1 - m), 0)] ++
        [(9, n3 + 4 * m, n3 + 4 * m + 2, n3 + 4 * m - 1)] := by
  unfold microProg
  rw [rangeFuel_eq_range hm, rangeFuel_eq_range (by omega : m ≤ N), List.range_succ,
    List.flatMap_append, List.flatMap_singleton]
  simp

set_option maxHeartbeats 1000000 in
lemma micro_run {Nm L nin N : ℕ} {inp : ℕ → ℕ} (hNm : 1 ≤ Nm) {vs : List ℕ}
    {n b hb r0 acc0 : ℕ} (hn : 4 ≤ n) (hlen : n + 2 * L + 3 ≤ vs.length)
    (hbv : V vs (n - 3) = b) (hD : ∀ j < L, V vs (n + 2 * j) = dbl Nm hb j) (hhb : hb < Nm)
    (hr0 : V vs (vs.length - 3) = r0) (hacc0 : V vs (vs.length - 1) = acc0)
    (hacc0lt : acc0 < Nm) :
    ∀ t, t ≤ L → t ≤ N → ∃ vs' : List ℕ, vs'.length = vs.length + 4 * t ∧
      Run Nm L nin inp vs (microProg (List.range N) L n vs.length t) vs' ∧
      V vs' (vs.length + 4 * t - 3) = (divPart Nm b hb L (r0, acc0) t).1 ∧
      V vs' (vs.length + 4 * t - 1) = (divPart Nm b hb L (r0, acc0) t).2 ∧
      (divPart Nm b hb L (r0, acc0) t).2 < Nm := by
  intro t
  induction t with
  | zero =>
    intro _ _
    refine ⟨vs, by omega, ?_, by simpa [divPart] using hr0, by simpa [divPart] using hacc0,
      by simpa [divPart] using hacc0lt⟩
    have h0 : microProg (List.range N) L n vs.length 0 = [] := by
      unfold microProg; rw [rangeFuel_eq_range (Nat.zero_le N)]; rfl
    rw [h0]; exact Run.nil _
  | succ t ih =>
    intro htL htN
    obtain ⟨vs1, hlen1, hrun1, hr, hacc, hacclt⟩ := ih (by omega) (by omega)
    obtain ⟨r, acc, hra⟩ : ∃ r acc, divPart Nm b hb L (r0, acc0) t = (r, acc) := ⟨_, _, rfl⟩
    rw [hra] at hr hacc hacclt
    simp only at hr hacc hacclt
    have hb1 : V vs1 (n - 3) = b := by rw [hrun1.V_lt (by omega)]; exact hbv
    have hD1 : V vs1 (n + 2 * (L - 1 - t)) = dbl Nm hb (L - 1 - t) := by
      rw [hrun1.V_lt (by omega)]; exact hD _ (by omega)
    have hdlt := dbl_lt hNm hhb (L - 1 - t)
    -- the comparison bit
    have hrun2 := hrun1.snoc (ins := (7, vs.length + 4 * t - 3, n - 3, L - 1 - t))
      (ok_ge (by omega) (by omega) (by omega))
    rw [val_ge, hb1, hr] at hrun2
    obtain ⟨q, hq⟩ : ∃ q : ℕ, (if b * 2 ^ (L - 1 - t) ≤ r then 1 else 0) = q := ⟨_, rfl⟩
    rw [hq] at hrun2
    -- the new remainder
    have hrun3 := hrun2.snoc (ins := (8, vs.length + 4 * t - 3, n - 3, L - 1 - t))
      (ok_csub (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])) (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])) (by omega))
    rw [val_csub, V_snoc_lt (by omega), V_snoc_lt (by omega), hb1, hr] at hrun3
    obtain ⟨r', hr'⟩ : ∃ r' : ℕ,
        (if b * 2 ^ (L - 1 - t) ≤ r then r - b * 2 ^ (L - 1 - t) else r) = r' := ⟨_, rfl⟩
    rw [hr'] at hrun3
    -- the candidate residue
    have hrun4 := hrun3.snoc (ins := (6, vs.length + 4 * t - 1, n + 2 * (L - 1 - t), 0))
      (ok_modsub 0 (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])) (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton]))
        (by rw [V_snoc_lt (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])), V_snoc_lt (by omega), hacc]; exact hacclt)
        (by rw [V_snoc_lt (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])), V_snoc_lt (by omega), hD1]; exact hdlt))
    rw [val_modsub, V_snoc_lt (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])), V_snoc_lt (by omega),
      V_snoc_lt (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])), V_snoc_lt (by omega), hacc, hD1] at hrun4
    obtain ⟨sr, hsr⟩ : ∃ sr : ℕ, (Nm + acc - dbl Nm hb (L - 1 - t)) % Nm = sr := ⟨_, rfl⟩
    rw [hsr] at hrun4
    -- the selection
    have hrun5 := hrun4.snoc
      (ins := (9, vs.length + 4 * t, vs.length + 4 * t + 2, vs.length + 4 * t - 1))
      (ok_mux (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])) (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])) (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])) (by omega) (by omega))
    rw [val_mux, V_snoc_lt (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])), V_snoc_lt (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])), V_snoc_eq (by omega),
      V_snoc_eq (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])), V_snoc_lt (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])), V_snoc_lt (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])),
      V_snoc_lt (by omega), hacc] at hrun5
    refine ⟨vs1 ++ [q] ++ [r'] ++ [sr] ++ [if q.testBit 0 then sr else acc], by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton]), ?_,
      ?_, ?_, ?_⟩
    · rw [microProg_succ htN]
      exact hrun5
    · rw [V_snoc_lt (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])), V_snoc_lt (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])), V_snoc_eq (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton]))]
      have hst : divPart Nm b hb L (r0, acc0) (t + 1) =
          micro Nm b hb (L - 1 - t) (divPart Nm b hb L (r0, acc0) t) := rfl
      rw [hst, hra, ← hr']
      unfold micro
      split_ifs <;> rfl
    · rw [V_snoc_eq (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton]))]
      have hst : divPart Nm b hb L (r0, acc0) (t + 1) =
          micro Nm b hb (L - 1 - t) (divPart Nm b hb L (r0, acc0) t) := rfl
      rw [hst, hra, ← hq, ← hsr]
      unfold micro
      by_cases hle : b * 2 ^ (L - 1 - t) ≤ r
      · simp [hle]
      · simp [hle]
    · have hst : divPart Nm b hb L (r0, acc0) (t + 1) =
          micro Nm b hb (L - 1 - t) (divPart Nm b hb L (r0, acc0) t) := rfl
      rw [hst, hra]
      unfold micro
      split_ifs
      · exact Nat.mod_lt _ hNm
      · exact hacclt

/-! ### One Euclid step -/

/-- The state held by the last four registers. -/
def st4 (vs : List ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (V vs (vs.length - 4), V vs (vs.length - 3), V vs (vs.length - 2), V vs (vs.length - 1))

def stepProg (fuel : List ℕ) (L n : ℕ) : List Ins :=
  dblProg fuel n (L - 1) ++ [(0, 0, 0, 0), (3, n - 4, 0, 0), (0, 0, 0, 0), (3, n - 2, 0, 0)] ++
  microProg fuel L n (n + 2 * L + 3) L ++
  [(3, n - 3, 0, 0), (3, n + 6 * L, 0, 0), (3, n - 1, 0, 0), (3, n + 6 * L + 2, 0, 0)]

set_option maxHeartbeats 1000000 in
lemma step_run {Nm L nin N : ℕ} {inp : ℕ → ℕ} (hN : L ≤ N) (hNm : 1 ≤ Nm) (hL : 1 ≤ L)
    {vs : List ℕ} (hlen : 4 ≤ vs.length) (hha : (st4 vs).2.2.1 < Nm)
    (hhb : (st4 vs).2.2.2 < Nm) :
    ∃ vs' : List ℕ, vs'.length = vs.length + (6 * L + 7) ∧
      Run Nm L nin inp vs (stepProg (List.range N) L vs.length) vs' ∧
      st4 vs' = estep Nm L (st4 vs) := by
  obtain ⟨a, ha'⟩ : ∃ a, V vs (vs.length - 4) = a := ⟨_, rfl⟩
  obtain ⟨b, hb'⟩ : ∃ b, V vs (vs.length - 3) = b := ⟨_, rfl⟩
  obtain ⟨ha, hha'⟩ : ∃ ha, V vs (vs.length - 2) = ha := ⟨_, rfl⟩
  obtain ⟨hb, hhb'⟩ : ∃ hb, V vs (vs.length - 1) = hb := ⟨_, rfl⟩
  have hst : st4 vs = (a, b, ha, hb) := by unfold st4; rw [ha', hb', hha', hhb']
  rw [hst] at hha hhb ⊢
  simp only at hha hhb
  -- the doubling chain
  obtain ⟨vsA, hlenA, hrunA, hvalA⟩ := dbl_run (L := L) (nin := nin) (inp := inp) (N := N)
    hNm (by omega) hhb' hhb (L - 1) (by omega)
  -- copies of `a` and `ha` in the positions expected by the rounds
  have hrunB1 := hrunA.snoc (ins := (0, 0, 0, 0)) (ok_nop 0 0 0)
  rw [val_nop] at hrunB1
  have hrunB2 := hrunB1.snoc (ins := (3, vs.length - 4, 0, 0)) (ok_mov 0 0 (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])))
  rw [val_mov, V_snoc_lt (by omega), hrunA.V_lt (by omega), ha'] at hrunB2
  have hrunB3 := hrunB2.snoc (ins := (0, 0, 0, 0)) (ok_nop 0 0 0)
  rw [val_nop] at hrunB3
  have hrunB4 := hrunB3.snoc (ins := (3, vs.length - 2, 0, 0)) (ok_mov 0 0 (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])))
  rw [val_mov, V_snoc_lt (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])), V_snoc_lt (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])), V_snoc_lt (by omega),
    hrunA.V_lt (by omega), hha'] at hrunB4
  obtain ⟨vsB, hvsB⟩ : ∃ vsB, vsA ++ [0] ++ [a] ++ [0] ++ [ha] = vsB := ⟨_, rfl⟩
  rw [hvsB] at hrunB4
  have hlenB : vsB.length = vs.length + 2 * L + 3 := by rw [← hvsB]; (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])
  have hBlt : ∀ i, i < vsA.length → V vsB i = V vsA i := fun i hi => by
    rw [← hvsB, V_snoc_lt (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])), V_snoc_lt (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])), V_snoc_lt (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])),
      V_snoc_lt hi]
  -- the rounds
  obtain ⟨vsC, hlenC, hrunC, hrC, haccC, _⟩ := micro_run (L := L) (nin := nin) (inp := inp)
    (N := N) hNm (vs := vsB) (n := vs.length) (b := b) (hb := hb) (r0 := a) (acc0 := ha) hlen
    (by omega)
    (by rw [hBlt _ (by omega), hrunA.V_lt (by omega)]; exact hb')
    (fun j hj => by rw [hBlt _ (by omega)]; exact hvalA j (by omega))
    hhb
    (by rw [← hvsB, V_snoc_lt (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])), V_snoc_lt (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])),
      V_snoc_eq (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton]))])
    (by rw [← hvsB, V_snoc_eq (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton]))])
    hha L le_rfl hN
  rw [hlenB] at hrunC hrC haccC hlenC
  have hCb : V vsC (vs.length - 3) = b := by
    rw [hrunC.V_lt (by omega), hBlt _ (by omega), hrunA.V_lt (by omega)]; exact hb'
  have hChb : V vsC (vs.length - 1) = hb := by
    rw [hrunC.V_lt (by omega), hBlt _ (by omega), hrunA.V_lt (by omega)]; exact hhb'
  obtain ⟨rL, hrL⟩ : ∃ rL, (divPart Nm b hb L (a, ha) L).1 = rL := ⟨_, rfl⟩
  obtain ⟨aL, haL⟩ : ∃ aL, (divPart Nm b hb L (a, ha) L).2 = aL := ⟨_, rfl⟩
  rw [hrL] at hrC
  rw [haL] at haccC
  have hrunBC := hrunB4.append hrunC
  -- the new state
  have hrunD1 := hrunBC.snoc (ins := (3, vs.length - 3, 0, 0)) (ok_mov 0 0 (by omega))
  rw [val_mov, hCb] at hrunD1
  have hrunD2 := hrunD1.snoc (ins := (3, vs.length + 6 * L, 0, 0)) (ok_mov 0 0 (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])))
  rw [val_mov, V_snoc_lt (by omega),
    show vs.length + 6 * L = vs.length + 2 * L + 3 + 4 * L - 3 by omega, hrC] at hrunD2
  have hrunD3 := hrunD2.snoc (ins := (3, vs.length - 1, 0, 0)) (ok_mov 0 0 (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])))
  rw [val_mov, V_snoc_lt (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])), V_snoc_lt (by omega), hChb] at hrunD3
  have hrunD4 := hrunD3.snoc (ins := (3, vs.length + 6 * L + 2, 0, 0))
    (ok_mov 0 0 (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])))
  rw [val_mov, V_snoc_lt (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])), V_snoc_lt (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])), V_snoc_lt (by omega),
    show vs.length + 6 * L + 2 = vs.length + 2 * L + 3 + 4 * L - 1 by omega, haccC] at hrunD4
  refine ⟨vsC ++ [b] ++ [rL] ++ [hb] ++ [aL], by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton]), ?_, ?_⟩
  · have hprog : stepProg (List.range N) L vs.length =
        dblProg (List.range N) vs.length (L - 1) ++ [(0, 0, 0, 0)] ++ [(3, vs.length - 4, 0, 0)] ++
          [(0, 0, 0, 0)] ++ [(3, vs.length - 2, 0, 0)] ++
          microProg (List.range N) L vs.length (vs.length + 2 * L + 3) L ++
          [(3, vs.length - 3, 0, 0)] ++ [(3, vs.length + 2 * L + 3 + 4 * L - 3, 0, 0)] ++
          [(3, vs.length - 1, 0, 0)] ++ [(3, vs.length + 2 * L + 3 + 4 * L - 1, 0, 0)] := by
      unfold stepProg
      rw [show vs.length + 2 * L + 3 + 4 * L - 3 = vs.length + 6 * L by omega,
        show vs.length + 2 * L + 3 + 4 * L - 1 = vs.length + 6 * L + 2 by omega]
      simp
    rw [hprog]
    exact hrunD4
  · unfold st4 estep
    have hl : (vsC ++ [b] ++ [rL] ++ [hb] ++ [aL]).length = vsC.length + 4 := by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])
    rw [hl, V_snoc_lt (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])), V_snoc_lt (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])), V_snoc_lt (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])),
      V_snoc_eq (by omega), V_snoc_lt (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])), V_snoc_lt (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])),
      V_snoc_eq (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])), V_snoc_lt (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])), V_snoc_eq (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])),
      V_snoc_eq (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton]))]
    simp only
    rw [hrL, haL]

/-! ### Runs of steps, sample pairs, and the whole program -/

lemma estep_res_lt {Nm L : ℕ} (hNm : 1 ≤ Nm) {s : ℕ × ℕ × ℕ × ℕ} (hha : s.2.2.1 < Nm)
    (hhb : s.2.2.2 < Nm) : (estep Nm L s).2.2.1 < Nm ∧ (estep Nm L s).2.2.2 < Nm := by
  obtain ⟨a, b, ha, hb⟩ := s
  obtain ⟨Q, _, _, hlt, _⟩ := divPart_spec (b := b) (L := L) (a := a) hNm hhb hha L le_rfl
  exact ⟨hhb, hlt⟩

def stepsProg (fuel : List ℕ) (L n m : ℕ) : List Ins :=
  (rangeFuel fuel m).flatMap (fun s => stepProg fuel L (n + s * (6 * L + 7)))

lemma stepsProg_succ {N L n m : ℕ} (hm : m + 1 ≤ N) :
    stepsProg (List.range N) L n (m + 1) =
      stepsProg (List.range N) L n m ++ stepProg (List.range N) L (n + m * (6 * L + 7)) := by
  unfold stepsProg
  rw [rangeFuel_eq_range hm, rangeFuel_eq_range (by omega : m ≤ N), List.range_succ,
    List.flatMap_append, List.flatMap_singleton]

lemma steps_run {Nm L nin N : ℕ} {inp : ℕ → ℕ} (hN : L ≤ N) (hNm : 1 ≤ Nm) (hL : 1 ≤ L)
    {vs : List ℕ} (hlen : 4 ≤ vs.length) (hha : (st4 vs).2.2.1 < Nm)
    (hhb : (st4 vs).2.2.2 < Nm) :
    ∀ m, m ≤ N → ∃ vs' : List ℕ, vs'.length = vs.length + m * (6 * L + 7) ∧
      Run Nm L nin inp vs (stepsProg (List.range N) L vs.length m) vs' ∧
      st4 vs' = (estep Nm L)^[m] (st4 vs) ∧ (st4 vs').2.2.1 < Nm ∧ (st4 vs').2.2.2 < Nm := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨vs, by omega, ?_, rfl, hha, hhb⟩
    have h0 : stepsProg (List.range N) L vs.length 0 = [] := by
      unfold stepsProg; rw [rangeFuel_eq_range (Nat.zero_le N)]; rfl
    rw [h0]; exact Run.nil _
  | succ m ih =>
    intro hm
    obtain ⟨vs1, hlen1, hrun1, hst1, hha1, hhb1⟩ := ih (by omega)
    obtain ⟨vs2, hlen2, hrun2, hst2⟩ := step_run (nin := nin) (inp := inp) hN hNm hL
      (vs := vs1) (by omega) hha1 hhb1
    rw [hlen1] at hrun2
    have hb2 := estep_res_lt (L := L) hNm hha1 hhb1
    rw [← hst2] at hb2
    refine ⟨vs2, ?_, ?_, ?_, hb2.1, hb2.2⟩
    · rw [hlen2, hlen1, Nat.add_mul]; omega
    · rw [stepsProg_succ hm]; exact hrun1.append hrun2
    · rw [hst2, hst1, Function.iterate_succ_apply']

def mergeProg (n i : ℕ) : List Ins :=
  [(4, n - 4, n - 3, 0), (2, 2 * i, 0, 0), (5, n - 2, n - 1, 0), (2, 2 * i + 1, 0, 0)]

lemma merge_run {Nm L nin : ℕ} {inp : ℕ → ℕ} {vs : List ℕ} (hlen : 4 ≤ vs.length)
    (hha : (st4 vs).2.2.1 < Nm) (hhb : (st4 vs).2.2.2 < Nm) {i : ℕ} (hi : 2 * i + 1 < nin) :
    ∃ vs' : List ℕ, vs'.length = vs.length + 4 ∧
      Run Nm L nin inp vs (mergeProg vs.length i) vs' ∧
      st4 vs' = emerge Nm (st4 vs) (inp (2 * i)) (inp (2 * i + 1)) := by
  have hha' : V vs (vs.length - 2) < Nm := hha
  have hhb' : V vs (vs.length - 1) < Nm := hhb
  have h1 := (Run.nil (Nm := Nm) (L := L) (nin := nin) (inp := inp) vs).snoc
    (ins := (4, vs.length - 4, vs.length - 3, 0)) (ok_xor 0 (by omega) (by omega))
  rw [val_xor] at h1
  have h2 := h1.snoc (ins := (2, 2 * i, 0, 0)) (ok_inp 0 0 (by omega))
  rw [val_inp] at h2
  have h3 := h2.snoc (ins := (5, vs.length - 2, vs.length - 1, 0))
    (ok_modadd 0 (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])) (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])) (by omega)
      (by rw [V_snoc_lt (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])), V_snoc_lt (by omega)]; exact hha')
      (by rw [V_snoc_lt (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])), V_snoc_lt (by omega)]; exact hhb'))
  rw [val_modadd, V_snoc_lt (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])), V_snoc_lt (by omega), V_snoc_lt (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])),
    V_snoc_lt (by omega)] at h3
  have h4 := h3.snoc (ins := (2, 2 * i + 1, 0, 0)) (ok_inp 0 0 hi)
  rw [val_inp] at h4
  refine ⟨vs ++ [V vs (vs.length - 4) ^^^ V vs (vs.length - 3)] ++ [inp (2 * i)] ++
    [(V vs (vs.length - 2) + V vs (vs.length - 1)) % Nm] ++ [inp (2 * i + 1)], ?_, ?_, ?_⟩
  · (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])
  · have hp : mergeProg vs.length i = [] ++ [(4, vs.length - 4, vs.length - 3, 0)] ++
        [(2, 2 * i, 0, 0)] ++ [(5, vs.length - 2, vs.length - 1, 0)] ++
        [(2, 2 * i + 1, 0, 0)] := rfl
    rw [hp]
    exact h4
  · unfold st4 emerge
    have hl : (vs ++ [V vs (vs.length - 4) ^^^ V vs (vs.length - 3)] ++ [inp (2 * i)] ++
        [(V vs (vs.length - 2) + V vs (vs.length - 1)) % Nm] ++ [inp (2 * i + 1)]).length =
        vs.length + 4 := by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])
    rw [hl, V_snoc_lt (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])), V_snoc_lt (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])), V_snoc_lt (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])),
      V_snoc_eq (by omega), V_snoc_lt (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])), V_snoc_lt (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])),
      V_snoc_eq (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])), V_snoc_lt (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])), V_snoc_eq (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton])),
      V_snoc_eq (by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton]))]

def pairProg (fuel : List ℕ) (L T n i : ℕ) : List Ins :=
  mergeProg n i ++ stepsProg fuel L (n + 4) T

lemma pair_run {Nm L T nin N : ℕ} {inp : ℕ → ℕ} (hN : max L T ≤ N) (hNm : 1 ≤ Nm)
    (hL : 1 ≤ L) {vs : List ℕ} (hlen : 4 ≤ vs.length) (hha : (st4 vs).2.2.1 < Nm)
    (hhb : (st4 vs).2.2.2 < Nm) {i : ℕ} (hi : 2 * i + 1 < nin) (hv : inp (2 * i + 1) < Nm) :
    ∃ vs' : List ℕ, vs'.length = vs.length + (4 + T * (6 * L + 7)) ∧
      Run Nm L nin inp vs (pairProg (List.range N) L T vs.length i) vs' ∧
      st4 vs' = epair Nm L T (st4 vs) (inp (2 * i), inp (2 * i + 1)) ∧
      (st4 vs').2.2.1 < Nm ∧ (st4 vs').2.2.2 < Nm := by
  obtain ⟨vs1, hlen1, hrun1, hst1⟩ := merge_run (L := L) (inp := inp) hlen hha hhb hi
  obtain ⟨vs2, hlen2, hrun2, hst2, hha2, hhb2⟩ := steps_run (nin := nin) (inp := inp)
    (N := N) (le_trans (le_max_left _ _) hN) hNm hL (vs := vs1) (by omega)
    (by rw [hst1]; exact Nat.mod_lt _ hNm) (by rw [hst1]; exact hv) T
    (le_trans (le_max_right _ _) hN)
  rw [hlen1] at hrun2
  refine ⟨vs2, by rw [hlen2, hlen1]; omega, hrun1.append hrun2, ?_, hha2, hhb2⟩
  rw [hst2, hst1]
  rfl

def pairsProg (fuel : List ℕ) (L T m : ℕ) : List Ins :=
  (rangeFuel fuel m).flatMap (fun i => pairProg fuel L T (4 + i * (4 + T * (6 * L + 7))) i)

lemma pairsProg_succ {N L T m : ℕ} (hm : m + 1 ≤ N) :
    pairsProg (List.range N) L T (m + 1) =
      pairsProg (List.range N) L T m ++
        pairProg (List.range N) L T (4 + m * (4 + T * (6 * L + 7))) m := by
  unfold pairsProg
  rw [rangeFuel_eq_range hm, rangeFuel_eq_range (by omega : m ≤ N), List.range_succ,
    List.flatMap_append, List.flatMap_singleton]

/-- The program: initial state `(N, 0, 0, 0)`, all sample pairs, and the final residue. -/
def gcdProg (fuel : List ℕ) (L T M : ℕ) : List Ins :=
  [(1, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0)] ++ pairsProg fuel L T M ++
  [(5, 4 + M * (4 + T * (6 * L + 7)) - 2, 4 + M * (4 + T * (6 * L + 7)) - 1, 0)]

/-- The first `m` sample pairs read from the input words. -/
def sampleList (inp : ℕ → ℕ) (m : ℕ) : List (ℕ × ℕ) :=
  (List.range m).map (fun i => (inp (2 * i), inp (2 * i + 1)))

lemma pairs_run {Nm L T N M : ℕ} {inp : ℕ → ℕ} (hN : max L (max T M) ≤ N) (hNm : 1 ≤ Nm)
    (hL : 1 ≤ L) (hinp : ∀ i < 2 * M, inp i < Nm) :
    ∀ m, m ≤ M → ∃ vs' : List ℕ, vs'.length = 4 + m * (4 + T * (6 * L + 7)) ∧
      Run Nm L (2 * M) inp []
        ([(1, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0)] ++
          pairsProg (List.range N) L T m) vs' ∧
      st4 vs' = (sampleList inp m).foldl (epair Nm L T) (Nm, 0, 0, 0) ∧
      (st4 vs').2.2.1 < Nm ∧ (st4 vs').2.2.2 < Nm := by
  have hNL : L ≤ N := le_trans (le_max_left _ _) hN
  have hNT : T ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNM : M ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  intro m
  induction m with
  | zero =>
    intro _
    have h1 := (Run.nil (Nm := Nm) (L := L) (nin := 2 * M) (inp := inp) []).snoc
      (ins := (1, 0, 0, 0)) (ok_const 0 0 0)
    rw [val_const] at h1
    have h2 := h1.snoc (ins := (0, 0, 0, 0)) (ok_nop 0 0 0)
    rw [val_nop] at h2
    have h3 := h2.snoc (ins := (0, 0, 0, 0)) (ok_nop 0 0 0)
    rw [val_nop] at h3
    have h4 := h3.snoc (ins := (0, 0, 0, 0)) (ok_nop 0 0 0)
    rw [val_nop] at h4
    have h0 : pairsProg (List.range N) L T 0 = [] := by
      unfold pairsProg; rw [rangeFuel_eq_range (Nat.zero_le N)]; rfl
    refine ⟨[Nm, 0, 0, 0], by simp, ?_, ?_, ?_, ?_⟩
    · rw [h0]; simpa using h4
    · simp [st4, V, sampleList]
    · simp [st4, V]; omega
    · simp [st4, V]; omega
  | succ m ih =>
    intro hm
    obtain ⟨vs1, hlen1, hrun1, hst1, hha1, hhb1⟩ := ih (by omega)
    obtain ⟨vs2, hlen2, hrun2, hst2, hha2, hhb2⟩ := pair_run (nin := 2 * M) (inp := inp)
      (N := N) (T := T) (max_le hNL hNT) hNm hL (vs := vs1) (by omega) hha1 hhb1 (i := m)
      (by omega) (hinp _ (by omega))
    rw [hlen1] at hrun2
    refine ⟨vs2, ?_, ?_, ?_, hha2, hhb2⟩
    · rw [hlen2, hlen1, Nat.add_mul]; omega
    · rw [pairsProg_succ (by omega), ← List.append_assoc]
      exact hrun1.append hrun2
    · rw [hst2, hst1]
      unfold sampleList
      rw [List.range_succ, List.map_append, List.foldl_append]
      rfl

theorem gcdProg_run {Nm L T N M : ℕ} {inp : ℕ → ℕ} (hN : max L (max T M) ≤ N) (hNm : 1 ≤ Nm)
    (hL : 1 ≤ L) (hinp : ∀ i < 2 * M, inp i < Nm) :
    ∃ vs' : List ℕ, vs'.length = 4 + M * (4 + T * (6 * L + 7)) + 1 ∧
      Run Nm L (2 * M) inp [] (gcdProg (List.range N) L T M) vs' ∧
      V vs' (4 + M * (4 + T * (6 * L + 7))) = recVal Nm L T (sampleList inp M) := by
  obtain ⟨vs1, hlen1, hrun1, hst1, hha1, hhb1⟩ := pairs_run hN hNm hL hinp M le_rfl
  have hha' : V vs1 (vs1.length - 2) < Nm := hha1
  have hhb' : V vs1 (vs1.length - 1) < Nm := hhb1
  rw [hlen1] at hha' hhb'
  have h2 := hrun1.snoc
    (ins := (5, 4 + M * (4 + T * (6 * L + 7)) - 2, 4 + M * (4 + T * (6 * L + 7)) - 1, 0))
    (ok_modadd 0 (by omega) (by omega) (by omega) hha' hhb')
  rw [val_modadd] at h2
  refine ⟨_, by (first | omega | (simp only [List.length_append, List.length_singleton]; omega) | simp only [List.length_append, List.length_singleton]), h2, ?_⟩
  rw [V_snoc_eq (by omega)]
  unfold recVal
  rw [← hst1]
  unfold st4
  rw [hlen1]

end Program

end GR

namespace GR

open GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity FA

section Circuit
open QAlgorithms.LocalHamiltonian OAI.MetricKMedian.Binary
open Automatic

/-! ### Layout of the recovery circuit

Input words `u₀, v₀, u₁, v₁, …` of `W` wires, the answer word, `W + 1` zero wires, the work
registers of the machine with word size `L = W + 1`, and the scratch area. -/

def gNreg (W M : ℕ) : ℕ := 4 + M * (4 + 4 * (W + 1) * (6 * (W + 1) + 7)) + 1

/-- The number of ancilla wires. -/
def gAnc (W M : ℕ) : ℕ := (W + 1) + gNreg W M * (2 * (W + 1)) + (9 * (W + 1) + 3)

def gTot (W M : ℕ) : ℕ := (2 * M + 1) * W + gAnc W M

def gB (W M : ℕ) : ℕ := (2 * M + 1) * W + (W + 1)

def gS (W M : ℕ) : ℕ := gB W M + gNreg W M * (2 * (W + 1))

lemma gTot_eq (W M : ℕ) : gTot W M = gS W M + (9 * (W + 1) + 3) := by
  unfold gTot gAnc gS gB; omega

lemma gS_eq (W M : ℕ) : gS W M = regOff (gB W M) (W + 1) (gNreg W M) := rfl

/-- The machine program of the recovery, as gates. -/
def gcdComp (fuel : List ℕ) (W M Nm K : ℕ) : List Op :=
  machOps fuel W (W + 1) (gB W M) (gS W M) Nm K (gcdProg fuel (W + 1) (4 * (W + 1)) M)

/-- Compute, add the result onto the answer word, uncompute. -/
def gcdOps (fuel : List ℕ) (W M Nm K : ℕ) : List Op :=
  gcdComp fuel W M Nm K ++
  cnotCopyOps fuel (regOff (gB W M) (W + 1) (gNreg W M - 1)) (2 * M * W) W ++
  (gcdComp fuel W M Nm K).reverse

lemma gNreg_ge (W M : ℕ) : M + 5 ≤ gNreg W M := by
  unfold gNreg
  have : M * 4 ≤ M * (4 + 4 * (W + 1) * (6 * (W + 1) + 7)) := Nat.mul_le_mul_left M (by omega)
  omega

lemma fuel_facts {N W M : ℕ} (hN : gTot W M ≤ N) :
    max (2 * (W + 1)) W ≤ N ∧ max (W + 1) (max (4 * (W + 1)) M) ≤ N ∧ gNreg W M ≤ N ∧ W ≤ N := by
  have h1 := gNreg_ge W M
  have h2 : gNreg W M ≤ gNreg W M * (2 * (W + 1)) := Nat.le_mul_of_pos_right _ (by omega)
  have h3 := gTot_eq W M
  have h4 : gB W M ≤ gS W M := by unfold gS; omega
  have h5 : gNreg W M * (2 * (W + 1)) ≤ gS W M := by unfold gS; omega
  refine ⟨max_le (by omega) (by omega), max_le (by omega) (max_le (by omega) (by omega)),
    by omega, by omega⟩

lemma gcdProg_length {N W M : ℕ} (hN : gTot W M ≤ N) :
    (gcdProg (List.range N) (W + 1) (4 * (W + 1)) M).length = gNreg W M ∧
    ProgWF (W + 1) (2 * M) 0 (gcdProg (List.range N) (W + 1) (4 * (W + 1)) M) := by
  obtain ⟨_, hN2, _, _⟩ := fuel_facts hN
  obtain ⟨vs', hlen, hrun, _⟩ := gcdProg_run (Nm := 1) (L := W + 1) (T := 4 * (W + 1))
    (M := M) (inp := fun _ => 0) hN2 le_rfl (by omega) (fun _ _ => by norm_num)
  have h := hrun.length_eq
  have hwf := hrun.wf
  rw [List.length_nil] at h hwf
  refine ⟨?_, hwf⟩
  unfold gNreg
  omega

theorem gcdComp_valid {N W M Nm K : ℕ} (hN : gTot W M ≤ N) :
    ∀ op ∈ gcdComp (List.range N) W M Nm K, ValidOp (gTot W M) op := by
  obtain ⟨hN1, _, hN3, _⟩ := fuel_facts hN
  obtain ⟨hlen, hwf⟩ := gcdProg_length hN
  have hinB : 2 * M * W ≤ gB W M - (W + 1) := by
    have : (2 * M + 1) * W = 2 * M * W + W := by ring
    unfold gB; omega
  unfold gcdComp
  rw [machOps_eq _ (by omega)]
  exact mach_valid hN1 (by omega) (by omega) (by unfold gB; omega) hinB
    (by rw [gTot_eq]) _ 0 hwf (by rw [Nat.zero_add, hlen, gS_eq])

theorem gcdOps_valid {N W M Nm K : ℕ} (hN : gTot W M ≤ N) :
    ∀ op ∈ gcdOps (List.range N) W M Nm K, ValidOp (gTot W M) op := by
  obtain ⟨_, _, _, hNW⟩ := fuel_facts hN
  have hc := gcdComp_valid (Nm := Nm) (K := K) hN
  have h1 := gNreg_ge W M
  have hr := regOff_lt (gB W M) (W + 1) (show gNreg W M - 1 < gNreg W M by omega)
  have hge := regOff_ge (gB W M) (W + 1) (gNreg W M - 1)
  have hS := gS_eq W M
  have hT := gTot_eq W M
  have hm : (2 * M + 1) * W = 2 * M * W + W := by ring
  have hB : gB W M = (2 * M + 1) * W + (W + 1) := rfl
  unfold gcdOps
  exact valid_append (valid_append hc
    (cnotCopyOps_valid hNW (by omega) (by omega) (Or.inr (by omega)))) (valid_reverse hc)

theorem gcdOps_length_le {N W M Nm K : ℕ} (hN : gTot W M ≤ N) :
    (gcdOps (List.range N) W M Nm K).length ≤ 2 * (gNreg W M * (41 * (W + 1) + 4)) + W := by
  obtain ⟨hN1, _, hN3, hNW⟩ := fuel_facts hN
  obtain ⟨hlen, _⟩ := gcdProg_length hN
  have h := mach_length (B := gB W M) (S := gS W M) (Nm := Nm) (K := K) hN1
    (by omega : W ≤ W + 1) (gcdProg (List.range N) (W + 1) (4 * (W + 1)) M) 0
  rw [hlen] at h
  have hc : (gcdComp (List.range N) W M Nm K).length ≤ gNreg W M * (41 * (W + 1) + 4) := by
    unfold gcdComp
    rw [machOps_eq _ (by omega)]
    exact h
  unfold gcdOps
  rw [List.length_append, List.length_append, List.length_reverse, cnotCopyOps_length hNW]
  omega

/-! ### Correctness on bit streams -/

set_option maxHeartbeats 1000000 in
theorem gcd_stream {N W M Nm : ℕ} (hN : gTot W M ≤ N) (hNm : 1 ≤ Nm) (hNmW : Nm < 2 ^ W)
    (s : ℕ → Bool) (inp : ℕ → ℕ)
    (hinp : ∀ i < 2 * M, inp i < Nm ∧ ∀ t < W, s (i * W + t) = (inp i).testBit t)
    (hzero : ∀ k, (2 * M + 1) * W ≤ k → s k = false) (k : ℕ) :
    evalOps (gcdOps (List.range N) W M Nm (2 ^ (W + 1) - Nm)) s k =
      if 2 * M * W ≤ k ∧ k < (2 * M + 1) * W then
        xor (s k) ((gcdRec Nm W (sampleList inp M)).testBit (k - 2 * M * W))
      else s k := by
  obtain ⟨hN1, hN2, hN3, hNW⟩ := fuel_facts hN
  obtain ⟨hlen, hwf⟩ := gcdProg_length hN
  have hm : (2 * M + 1) * W = 2 * M * W + W := by ring
  have hB : gB W M = (2 * M + 1) * W + (W + 1) := rfl
  have hS := gS_eq W M
  have hT := gTot_eq W M
  have hpow : 2 ^ (W + 1) = 2 * 2 ^ W := by rw [pow_succ]; ring
  have E : Env (gTot W M) N W (W + 1) (gB W M) (gS W M) Nm (2 ^ (W + 1) - Nm) (2 * M) inp s :=
    { hN := hN1
      hL := by omega
      hWL := by omega
      hNm := hNm
      hNmL := by omega
      hK := rfl
      hBL := by omega
      hpad := fun k h1 _ => hzero k (by omega)
      hinB := by omega
      hin := fun i hi => ⟨lt_trans (hinp i hi).1 hNmW, (hinp i hi).2⟩
      hS := by omega }
  obtain ⟨vs', hlen', hrun, hval⟩ := gcdProg_run (Nm := Nm) (L := W + 1) (T := 4 * (W + 1))
    (M := M) (inp := inp) hN2 hNm (by omega) (fun i hi => (hinp i hi).1)
  have hl := hrun.length_eq
  rw [List.length_nil, Nat.zero_add] at hl
  have hI := mach_eval E hrun s (MInv.init (fun k hk => hzero k (by omega)))
    (by rw [List.length_nil, Nat.zero_add, hlen, ← hS])
  rw [List.length_nil] at hI
  obtain ⟨comp, hcomp⟩ : ∃ comp, gcdComp (List.range N) W M Nm (2 ^ (W + 1) - Nm) = comp :=
    ⟨_, rfl⟩
  have hIc : MInv (W + 1) (gB W M) s (evalOps comp s) vs' := by
    rw [← hcomp]; unfold gcdComp; rw [machOps_eq _ (by omega)]; exact hI
  have hcompV : ∀ op ∈ comp, ValidOp (gTot W M) op := by
    rw [← hcomp]; exact gcdComp_valid hN
  have hcompW : ∀ op ∈ comp,
      opAllWires (fun k => ¬ (2 * M * W ≤ k ∧ k < (2 * M + 1) * W)) op := by
    rw [← hcomp]; unfold gcdComp; rw [machOps_eq _ (by omega)]
    exact mach_wires hN1 (by omega) (by omega) (by omega)
      (fun k hk => (by omega : ¬ (2 * M * W ≤ k ∧ k < (2 * M + 1) * W)))
      (fun k h1 _ => (by omega : ¬ (2 * M * W ≤ k ∧ k < (2 * M + 1) * W)))
      (fun j _ => by
        have : gB W M ≤ gS W M := by unfold gS; omega
        exact (by omega : ¬ (2 * M * W ≤ gS W M + j ∧ gS W M + j < (2 * M + 1) * W)))
      _ 0 hwf (by rw [Nat.zero_add, hlen, hS])
  have h5 := gNreg_ge W M
  have hlast : gNreg W M - 1 < vs'.length := by rw [hl, hlen]; omega
  have hge := regOff_ge (gB W M) (W + 1) (gNreg W M - 1)
  have hcopy := cnotCopyOps_eval (src := regOff (gB W M) (W + 1) (gNreg W M - 1))
    (dst := 2 * M * W) (len := W) hNW (Or.inr (by omega)) (evalOps comp s)
  have hb := evalOps_bennett_at (W := gTot W M)
    (fun k => 2 * M * W ≤ k ∧ k < (2 * M + 1) * W) comp
    (cnotCopyOps (List.range N) (regOff (gB W M) (W + 1) (gNreg W M - 1)) (2 * M * W) W) s
    hcompV hcompW (fun k hk => by rw [hcopy k, if_neg (by omega)])
  have hops : gcdOps (List.range N) W M Nm (2 ^ (W + 1) - Nm) =
      comp ++ cnotCopyOps (List.range N) (regOff (gB W M) (W + 1) (gNreg W M - 1))
        (2 * M * W) W ++ comp.reverse := by
    rw [gcdOps, hcomp]
  rw [hops]
  by_cases hk : 2 * M * W ≤ k ∧ k < (2 * M + 1) * W
  · rw [if_pos hk, hb.2 k hk, hcopy k, if_pos (by omega), hIc.low k (by omega),
      (hIc.val hlast).2 (k - 2 * M * W) (by omega)]
    have hv : vs'[gNreg W M - 1]?.getD 0 = gcdRec Nm W (sampleList inp M) := by
      have h1 : V vs' (gNreg W M - 1) = recVal Nm (W + 1) (4 * (W + 1)) (sampleList inp M) := by
        have : gNreg W M - 1 = 4 + M * (4 + 4 * (W + 1) * (6 * (W + 1) + 7)) := by
          unfold gNreg; omega
        rw [this]; exact hval
      have h2 : recVal Nm (W + 1) (4 * (W + 1)) (sampleList inp M) < Nm :=
        Nat.mod_lt _ hNm
      unfold gcdRec
      rw [Nat.mod_eq_of_lt (lt_trans h2 hNmW)]
      exact h1
    rw [hv]
  · rw [if_neg hk, hb.1 k hk]

end Circuit

end GR

namespace GR

open GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity FA

section Final
open QAlgorithms.LocalHamiltonian OAI.MetricKMedian.Binary
open Automatic

/-! ### Printers of the program -/

lemma poly_ins {β : Type} [Automatic.Coding β] {a b c d : β → ℕ} (ha : Automatic.Poly a)
    (hb : Automatic.Poly b) (hc : Automatic.Poly c) (hd : Automatic.Poly d) :
    Automatic.Poly (fun x => ((a x, b x, c x, d x) : Ins)) :=
  Automatic.Poly.pair ha (Automatic.Poly.pair hb (Automatic.Poly.pair hc hd))

lemma poly_dblProg {β : Type} [Automatic.Coding β] [Inhabited β] {fuel : β → List ℕ}
    {n m : β → ℕ} (hf : Automatic.Poly fuel) (hn : Automatic.Poly n) (hm : Automatic.Poly m) :
    Automatic.Poly (fun x => dblProg (fuel x) (n x) (m x)) := by
  have c : ∀ k : ℕ, Automatic.Poly (fun _ : β => k) := fun k => Automatic.Poly.const k
  have c' : ∀ k : ℕ, Automatic.Poly (fun _ : β × ℕ => k) := fun k => Automatic.Poly.const k
  have hn' := poly_comp_fst (β := ℕ) hn
  have hj : Automatic.Poly (fun p : β × ℕ => p.2) := Automatic.Poly.snd
  have hnj := poly_natAdd_comp hn' (poly_natMul_comp (c' 2) hj)
  unfold dblProg
  exact poly_cons_comp (poly_ins (c 3) (poly_natSub_comp hn (c 1)) (c 0) (c 0))
    (Automatic.Poly.list_flatMap
      (f := fun x j => [(3, n x + 2 * j, 0, 0), (5, n x + 2 * j, n x + 2 * j + 1, 0)])
      (poly_cons_comp (poly_ins (c' 3) hnj (c' 0) (c' 0))
        (poly_cons_comp (poly_ins (c' 5) hnj (poly_natAdd_comp hnj (c' 1)) (c' 0))
          (Automatic.Poly.const ([] : List Ins))))
      (poly_rangeFuel_comp hf hm))

lemma poly_microProg {β : Type} [Automatic.Coding β] [Inhabited β] {fuel : β → List ℕ}
    {L n n3 m : β → ℕ} (hf : Automatic.Poly fuel) (hL : Automatic.Poly L)
    (hn : Automatic.Poly n) (hn3 : Automatic.Poly n3) (hm : Automatic.Poly m) :
    Automatic.Poly (fun x => microProg (fuel x) (L x) (n x) (n3 x) (m x)) := by
  have c' : ∀ k : ℕ, Automatic.Poly (fun _ : β × ℕ => k) := fun k => Automatic.Poly.const k
  have hL' := poly_comp_fst (β := ℕ) hL
  have hn' := poly_comp_fst (β := ℕ) hn
  have hn3' := poly_comp_fst (β := ℕ) hn3
  have ht : Automatic.Poly (fun p : β × ℕ => p.2) := Automatic.Poly.snd
  have a4t := poly_natAdd_comp hn3' (poly_natMul_comp (c' 4) ht)
  have r := poly_natSub_comp a4t (c' 3)
  have b := poly_natSub_comp hn' (c' 3)
  have j := poly_natSub_comp (poly_natSub_comp hL' (c' 1)) ht
  have acc := poly_natSub_comp a4t (c' 1)
  have dj := poly_natAdd_comp hn' (poly_natMul_comp (c' 2) j)
  unfold microProg
  exact Automatic.Poly.list_flatMap
    (f := fun x t =>
      [(7, n3 x + 4 * t - 3, n x - 3, L x - 1 - t), (8, n3 x + 4 * t - 3, n x - 3, L x - 1 - t),
       (6, n3 x + 4 * t - 1, n x + 2 * (L x - 1 - t), 0),
       (9, n3 x + 4 * t, n3 x + 4 * t + 2, n3 x + 4 * t - 1)])
    (poly_cons_comp (poly_ins (c' 7) r b j)
      (poly_cons_comp (poly_ins (c' 8) r b j)
        (poly_cons_comp (poly_ins (c' 6) acc dj (c' 0))
          (poly_cons_comp (poly_ins (c' 9) a4t (poly_natAdd_comp a4t (c' 2)) acc)
            (Automatic.Poly.const ([] : List Ins))))))
    (poly_rangeFuel_comp hf hm)

lemma poly_stepProg {β : Type} [Automatic.Coding β] [Inhabited β] {fuel : β → List ℕ}
    {L n : β → ℕ} (hf : Automatic.Poly fuel) (hL : Automatic.Poly L) (hn : Automatic.Poly n) :
    Automatic.Poly (fun x => stepProg (fuel x) (L x) (n x)) := by
  have c : ∀ k : ℕ, Automatic.Poly (fun _ : β => k) := fun k => Automatic.Poly.const k
  have nil : Automatic.Poly (fun _ : β => ([] : List Ins)) := Automatic.Poly.const []
  have n6 := poly_natAdd_comp hn (poly_natMul_comp (c 6) hL)
  unfold stepProg
  exact poly_append_comp (poly_append_comp (poly_append_comp
    (poly_dblProg hf hn (poly_natSub_comp hL (c 1)))
    (poly_cons_comp (poly_ins (c 0) (c 0) (c 0) (c 0))
      (poly_cons_comp (poly_ins (c 3) (poly_natSub_comp hn (c 4)) (c 0) (c 0))
        (poly_cons_comp (poly_ins (c 0) (c 0) (c 0) (c 0))
          (poly_cons_comp (poly_ins (c 3) (poly_natSub_comp hn (c 2)) (c 0) (c 0)) nil)))))
    (poly_microProg hf hL hn
      (poly_natAdd_comp (poly_natAdd_comp hn (poly_natMul_comp (c 2) hL)) (c 3)) hL))
    (poly_cons_comp (poly_ins (c 3) (poly_natSub_comp hn (c 3)) (c 0) (c 0))
      (poly_cons_comp (poly_ins (c 3) n6 (c 0) (c 0))
        (poly_cons_comp (poly_ins (c 3) (poly_natSub_comp hn (c 1)) (c 0) (c 0))
          (poly_cons_comp (poly_ins (c 3) (poly_natAdd_comp n6 (c 2)) (c 0) (c 0)) nil))))

lemma poly_stepsProg {β : Type} [Automatic.Coding β] [Inhabited β] {fuel : β → List ℕ}
    {L n m : β → ℕ} (hf : Automatic.Poly fuel) (hL : Automatic.Poly L) (hn : Automatic.Poly n)
    (hm : Automatic.Poly m) :
    Automatic.Poly (fun x => stepsProg (fuel x) (L x) (n x) (m x)) := by
  have c' : ∀ k : ℕ, Automatic.Poly (fun _ : β × ℕ => k) := fun k => Automatic.Poly.const k
  have hL' := poly_comp_fst (β := ℕ) hL
  have hn' := poly_comp_fst (β := ℕ) hn
  have hs : Automatic.Poly (fun p : β × ℕ => p.2) := Automatic.Poly.snd
  unfold stepsProg
  exact Automatic.Poly.list_flatMap
    (f := fun x s => stepProg (fuel x) (L x) (n x + s * (6 * L x + 7)))
    (poly_stepProg (poly_comp_fst hf) hL'
      (poly_natAdd_comp hn' (poly_natMul_comp hs
        (poly_natAdd_comp (poly_natMul_comp (c' 6) hL') (c' 7)))))
    (poly_rangeFuel_comp hf hm)

lemma poly_mergeProg {β : Type} [Automatic.Coding β] [Inhabited β] {n i : β → ℕ}
    (hn : Automatic.Poly n) (hi : Automatic.Poly i) :
    Automatic.Poly (fun x => mergeProg (n x) (i x)) := by
  have c : ∀ k : ℕ, Automatic.Poly (fun _ : β => k) := fun k => Automatic.Poly.const k
  have h2i := poly_natMul_comp (c 2) hi
  unfold mergeProg
  exact poly_cons_comp
    (poly_ins (c 4) (poly_natSub_comp hn (c 4)) (poly_natSub_comp hn (c 3)) (c 0))
    (poly_cons_comp (poly_ins (c 2) h2i (c 0) (c 0))
      (poly_cons_comp
        (poly_ins (c 5) (poly_natSub_comp hn (c 2)) (poly_natSub_comp hn (c 1)) (c 0))
        (poly_cons_comp (poly_ins (c 2) (poly_natAdd_comp h2i (c 1)) (c 0) (c 0))
          (Automatic.Poly.const ([] : List Ins)))))

lemma poly_pairProg {β : Type} [Automatic.Coding β] [Inhabited β] {fuel : β → List ℕ}
    {L T n i : β → ℕ} (hf : Automatic.Poly fuel) (hL : Automatic.Poly L) (hT : Automatic.Poly T)
    (hn : Automatic.Poly n) (hi : Automatic.Poly i) :
    Automatic.Poly (fun x => pairProg (fuel x) (L x) (T x) (n x) (i x)) := by
  unfold pairProg
  exact poly_append_comp (poly_mergeProg hn hi)
    (poly_stepsProg hf hL (poly_natAdd_comp hn (Automatic.Poly.const 4)) hT)

lemma poly_gcdProg {β : Type} [Automatic.Coding β] [Inhabited β] {fuel : β → List ℕ}
    {L T M : β → ℕ} (hf : Automatic.Poly fuel) (hL : Automatic.Poly L) (hT : Automatic.Poly T)
    (hM : Automatic.Poly M) :
    Automatic.Poly (fun x => gcdProg (fuel x) (L x) (T x) (M x)) := by
  have c : ∀ k : ℕ, Automatic.Poly (fun _ : β => k) := fun k => Automatic.Poly.const k
  have c' : ∀ k : ℕ, Automatic.Poly (fun _ : β × ℕ => k) := fun k => Automatic.Poly.const k
  have hL' := poly_comp_fst (β := ℕ) hL
  have hT' := poly_comp_fst (β := ℕ) hT
  have hi : Automatic.Poly (fun p : β × ℕ => p.2) := Automatic.Poly.snd
  have hP' := poly_natAdd_comp (c' 4) (poly_natMul_comp hT'
    (poly_natAdd_comp (poly_natMul_comp (c' 6) hL') (c' 7)))
  have hP := poly_natAdd_comp (c 4) (poly_natMul_comp hT
    (poly_natAdd_comp (poly_natMul_comp (c 6) hL) (c 7)))
  have hend := poly_natAdd_comp (c 4) (poly_natMul_comp hM hP)
  have hpairs : Automatic.Poly (fun x => pairsProg (fuel x) (L x) (T x) (M x)) := by
    unfold pairsProg
    exact Automatic.Poly.list_flatMap
      (f := fun x i => pairProg (fuel x) (L x) (T x) (4 + i * (4 + T x * (6 * L x + 7))) i)
      (poly_pairProg (poly_comp_fst hf) hL' hT'
        (poly_natAdd_comp (c' 4) (poly_natMul_comp hi hP')) hi)
      (poly_rangeFuel_comp hf hM)
  unfold gcdProg
  exact poly_append_comp (poly_append_comp
    (poly_cons_comp (poly_ins (c 1) (c 0) (c 0) (c 0))
      (poly_cons_comp (poly_ins (c 0) (c 0) (c 0) (c 0))
        (poly_cons_comp (poly_ins (c 0) (c 0) (c 0) (c 0))
          (poly_cons_comp (poly_ins (c 0) (c 0) (c 0) (c 0))
            (Automatic.Poly.const ([] : List Ins))))))
    hpairs)
    (poly_cons_comp
      (poly_ins (c 5) (poly_natSub_comp hend (c 2)) (poly_natSub_comp hend (c 1)) (c 0))
      (Automatic.Poly.const ([] : List Ins)))

lemma poly_gNreg {β : Type} [Automatic.Coding β] {W M : β → ℕ} (hW : Automatic.Poly W)
    (hM : Automatic.Poly M) : Automatic.Poly (fun x => gNreg (W x) (M x)) := by
  have c : ∀ k : ℕ, Automatic.Poly (fun _ : β => k) := fun k => Automatic.Poly.const k
  have hL := poly_natAdd_comp hW (c 1)
  unfold gNreg
  exact poly_natAdd_comp (poly_natAdd_comp (c 4) (poly_natMul_comp hM
    (poly_natAdd_comp (c 4) (poly_natMul_comp (poly_natMul_comp (c 4) hL)
      (poly_natAdd_comp (poly_natMul_comp (c 6) hL) (c 7)))))) (c 1)

lemma poly_gB {β : Type} [Automatic.Coding β] {W M : β → ℕ} (hW : Automatic.Poly W)
    (hM : Automatic.Poly M) : Automatic.Poly (fun x => gB (W x) (M x)) := by
  have c : ∀ k : ℕ, Automatic.Poly (fun _ : β => k) := fun k => Automatic.Poly.const k
  unfold gB
  exact poly_natAdd_comp (poly_natMul_comp (poly_natAdd_comp (poly_natMul_comp (c 2) hM) (c 1))
    hW) (poly_natAdd_comp hW (c 1))

lemma poly_gS {β : Type} [Automatic.Coding β] {W M : β → ℕ} (hW : Automatic.Poly W)
    (hM : Automatic.Poly M) : Automatic.Poly (fun x => gS (W x) (M x)) := by
  have c : ∀ k : ℕ, Automatic.Poly (fun _ : β => k) := fun k => Automatic.Poly.const k
  unfold gS
  exact poly_natAdd_comp (poly_gB hW hM) (poly_natMul_comp (poly_gNreg hW hM)
    (poly_natMul_comp (c 2) (poly_natAdd_comp hW (c 1))))

lemma poly_gTot {β : Type} [Automatic.Coding β] {W M : β → ℕ} (hW : Automatic.Poly W)
    (hM : Automatic.Poly M) : Automatic.Poly (fun x => gTot (W x) (M x)) := by
  have c : ∀ k : ℕ, Automatic.Poly (fun _ : β => k) := fun k => Automatic.Poly.const k
  have hL := poly_natAdd_comp hW (c 1)
  unfold gTot gAnc
  exact poly_natAdd_comp (poly_natMul_comp (poly_natAdd_comp (poly_natMul_comp (c 2) hM) (c 1))
    hW) (poly_natAdd_comp (poly_natAdd_comp hL (poly_natMul_comp (poly_gNreg hW hM)
      (poly_natMul_comp (c 2) hL))) (poly_natAdd_comp (poly_natMul_comp (c 9) hL) (c 3)))

lemma poly_gcdOps {β : Type} [Automatic.Coding β] [Inhabited β] {fuel : β → List ℕ}
    {W M Nm K : β → ℕ} (hf : Automatic.Poly fuel) (hW : Automatic.Poly W)
    (hM : Automatic.Poly M) (hNm : Automatic.Poly Nm) (hK : Automatic.Poly K) :
    Automatic.Poly (fun x => gcdOps (fuel x) (W x) (M x) (Nm x) (K x)) := by
  have c : ∀ k : ℕ, Automatic.Poly (fun _ : β => k) := fun k => Automatic.Poly.const k
  have hL := poly_natAdd_comp hW (c 1)
  have hB := poly_gB hW hM
  have hcomp : Automatic.Poly (fun x => gcdComp (fuel x) (W x) (M x) (Nm x) (K x)) := by
    unfold gcdComp
    exact poly_machOps hf hW hL hB (poly_gS hW hM) hNm hK
      (poly_gcdProg hf hL (poly_natMul_comp (c 4) hL) hM)
  unfold gcdOps
  exact poly_append_comp (poly_append_comp hcomp
    (poly_cnotCopyOps_comp hf
      (poly_regOff hB hL (poly_natSub_comp (poly_gNreg hW hM) (c 1)))
      (poly_natMul_comp (poly_natMul_comp (c 2) hM) hW) hW))
    (poly_listReverse_comp hcomp)

/-! ### The printer on the tape `(binary N ++ unary W, unary M)` -/

def NmRaw (p : Str × Str) : ℕ := parseBinFrom p.1 0

def WRaw (p : Str × Str) : ℕ := p.1.length - (binEndAfter p.1 0 + 2) - 1

def MRaw (p : Str × Str) : ℕ := p.2.length - 1

def fuelP (p : Str × Str) : List ℕ := fuelI (p.1 ++ p.2)

def gcdRaw (p : Str × Str) : List Op :=
  gcdOps (fuelP p) (WRaw p) (MRaw p) (NmRaw p) (pow2Fuel (fuelP p) (WRaw p + 1) - NmRaw p)

def gcdPrint (p : Str × Str) : Str :=
  encNatFuel (fuelP p) (gTot (WRaw p) (MRaw p)) ++
    encRawLayerFuel (fuelP p) (rawCompileOps (gcdRaw p))

lemma poly_gcdPrint : Automatic.Poly gcdPrint := by
  have hfst : Automatic.Poly (fun p : Str × Str => p.1) := Automatic.Poly.fst
  have hsnd : Automatic.Poly (fun p : Str × Str => p.2) := Automatic.Poly.snd
  have c : ∀ k : ℕ, Automatic.Poly (fun _ : Str × Str => k) := fun k => Automatic.Poly.const k
  have hNm : Automatic.Poly NmRaw := poly_parseBinFrom_comp hfst (c 0)
  have hW : Automatic.Poly WRaw :=
    poly_natSub_comp (poly_natSub_comp (Automatic.Poly.comp Automatic.Poly.list_length hfst)
      (poly_natAdd_comp (poly_binEndAfter_comp hfst (c 0)) (c 2))) (c 1)
  have hM : Automatic.Poly MRaw :=
    poly_natSub_comp (Automatic.Poly.comp Automatic.Poly.list_length hsnd) (c 1)
  have hfuel : Automatic.Poly fuelP := by
    show Automatic.Poly (fun p : Str × Str => fuelI (p.1 ++ p.2))
    exact Automatic.Poly.comp poly_fuelI (poly_append_comp hfst hsnd)
  have hK : Automatic.Poly (fun p => pow2Fuel (fuelP p) (WRaw p + 1) - NmRaw p) :=
    poly_natSub_comp (poly_pow2Fuel_comp hfuel (poly_natAdd_comp hW (c 1))) hNm
  have hops : Automatic.Poly gcdRaw := poly_gcdOps hfuel hW hM hNm hK
  exact poly_append_comp (poly_encNatFuel_comp hfuel (poly_gTot hW hM))
    (poly_encRawLayerFuel_comp hfuel (poly_rawCompileOps_comp hops))

lemma encNat_length (k : ℕ) : (encNat k).length = k + 1 := by simp [encNat]

lemma tape_Nm (Nm W M : ℕ) : NmRaw (encBin Nm ++ encNat W, encNat M) = Nm := by
  have := parseBinFrom_eq [] Nm (encNat W) ⟨0, rfl⟩
  simpa [NmRaw] using this

lemma tape_W (Nm W M : ℕ) : WRaw (encBin Nm ++ encNat W, encNat M) = W := by
  have h := binEndAfter_eq [] Nm (encNat W) ⟨0, rfl⟩
  simp only [List.nil_append, List.length_nil, Nat.zero_add] at h
  unfold WRaw
  simp only [h, List.length_append, encBin_length, encNat_length]
  omega

lemma tape_M (Nm W M : ℕ) : MRaw (encBin Nm ++ encNat W, encNat M) = M := by
  unfold MRaw
  simp only [encNat_length]
  omega

/-! ### Sizes -/

lemma size_bounds {W M X : ℕ} (hW : W + 1 ≤ X) (hM : M ≤ X) :
    gTot W M ≤ 138 * X ^ 4 ∧
    24 * (2 * (gNreg W M * (41 * (W + 1) + 4)) + W) ≤ 131784 * X ^ 4 := by
  have hX1 : 1 ≤ X := by omega
  have hW' : W ≤ X := by omega
  have h34 : X ^ 3 ≤ X ^ 4 := Nat.pow_le_pow_right hX1 (by norm_num)
  have h24 : X ^ 2 ≤ X ^ 4 := Nat.pow_le_pow_right hX1 (by norm_num)
  have h23 : X ^ 2 ≤ X ^ 3 := Nat.pow_le_pow_right hX1 (by norm_num)
  have h13 : X ≤ X ^ 3 := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ 3 := Nat.pow_le_pow_right hX1 (by norm_num)
  have h03 : 1 ≤ X ^ 3 := Nat.one_le_pow _ _ hX1
  have hn : gNreg W M ≤ 61 * X ^ 3 := by
    calc gNreg W M ≤ 4 + X * (4 + 4 * X * (6 * X + 7)) + 1 := by
          unfold gNreg
          gcongr
      _ = 24 * X ^ 3 + 28 * X ^ 2 + 4 * X + 5 := by ring
      _ ≤ 61 * X ^ 3 := by omega
  constructor
  · calc gTot W M ≤ (2 * X + 1) * X + (X + 61 * X ^ 3 * (2 * X) + (9 * X + 3)) := by
          unfold gTot gAnc
          gcongr
      _ = 122 * X ^ 4 + 2 * X ^ 2 + 11 * X + 3 := by ring
      _ ≤ 138 * X ^ 4 := by omega
  · calc 24 * (2 * (gNreg W M * (41 * (W + 1) + 4)) + W)
        ≤ 24 * (2 * (61 * X ^ 3 * (41 * X + 4)) + X) := by gcongr
      _ = 120048 * X ^ 4 + 11712 * X ^ 3 + 24 * X := by ring
      _ ≤ 131784 * X ^ 4 := by omega

lemma poly_bound {a e Bq x : ℕ} (hB : 1 ≤ Bq) (hx : x ≤ a * Bq ^ e) (C : ℕ) :
    C * x ^ 4 ≤ (C * a ^ 4 + 4 * e) * Bq ^ (C * a ^ 4 + 4 * e) := by
  calc C * x ^ 4 ≤ C * (a * Bq ^ e) ^ 4 := by gcongr
    _ = C * a ^ 4 * Bq ^ (4 * e) := by rw [mul_pow, ← pow_mul, Nat.mul_comm e 4]; ring
    _ ≤ (C * a ^ 4 + 4 * e) * Bq ^ (C * a ^ 4 + 4 * e) :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hB (by omega))

/-! ### Words as numbers -/

lemma bitSum_spec (b : ℕ → Bool) :
    ∀ W, (∑ j ∈ Finset.range W, if b j then 2 ^ j else 0) < 2 ^ W ∧
      ∀ t < W, (∑ j ∈ Finset.range W, if b j then 2 ^ j else 0).testBit t = b t := by
  intro W
  induction W with
  | zero => simp
  | succ W ih =>
    rw [Finset.sum_range_succ]
    obtain ⟨hlt, hbits⟩ := ih
    have hpow : 2 ^ (W + 1) = 2 * 2 ^ W := by rw [pow_succ]; ring
    cases hb : b W
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      refine ⟨by omega, fun t ht => ?_⟩
      by_cases htW : t < W
      · exact hbits t htW
      · have : t = W := by omega
        subst this
        rw [hb]
        exact Nat.testBit_lt_two_pow hlt
    · simp only [↓reduceIte]
      refine ⟨by omega, fun t ht => ?_⟩
      by_cases htW : t < W
      · rw [Nat.add_comm, Nat.testBit_two_pow_add_gt htW]
        exact hbits t htW
      · have : t = W := by omega
        subst this
        rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt, hb]
        rfl

lemma readReg_eq {n : ℕ} (q : Qubits n) (off W : ℕ) :
    (∑ j : Fin W, if h : off + j.val < n then (if q ⟨off + j.val, h⟩ then 2 ^ j.val else 0)
      else 0) = ∑ j ∈ Finset.range W, if toInf q (off + j) then 2 ^ j else 0 := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => if toInf q (off + j) then 2 ^ j else 0) W]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : off + j.val < n
  · simp [toInf, h]
  · simp [toInf, h]

/-! ### The circuit for given numbers -/

set_option maxHeartbeats 2000000 in
theorem print_spec (Nm W M : ℕ) (hNm : 1 ≤ Nm) (hNmW : Nm < 2 ^ W) :
    ∃ c : List (Instr (gTot W M)),
      gcdPrint (encBin Nm ++ encNat W, encNat M) = encNat (gTot W M) ++ encLayer c ∧
      c.length ≤ 131784 * (W + M + 1) ^ 4 ∧
      ∀ (q : Qubits (gTot W M)),
        (∀ p : Fin (gTot W M), (2 * M + 1) * W ≤ p.val → q p = false) →
        (∀ i : Fin M,
          (∑ j : Fin W, if h : 2 * i.val * W + j.val < gTot W M then
            (if q ⟨2 * i.val * W + j.val, h⟩ then 2 ^ j.val else 0) else 0) < Nm ∧
          (∑ j : Fin W, if h : (2 * i.val + 1) * W + j.val < gTot W M then
            (if q ⟨(2 * i.val + 1) * W + j.val, h⟩ then 2 ^ j.val else 0) else 0) < Nm) →
        act (circUnitary c) (ket q) = ket (fun p : Fin (gTot W M) =>
          if 2 * M * W ≤ p.val ∧ p.val < (2 * M + 1) * W then
            xor (q p) (Nat.testBit (gcdRec Nm W (List.ofFn fun i : Fin M =>
              ((∑ j : Fin W, if h : 2 * i.val * W + j.val < gTot W M then
                (if q ⟨2 * i.val * W + j.val, h⟩ then 2 ^ j.val else 0) else 0),
               (∑ j : Fin W, if h : (2 * i.val + 1) * W + j.val < gTot W M then
                (if q ⟨(2 * i.val + 1) * W + j.val, h⟩ then 2 ^ j.val else 0) else 0))))
              (p.val - 2 * M * W))
          else q p) := by
  obtain ⟨F, hF⟩ : ∃ F, (fuelBig ((encBin Nm ++ encNat W) ++ encNat M)).length = F := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, ((encBin Nm ++ encNat W) ++ encNat M).length + 2 = X := ⟨_, rfl⟩
  have hFX : F = 262144 * X ^ 16 := by rw [← hF, fuelBig_length, hX]
  have hXW : W + 1 ≤ X := by
    rw [← hX]; simp only [List.length_append, encBin_length, encNat_length]; omega
  have hXM : M ≤ X := by
    rw [← hX]; simp only [List.length_append, encBin_length, encNat_length]; omega
  have hX1 : 1 ≤ X := by omega
  have h416 : X ^ 4 ≤ X ^ 16 := Nat.pow_le_pow_right hX1 (by norm_num)
  have h016 : 1 ≤ X ^ 16 := Nat.one_le_pow _ _ hX1
  obtain ⟨hsz1, hsz2⟩ := size_bounds hXW hXM
  have hNF : gTot W M ≤ F := by omega
  have hfuel : fuelP (encBin Nm ++ encNat W, encNat M) = List.range F := by
    unfold fuelP fuelI; rw [hF]
  have hW1F : W + 1 ≤ F := by
    have := (fuel_facts hNF).2.1
    exact le_trans (le_max_left _ _) this
  have hraw : gcdRaw (encBin Nm ++ encNat W, encNat M) =
      gcdOps (List.range F) W M Nm (2 ^ (W + 1) - Nm) := by
    unfold gcdRaw
    rw [hfuel, tape_W, tape_M, tape_Nm, pow2Fuel_eq hW1F]
  have hvalid := gcdOps_valid (Nm := Nm) (K := 2 ^ (W + 1) - Nm) hNF
  have hlen := gcdOps_length_le (Nm := Nm) (K := 2 ^ (W + 1) - Nm) hNF
  have hclen := compileOps_length_le (gTot W M) (gcdOps (List.range F) W M Nm (2 ^ (W + 1) - Nm))
  refine ⟨compileOps (gTot W M) (gcdOps (List.range F) W M Nm (2 ^ (W + 1) - Nm)), ?_, ?_, ?_⟩
  · unfold gcdPrint
    rw [hraw, hfuel, tape_W, tape_M, encNatFuel_eq hNF, ← compileOps_toRawInstr _ hvalid,
      encRawLayerFuel_eq (by omega) hNF _ (by omega)]
  · have := (size_bounds (W := W) (M := M) (X := W + M + 1) (by omega) (by omega)).2
    omega
  · intro q hz hin
    rw [circUnitary_compileOps _ hvalid, act_permMat]
    refine congrArg ket (funext fun p => ?_)
    obtain ⟨inp, hinpd⟩ : ∃ inp : ℕ → ℕ, inp = fun i =>
        ∑ j ∈ Finset.range W, if toInf q (i * W + j) then 2 ^ j else 0 := ⟨_, rfl⟩
    have hinp : ∀ i < 2 * M, inp i < Nm ∧ ∀ t < W, toInf q (i * W + t) = (inp i).testBit t := by
      intro i hi
      refine ⟨?_, fun t ht => ?_⟩
      · obtain ⟨i', hi'⟩ : ∃ i', i = 2 * i' ∨ i = 2 * i' + 1 := ⟨i / 2, by omega⟩
        have hiM : i' < M := by omega
        have h := hin ⟨i', hiM⟩
        rw [readReg_eq, readReg_eq] at h
        rcases hi' with rfl | rfl
        · rw [hinpd]; exact h.1
        · rw [hinpd]; exact h.2
      · rw [hinpd]
        exact ((bitSum_spec (fun j => toInf q (i * W + j)) W).2 t ht).symm
    have hzero : ∀ k, (2 * M + 1) * W ≤ k → toInf q k = false := by
      intro k hk
      unfold toInf
      by_cases hkt : k < gTot W M
      · rw [dif_pos hkt]; exact hz ⟨k, hkt⟩ hk
      · rw [dif_neg hkt]
    have hstream := gcd_stream hNF hNm hNmW (toInf q) inp hinp hzero p.val
    have hqp : toInf q p.val = q p := by simp [toInf, p.isLt]
    have hlist : (List.ofFn fun i : Fin M =>
        ((∑ j : Fin W, if h : 2 * i.val * W + j.val < gTot W M then
          (if q ⟨2 * i.val * W + j.val, h⟩ then 2 ^ j.val else 0) else 0),
         (∑ j : Fin W, if h : (2 * i.val + 1) * W + j.val < gTot W M then
          (if q ⟨(2 * i.val + 1) * W + j.val, h⟩ then 2 ^ j.val else 0) else 0))) =
        sampleList inp M := by
      apply List.ext_getElem?
      intro i
      rw [List.getElem?_ofFn]
      unfold sampleList
      rw [List.getElem?_map]
      by_cases hi : i < M
      · rw [dif_pos hi, List.getElem?_range hi, Option.map_some, readReg_eq, readReg_eq, hinpd]
      · rw [dif_neg hi, List.getElem?_eq_none (by simp; omega), Option.map_none]
    rw [hlist]
    show evalOps (gcdOps (List.range F) W M Nm (2 ^ (W + 1) - Nm)) (toInf q) p.val = _
    rw [hstream, hqp]

/-! ### The theorem -/

theorem gcdRecover_main
    {P : FieldData → Prop}
    (N W : FieldData → ℕ) (M : FieldData → ℕ → ℕ) [∀ D, NeZero (N D)]
    (hN : ∀ D, P D → 1 ≤ N D ∧ N D < 2 ^ W D)
    (hfN : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = LocalHamiltonian.encBin (N D))
    (hfW : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = encNat (W D))
    (hfM : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → ∀ k, f (D.encData ++ encNat k) = encNat (M D k))
    (hWbnd : ∃ c : ℕ, ∀ D, P D → W D ≤ c * (Nat.log 2 D.q + 2) ^ c)
    (hMbnd : ∃ c : ℕ, ∀ D, P D → ∀ k, M D k ≤ c * (Nat.log 2 D.q + k + 2) ^ c) :
    ∃ (rec : ℕ → ℕ → List (ℕ × ℕ) → ℕ) (ancW : FieldData → ℕ → ℕ) (f : Str → Str) (c_anc c_len : ℕ),
      PolyTimeComputable f ∧
      (∀ D, P D → ∀ k, ancW D k ≤ c_anc * (Nat.log 2 D.q + k + 2) ^ c_anc) ∧
      (∀ N₀ W₀, [NeZero N₀] → 1 ≤ N₀ → N₀ < 2 ^ W₀ →
        ∀ (d : ZMod N₀) (uvs : List (ℕ × ℕ)),
          (∀ p ∈ uvs, p.1 < N₀ ∧ p.2 < N₀ ∧ (p.2 : ZMod N₀) = (p.1 : ZMod N₀) * d) →
          List.foldl Nat.gcd N₀ (uvs.map Prod.fst) = 1 →
          rec N₀ W₀ uvs = ZMod.val d) ∧
      (∀ N₀ W₀ uvs, rec N₀ W₀ uvs < 2 ^ W₀) ∧
      (∀ D, P D → ∀ k, ∃ c : List (Instr ((2 * M D k + 1) * W D + ancW D k)),
        f (D.encData ++ encNat k) = encNat ((2 * M D k + 1) * W D + ancW D k) ++ encLayer c ∧
        c.length ≤ c_len * (Nat.log 2 D.q + k + 2) ^ c_len ∧
        ∀ (q : Qubits ((2 * M D k + 1) * W D + ancW D k)),
          let totW := (2 * M D k + 1) * W D + ancW D k
          let readReg := fun (off : ℕ) =>
            ∑ j : Fin (W D), if h : off + j.val < totW then (if q ⟨off + j.val, h⟩ then 2 ^ j.val else 0) else 0
          (∀ (p : Fin totW), (2 * M D k + 1) * W D ≤ p.val → q p = false) →
          (∀ i : Fin (M D k), readReg (2 * i.val * W D) < N D ∧ readReg ((2 * i.val + 1) * W D) < N D) →
          act (circUnitary c) (ket q) =
            ket (fun p : Fin totW =>
              if h : 2 * M D k * W D ≤ p.val ∧ p.val < (2 * M D k + 1) * W D then
                let uvs := List.ofFn fun i : Fin (M D k) =>
                  (readReg (2 * i.val * W D), readReg ((2 * i.val + 1) * W D))
                xor (q p) (Nat.testBit (rec (N D) (W D) uvs) (p.val - 2 * M D k * W D))
              else q p)) := by
  obtain ⟨fN, hfNp, hfNe⟩ := hfN
  obtain ⟨fW, hfWp, hfWe⟩ := hfW
  obtain ⟨fM, hfMp, hfMe⟩ := hfM
  obtain ⟨cW, hcW⟩ := hWbnd
  obtain ⟨cM, hcM⟩ := hMbnd
  have ht1 : Automatic.Poly (fun p : Str × Str => p.1 ++ p.2) :=
    poly_append_comp Automatic.Poly.fst Automatic.Poly.snd
  have hg1 := IntervalPTGlue.pairPost (IntervalPTGlue.onData hfNp) (IntervalPTGlue.onData hfWp)
    ht1
  have hf := IntervalPTGlue.pairPost hg1 hfMp poly_gcdPrint
  -- polynomial bounds of the two size parameters
  have hsize : ∀ D, P D → ∀ k, W D + M D k + 1 ≤
      (cW + cM + 1) * (Nat.log 2 D.q + k + 2) ^ (cW + cM) := by
    intro D hD k
    obtain ⟨Bq, hBq⟩ : ∃ Bq, Nat.log 2 D.q + k + 2 = Bq := ⟨_, rfl⟩
    have hB1 : 1 ≤ Bq := by omega
    have h1 : W D ≤ cW * Bq ^ (cW + cM) := by
      calc W D ≤ cW * (Nat.log 2 D.q + 2) ^ cW := hcW D hD
        _ ≤ cW * Bq ^ cW := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        _ ≤ cW * Bq ^ (cW + cM) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB1 (by omega))
    have h2 : M D k ≤ cM * Bq ^ (cW + cM) := by
      calc M D k ≤ cM * (Nat.log 2 D.q + k + 2) ^ cM := hcM D hD k
        _ = cM * Bq ^ cM := by rw [hBq]
        _ ≤ cM * Bq ^ (cW + cM) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB1 (by omega))
    have h3 : 1 ≤ Bq ^ (cW + cM) := Nat.one_le_pow _ _ hB1
    rw [hBq, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega
  refine ⟨gcdRec, fun D k => gAnc (W D) (M D k), _, 138 * (cW + cM + 1) ^ 4 + 4 * (cW + cM),
    131784 * (cW + cM + 1) ^ 4 + 4 * (cW + cM), hf, ?_, ?_, ?_, ?_⟩
  · intro D hD k
    have hs := (size_bounds (W := W D) (M := M D k) (X := W D + M D k + 1) (by omega)
      (by omega)).1
    have hb := poly_bound (Bq := Nat.log 2 D.q + k + 2) (by omega) (hsize D hD k) 138
    have hle : gAnc (W D) (M D k) ≤ gTot (W D) (M D k) := by unfold gTot; omega
    exact le_trans hle (le_trans hs hb)
  · intro N₀ W₀ _ h1 h2 d uvs hall hg
    exact gcdRec_correct N₀ W₀ h1 h2 d uvs hall hg
  · intro N₀ W₀ uvs
    exact gcdRec_lt N₀ W₀ uvs
  · intro D hD k
    obtain ⟨c, hprint, hclen, hact⟩ := print_spec (N D) (W D) (M D k) (hN D hD).1 (hN D hD).2
    refine ⟨c, ?_, ?_, ?_⟩
    · show gcdPrint ((fN (IntervalPTGlue.extractData (D.encData ++ encNat k)) ++
        fW (IntervalPTGlue.extractData (D.encData ++ encNat k))), fM (D.encData ++ encNat k)) = _
      rw [IntervalPTGlue.extractData_encData, hfNe D hD, hfWe D hD, hfMe D hD k]
      exact hprint
    · have hb := poly_bound (Bq := Nat.log 2 D.q + k + 2) (by omega) (hsize D hD k) 131784
      exact le_trans hclen hb
    · intro q totW readReg hz hin
      have h := hact q hz hin
      refine h.trans (congrArg ket (funext fun p => ?_))
      by_cases hp : 2 * M D k * W D ≤ p.val ∧ p.val < (2 * M D k + 1) * W D
      · rw [if_pos hp, dif_pos hp]
        rfl
      · rw [if_neg hp, dif_neg hp]

end Final

end GR

open GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity

theorem solution
    {P : FieldData → Prop}
    (N W : FieldData → ℕ) (M : FieldData → ℕ → ℕ) [∀ D, NeZero (N D)]
    (hN : ∀ D, P D → 1 ≤ N D ∧ N D < 2 ^ W D)
    (hfN : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = LocalHamiltonian.encBin (N D))
    (hfW : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = encNat (W D))
    (hfM : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → ∀ k, f (D.encData ++ encNat k) = encNat (M D k))
    (hWbnd : ∃ c : ℕ, ∀ D, P D → W D ≤ c * (Nat.log 2 D.q + 2) ^ c)
    (hMbnd : ∃ c : ℕ, ∀ D, P D → ∀ k, M D k ≤ c * (Nat.log 2 D.q + k + 2) ^ c) :
    ∃ (rec : ℕ → ℕ → List (ℕ × ℕ) → ℕ) (ancW : FieldData → ℕ → ℕ) (f : Str → Str) (c_anc c_len : ℕ),
      PolyTimeComputable f ∧
      (∀ D, P D → ∀ k, ancW D k ≤ c_anc * (Nat.log 2 D.q + k + 2) ^ c_anc) ∧
      (∀ N₀ W₀, [NeZero N₀] → 1 ≤ N₀ → N₀ < 2 ^ W₀ →
        ∀ (d : ZMod N₀) (uvs : List (ℕ × ℕ)),
          (∀ p ∈ uvs, p.1 < N₀ ∧ p.2 < N₀ ∧ (p.2 : ZMod N₀) = (p.1 : ZMod N₀) * d) →
          List.foldl Nat.gcd N₀ (uvs.map Prod.fst) = 1 →
          rec N₀ W₀ uvs = ZMod.val d) ∧
      (∀ N₀ W₀ uvs, rec N₀ W₀ uvs < 2 ^ W₀) ∧
      (∀ D, P D → ∀ k, ∃ c : List (Instr ((2 * M D k + 1) * W D + ancW D k)),
        f (D.encData ++ encNat k) = encNat ((2 * M D k + 1) * W D + ancW D k) ++ encLayer c ∧
        c.length ≤ c_len * (Nat.log 2 D.q + k + 2) ^ c_len ∧
        ∀ (q : Qubits ((2 * M D k + 1) * W D + ancW D k)),
          let totW := (2 * M D k + 1) * W D + ancW D k
          let readReg := fun (off : ℕ) =>
            ∑ j : Fin (W D), if h : off + j.val < totW then (if q ⟨off + j.val, h⟩ then 2 ^ j.val else 0) else 0
          (∀ (p : Fin totW), (2 * M D k + 1) * W D ≤ p.val → q p = false) →
          (∀ i : Fin (M D k), readReg (2 * i.val * W D) < N D ∧ readReg ((2 * i.val + 1) * W D) < N D) →
          act (circUnitary c) (ket q) =
            ket (fun p : Fin totW =>
              if h : 2 * M D k * W D ≤ p.val ∧ p.val < (2 * M D k + 1) * W D then
                let uvs := List.ofFn fun i : Fin (M D k) =>
                  (readReg (2 * i.val * W D), readReg ((2 * i.val + 1) * W D))
                xor (q p) (Nat.testBit (rec (N D) (W D) uvs) (p.val - 2 * M D k * W D))
              else q p)) :=
  GR.gcdRecover_main N W M hN hfN hfW hfM hWbnd hMbnd
