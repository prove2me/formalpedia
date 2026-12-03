-- Prove2me | solution 1 for GL2QFT.Circuits.quadraticRoot_uniform
-- status  : ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-12-02T22:07:03.888162+00:00
-- url     : https://prove2.me/submissions/2703ee43-4c91-4dd3-813b-1e3382bbdf7e

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime

/-!
# A uniform root oracle for `X² − X + t` in `F_{q²}`

The root is the output of a straight-line program over `F_q` whose length depends on `D`; the
circuit runs it on fresh registers, copies the two coordinates of the root to the output
register, and runs it backwards.

* Odd `q`, `q − 1 = 2^s (2E + 1)`: the root is `(1 + x)/2` with `x² = a := 1 − 4t`, computed by
  a branch-free Tonelli–Shanks iteration inside `F_{q²}`. With `d = F₁² − 4F₀` (a non-square,
  since `F` is irreducible) and `γ = d^E (F₁ + 2Y)` one has `γ² = d^{2E+1} ∈ F_q` and
  `γ^{2^s} = d^{(q−1)/2} = −1`. Start from `u = a^{2E+1}`, `x = a^{E+1}`, `c = γ`; in each of the
  `s` steps put `v = u^{2^{k−1}}`, `f = (1 − v)/2 ∈ {0, 1}` and update
  `x ↦ x (1 + f (c − 1))`, `u ↦ u (1 + f (c² − 1))`, `c ↦ c²` (`QR.ts_step`). The invariant
  `x² = a u` holds throughout and `u` ends at `1` (or `a = u = x = 0`). The squaring chain of
  every step is padded to `s − 1` multiplications so that all blocks have the same length.
* Even `q = 2^r`: with `c = F₁^{-1}` (`F₁ ≠ 0`) and `e = F₀ c²`, the Artin–Schreier recurrence
  `T ↦ T²`, `A ↦ T + A`, `E ↦ E²`, `X ↦ X + E A` run `r` times from `(t, 0, e, 0)` gives
  `X² + X = e (Tr t + t) + t (Tr e + e)` (`QR.asSeq_inv`); `Tr e = 1` because `F` has no root
  in `F_q` (`QR.tr2_e`), and the root is `X + Tr(t) · c Y`.

Parts: (1) the reversible gate engine and polynomial-basis arithmetic of `F_q` (namespace `FA`);
(2) straight-line programs over `F_q` compiled to gate lists (`FA.slp_eval`, `slp_valid`,
`slp_wires`, `slp_length`) and coordinates in `F_{q²}`; (3) the algebra (`QR.ts_step`,
`QR.asSeq_inv`, `QR.disc_pow`, `QR.tr2_e`); (4) programs given as data: the canonical
register values `QR.slpVal`, block layouts, and the printer lemma `QR.poly_slpOpsT`; (5) the two
programs and their correctness (`QR.oddRoot_eq`, `QR.evenRoot_eq`, `QR.rootOf_eq`); (6) the
circuit (`QR.qr_stream`), the printer and the size bounds; (7) `QR.root_uniform`.

The reversible gate engine and the field arithmetic of part (1) are adapted from dmitry,
Prove2Me submission b21c5de7-7614-4c40-845e-0dfba8fad98f, and marozols, submissions
80849078-bad2-4210-b1f7-6725ef84a215 (`GL2QFT.Circuits.bruhatFieldCoordinates_uniform`) and
`GL2QFT.Circuits.fq_powMul_and_exp_uniform`; the straight-line program layer and the `F_{q²}`
coordinates of part (2) are from marozols, submission 3b46ec69-aa69-4096-b071-1fdb55e4f3b6
(`GL2QFT.Circuits.branchRatioErase_uniform`), Apache-2.0.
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

namespace FA

open GL2QFT GL2QFT.Circuits GL2QFT.Supplement GL2QFT.Supplement.TotalA
  GL2QFT.Supplement.AGammaGates QAlgorithms QAlgorithms.Complexity

section Slp
open QAlgorithms.LocalHamiltonian OAI.MetricKMedian.Binary
open Automatic

/-! ### Two more register steps -/

/-- Copy an input register lying below the work area into the next work register. -/
lemma RegInv.copyIn {D : FieldData} {N B L xOff : ℕ} {s0 s : ℕ → Bool} {vals : List (ℕ → ℕ)}
    (h : RegInv D B L s0 s vals) (n : ℕ) (hn : vals.length = n) (hN : D.r * L ≤ N)
    (hx : xOff + D.r * L ≤ B) (u : ℕ → ℕ) (hu : ∀ j < D.r, u j < D.p)
    (hxv : Holds s0 xOff D.r L u) :
    RegInv D B L s0
      (evalOps (cnotCopyOps (List.range N) xOff (B + n * (D.r * L)) (D.r * L)) s)
      (vals ++ [u]) := by
  have hev := cnotCopyOps_eval (src := xOff) (dst := B + n * (D.r * L)) hN (Or.inl (by omega)) s
  refine h.step n hn u hu (fun k hk => ?_) (fun j hj i hi => ?_)
  · rw [hev k, if_neg hk]
  · have hlt := slot_lt hj hi
    rw [hev, if_pos (by omega)]
    have hsrc : xOff + (B + n * (D.r * L) + j * L + i - (B + n * (D.r * L))) =
        xOff + j * L + i := by omega
    rw [hsrc, h.low (xOff + j * L + i) (by omega), hxv j hj i hi]

/-- Power with a classical exponent, given by its bits. -/
lemma RegInv.pow {D : FieldData} {W N B L K : ℕ} {s0 s : ℕ → Bool} {vals : List (ℕ → ℕ)}
    (h : RegInv D B L s0 s vals) (expBits : List Bool) (n nreg a : ℕ) (hn : vals.length = n)
    (ha : a < vals.length) (hnreg : n < nreg)
    (hN : max (D.r * L) (max (max D.r L) expBits.length) ≤ N) (hL : 1 ≤ L)
    (hW : B + nreg * (D.r * L) + fqPowScrW expBits.length D.r L ≤ W)
    (hML : 2 * D.p < 2 ^ L) (hK : K = 2 ^ L - D.p) :
    ∃ w : ℕ → ℕ, polyEvalFq D w = polyEvalFq D vals[a] ^ decodeBits expBits ∧
      RegInv D B L s0 (evalOps (fqPowOps (List.range N) (negFList D) expBits D.r
        (B + a * (D.r * L)) (B + n * (D.r * L)) (B + nreg * (D.r * L)) K L) s) (vals ++ [w]) := by
  subst hn
  have ha' : a * (D.r * L) + D.r * L ≤ vals.length * (D.r * L) := by
    calc a * (D.r * L) + D.r * L = (a + 1) * (D.r * L) := by ring
      _ ≤ vals.length * (D.r * L) := Nat.mul_le_mul_right _ ha
  have hn' : vals.length * (D.r * L) + D.r * L ≤ nreg * (D.r * L) := by
    calc vals.length * (D.r * L) + D.r * L = (vals.length + 1) * (D.r * L) := by ring
      _ ≤ nreg * (D.r * L) := Nat.mul_le_mul_right _ hnreg
  have hev := fqPowOps_eval D expBits (W := W) (N := N) (xOff := B + a * (D.r * L))
    (dst := B + vals.length * (D.r * L)) (scr := B + nreg * (D.r * L)) (K := K) (L := L) hN hL
    (by omega) (by omega) hW (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    hML hK vals[a] (h.reg a ha).1 s (h.reg a ha).2 (fun k hk => h.high _ (by omega))
  dsimp only at hev
  obtain ⟨hout, w, hw, hpoly, hval⟩ := hev
  exact ⟨w, hpoly, h.step _ rfl w hw hout hval⟩

/-! ### Straight-line programs over `F_q` -/

/-- One step of a straight-line program; each step fills the next work register. -/
inductive Ins where
  | load (c : ℕ)
  | inp (i : ℕ)
  | add (a b : ℕ)
  | sub (a b : ℕ)
  | mul (a b : ℕ)
  | pow (a : ℕ)

/-- The gates of one step, writing work register `n`. -/
def insOps (fuel negF : List ℕ) (consts : List (List ℕ)) (inOffs : List ℕ) (expBits : List Bool)
    (r B nreg M K L n : ℕ) : Ins → List Op
  | .load c => loadOps fuel (consts[c]?.getD []) r (B + n * (r * L)) L
  | .inp i => cnotCopyOps fuel (inOffs[i]?.getD 0) (B + n * (r * L)) (r * L)
  | .add a b => fqAddOps fuel r (B + a * (r * L)) (B + b * (r * L)) (B + n * (r * L))
      (B + nreg * (r * L)) K L
  | .sub a b => fqSubOps fuel r (B + a * (r * L)) (B + b * (r * L)) (B + n * (r * L))
      (B + nreg * (r * L)) M K L
  | .mul a b => fqMulOps fuel negF r (B + a * (r * L)) (B + b * (r * L)) (B + n * (r * L))
      (B + nreg * (r * L)) K L
  | .pow a => fqPowOps fuel negF expBits r (B + a * (r * L)) (B + n * (r * L))
      (B + nreg * (r * L)) K L

/-- The gates of a program whose first step writes work register `n`. -/
def slpOps (fuel negF : List ℕ) (consts : List (List ℕ)) (inOffs : List ℕ) (expBits : List Bool)
    (r B nreg M K L : ℕ) : ℕ → List Ins → List Op
  | _, [] => []
  | n, ins :: rest => insOps fuel negF consts inOffs expBits r B nreg M K L n ins ++
      slpOps fuel negF consts inOffs expBits r B nreg M K L (n + 1) rest

/-- The value of a step, given the values `V` of the earlier registers. -/
def insVal {F : Type*} [Field F] (cv iv : ℕ → F) (e : ℕ) (V : ℕ → F) : Ins → F
  | .load c => cv c
  | .inp i => iv i
  | .add a b => V a + V b
  | .sub a b => V a - V b
  | .mul a b => V a * V b
  | .pow a => V a ^ e

/-- Operands refer to earlier registers (and `add` to two different ones in increasing order). -/
def insWF (nconst nin n : ℕ) : Ins → Bool
  | .load c => decide (c < nconst)
  | .inp i => decide (i < nin)
  | .add a b => decide (a < b) && decide (b < n)
  | .sub a b => decide (a < n) && decide (b < n)
  | .mul a b => decide (a < n) && decide (b < n)
  | .pow a => decide (a < n)

def slpWF (nconst nin nreg : ℕ) : ℕ → List Ins → Bool
  | _, [] => true
  | n, ins :: rest => insWF nconst nin n ins && decide (n < nreg) &&
      slpWF nconst nin nreg (n + 1) rest

lemma slpWF_cons {nconst nin nreg n : ℕ} {ins : Ins} {rest : List Ins}
    (h : slpWF nconst nin nreg n (ins :: rest) = true) :
    insWF nconst nin n ins = true ∧ n < nreg ∧ slpWF nconst nin nreg (n + 1) rest = true := by
  simp only [slpWF, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

lemma insVal_congr {F : Type*} [Field F] (cv iv : ℕ → F) (e : ℕ) {V V' : ℕ → F} {nconst nin n : ℕ}
    {ins : Ins} (hwf : insWF nconst nin n ins = true) (h : ∀ a < n, V a = V' a) :
    insVal cv iv e V ins = insVal cv iv e V' ins := by
  cases ins with
  | load c => rfl
  | inp i => rfl
  | add a b =>
    simp only [insWF, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [insVal, h a (by omega), h b hwf.2]
  | sub a b =>
    simp only [insWF, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [insVal, h a hwf.1, h b hwf.2]
  | mul a b =>
    simp only [insWF, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [insVal, h a hwf.1, h b hwf.2]
  | pow a =>
    simp only [insWF, decide_eq_true_eq] at hwf
    simp only [insVal, h a hwf]

/-- The field element held by work register `i`. -/
def PE (D : FieldData) (vals : List (ℕ → ℕ)) (i : ℕ) : D.Fq :=
  polyEvalFq D (vals[i]?.getD (fun _ => 0))

lemma PE_lt (D : FieldData) (vals : List (ℕ → ℕ)) {i : ℕ} (hi : i < vals.length) :
    PE D vals i = polyEvalFq D vals[i] := by
  simp [PE, hi]

lemma PE_append_left (D : FieldData) (vals l : List (ℕ → ℕ)) {i : ℕ} (hi : i < vals.length) :
    PE D (vals ++ l) i = PE D vals i := by
  simp [PE, List.getElem?_append_left hi]

lemma PE_append_mid (D : FieldData) (vals l : List (ℕ → ℕ)) (w : ℕ → ℕ) :
    PE D (vals ++ w :: l) vals.length = polyEvalFq D w := by
  simp [PE]

/-- A well-formed program run on a register state fills one work register per step with the
values prescribed by `insVal`. -/
theorem slp_eval (D : FieldData) {W N B K L nreg : ℕ} (consts : List (List ℕ)) (inOffs : List ℕ)
    (expBits : List Bool) (cv iv : ℕ → D.Fq)
    (hN : max (D.r * L) (max (max D.r L) expBits.length) ≤ N) (hL : 1 ≤ L)
    (hW : B + nreg * (D.r * L) + fqPowScrW expBits.length D.r L ≤ W)
    (hML : 2 * D.p < 2 ^ L) (hK : K = 2 ^ L - D.p)
    (hconst : ∀ c < consts.length, (∀ j < D.r, (consts[c]?.getD [])[j]?.getD 0 < D.p) ∧
      polyEvalFq D (fun j => (consts[c]?.getD [])[j]?.getD 0) = cv c)
    (s0 : ℕ → Bool)
    (hin : ∀ i < inOffs.length, inOffs[i]?.getD 0 + D.r * L ≤ B ∧
      ∃ u : ℕ → ℕ, (∀ j < D.r, u j < D.p) ∧ Holds s0 (inOffs[i]?.getD 0) D.r L u ∧
        polyEvalFq D u = iv i) :
    ∀ (prog : List Ins) (vals : List (ℕ → ℕ)) (s : ℕ → Bool),
      RegInv D B L s0 s vals → slpWF consts.length inOffs.length nreg vals.length prog = true →
      ∃ vals' : List (ℕ → ℕ), vals'.length = prog.length ∧
        RegInv D B L s0 (evalOps (slpOps (List.range N) (negFList D) consts inOffs expBits D.r B
          nreg D.p K L vals.length prog) s) (vals ++ vals') ∧
        ∀ k (hk : k < prog.length), PE D (vals ++ vals') (vals.length + k) =
          insVal cv iv (decodeBits expBits) (PE D (vals ++ vals')) prog[k] := by
  have hNmul : max (D.r * L) (max D.r L) ≤ N :=
    max_le (le_trans (le_max_left _ _) hN)
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN))
  have hNrL : max D.r L ≤ N := le_trans (le_max_right _ _) hNmul
  have hNR : D.r * L ≤ N := le_trans (le_max_left _ _) hN
  have hWm : B + nreg * (D.r * L) + fqMulScrW D.r L ≤ W :=
    le_trans (Nat.add_le_add_left (fqMulScrW_le_fqPowScrW expBits.length D.r L) _) hW
  intro prog
  induction prog with
  | nil =>
    intro vals s hI _
    exact ⟨[], rfl, by simpa [slpOps] using hI, fun k hk => absurd hk (by simp)⟩
  | cons ins rest ih =>
    intro vals s hI hwf
    obtain ⟨hins, hnreg, hrest⟩ := slpWF_cons hwf
    -- one step
    have hstep : ∃ w : ℕ → ℕ,
        RegInv D B L s0 (evalOps (insOps (List.range N) (negFList D) consts inOffs expBits D.r B
          nreg D.p K L vals.length ins) s) (vals ++ [w]) ∧
        polyEvalFq D w = insVal cv iv (decodeBits expBits) (PE D vals) ins := by
      cases ins with
      | load c =>
        simp only [insWF, decide_eq_true_eq] at hins
        obtain ⟨hlt, hval⟩ := hconst c hins
        exact ⟨_, hI.load (N := N) vals.length rfl (consts[c]?.getD []) hNrL hlt, hval⟩
      | inp i =>
        simp only [insWF, decide_eq_true_eq] at hins
        obtain ⟨hoff, u, hu, hh, hval⟩ := hin i hins
        exact ⟨u, hI.copyIn (N := N) vals.length rfl hNR hoff u hu hh, hval⟩
      | add a b =>
        simp only [insWF, Bool.and_eq_true, decide_eq_true_eq] at hins
        obtain ⟨w, hw, hI'⟩ := hI.add (W := W) (N := N) (K := K) vals.length nreg a b rfl hins.1
          hins.2 hnreg hNrL hL hWm hML hK
        refine ⟨w, hI', ?_⟩
        rw [hw, insVal, PE_lt D vals (by omega), PE_lt D vals hins.2]
      | sub a b =>
        simp only [insWF, Bool.and_eq_true, decide_eq_true_eq] at hins
        obtain ⟨w, hw, hI'⟩ := hI.sub (W := W) (N := N) (K := K) vals.length nreg a b rfl hins.1
          hins.2 hnreg hNrL hL hWm hML hK
        refine ⟨w, hI', ?_⟩
        rw [hw, insVal, PE_lt D vals hins.1, PE_lt D vals hins.2]
      | mul a b =>
        simp only [insWF, Bool.and_eq_true, decide_eq_true_eq] at hins
        obtain ⟨w, hw, hI'⟩ := hI.mul (W := W) (N := N) (K := K) vals.length nreg a b rfl hins.1
          hins.2 hnreg hNmul hL hWm hML hK
        refine ⟨w, hI', ?_⟩
        rw [hw, insVal, PE_lt D vals hins.1, PE_lt D vals hins.2]
      | pow a =>
        simp only [insWF, decide_eq_true_eq] at hins
        obtain ⟨w, hw, hI'⟩ := hI.pow (W := W) (N := N) (K := K) expBits vals.length nreg a rfl
          hins hnreg hN hL hW hML hK
        refine ⟨w, hI', ?_⟩
        rw [hw, insVal, PE_lt D vals hins]
    obtain ⟨w, hIw, hwval⟩ := hstep
    have hlen1 : (vals ++ [w]).length = vals.length + 1 := by simp
    obtain ⟨vals'', hlen'', hI'', hsteps⟩ := ih (vals ++ [w]) _ hIw (by rw [hlen1]; exact hrest)
    have happ : vals ++ [w] ++ vals'' = vals ++ w :: vals'' := by simp
    refine ⟨w :: vals'', by simp [hlen''], ?_, ?_⟩
    · rw [slpOps, evalOps_append, ← happ]
      rw [hlen1] at hI''
      exact hI''
    · intro k hk
      cases k with
      | zero =>
        rw [Nat.add_zero, PE_append_mid, hwval]
        exact insVal_congr cv iv _ hins (fun a ha => (PE_append_left D vals _ ha).symm)
      | succ k =>
        have hk' : k < rest.length := by simpa using hk
        have := hsteps k hk'
        rw [happ, hlen1] at this
        rw [show vals.length + (k + 1) = vals.length + 1 + k by omega, this]
        rfl

/-! ### Validity, wires, size and printing of programs -/

lemma reg_le {a n R : ℕ} (h : a < n) : a * R + R ≤ n * R := by
  calc a * R + R = (a + 1) * R := by ring
    _ ≤ n * R := Nat.mul_le_mul_right _ h

lemma cnotCopyOps_length {N src dst len : ℕ} (hN : len ≤ N) :
    (cnotCopyOps (List.range N) src dst len).length = len := by
  simp [cnotCopyOps, rangeFuel_eq_range hN]

theorem slp_valid {W N : ℕ} (negF : List ℕ) (consts : List (List ℕ)) (inOffs : List ℕ)
    (expBits : List Bool) {r B nreg M K L : ℕ}
    (hN : max (r * L) (max (max r L) expBits.length) ≤ N) (hL : 1 ≤ L) (hr : 1 ≤ r)
    (hW : B + nreg * (r * L) + fqPowScrW expBits.length r L ≤ W)
    (hin : ∀ i < inOffs.length, inOffs[i]?.getD 0 + r * L ≤ B) :
    ∀ (prog : List Ins) (n : ℕ), slpWF consts.length inOffs.length nreg n prog = true →
      ∀ op ∈ slpOps (List.range N) negF consts inOffs expBits r B nreg M K L n prog,
        ValidOp W op := by
  have hNmul : max (r * L) (max r L) ≤ N :=
    max_le (le_trans (le_max_left _ _) hN)
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN))
  have hNrL : max r L ≤ N := le_trans (le_max_right _ _) hNmul
  have hNR : r * L ≤ N := le_trans (le_max_left _ _) hN
  have hmp := fqMulScrW_le_fqPowScrW expBits.length r L
  have h9 := fqMulScrW_ge_nine_add_three r L hr hL
  intro prog
  induction prog with
  | nil => intro n _ op hop; simp [slpOps] at hop
  | cons ins rest ih =>
    intro n hwf op hop
    obtain ⟨hins, hnreg, hrest⟩ := slpWF_cons hwf
    have hn' := reg_le (R := r * L) hnreg
    simp only [slpOps, List.mem_append] at hop
    rcases hop with hop | hop
    · cases ins with
      | load c => exact loadOps_valid _ hNrL (by omega) op hop
      | inp i =>
        simp only [insWF, decide_eq_true_eq] at hins
        have hi := hin i hins
        exact cnotCopyOps_valid hNR (by omega) (by omega) (Or.inl (by omega)) op hop
      | add a b =>
        simp only [insWF, Bool.and_eq_true, decide_eq_true_eq] at hins
        have hab := reg_le (R := r * L) hins.1
        have hb := reg_le (R := r * L) hins.2
        exact fqAddOps_valid hNrL hL (by omega) (by omega) (by omega) (by omega)
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) op hop
      | sub a b =>
        simp only [insWF, Bool.and_eq_true, decide_eq_true_eq] at hins
        have ha := reg_le (R := r * L) hins.1
        have hb := reg_le (R := r * L) hins.2
        exact fqSubOps_valid hNrL hL (by omega) (by omega) (by omega) (by omega)
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) op hop
      | mul a b =>
        simp only [insWF, Bool.and_eq_true, decide_eq_true_eq] at hins
        have ha := reg_le (R := r * L) hins.1
        have hb := reg_le (R := r * L) hins.2
        exact fqMulOps_valid negF hNmul hL hr (by omega) (by omega) (by omega) (by omega)
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) op hop
      | pow a =>
        simp only [insWF, decide_eq_true_eq] at hins
        have ha := reg_le (R := r * L) hins
        exact fqPowOps_valid negF expBits hN hL hr (by omega) (by omega) hW
          (Or.inl (by omega)) (Or.inl (by omega)) op hop
    · exact ih (n + 1) hrest op hop

theorem slp_wires {P : ℕ → Prop} {N : ℕ} (negF : List ℕ) (consts : List (List ℕ))
    (inOffs : List ℕ) (expBits : List Bool) {r B nreg M K L : ℕ}
    (hN : max (r * L) (max (max r L) expBits.length) ≤ N) (hL : 1 ≤ L) (hr : 1 ≤ r)
    (hwork : ∀ k < nreg * (r * L) + fqPowScrW expBits.length r L, P (B + k))
    (hinP : ∀ i < inOffs.length, ∀ t < r * L, P (inOffs[i]?.getD 0 + t)) :
    ∀ (prog : List Ins) (n : ℕ), slpWF consts.length inOffs.length nreg n prog = true →
      ∀ op ∈ slpOps (List.range N) negF consts inOffs expBits r B nreg M K L n prog,
        opAllWires P op := by
  have hNmul : max (r * L) (max r L) ≤ N :=
    max_le (le_trans (le_max_left _ _) hN)
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN))
  have hNrL : max r L ≤ N := le_trans (le_max_right _ _) hNmul
  have hNR : r * L ≤ N := le_trans (le_max_left _ _) hN
  have hmp := fqMulScrW_le_fqPowScrW expBits.length r L
  have h9 := fqMulScrW_ge_nine_add_three r L hr hL
  have hreg : ∀ c, c < nreg → ∀ i < r * L, P (B + c * (r * L) + i) := fun c hc i hi => by
    have hc' := reg_le (R := r * L) hc
    have := hwork (c * (r * L) + i) (by omega)
    simpa [Nat.add_assoc] using this
  have hscr : ∀ len, len ≤ fqPowScrW expBits.length r L → ∀ k < len,
      P (B + nreg * (r * L) + k) := fun len hlen k hk => by
    have := hwork (nreg * (r * L) + k) (by omega)
    simpa [Nat.add_assoc] using this
  intro prog
  induction prog with
  | nil => intro n _ op hop; simp [slpOps] at hop
  | cons ins rest ih =>
    intro n hwf op hop
    obtain ⟨hins, hnreg, hrest⟩ := slpWF_cons hwf
    simp only [slpOps, List.mem_append] at hop
    rcases hop with hop | hop
    · cases ins with
      | load c => exact loadOps_wires _ hNrL (hreg n hnreg) op hop
      | inp i =>
        simp only [insWF, decide_eq_true_eq] at hins
        exact cnotCopyOps_wires hNR (fun t ht => ⟨hinP i hins t ht, hreg n hnreg t ht⟩) op hop
      | add a b =>
        simp only [insWF, Bool.and_eq_true, decide_eq_true_eq] at hins
        exact fqAddOps_wires hNrL (hreg a (by omega)) (hreg b (by omega)) (hreg n hnreg)
          (hscr _ (by omega)) op hop
      | sub a b =>
        simp only [insWF, Bool.and_eq_true, decide_eq_true_eq] at hins
        exact fqSubOps_wires hNrL (hreg a (by omega)) (hreg b (by omega)) (hreg n hnreg)
          (hscr _ (by omega)) op hop
      | mul a b =>
        simp only [insWF, Bool.and_eq_true, decide_eq_true_eq] at hins
        exact fqMulOps_wires negF hNmul hr (hreg a (by omega)) (hreg b (by omega))
          (hreg n hnreg) (hscr _ hmp) op hop
      | pow a =>
        simp only [insWF, decide_eq_true_eq] at hins
        exact fqPowOps_wires negF expBits hN hL hr (hreg a (by omega)) (hreg n hnreg)
          (hscr _ le_rfl) op hop
    · exact ih (n + 1) hrest op hop

theorem slp_length {N : ℕ} (negF : List ℕ) (consts : List (List ℕ)) (inOffs : List ℕ)
    (expBits : List Bool) {r B nreg M K L : ℕ}
    (hN : max (r * L) (max (max r L) expBits.length) ≤ N) (hL : 1 ≤ L) (hr : 1 ≤ r) :
    ∀ (prog : List Ins) (n : ℕ),
      (slpOps (List.range N) negF consts inOffs expBits r B nreg M K L n prog).length ≤
        prog.length * (3810 * (expBits.length + 1) * r * r * L * L) := by
  have hNmul : max (r * L) (max r L) ≤ N :=
    max_le (le_trans (le_max_left _ _) hN)
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN))
  have hNrL : max r L ≤ N := le_trans (le_max_right _ _) hNmul
  have hNR : r * L ≤ N := le_trans (le_max_left _ _) hN
  obtain ⟨Q, hQ⟩ : ∃ Q, r * r * L * L = Q := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, expBits.length = E := ⟨_, rfl⟩
  have hRQ : r * L ≤ Q := by
    rw [← hQ]
    calc r * L ≤ (r * r) * (L * L) :=
          Nat.mul_le_mul (Nat.le_mul_of_pos_right r hr) (Nat.le_mul_of_pos_right L hL)
      _ = r * r * L * L := by ring
  have hrR : r ≤ r * L := Nat.le_mul_of_pos_right r hL
  have hT : 3810 * (E + 1) * r * r * L * L = 3810 * (E * Q) + 3810 * Q := by rw [← hQ]; ring
  have h950 : 950 * r * r * L * L = 950 * Q := by rw [← hQ]; ring
  have hadd : r * (25 * L + 2) = 25 * (r * L) + 2 * r := by ring
  have hsub : r * (41 * L + 4) = 41 * (r * L) + 4 * r := by ring
  have hins : ∀ (n : ℕ) (ins : Ins),
      (insOps (List.range N) negF consts inOffs expBits r B nreg M K L n ins).length ≤
        3810 * (E + 1) * r * r * L * L := by
    intro n ins
    cases ins with
    | load c =>
      have := loadOps_length_le (dst := B + n * (r * L)) (consts[c]?.getD []) hNrL
      simp only [insOps]; omega
    | inp i =>
      have := cnotCopyOps_length (src := inOffs[i]?.getD 0) (dst := B + n * (r * L)) hNR
      simp only [insOps]; omega
    | add a b =>
      have := fqAddOps_length_le (aOff := B + a * (r * L)) (bOff := B + b * (r * L))
        (dst := B + n * (r * L)) (scr := B + nreg * (r * L)) (K := K) hNrL
      simp only [insOps]; omega
    | sub a b =>
      have := fqSubOps_length_le (aOff := B + a * (r * L)) (bOff := B + b * (r * L))
        (dst := B + n * (r * L)) (scr := B + nreg * (r * L)) (M := M) (K := K) hNrL
      simp only [insOps]; omega
    | mul a b =>
      have := fqMulOps_length_le negF (aOff := B + a * (r * L)) (bOff := B + b * (r * L))
        (dst := B + n * (r * L)) (scr := B + nreg * (r * L)) (K := K) hNmul hL hr
      simp only [insOps]; omega
    | pow a =>
      have := fqPowOps_length_le negF expBits (xOff := B + a * (r * L))
        (dst := B + n * (r * L)) (scr := B + nreg * (r * L)) (K := K) hN hL hr
      rw [hE] at this
      simp only [insOps]; omega
  intro prog
  induction prog with
  | nil => intro n; simp [slpOps]
  | cons ins rest ih =>
    intro n
    have h1 := hins n ins
    have h2 := ih (n + 1)
    rw [hE] at h2 ⊢
    rw [slpOps, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem poly_slpOps {α : Type} [Automatic.Coding α] [Inhabited α] {fuel negF : α → List ℕ}
    {consts : α → List (List ℕ)} {inOffs : α → List ℕ} {expBits : α → List Bool}
    {r B M K L : α → ℕ} (nreg : ℕ)
    (hf : Automatic.Poly fuel) (hnf : Automatic.Poly negF) (hc : Automatic.Poly consts)
    (hi : Automatic.Poly inOffs) (he : Automatic.Poly expBits) (hr : Automatic.Poly r)
    (hB : Automatic.Poly B) (hM : Automatic.Poly M) (hK : Automatic.Poly K)
    (hL : Automatic.Poly L) :
    ∀ (prog : List Ins) (n : ℕ), Automatic.Poly (fun x =>
      slpOps (fuel x) (negF x) (consts x) (inOffs x) (expBits x) (r x) (B x) nreg (M x) (K x)
        (L x) n prog) := by
  have hR := poly_natMul_comp hr hL
  have hreg : ∀ c : ℕ, Automatic.Poly (fun x => B x + c * (r x * L x)) := fun c =>
    poly_natAdd_comp hB (poly_natMul_comp (Automatic.Poly.const c) hR)
  have hins : ∀ (n : ℕ) (ins : Ins), Automatic.Poly (fun x =>
      insOps (fuel x) (negF x) (consts x) (inOffs x) (expBits x) (r x) (B x) nreg (M x) (K x)
        (L x) n ins) := by
    intro n ins
    cases ins with
    | load c =>
      exact poly_loadOps_comp hf
        (Automatic.Poly.list_getD_comp ([] : List ℕ) hc (Automatic.Poly.const c)) hr (hreg n) hL
    | inp i =>
      exact poly_cnotCopyOps_comp hf
        (Automatic.Poly.list_getD_comp 0 hi (Automatic.Poly.const i)) (hreg n) hR
    | add a b => exact poly_fqAddOps_comp hf hr (hreg a) (hreg b) (hreg n) (hreg nreg) hK hL
    | sub a b => exact poly_fqSubOps_comp hf hr (hreg a) (hreg b) (hreg n) (hreg nreg) hM hK hL
    | mul a b => exact poly_fqMulOps_comp hf hnf hr (hreg a) (hreg b) (hreg n) (hreg nreg) hK hL
    | pow a => exact poly_fqPowOps_comp hf hnf he hr (hreg a) (hreg n) (hreg nreg) hK hL
  intro prog
  induction prog with
  | nil => intro n; exact Automatic.Poly.const ([] : List Op)
  | cons ins rest ih => intro n; exact poly_append_comp (hins n ins) (ih (n + 1))

end Slp

end FA

namespace FA

open GL2QFT GL2QFT.Circuits GL2QFT.Supplement GL2QFT.Supplement.TotalA
  GL2QFT.Supplement.AGammaGates QAlgorithms QAlgorithms.Complexity

section Coords
open Polynomial

/-! ### Coordinates in `F_{q²} = F_q[Y]/(Y² + F₁ Y + F₀)` -/

/-- The first coordinate of `z` in the basis `1, Y`. -/
def co0 (D : FieldData) (z : D.Fq2) : D.Fq := (AdjoinRoot.modByMonicHom D.F_monic z).coeff 0

/-- The second coordinate of `z` in the basis `1, Y`. -/
def co1 (D : FieldData) (z : D.Fq2) : D.Fq := (AdjoinRoot.modByMonicHom D.F_monic z).coeff 1

lemma F_degree (D : FieldData) : D.F.degree = 2 := by
  rw [Polynomial.degree_eq_natDegree D.F_monic.ne_zero, D.F_deg]; rfl

lemma F_expand (D : FieldData) :
    D.F = X ^ 2 + C (D.F.coeff 1) * X + C (D.F.coeff 0) := by
  obtain ⟨F0, hF0⟩ : ∃ F0, D.F.coeff 0 = F0 := ⟨_, rfl⟩
  obtain ⟨F1, hF1⟩ : ∃ F1, D.F.coeff 1 = F1 := ⟨_, rfl⟩
  have h := D.F_monic.as_sum
  rw [D.F_deg, Finset.sum_range_succ, Finset.sum_range_one, hF0, hF1] at h
  rw [h]; simp; ring

lemma Y_sq (D : FieldData) :
    AdjoinRoot.root D.F ^ 2 + algebraMap D.Fq D.Fq2 (D.F.coeff 1) * AdjoinRoot.root D.F +
      algebraMap D.Fq D.Fq2 (D.F.coeff 0) = 0 := by
  have h : AdjoinRoot.mk D.F D.F = 0 := AdjoinRoot.mk_self
  have h' : AdjoinRoot.mk D.F (X ^ 2 + C (D.F.coeff 1) * X + C (D.F.coeff 0)) = 0 := by
    rw [← F_expand D]; exact h
  simpa [AdjoinRoot.mk_C, AdjoinRoot.mk_X, AdjoinRoot.algebraMap_eq] using h'

/-- Every element is `a + b Y` with its two coordinates. -/
lemma fq2_decomp (D : FieldData) (z : D.Fq2) :
    z = algebraMap D.Fq D.Fq2 (co0 D z) + algebraMap D.Fq D.Fq2 (co1 D z) * AdjoinRoot.root D.F := by
  unfold co0 co1
  obtain ⟨P, hP⟩ : ∃ P, AdjoinRoot.modByMonicHom D.F_monic z = P := ⟨_, rfl⟩
  have hmk : AdjoinRoot.mk D.F P = z := by
    rw [← hP]; exact AdjoinRoot.mk_leftInverse D.F_monic z
  have hPlt : P.degree < 2 := by
    rw [← hP, ← F_degree D]
    have hh : AdjoinRoot.modByMonicHom D.F_monic z =
        AdjoinRoot.modByMonicHom D.F_monic (AdjoinRoot.mk D.F P) := by rw [hmk]
    rw [hh, AdjoinRoot.modByMonicHom_mk]
    exact Polynomial.degree_modByMonic_lt _ D.F_monic
  have hPdeg : P.natDegree ≤ 1 := by
    by_cases h0 : P = 0
    · simp [h0]
    · have : P.natDegree < 2 :=
        (Polynomial.natDegree_lt_iff_degree_lt h0).mpr (by exact_mod_cast hPlt)
      omega
  have hPeq : P = C (P.coeff 1) * X + C (P.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one hPdeg
  rw [hP]
  conv_lhs => rw [← hmk, hPeq]
  simp [AdjoinRoot.mk_C, AdjoinRoot.mk_X, AdjoinRoot.algebraMap_eq]
  ring

/-- The coordinates of `a + b Y`. -/
lemma co_mk (D : FieldData) (a b : D.Fq) :
    co0 D (algebraMap D.Fq D.Fq2 a + algebraMap D.Fq D.Fq2 b * AdjoinRoot.root D.F) = a ∧
    co1 D (algebraMap D.Fq D.Fq2 a + algebraMap D.Fq D.Fq2 b * AdjoinRoot.root D.F) = b := by
  have he : algebraMap D.Fq D.Fq2 a + algebraMap D.Fq D.Fq2 b * AdjoinRoot.root D.F =
      AdjoinRoot.mk D.F (C a + C b * X) := by
    simp [AdjoinRoot.mk_C, AdjoinRoot.mk_X, AdjoinRoot.algebraMap_eq]
  have hdeg : (C a + C b * X : D.Fq[X]).degree < D.F.degree := by
    rw [F_degree D]
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _) (by decide)
  have hmod : AdjoinRoot.modByMonicHom D.F_monic (AdjoinRoot.mk D.F (C a + C b * X)) =
      C a + C b * X := by
    rw [AdjoinRoot.modByMonicHom_mk]
    exact (Polynomial.modByMonic_eq_self_iff D.F_monic).mpr hdeg
  unfold co0 co1
  rw [he, hmod]
  constructor <;> simp

lemma co_eq (D : FieldData) {z : D.Fq2} {a b : D.Fq}
    (h : z = algebraMap D.Fq D.Fq2 a + algebraMap D.Fq D.Fq2 b * AdjoinRoot.root D.F) :
    co0 D z = a ∧ co1 D z = b := by
  rw [h]; exact co_mk D a b

lemma co_one (D : FieldData) : co0 D 1 = 1 ∧ co1 D 1 = 0 :=
  co_eq D (by simp)

lemma co_zero (D : FieldData) : co0 D 0 = 0 ∧ co1 D 0 = 0 :=
  co_eq D (by simp)

/-- The product of `a + b Y` and `c + d Y`. -/
lemma mk_mul (D : FieldData) (a b c d : D.Fq) :
    (algebraMap D.Fq D.Fq2 a + algebraMap D.Fq D.Fq2 b * AdjoinRoot.root D.F) *
      (algebraMap D.Fq D.Fq2 c + algebraMap D.Fq D.Fq2 d * AdjoinRoot.root D.F) =
    algebraMap D.Fq D.Fq2 (a * c - b * d * D.F.coeff 0) +
      algebraMap D.Fq D.Fq2 (a * d + b * c - b * d * D.F.coeff 1) * AdjoinRoot.root D.F := by
  have hY := Y_sq D
  simp only [map_sub, map_add, map_mul]
  linear_combination (algebraMap D.Fq D.Fq2 b * algebraMap D.Fq D.Fq2 d) * hY

lemma co_mul (D : FieldData) (z w : D.Fq2) :
    co0 D (z * w) = co0 D z * co0 D w - co1 D z * co1 D w * D.F.coeff 0 ∧
    co1 D (z * w) = co0 D z * co1 D w + co1 D z * co0 D w - co1 D z * co1 D w * D.F.coeff 1 := by
  refine co_eq D ?_
  rw [← mk_mul, ← fq2_decomp, ← fq2_decomp]

lemma co_one_add (D : FieldData) (z : D.Fq2) :
    co0 D (1 + z) = 1 + co0 D z ∧ co1 D (1 + z) = co1 D z := by
  refine co_eq D ?_
  conv_lhs => rw [fq2_decomp D z]
  simp only [map_add, map_one]
  ring

lemma co_algebraMap_mul (D : FieldData) (t : D.Fq) (z : D.Fq2) :
    co0 D (algebraMap D.Fq D.Fq2 t * z) = t * co0 D z ∧
    co1 D (algebraMap D.Fq D.Fq2 t * z) = t * co1 D z := by
  refine co_eq D ?_
  conv_lhs => rw [fq2_decomp D z]
  simp only [map_mul]
  ring

/-- The norm form `a² − a b F₁ + b² F₀` vanishes only at the origin. -/
lemma norm_form_ne_zero (D : FieldData) {a b : D.Fq} (h : ¬ (a = 0 ∧ b = 0)) :
    a * a - a * (b * D.F.coeff 1) + b * b * D.F.coeff 0 ≠ 0 := by
  have : IsDomain D.Fq2 := inferInstance
  intro hN
  have hprod := mk_mul D a b (a - b * D.F.coeff 1) (-b)
  have h1 : a * (a - b * D.F.coeff 1) - b * -b * D.F.coeff 0 = 0 := by linear_combination hN
  have h2 : a * -b + b * (a - b * D.F.coeff 1) - b * -b * D.F.coeff 1 = 0 := by ring
  rw [h1, h2, map_zero, zero_mul, add_zero] at hprod
  rcases mul_eq_zero.mp hprod with hz | hz
  · have hc := co_mk D a b
    rw [hz] at hc
    exact h ⟨hc.1.symm.trans (co_zero D).1, hc.2.symm.trans (co_zero D).2⟩
  · have hc := co_mk D (a - b * D.F.coeff 1) (-b)
    rw [hz] at hc
    have hb : b = 0 := by
      have := hc.2.symm.trans (co_zero D).2
      exact neg_eq_zero.mp this
    have ha : a = 0 := by
      have := hc.1.symm.trans (co_zero D).1
      rw [hb] at this
      simpa using this
    exact h ⟨ha, hb⟩

end Coords

end FA

namespace QR

open GL2QFT GL2QFT.Circuits FA

section AbstractAlgebra

/-! ### One step of the branch-free Tonelli–Shanks iteration -/

/-- If `x² = b u`, `u^{2^{k+1}} = 1` and `c^{2^{k+1}} = −1`, then with `v = u^{2^k}`,
`f = (1 − v)/2`, the updates `x ↦ x (1 + f (c − 1))`, `u ↦ u (1 + f (c² − 1))` keep `x² = b u`
and halve the order bound of `u`. -/
lemma ts_step {L : Type*} [Field L] (h2 : (2 : L) ≠ 0) (k : ℕ) {b u x c f : L}
    (hx : x ^ 2 = b * u) (hu : u ^ 2 ^ (k + 1) = 1) (hc : c ^ 2 ^ (k + 1) = -1)
    (hf : 2 * f = 1 - u ^ 2 ^ k) :
    (x * (1 + f * (c - 1))) ^ 2 = b * (u * (1 + f * (c ^ 2 - 1))) ∧
      (u * (1 + f * (c ^ 2 - 1))) ^ 2 ^ k = 1 := by
  have hv : (u ^ 2 ^ k) ^ 2 = 1 := by rw [← pow_mul, ← pow_succ]; exact hu
  have hv' : (u ^ 2 ^ k - 1) * (u ^ 2 ^ k + 1) = 0 := by linear_combination hv
  rcases mul_eq_zero.mp hv' with h | h
  · have hv1 : u ^ 2 ^ k = 1 := sub_eq_zero.mp h
    have hf0 : f = 0 := by
      rw [hv1, sub_self] at hf
      exact (mul_eq_zero.mp hf).resolve_left h2
    subst hf0
    refine ⟨by rw [show (x * (1 + 0 * (c - 1))) ^ 2 = x ^ 2 by ring, hx]; ring, ?_⟩
    rw [show u * (1 + 0 * (c ^ 2 - 1)) = u by ring]
    exact hv1
  · have hv1 : u ^ 2 ^ k = -1 := eq_neg_of_add_eq_zero_left h
    have hf1 : f = 1 := by
      rw [hv1] at hf
      have h' : 2 * (f - 1) = 0 := by linear_combination hf
      exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left h2)
    subst hf1
    constructor
    · rw [show (x * (1 + 1 * (c - 1))) ^ 2 = x ^ 2 * c ^ 2 by ring, hx]; ring
    · rw [show u * (1 + 1 * (c ^ 2 - 1)) = u * c ^ 2 by ring, mul_pow, hv1, ← pow_mul,
        ← pow_succ', hc]
      ring

/-- The zero case of the step. -/
lemma ts_step_zero {L : Type*} [Field L] {u x c f : L} (hu : u = 0) (hx : x = 0) :
    u * (1 + f * (c ^ 2 - 1)) = 0 ∧ x * (1 + f * (c - 1)) = 0 := by
  subst hu; subst hx; simp

/-! ### The Artin–Schreier recurrence in characteristic two -/

/-- `(T, A, E, X)` with `T = t^{2^n}`, `A = Σ_{j<n} t^{2^j}`, `E = δ^{2^n}`,
`X = Σ_{i<j<n} δ^{2^j} t^{2^i}`. -/
def asSeq {F : Type*} [CommRing F] (δ t : F) : ℕ → F × F × F × F
  | 0 => (t, 0, δ, 0)
  | n + 1 =>
    ((asSeq δ t n).1 * (asSeq δ t n).1, (asSeq δ t n).1 + (asSeq δ t n).2.1,
      (asSeq δ t n).2.2.1 * (asSeq δ t n).2.2.1,
      (asSeq δ t n).2.2.2 + (asSeq δ t n).2.2.1 * (asSeq δ t n).2.1)

lemma sum_sq_char_two {F : Type*} [CommRing F] [CharP F 2] (n : ℕ) (g : ℕ → F) :
    (∑ j ∈ Finset.range n, g j) ^ 2 = ∑ j ∈ Finset.range n, g j ^ 2 := by
  have : ExpChar F 2 := ExpChar.prime Nat.prime_two
  exact sum_pow_char 2 _ _

lemma asSeq_inv {F : Type*} [CommRing F] [CharP F 2] (δ t : F) (n : ℕ) :
    (asSeq δ t n).1 = t ^ 2 ^ n ∧ (asSeq δ t n).2.2.1 = δ ^ 2 ^ n ∧
    (asSeq δ t n).2.1 = ∑ j ∈ Finset.range n, t ^ 2 ^ j ∧
    (asSeq δ t n).2.2.2 ^ 2 + (asSeq δ t n).2.2.2 =
      δ ^ 2 ^ n * ((∑ j ∈ Finset.range n, t ^ 2 ^ j) + t) +
        t * ((∑ j ∈ Finset.range n, δ ^ 2 ^ j) + δ) := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  induction n with
  | zero =>
    refine ⟨by simp [asSeq], by simp [asSeq], by simp [asSeq], ?_⟩
    simp only [asSeq, pow_zero, pow_one, Finset.range_zero, Finset.sum_empty, zero_add]
    linear_combination (-(δ * t)) * h2
  | succ n ih =>
    obtain ⟨hT, hE, hA, hX⟩ := ih
    obtain ⟨T, A, E, X, hn⟩ : ∃ T A E X, asSeq δ t n = (T, A, E, X) :=
      ⟨_, _, _, _, rfl⟩
    have hs : asSeq δ t (n + 1) = (T * T, T + A, E * E, X + E * A) := by
      rw [asSeq, hn]
    rw [hs]
    rw [hn] at hT hE hA hX
    dsimp only at hT hE hA hX ⊢
    have hA2 : A ^ 2 = ∑ j ∈ Finset.range n, t ^ 2 ^ (j + 1) := by
      rw [hA, sum_sq_char_two]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← pow_mul, pow_succ]
    have hsucc : ∑ j ∈ Finset.range (n + 1), t ^ 2 ^ j =
        (∑ j ∈ Finset.range n, t ^ 2 ^ (j + 1)) + t := by
      rw [Finset.sum_range_succ']; simp
    have hsuccT : ∑ j ∈ Finset.range (n + 1), t ^ 2 ^ j = T + A := by
      rw [Finset.sum_range_succ, hA, hT]; ring
    have hsuccD : ∑ j ∈ Finset.range (n + 1), δ ^ 2 ^ j =
        (∑ j ∈ Finset.range n, δ ^ 2 ^ j) + E := by
      rw [Finset.sum_range_succ, hE]
    have hE2 : δ ^ 2 ^ (n + 1) = E * E := by rw [hE, ← pow_two, ← pow_mul, pow_succ]
    refine ⟨by rw [hT, ← pow_two, ← pow_mul, pow_succ], hE2.symm, hsuccT.symm, ?_⟩
    have key : (∑ j ∈ Finset.range (n + 1), t ^ 2 ^ j) = A ^ 2 + t := by rw [hsucc, hA2]
    rw [hsuccD, hE2, key]
    rw [← hE, ← hA] at hX
    linear_combination hX + (E * A + X * E * A - E * E * t) * h2

end AbstractAlgebra

section FieldFacts

open Polynomial

instance charP_Fq (D : FieldData) : CharP D.Fq D.p :=
  charP_of_injective_algebraMap (algebraMap (ZMod D.p) D.Fq).injective D.p

lemma ringChar_Fq (D : FieldData) : ringChar D.Fq = D.p := ringChar.eq D.Fq D.p

/-- `F` has no root in `F_q`. -/
lemma F_no_root (D : FieldData) (y : D.Fq) : y * y + D.F.coeff 1 * y + D.F.coeff 0 ≠ 0 := by
  intro h
  have hroot : D.F.IsRoot y := by
    rw [IsRoot, F_expand D]
    simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C]
    linear_combination h
  have h1 := degree_eq_one_of_irreducible_of_root D.F_irr hroot
  rw [F_degree D] at h1
  exact absurd h1 (by decide)

lemma pow_q (D : FieldData) (z : D.Fq) : z ^ D.q = z := by
  rw [← card_Fq D]; exact FiniteField.pow_card z

/-! #### Odd characteristic -/

lemma two_ne_zero_of_odd (D : FieldData) (hp : D.p ≠ 2) : (2 : D.Fq) ≠ 0 :=
  Ring.two_ne_zero (by rw [ringChar_Fq]; exact hp)

/-- The discriminant `F₁² − 4F₀` is not a square in `F_q`. -/
lemma disc_not_square (D : FieldData) (hp : D.p ≠ 2) :
    ¬ IsSquare (D.F.coeff 1 * D.F.coeff 1 - 4 * D.F.coeff 0) := by
  rintro ⟨e, he⟩
  have h2 := two_ne_zero_of_odd D hp
  have h4 : (4 : D.Fq) ≠ 0 := by
    rw [show (4 : D.Fq) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  apply F_no_root D ((e - D.F.coeff 1) / 2)
  have hy : (e - D.F.coeff 1) / 2 * ((e - D.F.coeff 1) / 2) + D.F.coeff 1 * ((e - D.F.coeff 1) / 2)
      + D.F.coeff 0 = (e * e - (D.F.coeff 1 * D.F.coeff 1 - 4 * D.F.coeff 0)) / 4 := by
    field_simp; ring
  rw [hy, ← he, sub_self, zero_div]

lemma disc_pow (D : FieldData) (hp : D.p ≠ 2) :
    (D.F.coeff 1 * D.F.coeff 1 - 4 * D.F.coeff 0) ^ (D.q / 2) = -1 := by
  have hc : ringChar D.Fq ≠ 2 := by rw [ringChar_Fq]; exact hp
  have hd : D.F.coeff 1 * D.F.coeff 1 - 4 * D.F.coeff 0 ≠ 0 := by
    intro h0
    exact disc_not_square D hp ⟨0, by rw [h0]; ring⟩
  rw [← card_Fq D]
  rcases FiniteField.pow_dichotomy hc hd with h | h
  · exact absurd ((FiniteField.isSquare_iff hc hd).mpr h) (disc_not_square D hp)
  · exact h

/-! #### Characteristic two -/

lemma charTwo_Fq (D : FieldData) (hp : D.p = 2) : CharP D.Fq 2 := by
  have := charP_Fq D; exact CharP.congr D.p hp

lemma q_eq_two_pow (D : FieldData) (hp : D.p = 2) : D.q = 2 ^ D.r := by
  unfold FieldData.q; rw [hp]

/-- The absolute trace `Σ_{j<r} z^{2^j}`. -/
def tr2 (D : FieldData) (z : D.Fq) : D.Fq := ∑ j ∈ Finset.range D.r, z ^ 2 ^ j

lemma tr2_sq (D : FieldData) (hp : D.p = 2) (z : D.Fq) : tr2 D z ^ 2 = tr2 D z := by
  have := charTwo_Fq D hp
  unfold tr2
  rw [sum_sq_char_two]
  have hzq : z ^ 2 ^ D.r = z := by rw [← q_eq_two_pow D hp]; exact pow_q D z
  obtain ⟨r', hr'⟩ : ∃ r', D.r = r' + 1 := ⟨D.r - 1, by have := D.hr; omega⟩
  rw [hr', Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [← pow_mul, ← pow_succ]
  rw [← hr', hzq]
  ring

lemma tr2_cases (D : FieldData) (hp : D.p = 2) (z : D.Fq) : tr2 D z = 0 ∨ tr2 D z = 1 := by
  have h := tr2_sq D hp z
  have h' : tr2 D z * (tr2 D z - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h' with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

lemma exists_tr2_one (D : FieldData) (hp : D.p = 2) : ∃ δ : D.Fq, tr2 D δ = 1 := by
  by_contra hno
  push Not at hno
  have hall : ∀ δ : D.Fq, tr2 D δ = 0 := fun δ => (tr2_cases D hp δ).resolve_right (hno δ)
  set P : D.Fq[X] := ∑ j ∈ Finset.range D.r, X ^ 2 ^ j with hP
  have heval : ∀ δ : D.Fq, P.eval δ = 0 := fun δ => by
    rw [hP, eval_finsetSum]; simpa [tr2] using hall δ
  have hr := D.hr
  have hdeg : P.natDegree ≤ 2 ^ (D.r - 1) := by
    rw [hP]
    refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    rw [natDegree_X_pow]
    exact Nat.pow_le_pow_right (by norm_num) (by rw [Finset.mem_range] at hj; omega)
  have hlt : 2 ^ (D.r - 1) < 2 ^ D.r := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hcard : Fintype.card D.Fq = 2 ^ D.r := by rw [card_Fq, q_eq_two_pow D hp]
  have hP0 : P = 0 := by
    refine eq_zero_of_forall_eval_zero_of_natDegree_lt_card P heval ?_
    rw [Cardinal.mk_fintype, hcard]
    exact_mod_cast lt_of_le_of_lt hdeg hlt
  have hcoeff : P.coeff (2 ^ (D.r - 1)) = 1 := by
    rw [hP, finsetSum_coeff]
    simp only [coeff_X_pow]
    rw [Finset.sum_eq_single (D.r - 1)]
    · simp
    · intro j _ hj
      rw [if_neg]
      intro h
      exact hj (Nat.pow_right_injective (le_refl 2) h).symm
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  rw [hP0, coeff_zero] at hcoeff
  exact zero_ne_one hcoeff

lemma F1_ne_zero (D : FieldData) (hp : D.p = 2) : D.F.coeff 1 ≠ 0 := by
  have := charTwo_Fq D hp
  intro h1
  have h2 : (2 : D.Fq) = 0 := CharP.cast_eq_zero D.Fq 2
  obtain ⟨r', hr'⟩ : ∃ r', D.r = r' + 1 := ⟨D.r - 1, by have := D.hr; omega⟩
  apply F_no_root D (D.F.coeff 0 ^ 2 ^ r')
  have hq : (D.F.coeff 0 ^ 2 ^ r') * (D.F.coeff 0 ^ 2 ^ r') = D.F.coeff 0 := by
    rw [← pow_two, ← pow_mul, ← pow_succ, ← hr', ← q_eq_two_pow D hp, pow_q]
  rw [hq, h1]
  linear_combination D.F.coeff 0 * h2

/-- With `c = F₁^{q−2} = F₁⁻¹` and `e = F₀ c²`, the trace of `e` is one. -/
lemma tr2_e (D : FieldData) (hp : D.p = 2) :
    tr2 D (D.F.coeff 0 * (D.F.coeff 1 ^ (D.q - 2) * D.F.coeff 1 ^ (D.q - 2))) = 1 := by
  have := charTwo_Fq D hp
  have h2 : (2 : D.Fq) = 0 := CharP.cast_eq_zero D.Fq 2
  set c1 := D.F.coeff 1
  set c0 := D.F.coeff 0
  have hc1 := F1_ne_zero D hp
  have hinv : c1 ^ (D.q - 2) * c1 = 1 := by
    rw [fq_pow_q_sub_two_eq_inv D hc1]; exact inv_mul_cancel₀ hc1
  set e := c0 * (c1 ^ (D.q - 2) * c1 ^ (D.q - 2))
  rcases tr2_cases D hp e with h0 | h1
  · exfalso
    obtain ⟨δ, hδ⟩ := exists_tr2_one D hp
    obtain ⟨_, hE, hA, hX⟩ := asSeq_inv δ e D.r
    set X := (asSeq δ e D.r).2.2.2
    have hδq : δ ^ 2 ^ D.r = δ := by rw [← q_eq_two_pow D hp]; exact pow_q D δ
    have hA' : (∑ j ∈ Finset.range D.r, e ^ 2 ^ j) = 0 := h0
    have hD' : (∑ j ∈ Finset.range D.r, δ ^ 2 ^ j) = 1 := hδ
    rw [hδq, hA', hD'] at hX
    apply F_no_root D (c1 * X)
    have hce : c1 * c1 * e = c0 := by
      calc c1 * c1 * e = c0 * ((c1 ^ (D.q - 2) * c1) * (c1 ^ (D.q - 2) * c1)) := by ring
        _ = c0 := by rw [hinv]; ring
    linear_combination (c1 * c1) * hX + hce + (δ * e * c1 * c1 + c0) * h2
  · exact h1

end FieldFacts

end QR

namespace QR

open GL2QFT GL2QFT.Circuits FA

section DynSlp
open QAlgorithms.LocalHamiltonian OAI.MetricKMedian.Binary
open Automatic

/-! ### The value of a straight-line program -/

/-- The values of the registers of a program, computed from the earlier registers. -/
def slpVal {F : Type*} [Field F] (cv iv : ℕ → F) (e : ℕ) (prog : List Ins) (k : ℕ) : F :=
  if h : k < prog.length then
    insVal cv iv e (fun j => if hj : j < k then slpVal cv iv e prog j else 0) prog[k]
  else 0
termination_by k
decreasing_by exact hj

lemma slpWF_get {nc ni nreg : ℕ} :
    ∀ (prog : List Ins) (n : ℕ), slpWF nc ni nreg n prog = true →
      ∀ k (hk : k < prog.length), insWF nc ni (n + k) prog[k] = true ∧ n + k < nreg := by
  intro prog
  induction prog with
  | nil => intro n _ k hk; simp at hk
  | cons ins rest ih =>
    intro n hwf k hk
    obtain ⟨hins, hn, hrest⟩ := slpWF_cons hwf
    cases k with
    | zero => exact ⟨by simpa using hins, by simpa using hn⟩
    | succ k =>
      have := ih (n + 1) hrest k (by simpa using hk)
      rw [show n + (k + 1) = n + 1 + k by omega]
      simpa using this

lemma slpVal_step {F : Type*} [Field F] (cv iv : ℕ → F) (e : ℕ) {nc ni nreg : ℕ}
    {prog : List Ins} (hwf : slpWF nc ni nreg 0 prog = true) (k : ℕ) (hk : k < prog.length) :
    slpVal cv iv e prog k = insVal cv iv e (slpVal cv iv e prog) prog[k] := by
  rw [slpVal, dif_pos hk]
  have hins := (slpWF_get prog 0 hwf k hk).1
  rw [Nat.zero_add] at hins
  exact insVal_congr cv iv e hins (fun a ha => by rw [dif_pos ha])

lemma slpVal_at {F : Type*} [Field F] (cv iv : ℕ → F) (e : ℕ) {nc ni nreg : ℕ}
    {prog : List Ins} (hwf : slpWF nc ni nreg 0 prog = true) {k : ℕ} {ins : Ins}
    (h : prog[k]? = some ins) :
    slpVal cv iv e prog k = insVal cv iv e (slpVal cv iv e prog) ins := by
  obtain ⟨hk, hget⟩ := List.getElem?_eq_some_iff.mp h
  rw [slpVal_step cv iv e hwf k hk, hget]

/-- Any assignment satisfying the step equations is the canonical one. -/
lemma slpVal_unique {F : Type*} [Field F] (cv iv : ℕ → F) (e : ℕ) {nc ni nreg : ℕ}
    {prog : List Ins} (hwf : slpWF nc ni nreg 0 prog = true) (V : ℕ → F)
    (hV : ∀ k (hk : k < prog.length), V k = insVal cv iv e V prog[k]) :
    ∀ k, k < prog.length → V k = slpVal cv iv e prog k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rw [hV k hk, slpVal_step cv iv e hwf k hk]
    have hins := (slpWF_get prog 0 hwf k hk).1
    rw [Nat.zero_add] at hins
    exact insVal_congr cv iv e hins (fun a ha => ih a ha (by omega))

/-- Well-formedness from the instructions at each index. -/
lemma slpWF_of_get {nc ni nreg : ℕ} :
    ∀ (prog : List Ins) (n : ℕ),
      (∀ k (hk : k < prog.length), insWF nc ni (n + k) prog[k] = true) →
      n + prog.length ≤ nreg → slpWF nc ni nreg n prog = true := by
  intro prog
  induction prog with
  | nil => intro n _ _; rfl
  | cons ins rest ih =>
    intro n h hlen
    simp only [slpWF, Bool.and_eq_true, decide_eq_true_eq]
    have h0 := h 0 (by simp)
    rw [Nat.add_zero] at h0
    refine ⟨⟨h0, by simp at hlen; omega⟩, ?_⟩
    refine ih (n + 1) (fun k hk => ?_) (by simp at hlen; omega)
    have := h (k + 1) (by simp; omega)
    rw [show n + (k + 1) = n + 1 + k by omega] at this
    simpa using this

lemma slpWF_of_get? {nc ni : ℕ} (prog : List Ins)
    (h : ∀ k ins, prog[k]? = some ins → insWF nc ni k ins = true) :
    slpWF nc ni prog.length 0 prog = true :=
  slpWF_of_get prog 0 (fun k hk => by
    rw [Nat.zero_add]; exact h k _ (List.getElem?_eq_getElem hk)) (by omega)

/-! ### Programs made of a prefix, equal-length blocks and a suffix -/

lemma flatMap_range_length {α : Type*} (g : ℕ → List α) (Lb : ℕ)
    (hg : ∀ i, (g i).length = Lb) (n : ℕ) :
    ((List.range n).flatMap g).length = n * Lb := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [hg]; ring

lemma getElem?_flatMap_range {α : Type*} (g : ℕ → List α) (Lb : ℕ)
    (hg : ∀ i, (g i).length = Lb) (n : ℕ) {i j : ℕ} (hi : i < n) (hj : j < Lb) :
    ((List.range n).flatMap g)[i * Lb + j]? = (g i)[j]? := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    by_cases hin : i < n
    · have hlt : i * Lb + j < ((List.range n).flatMap g).length := by
        rw [flatMap_range_length g Lb hg]
        calc i * Lb + j < i * Lb + Lb := by omega
          _ = (i + 1) * Lb := by ring
          _ ≤ n * Lb := Nat.mul_le_mul_right _ hin
      rw [List.getElem?_append_left hlt, ih hin]
    · have hieq : i = n := by omega
      subst hieq
      rw [List.getElem?_append_right (by rw [flatMap_range_length g Lb hg]; omega),
        flatMap_range_length g Lb hg]
      simp

/-- A program `pre ++ blocks ++ post`. -/
lemma layout_pre {α : Type*} (pre post : List α) (g : ℕ → List α) (n k : ℕ)
    (hk : k < pre.length) :
    (pre ++ (List.range n).flatMap g ++ post)[k]? = pre[k]? := by
  rw [List.append_assoc, List.getElem?_append_left hk]

lemma layout_blk {α : Type*} (pre post : List α) (g : ℕ → List α) (Lb : ℕ)
    (hg : ∀ i, (g i).length = Lb) (n : ℕ) {i j : ℕ} (hi : i < n) (hj : j < Lb) :
    (pre ++ (List.range n).flatMap g ++ post)[pre.length + i * Lb + j]? = (g i)[j]? := by
  have hlt : i * Lb + j < ((List.range n).flatMap g).length := by
    rw [flatMap_range_length g Lb hg]
    calc i * Lb + j < i * Lb + Lb := by omega
      _ = (i + 1) * Lb := by ring
      _ ≤ n * Lb := Nat.mul_le_mul_right _ hi
  rw [List.append_assoc, List.getElem?_append_right (by omega),
    show pre.length + i * Lb + j - pre.length = i * Lb + j by omega,
    List.getElem?_append_left hlt, getElem?_flatMap_range g Lb hg n hi hj]

lemma layout_post {α : Type*} (pre post : List α) (g : ℕ → List α) (Lb : ℕ)
    (hg : ∀ i, (g i).length = Lb) (n j : ℕ) :
    (pre ++ (List.range n).flatMap g ++ post)[pre.length + n * Lb + j]? = post[j]? := by
  rw [List.getElem?_append_right (by rw [List.length_append, flatMap_range_length g Lb hg]; omega),
    List.length_append, flatMap_range_length g Lb hg]
  congr 1
  omega

lemma layout_length {α : Type*} (pre post : List α) (g : ℕ → List α) (Lb : ℕ)
    (hg : ∀ i, (g i).length = Lb) (n : ℕ) :
    (pre ++ (List.range n).flatMap g ++ post).length = pre.length + n * Lb + post.length := by
  rw [List.length_append, List.length_append, flatMap_range_length g Lb hg]

/-- Every index of a layout is in the prefix, in a block, or in the suffix. -/
lemma layout_cases (preL Lb n k : ℕ) (hLb : 0 < Lb) :
    k < preL ∨ (∃ i j, i < n ∧ j < Lb ∧ k = preL + i * Lb + j) ∨
      ∃ j, k = preL + n * Lb + j := by
  by_cases h1 : k < preL
  · exact Or.inl h1
  · by_cases h2 : k < preL + n * Lb
    · refine Or.inr (Or.inl ⟨(k - preL) / Lb, (k - preL) % Lb, ?_, Nat.mod_lt _ hLb, ?_⟩)
      · rw [Nat.div_lt_iff_lt_mul hLb]; omega
      · have := Nat.div_add_mod (k - preL) Lb
        rw [Nat.mul_comm] at this
        omega
    · exact Or.inr (Or.inr ⟨k - (preL + n * Lb), by omega⟩)

/-! ### Programs as data -/

def decIns (c : ℕ × ℕ × ℕ) : Ins :=
  if c.1 = 0 then .load c.2.1 else if c.1 = 1 then .inp c.2.1
  else if c.1 = 2 then .add c.2.1 c.2.2 else if c.1 = 3 then .sub c.2.1 c.2.2
  else if c.1 = 4 then .mul c.2.1 c.2.2 else .pow c.2.1

def encIns : Ins → ℕ × ℕ × ℕ
  | .load c => (0, c, 0)
  | .inp i => (1, i, 0)
  | .add a b => (2, a, b)
  | .sub a b => (3, a, b)
  | .mul a b => (4, a, b)
  | .pow a => (5, a, 0)

lemma decIns_encIns (ins : Ins) : decIns (encIns ins) = ins := by
  cases ins <;> simp [decIns, encIns]

lemma map_decIns_encIns (prog : List Ins) : (prog.map encIns).map decIns = prog := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id prog]
  exact List.map_congr_left (fun ins _ => decIns_encIns ins)

/-- The gates of one encoded step. -/
def insOpsT (fuel negF : List ℕ) (consts : List (List ℕ)) (inOffs : List ℕ) (expBits : List Bool)
    (r B nreg M K L n : ℕ) (c : ℕ × ℕ × ℕ) : List Op :=
  if c.1 = 0 then loadOps fuel (consts[c.2.1]?.getD []) r (B + n * (r * L)) L
  else if c.1 = 1 then cnotCopyOps fuel (inOffs[c.2.1]?.getD 0) (B + n * (r * L)) (r * L)
  else if c.1 = 2 then fqAddOps fuel r (B + c.2.1 * (r * L)) (B + c.2.2 * (r * L))
    (B + n * (r * L)) (B + nreg * (r * L)) K L
  else if c.1 = 3 then fqSubOps fuel r (B + c.2.1 * (r * L)) (B + c.2.2 * (r * L))
    (B + n * (r * L)) (B + nreg * (r * L)) M K L
  else if c.1 = 4 then fqMulOps fuel negF r (B + c.2.1 * (r * L)) (B + c.2.2 * (r * L))
    (B + n * (r * L)) (B + nreg * (r * L)) K L
  else fqPowOps fuel negF expBits r (B + c.2.1 * (r * L)) (B + n * (r * L))
    (B + nreg * (r * L)) K L

lemma insOps_decIns (fuel negF : List ℕ) (consts : List (List ℕ)) (inOffs : List ℕ)
    (expBits : List Bool) (r B nreg M K L n : ℕ) (c : ℕ × ℕ × ℕ) :
    insOps fuel negF consts inOffs expBits r B nreg M K L n (decIns c) =
      insOpsT fuel negF consts inOffs expBits r B nreg M K L n c := by
  unfold decIns insOpsT
  split_ifs <;> rfl

lemma slpOps_eq_flatMap (fuel negF : List ℕ) (consts : List (List ℕ)) (inOffs : List ℕ)
    (expBits : List Bool) (r B nreg M K L : ℕ) :
    ∀ (prog : List Ins) (n : ℕ),
      slpOps fuel negF consts inOffs expBits r B nreg M K L n prog =
        (List.range prog.length).flatMap (fun i =>
          insOps fuel negF consts inOffs expBits r B nreg M K L (n + i)
            (prog[i]?.getD (.load 0))) := by
  intro prog
  induction prog with
  | nil => intro n; simp [slpOps]
  | cons ins rest ih =>
    intro n
    rw [slpOps, ih (n + 1), List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map]
    simp only [Nat.add_zero, List.getElem?_cons_zero, Option.getD_some,
      List.getElem?_cons_succ]
    congr 1
    refine List.flatMap_congr (fun i _ => ?_)
    rw [show n + (i + 1) = n + 1 + i by omega]

theorem poly_slpOpsT {α : Type} [Automatic.Coding α] [Inhabited α] {fuel negF : α → List ℕ}
    {consts : α → List (List ℕ)} {inOffs : α → List ℕ} {expBits : α → List Bool}
    {r B nreg M K L : α → ℕ} {progT : α → List (ℕ × ℕ × ℕ)}
    (hf : Automatic.Poly fuel) (hnf : Automatic.Poly negF) (hc : Automatic.Poly consts)
    (hi : Automatic.Poly inOffs) (he : Automatic.Poly expBits) (hr : Automatic.Poly r)
    (hB : Automatic.Poly B) (hnreg : Automatic.Poly nreg) (hM : Automatic.Poly M)
    (hK : Automatic.Poly K) (hL : Automatic.Poly L) (hP : Automatic.Poly progT) :
    Automatic.Poly (fun x =>
      slpOps (fuel x) (negF x) (consts x) (inOffs x) (expBits x) (r x) (B x) (nreg x) (M x)
        (K x) (L x) 0 ((progT x).map decIns)) := by
  have heq : (fun x => slpOps (fuel x) (negF x) (consts x) (inOffs x) (expBits x) (r x) (B x)
      (nreg x) (M x) (K x) (L x) 0 ((progT x).map decIns)) = fun x =>
      (List.range (progT x).length).flatMap (fun i =>
        insOpsT (fuel x) (negF x) (consts x) (inOffs x) (expBits x) (r x) (B x) (nreg x) (M x)
          (K x) (L x) i ((progT x)[i]?.getD (0, 0, 0))) := by
    funext x
    rw [slpOps_eq_flatMap, List.length_map]
    refine List.flatMap_congr (fun i _ => ?_)
    rw [Nat.zero_add, ← insOps_decIns]
    congr 1
    rw [List.getElem?_map]
    cases (progT x)[i]? with
    | none => rfl
    | some c => rfl
  rw [heq]
  -- polynomiality of the body in `(x, i)`
  have P1 {γ : Type} [Automatic.Coding γ] {g : α → γ} (h : Automatic.Poly g) :
      Automatic.Poly (fun y : α × ℕ => g y.1) := poly_comp_fst h
  have hR := poly_natMul_comp (P1 hr) (P1 hL)
  have hcT : Automatic.Poly (fun y : α × ℕ => (progT y.1)[y.2]?.getD (0, 0, 0)) :=
    Automatic.Poly.list_getD_comp (0, 0, 0) (P1 hP) Automatic.Poly.snd
  have hc1 : Automatic.Poly (fun y : α × ℕ => ((progT y.1)[y.2]?.getD (0, 0, 0)).1) :=
    Automatic.Poly.comp Automatic.Poly.fst hcT
  have hc2 : Automatic.Poly (fun y : α × ℕ => ((progT y.1)[y.2]?.getD (0, 0, 0)).2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd hcT)
  have hc3 : Automatic.Poly (fun y : α × ℕ => ((progT y.1)[y.2]?.getD (0, 0, 0)).2.2) :=
    Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd hcT)
  have hreg : ∀ {g : α × ℕ → ℕ}, Automatic.Poly g →
      Automatic.Poly (fun y : α × ℕ => B y.1 + g y * (r y.1 * L y.1)) := fun hg =>
    poly_natAdd_comp (P1 hB) (poly_natMul_comp hg hR)
  have hn := hreg Automatic.Poly.snd
  have hscr := hreg (P1 hnreg)
  have ha := hreg hc2
  have hb := hreg hc3
  have heqc : ∀ k : ℕ, Automatic.Poly (fun y : α × ℕ =>
      decide (((progT y.1)[y.2]?.getD (0, 0, 0)).1 = k)) := fun k =>
    Automatic.Poly.nat_eq_comp hc1 (Automatic.Poly.const k)
  refine Automatic.Poly.list_flatMap
    (f := fun x i => insOpsT (fuel x) (negF x) (consts x) (inOffs x) (expBits x) (r x) (B x)
      (nreg x) (M x) (K x) (L x) i ((progT x)[i]?.getD (0, 0, 0))) ?_
    (poly_list_indices_comp hP)
  unfold insOpsT
  refine Automatic.Poly.ite_prop (heqc 0) ?_ ?_
  · exact poly_loadOps_comp (P1 hf)
      (Automatic.Poly.list_getD_comp ([] : List ℕ) (P1 hc) hc2) (P1 hr) hn (P1 hL)
  refine Automatic.Poly.ite_prop (heqc 1) ?_ ?_
  · exact poly_cnotCopyOps_comp (P1 hf) (Automatic.Poly.list_getD_comp 0 (P1 hi) hc2) hn hR
  refine Automatic.Poly.ite_prop (heqc 2) ?_ ?_
  · exact poly_fqAddOps_comp (P1 hf) (P1 hr) ha hb hn hscr (P1 hK) (P1 hL)
  refine Automatic.Poly.ite_prop (heqc 3) ?_ ?_
  · exact poly_fqSubOps_comp (P1 hf) (P1 hr) ha hb hn hscr (P1 hM) (P1 hK) (P1 hL)
  refine Automatic.Poly.ite_prop (heqc 4) ?_ ?_
  · exact poly_fqMulOps_comp (P1 hf) (P1 hnf) (P1 hr) ha hb hn hscr (P1 hK) (P1 hL)
  · exact poly_fqPowOps_comp (P1 hf) (P1 hnf) (P1 he) (P1 hr) ha hn hscr (P1 hK) (P1 hL)

end DynSlp

end QR

namespace QR

open GL2QFT GL2QFT.Circuits FA

section Programs

/-! ### Constants and coordinates -/

/-- The constant registers: `F₀, F₁, 1, (p+1)/2, 0`. -/
def cvOf (D : FieldData) (c : ℕ) : D.Fq :=
  if c = 0 then D.F.coeff 0 else if c = 1 then D.F.coeff 1 else if c = 2 then 1
  else if c = 3 then (((D.p + 1) / 2 : ℕ) : D.Fq) else 0

/-- `a + b Y`. -/
def mk (D : FieldData) (a b : D.Fq) : D.Fq2 :=
  algebraMap D.Fq D.Fq2 a + algebraMap D.Fq D.Fq2 b * AdjoinRoot.root D.F

lemma mk_mul' (D : FieldData) (a b c d : D.Fq) :
    mk D a b * mk D c d = mk D (a * c - b * d * D.F.coeff 0)
      (a * d + b * c - b * d * D.F.coeff 1) := mk_mul D a b c d

lemma mk_inj (D : FieldData) {a b c d : D.Fq} (h : mk D a b = mk D c d) : a = c ∧ b = d := by
  have h1 := co_mk D a b
  have h2 := co_mk D c d
  unfold mk at h
  rw [h] at h1
  exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩

lemma mk_zero_right (D : FieldData) (a : D.Fq) : mk D a 0 = algebraMap D.Fq D.Fq2 a := by
  simp [mk]

lemma half_spec (D : FieldData) (hp : D.p ≠ 2) : 2 * (((D.p + 1) / 2 : ℕ) : D.Fq) = 1 := by
  have hodd : D.p % 2 = 1 := (D.hp.eq_two_or_odd).resolve_left hp
  have h : 2 * ((D.p + 1) / 2) = D.p + 1 := by omega
  have hcast : ((2 * ((D.p + 1) / 2) : ℕ) : D.Fq) = ((D.p + 1 : ℕ) : D.Fq) := by rw [h]
  push_cast at hcast
  rw [hcast, CharP.cast_eq_zero, zero_add]

/-! ### The program for odd `q` -/

/-- Registers `0 … 22`: constants, `t`, `a = 1 − 4t`, `d = F₁² − 4F₀`, `A = a^E`, `u = A² a`,
`x = A a`, `D = d^E`, and the two coordinates of `γ = D (F₁ + 2Y)`. -/
def oddPre : List Ins :=
  [.load 0, .load 1, .load 2, .load 3, .load 4, .inp 0,
   .sub 2 5, .sub 6 5, .sub 7 5, .sub 8 5,
   .mul 1 1, .sub 10 0, .sub 11 0, .sub 12 0, .sub 13 0,
   .pow 9, .mul 15 15, .mul 16 9, .mul 15 9,
   .pow 14, .mul 19 1, .mul 19 2, .add 19 21]

/-- First register of block `i`; the blocks have `c + 33` registers. -/
def oddBase (c i : ℕ) : ℕ := 23 + i * (c + 33)

/-- The state registers `(c₀, c₁, x₀, x₁, u)` read by block `i`. -/
def oddInit (f : ℕ) : ℕ :=
  if f = 0 then 20 else if f = 1 then 22 else if f = 2 then 18 else if f = 3 then 4 else 17

def oddOff (f : ℕ) : ℕ :=
  if f = 0 then 10 else if f = 1 then 5 else if f = 2 then 19 else if f = 3 then 14 else 1

def oddSrc (c i f : ℕ) : ℕ := if i = 0 then oddInit f else oddBase c i - oddOff f

def oddCopies (c i : ℕ) : List Ins := (List.range 5).map fun f => .mul (oddSrc c i f) 2

/-- `c` squarings, of which only the first `c − i` are real. -/
def oddChain (c i : ℕ) : List Ins := (List.range c).map fun j =>
  .mul (oddBase c i + 4 + j) (if i + j < c then oddBase c i + 4 + j else 2)

/-- One Tonelli–Shanks step; `b` is the block base and `T = b + c + 5`. -/
def oddTail (b T : ℕ) : List Ins :=
  [.sub 2 (T - 1), .mul T 3, .sub b 2, .mul (T + 1) (T + 2), .add 2 (T + 3),
   .mul (T + 1) (b + 1),
   .mul (b + 2) (T + 4), .mul (b + 3) (T + 5), .mul (T + 7) 0, .sub (T + 6) (T + 8),
   .mul (b + 2) (T + 5), .mul (b + 3) (T + 4), .add (T + 10) (T + 11), .mul (T + 7) 1,
   .sub (T + 12) (T + 13),
   .mul b b, .mul (b + 1) (b + 1), .mul (T + 16) 0, .sub (T + 15) (T + 17),
   .mul b (b + 1), .mul b (b + 1), .add (T + 19) (T + 20), .mul (T + 16) 1,
   .sub (T + 21) (T + 22),
   .sub (T + 18) 2, .mul (T + 1) (T + 24), .add 2 (T + 25), .mul (b + 4) (T + 26)]

def oddBlk (c i : ℕ) : List Ins :=
  oddCopies c i ++ oddChain c i ++ oddTail (oddBase c i) (oddBase c i + c + 5)

/-- `((1 + x₀)/2, x₁/2)`. -/
def oddPost (c : ℕ) : List Ins :=
  [.add 2 (oddBase c (c + 1) - 19), .mul (oddBase c (c + 1)) 3,
   .mul (oddBase c (c + 1) - 14) 3]

/-- The program for `q − 1 = 2^{c+1} m`. -/
def oddProg (c : ℕ) : List Ins := oddPre ++ (List.range (c + 1)).flatMap (oddBlk c) ++ oddPost c

lemma oddPre_length : oddPre.length = 23 := rfl

lemma oddTail_length (b T : ℕ) : (oddTail b T).length = 28 := rfl

lemma oddBlk_length (c i : ℕ) : (oddBlk c i).length = c + 33 := by
  simp [oddBlk, oddCopies, oddChain, oddTail]; omega

lemma oddProg_length (c : ℕ) : (oddProg c).length = oddBase c (c + 1) + 3 := by
  rw [oddProg, layout_length _ _ _ (c + 33) (oddBlk_length c)]
  simp [oddPre_length, oddPost, oddBase]

lemma oddProg_pre (c k : ℕ) (hk : k < 23) : (oddProg c)[k]? = oddPre[k]? :=
  layout_pre _ _ _ _ _ hk

lemma oddProg_blk (c : ℕ) {i j : ℕ} (hi : i < c + 1) (hj : j < c + 33) :
    (oddProg c)[oddBase c i + j]? = (oddBlk c i)[j]? := by
  have h := layout_blk oddPre (oddPost c) (oddBlk c) (c + 33) (oddBlk_length c) (c + 1) hi hj
  rw [oddPre_length] at h
  exact h

lemma oddProg_post (c j : ℕ) : (oddProg c)[oddBase c (c + 1) + j]? = (oddPost c)[j]? := by
  have h := layout_post oddPre (oddPost c) (oddBlk c) (c + 33) (oddBlk_length c) (c + 1) j
  rw [oddPre_length] at h
  exact h

lemma oddBlk_copy (c i : ℕ) {f : ℕ} (hf : f < 5) :
    (oddBlk c i)[f]? = some (.mul (oddSrc c i f) 2) := by
  rw [oddBlk, List.append_assoc, List.getElem?_append_left (by simp [oddCopies]; omega)]
  simp [oddCopies, hf]

lemma oddBlk_chain (c i : ℕ) {j : ℕ} (hj : j < c) :
    (oddBlk c i)[5 + j]? = some (.mul (oddBase c i + 4 + j)
      (if i + j < c then oddBase c i + 4 + j else 2)) := by
  rw [oddBlk, List.getElem?_append_left (by simp [oddCopies, oddChain]; omega),
    List.getElem?_append_right (by simp [oddCopies])]
  simp [oddCopies, oddChain, hj]

lemma oddBlk_tail (c i m : ℕ) :
    (oddBlk c i)[c + 5 + m]? = (oddTail (oddBase c i) (oddBase c i + c + 5))[m]? := by
  rw [oddBlk, List.getElem?_append_right (by simp [oddCopies, oddChain]; omega)]
  congr 1
  simp [oddCopies, oddChain]; omega

lemma oddSrc_lt (c i f : ℕ) (_hi : i < c + 1) : oddSrc c i f < oddBase c i := by
  unfold oddSrc oddInit oddOff oddBase
  split_ifs <;> omega

lemma oddSrc_succ (c i f : ℕ) :
    oddSrc c (i + 1) f = oddBase c i + c + 5 +
      (if f = 0 then 18 else if f = 1 then 23 else if f = 2 then 9 else if f = 3 then 14
        else 27) := by
  unfold oddSrc oddOff oddBase
  rw [if_neg (by omega)]
  split_ifs <;> ring_nf <;> omega

lemma oddProg_wf (c : ℕ) : slpWF 5 1 (oddProg c).length 0 (oddProg c) = true := by
  refine slpWF_of_get? _ fun k ins h => ?_
  rcases layout_cases 23 (c + 33) (c + 1) k (by omega) with hk | ⟨i, j, hi, hj, rfl⟩ | ⟨j, rfl⟩
  · rw [oddProg_pre c k hk] at h
    interval_cases k <;> simp [oddPre] at h <;> subst h <;> rfl
  · have hb : oddBase c i = 23 + i * (c + 33) := rfl
    rw [← hb, oddProg_blk c hi hj] at h
    by_cases h5 : j < 5
    · rw [oddBlk_copy c i h5] at h
      cases h
      have := oddSrc_lt c i j hi
      simp [insWF]; omega
    · by_cases hc : j < c + 5
      · obtain ⟨j', rfl⟩ : ∃ j', j = 5 + j' := ⟨j - 5, by omega⟩
        rw [oddBlk_chain c i (by omega)] at h
        cases h
        simp [insWF]; split_ifs <;> omega
      · obtain ⟨m, rfl⟩ : ∃ m, j = c + 5 + m := ⟨j - (c + 5), by omega⟩
        rw [oddBlk_tail] at h
        have hm : m < 28 := by omega
        interval_cases m <;> simp [oddTail] at h <;> subst h <;> simp [insWF] <;> omega
  · have hb : oddBase c (c + 1) = 23 + (c + 1) * (c + 33) := rfl
    rw [← hb, oddProg_post] at h
    have hj : j < 3 := by
      by_contra hj
      rw [List.getElem?_eq_none (by simp [oddPost]; omega)] at h
      exact absurd h (by simp)
    interval_cases j <;> simp [oddPost] at h <;> subst h <;> simp [insWF] <;> omega

end Programs

section OddSem

variable (D : FieldData) (c E : ℕ) (t : D.Fq)

/-- The register values of the odd program on input `t`. -/
def oddV : ℕ → D.Fq := slpVal (cvOf D) (fun _ => t) E (oddProg c)

lemma oddV_at {k : ℕ} {ins : Ins} (h : (oddProg c)[k]? = some ins) :
    oddV D c E t k = insVal (cvOf D) (fun _ => t) E (oddV D c E t) ins :=
  slpVal_at _ _ _ (oddProg_wf c) h

lemma oddV_pre_at (k : ℕ) (hk : k < 23) {ins : Ins} (h : oddPre[k]? = some ins) :
    oddV D c E t k = insVal (cvOf D) (fun _ => t) E (oddV D c E t) ins :=
  oddV_at D c E t (by rw [oddProg_pre c k hk]; exact h)

lemma oddV_pre :
    oddV D c E t 0 = D.F.coeff 0 ∧ oddV D c E t 1 = D.F.coeff 1 ∧ oddV D c E t 2 = 1 ∧
    oddV D c E t 3 = (((D.p + 1) / 2 : ℕ) : D.Fq) ∧ oddV D c E t 4 = 0 ∧
    oddV D c E t 17 = (1 - 4 * t) ^ E * (1 - 4 * t) ^ E * (1 - 4 * t) ∧
    oddV D c E t 18 = (1 - 4 * t) ^ E * (1 - 4 * t) ∧
    oddV D c E t 20 = (D.F.coeff 1 * D.F.coeff 1 - 4 * D.F.coeff 0) ^ E * D.F.coeff 1 ∧
    oddV D c E t 22 = (D.F.coeff 1 * D.F.coeff 1 - 4 * D.F.coeff 0) ^ E +
      (D.F.coeff 1 * D.F.coeff 1 - 4 * D.F.coeff 0) ^ E := by
  have g := fun (k : ℕ) (hk : k < 23) (ins : Ins) (h : oddPre[k]? = some ins) =>
    oddV_pre_at D c E t k hk h
  have e0 := g 0 (by norm_num) _ rfl
  have e1 := g 1 (by norm_num) _ rfl
  have e2 := g 2 (by norm_num) _ rfl
  have e3 := g 3 (by norm_num) _ rfl
  have e4 := g 4 (by norm_num) _ rfl
  have e5 := g 5 (by norm_num) _ rfl
  have e6 := g 6 (by norm_num) _ rfl
  have e7 := g 7 (by norm_num) _ rfl
  have e8 := g 8 (by norm_num) _ rfl
  have e9 := g 9 (by norm_num) _ rfl
  have e10 := g 10 (by norm_num) _ rfl
  have e11 := g 11 (by norm_num) _ rfl
  have e12 := g 12 (by norm_num) _ rfl
  have e13 := g 13 (by norm_num) _ rfl
  have e14 := g 14 (by norm_num) _ rfl
  have e15 := g 15 (by norm_num) _ rfl
  have e16 := g 16 (by norm_num) _ rfl
  have e17 := g 17 (by norm_num) _ rfl
  have e18 := g 18 (by norm_num) _ rfl
  have e19 := g 19 (by norm_num) _ rfl
  have e20 := g 20 (by norm_num) _ rfl
  have e21 := g 21 (by norm_num) _ rfl
  have e22 := g 22 (by norm_num) _ rfl
  simp [insVal, cvOf] at e0 e1 e2 e3 e4
  simp only [insVal] at e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18
  simp only [insVal] at e19 e20 e21 e22
  have ha : oddV D c E t 9 = 1 - 4 * t := by rw [e9, e8, e7, e6, e5, e2]; ring
  have hd : oddV D c E t 14 = D.F.coeff 1 * D.F.coeff 1 - 4 * D.F.coeff 0 := by
    rw [e14, e13, e12, e11, e10, e1, e0]; ring
  refine ⟨e0, e1, e2, e3, e4, ?_, ?_, ?_, ?_⟩
  · rw [e17, e16, e15, ha]
  · rw [e18, e15, ha]
  · rw [e20, e19, hd, e1]
  · rw [e22, e21, e19, hd, e2, mul_one]

/-- One block: the new state in terms of the old one. -/
lemma oddV_block (i : ℕ) (hi : i < c + 1) (ck0 ck1 x0 x1 u : D.Fq)
    (h0 : oddV D c E t (oddSrc c i 0) = ck0) (h1 : oddV D c E t (oddSrc c i 1) = ck1)
    (h2 : oddV D c E t (oddSrc c i 2) = x0) (h3 : oddV D c E t (oddSrc c i 3) = x1)
    (h4 : oddV D c E t (oddSrc c i 4) = u) :
    oddV D c E t (oddSrc c (i + 1) 0) = ck0 * ck0 - ck1 * ck1 * D.F.coeff 0 ∧
    oddV D c E t (oddSrc c (i + 1) 1) = ck0 * ck1 + ck0 * ck1 - ck1 * ck1 * D.F.coeff 1 ∧
    oddV D c E t (oddSrc c (i + 1) 2) =
      x0 * (1 + (1 - u ^ 2 ^ (c - i)) * (((D.p + 1) / 2 : ℕ) : D.Fq) * (ck0 - 1)) -
        x1 * ((1 - u ^ 2 ^ (c - i)) * (((D.p + 1) / 2 : ℕ) : D.Fq) * ck1) * D.F.coeff 0 ∧
    oddV D c E t (oddSrc c (i + 1) 3) =
      x0 * ((1 - u ^ 2 ^ (c - i)) * (((D.p + 1) / 2 : ℕ) : D.Fq) * ck1) +
        x1 * (1 + (1 - u ^ 2 ^ (c - i)) * (((D.p + 1) / 2 : ℕ) : D.Fq) * (ck0 - 1)) -
        x1 * ((1 - u ^ 2 ^ (c - i)) * (((D.p + 1) / 2 : ℕ) : D.Fq) * ck1) * D.F.coeff 1 ∧
    oddV D c E t (oddSrc c (i + 1) 4) =
      u * (1 + (1 - u ^ 2 ^ (c - i)) * (((D.p + 1) / 2 : ℕ) : D.Fq) *
        ((ck0 * ck0 - ck1 * ck1 * D.F.coeff 0) - 1)) := by
  obtain ⟨p0, p1, p2, p3, -, -, -, -, -⟩ := oddV_pre D c E t
  set V := oddV D c E t with hVdef
  set b := oddBase c i with hb
  have hblk : ∀ j, j < c + 33 → ∀ ins, (oddBlk c i)[j]? = some ins →
      V (b + j) = insVal (cvOf D) (fun _ => t) E V ins := fun j hj ins h =>
    oddV_at D c E t (by rw [oddProg_blk c hi hj]; exact h)
  -- copies
  have hcp : ∀ f, f < 5 → V (b + f) = V (oddSrc c i f) := fun f hf => by
    rw [hblk f (by omega) _ (oddBlk_copy c i hf)]
    simp only [insVal, p2, mul_one]
  -- the chain of squarings
  have hch : ∀ j, j ≤ c → V (b + 4 + j) = V (b + 4) ^ 2 ^ (min j (c - i)) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have e := hblk (5 + j) (by omega) _ (oddBlk_chain c i (by omega))
      rw [show b + (5 + j) = b + 4 + (j + 1) by omega, ← hb] at e
      rw [e]
      simp only [insVal]
      split_ifs with hij
      · rw [ih (by omega), show min (j + 1) (c - i) = min j (c - i) + 1 by omega, pow_succ,
          pow_mul, sq]
      · rw [ih (by omega), p2, mul_one, show min (j + 1) (c - i) = min j (c - i) by omega]
  have hv : V (b + c + 4) = u ^ 2 ^ (c - i) := by
    rw [show b + c + 4 = b + 4 + c by omega, hch c le_rfl, show min c (c - i) = c - i by omega,
      show b + 4 = b + 4 by rfl, hcp 4 (by omega), h4]
  -- the tail
  set T := b + c + 5 with hT
  have htl : ∀ m, m < 28 → ∀ ins, (oddTail b T)[m]? = some ins →
      V (T + m) = insVal (cvOf D) (fun _ => t) E V ins := fun m hm ins h => by
    have e := hblk (c + 5 + m) (by omega) ins (by rw [oddBlk_tail]; exact h)
    rw [show b + (c + 5 + m) = T + m by omega] at e
    exact e
  have t0 := htl 0 (by norm_num) _ rfl
  have t1 := htl 1 (by norm_num) _ rfl
  have t2 := htl 2 (by norm_num) _ rfl
  have t3 := htl 3 (by norm_num) _ rfl
  have t4 := htl 4 (by norm_num) _ rfl
  have t5 := htl 5 (by norm_num) _ rfl
  have t6 := htl 6 (by norm_num) _ rfl
  have t7 := htl 7 (by norm_num) _ rfl
  have t8 := htl 8 (by norm_num) _ rfl
  have t9 := htl 9 (by norm_num) _ rfl
  have t10 := htl 10 (by norm_num) _ rfl
  have t11 := htl 11 (by norm_num) _ rfl
  have t12 := htl 12 (by norm_num) _ rfl
  have t13 := htl 13 (by norm_num) _ rfl
  have t14 := htl 14 (by norm_num) _ rfl
  have t15 := htl 15 (by norm_num) _ rfl
  have t16 := htl 16 (by norm_num) _ rfl
  have t17 := htl 17 (by norm_num) _ rfl
  have t18 := htl 18 (by norm_num) _ rfl
  have t19 := htl 19 (by norm_num) _ rfl
  have t20 := htl 20 (by norm_num) _ rfl
  have t21 := htl 21 (by norm_num) _ rfl
  have t22 := htl 22 (by norm_num) _ rfl
  have t23 := htl 23 (by norm_num) _ rfl
  have t24 := htl 24 (by norm_num) _ rfl
  have t25 := htl 25 (by norm_num) _ rfl
  have t26 := htl 26 (by norm_num) _ rfl
  have t27 := htl 27 (by norm_num) _ rfl
  simp only [insVal, Nat.add_zero] at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  simp only [insVal] at t10 t11 t12 t13 t14 t15 t16 t17 t18 t19
  simp only [insVal] at t20 t21 t22 t23 t24 t25 t26 t27
  have hTm : T - 1 = b + c + 4 := by omega
  rw [hTm, hv, p2] at t0
  rw [p3] at t1
  have c0 := hcp 0 (by omega)
  have c1 := hcp 1 (by omega)
  have c2 := hcp 2 (by omega)
  have c3 := hcp 3 (by omega)
  have c4 := hcp 4 (by omega)
  rw [Nat.add_zero, h0] at c0
  rw [h1] at c1
  rw [h2] at c2
  rw [h3] at c3
  rw [h4] at c4
  have s0 : oddSrc c (i + 1) 0 = T + 18 := by rw [oddSrc_succ]; simp <;> omega
  have s1 : oddSrc c (i + 1) 1 = T + 23 := by rw [oddSrc_succ]; simp <;> omega
  have s2 : oddSrc c (i + 1) 2 = T + 9 := by rw [oddSrc_succ]; simp <;> omega
  have s3 : oddSrc c (i + 1) 3 = T + 14 := by rw [oddSrc_succ]; simp <;> omega
  have s4 : oddSrc c (i + 1) 4 = T + 27 := by rw [oddSrc_succ]; simp <;> omega
  rw [s0, s1, s2, s3, s4]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [t18, t15, t17, t16, c0, c1, p0]
  · rw [t23, t21, t19, t20, t22, t16, c0, c1, p1]
  · rw [t9, t6, t8, t7, t4, t5, t3, t2, t1, t0, c0, c1, c2, c3, p0, p2]
  · rw [t14, t12, t10, t11, t13, t7, t4, t5, t3, t2, t1, t0, c0, c1, c2, c3, p1, p2]
  · rw [t27, t26, t25, t24, t18, t15, t17, t16, t1, t0, c0, c1, c4, p0, p2]

end OddSem

section OddRoot

variable (D : FieldData) (c E : ℕ) (t : D.Fq)

/-- `γ = d^E (F₁ + 2Y)` with `d = F₁² − 4F₀`. -/
def gam : D.Fq2 :=
  mk D ((D.F.coeff 1 * D.F.coeff 1 - 4 * D.F.coeff 0) ^ E * D.F.coeff 1)
    ((D.F.coeff 1 * D.F.coeff 1 - 4 * D.F.coeff 0) ^ E +
      (D.F.coeff 1 * D.F.coeff 1 - 4 * D.F.coeff 0) ^ E)

lemma gam_sq : gam D E ^ 2 = algebraMap D.Fq D.Fq2
    ((D.F.coeff 1 * D.F.coeff 1 - 4 * D.F.coeff 0) ^ E *
      (D.F.coeff 1 * D.F.coeff 1 - 4 * D.F.coeff 0) ^ E *
      (D.F.coeff 1 * D.F.coeff 1 - 4 * D.F.coeff 0)) := by
  set dd := D.F.coeff 1 * D.F.coeff 1 - 4 * D.F.coeff 0 with hdd
  have hω : (algebraMap D.Fq D.Fq2 (D.F.coeff 1) + 2 * AdjoinRoot.root D.F) ^ 2 =
      algebraMap D.Fq D.Fq2 dd := by
    rw [hdd]
    simp only [map_sub, map_mul, map_ofNat]
    linear_combination 4 * Y_sq D
  have hg : gam D E = algebraMap D.Fq D.Fq2 (dd ^ E) *
      (algebraMap D.Fq D.Fq2 (D.F.coeff 1) + 2 * AdjoinRoot.root D.F) := by
    unfold gam mk
    rw [← hdd]
    simp only [map_mul, map_add]
    ring
  rw [hg, mul_pow, hω, ← map_pow, ← map_mul]
  congr 1
  ring

lemma q_odd (D : FieldData) (hp : D.p ≠ 2) : D.q % 2 = 1 := by
  have hodd : D.p % 2 = 1 := (D.hp.eq_two_or_odd).resolve_left hp
  unfold FieldData.q
  simp [Nat.pow_mod, hodd]

lemma gam_pow (hp : D.p ≠ 2) (hq : D.q - 1 = 2 ^ (c + 1) * (2 * E + 1)) :
    gam D E ^ 2 ^ (c + 1) = -1 := by
  rw [pow_succ', pow_mul, gam_sq, ← map_pow]
  set d := D.F.coeff 1 * D.F.coeff 1 - 4 * D.F.coeff 0
  have hd : (d ^ E * d ^ E * d) ^ 2 ^ c = d ^ (D.q / 2) := by
    rw [← pow_add, ← pow_succ, ← pow_mul]
    congr 1
    have h1 := q_odd D hp
    have hpos : 0 < 2 ^ c * (2 * E + 1) := by positivity
    have : D.q / 2 = 2 ^ c * (2 * E + 1) := by
      have hq' : D.q - 1 = 2 * (2 ^ c * (2 * E + 1)) := by rw [hq]; ring
      generalize 2 ^ c * (2 * E + 1) = X at hq' hpos ⊢
      omega
    rw [this]; ring
  rw [hd, disc_pow D hp, map_neg, map_one]

/-- The state read by block `i`. -/
def oddC (i : ℕ) : D.Fq2 :=
  mk D (oddV D c E t (oddSrc c i 0)) (oddV D c E t (oddSrc c i 1))

def oddX (i : ℕ) : D.Fq2 :=
  mk D (oddV D c E t (oddSrc c i 2)) (oddV D c E t (oddSrc c i 3))

def oddU (i : ℕ) : D.Fq := oddV D c E t (oddSrc c i 4)

lemma oddInv (hp : D.p ≠ 2) (hq : D.q - 1 = 2 ^ (c + 1) * (2 * E + 1)) :
    ∀ i, i ≤ c + 1 →
      oddC D c E t i = gam D E ^ 2 ^ i ∧
      oddX D c E t i ^ 2 = algebraMap D.Fq D.Fq2 (1 - 4 * t) *
        algebraMap D.Fq D.Fq2 (oddU D c E t i) ∧
      (1 - 4 * t ≠ 0 → oddU D c E t i ^ 2 ^ (c + 1 - i) = 1) ∧
      (1 - 4 * t = 0 → oddU D c E t i = 0 ∧ oddX D c E t i = 0) := by
  obtain ⟨p0, p1, p2, p3, p4, p17, p18, p20, p22⟩ := oddV_pre D c E t
  set a := 1 - 4 * t with ha
  have h2 := half_spec D hp
  set h := (((D.p + 1) / 2 : ℕ) : D.Fq) with hh
  have h2L : (2 : D.Fq2) ≠ 0 := by
    have := two_ne_zero_of_odd D hp
    intro h0
    apply this
    have : algebraMap D.Fq D.Fq2 2 = algebraMap D.Fq D.Fq2 0 := by rw [map_ofNat, h0, map_zero]
    exact (algebraMap D.Fq D.Fq2).injective this
  have h2L' : (2 : D.Fq2) * algebraMap D.Fq D.Fq2 h = 1 := by
    have := congrArg (algebraMap D.Fq D.Fq2) h2
    rw [map_mul, map_ofNat, map_one] at this
    exact this
  intro i
  induction i with
  | zero =>
    intro _
    have s0 : oddSrc c 0 0 = 20 := rfl
    have s1 : oddSrc c 0 1 = 22 := rfl
    have s2 : oddSrc c 0 2 = 18 := rfl
    have s3 : oddSrc c 0 3 = 4 := rfl
    have s4 : oddSrc c 0 4 = 17 := rfl
    unfold oddC oddX oddU
    rw [s0, s1, s2, s3, s4, p20, p22, p18, p4, p17, mk_zero_right]
    refine ⟨by rw [pow_zero, pow_one]; rfl, ?_, ?_, ?_⟩
    · rw [← map_pow, ← map_mul]; congr 1; ring
    · intro ha0
      rw [Nat.sub_zero, ← pow_add, ← pow_succ, ← pow_mul]
      have : (E + E + 1) * 2 ^ (c + 1) = D.q - 1 := by rw [hq]; ring
      rw [this, ← card_Fq D]
      exact FiniteField.pow_card_sub_one_eq_one a ha0
    · intro ha0
      rw [ha0]
      simp
  | succ i ih =>
    intro hi
    obtain ⟨hC, hX, hU, hZ⟩ := ih (by omega)
    obtain ⟨b0, b1, b2, b3, b4⟩ := oddV_block D c E t i (by omega) _ _ _ _ _ rfl rfl rfl rfl rfl
    set ck0 := oddV D c E t (oddSrc c i 0)
    set ck1 := oddV D c E t (oddSrc c i 1)
    set x0 := oddV D c E t (oddSrc c i 2)
    set x1 := oddV D c E t (oddSrc c i 3)
    set u := oddV D c E t (oddSrc c i 4)
    set f := (1 - u ^ 2 ^ (c - i)) * h with hf
    have hCdef : oddC D c E t i = mk D ck0 ck1 := rfl
    have hXdef : oddX D c E t i = mk D x0 x1 := rfl
    have hUdef : oddU D c E t i = u := rfl
    -- the new `c`
    have hC' : oddC D c E t (i + 1) = oddC D c E t i * oddC D c E t i := by
      rw [hCdef]
      unfold oddC
      rw [b0, b1, mk_mul']
      congr 1 <;> ring
    -- `c²` lies in `F_q`
    set g := (D.F.coeff 1 * D.F.coeff 1 - 4 * D.F.coeff 0) ^ E *
      (D.F.coeff 1 * D.F.coeff 1 - 4 * D.F.coeff 0) ^ E *
      (D.F.coeff 1 * D.F.coeff 1 - 4 * D.F.coeff 0)
    have hCsq : oddC D c E t i * oddC D c E t i = algebraMap D.Fq D.Fq2 (g ^ 2 ^ i) := by
      rw [hC, ← pow_two, ← pow_mul, mul_comm, pow_mul, gam_sq, map_pow]
    have hn0 : ck0 * ck0 - ck1 * ck1 * D.F.coeff 0 = g ^ 2 ^ i := by
      have := hC'.trans hCsq
      unfold oddC at this
      rw [b0, b1, ← mk_zero_right] at this
      exact (mk_inj D this).1
    -- the new `x` and `u`
    have hlam : mk D (1 + f * (ck0 - 1)) (f * ck1) =
        1 + algebraMap D.Fq D.Fq2 f * (oddC D c E t i - 1) := by
      rw [hCdef]; unfold mk; simp only [map_add, map_mul, map_sub, map_one]; ring
    have hX' : oddX D c E t (i + 1) =
        oddX D c E t i * (1 + algebraMap D.Fq D.Fq2 f * (oddC D c E t i - 1)) := by
      rw [hXdef, ← hlam]
      unfold oddX
      rw [b2, b3, mk_mul']
    have hU' : algebraMap D.Fq D.Fq2 (oddU D c E t (i + 1)) =
        algebraMap D.Fq D.Fq2 u *
          (1 + algebraMap D.Fq D.Fq2 f * (oddC D c E t i ^ 2 - 1)) := by
      unfold oddU
      rw [b4, hn0, pow_two, hCsq]
      simp only [map_mul, map_add, map_sub, map_one]
    have hUeq : oddU D c E t (i + 1) = u * (1 + f * (g ^ 2 ^ i - 1)) := by
      unfold oddU; rw [b4, hn0]
    have hcs : c + 1 - i = c - i + 1 := by omega
    refine ⟨by rw [hC', ← pow_two, hC, ← pow_mul, ← pow_succ], ?_, ?_, ?_⟩
    · by_cases ha0 : a = 0
      · obtain ⟨hu0, hx0⟩ := hZ ha0
        rw [hX', hx0, ha0]; simp
      · have hu1 := hU ha0
        rw [hUdef, hcs] at hu1
        have hst := ts_step h2L (c - i) (b := algebraMap D.Fq D.Fq2 a)
          (u := algebraMap D.Fq D.Fq2 u) (x := oddX D c E t i) (c := oddC D c E t i)
          (f := algebraMap D.Fq D.Fq2 f) (by rw [hX, hUdef])
          (by rw [← map_pow, hu1, map_one])
          (by rw [hC, ← pow_mul, ← pow_add, show i + (c - i + 1) = c + 1 by omega,
                gam_pow D c E hp hq])
          (by rw [hf, map_mul, map_sub, map_one, map_pow]
              linear_combination (1 - algebraMap D.Fq D.Fq2 u ^ 2 ^ (c - i)) * h2L')
        rw [hX', hU']
        exact hst.1
    · intro ha0
      have hu1 := hU ha0
      rw [hUdef, hcs] at hu1
      have hst := ts_step h2L (c - i) (b := algebraMap D.Fq D.Fq2 a)
        (u := algebraMap D.Fq D.Fq2 u) (x := oddX D c E t i) (c := oddC D c E t i)
        (f := algebraMap D.Fq D.Fq2 f) (by rw [hX, hUdef])
        (by rw [← map_pow, hu1, map_one])
        (by rw [hC, ← pow_mul, ← pow_add, show i + (c - i + 1) = c + 1 by omega,
              gam_pow D c E hp hq])
        (by rw [hf, map_mul, map_sub, map_one, map_pow]
            linear_combination (1 - algebraMap D.Fq D.Fq2 u ^ 2 ^ (c - i)) * h2L')
      have h2' := hst.2
      rw [← hU', show c + 1 - (i + 1) = c - i by omega] at *
      rw [← map_pow] at h2'
      exact (algebraMap D.Fq D.Fq2).injective (h2'.trans (map_one _).symm)
    · intro ha0
      obtain ⟨hu0, hx0⟩ := hZ ha0
      refine ⟨?_, ?_⟩
      · rw [hUeq, ← hUdef, hu0, zero_mul]
      · rw [hX', hx0, zero_mul]

/-- The root computed by the odd program: its last two registers. -/
def oddRoot : D.Fq2 :=
  mk D (oddV D c E t (oddBase c (c + 1) + 1)) (oddV D c E t (oddBase c (c + 1) + 2))

lemma oddV_post :
    oddV D c E t (oddBase c (c + 1) + 1) =
      (1 + oddV D c E t (oddSrc c (c + 1) 2)) * (((D.p + 1) / 2 : ℕ) : D.Fq) ∧
    oddV D c E t (oddBase c (c + 1) + 2) =
      oddV D c E t (oddSrc c (c + 1) 3) * (((D.p + 1) / 2 : ℕ) : D.Fq) := by
  obtain ⟨-, -, p2, p3, -⟩ := oddV_pre D c E t
  have g := fun (j : ℕ) (ins : Ins) (h : (oddPost c)[j]? = some ins) =>
    oddV_at D c E t (by rw [oddProg_post c j]; exact h)
  have e0 := g 0 _ rfl
  have e1 := g 1 _ rfl
  have e2 := g 2 _ rfl
  simp only [insVal, Nat.add_zero] at e0 e1 e2
  have s2 : oddSrc c (c + 1) 2 = oddBase c (c + 1) - 19 := by simp [oddSrc, oddOff]
  have s3 : oddSrc c (c + 1) 3 = oddBase c (c + 1) - 14 := by simp [oddSrc, oddOff]
  rw [s2, s3, e1, e2, e0, p2, p3]
  exact ⟨rfl, rfl⟩

theorem oddRoot_eq (hp : D.p ≠ 2) (hq : D.q - 1 = 2 ^ (c + 1) * (2 * E + 1)) :
    oddRoot D c E t ^ 2 - oddRoot D c E t + algebraMap D.Fq D.Fq2 t = 0 := by
  obtain ⟨-, hX, hU, hZ⟩ := oddInv D c E t hp hq (c + 1) le_rfl
  have hX2 : oddX D c E t (c + 1) ^ 2 = algebraMap D.Fq D.Fq2 (1 - 4 * t) := by
    by_cases ha : 1 - 4 * t = 0
    · rw [(hZ ha).2, ha]; simp
    · have h1 := hU ha
      rw [Nat.sub_self, pow_zero, pow_one] at h1
      rw [hX, h1, map_one, mul_one]
  obtain ⟨q1, q2⟩ := oddV_post D c E t
  have h2 := half_spec D hp
  have h2L : (2 : D.Fq2) * algebraMap D.Fq D.Fq2 (((D.p + 1) / 2 : ℕ) : D.Fq) = 1 := by
    have := congrArg (algebraMap D.Fq D.Fq2) h2
    rw [map_mul, map_ofNat, map_one] at this
    exact this
  have hroot : oddRoot D c E t = algebraMap D.Fq D.Fq2 (((D.p + 1) / 2 : ℕ) : D.Fq) *
      (1 + oddX D c E t (c + 1)) := by
    unfold oddRoot oddX mk
    rw [q1, q2]
    simp only [map_mul, map_add, map_one]
    ring
  rw [hroot]
  set R := algebraMap D.Fq D.Fq2 (((D.p + 1) / 2 : ℕ) : D.Fq)
  set X := oddX D c E t (c + 1)
  set T := algebraMap D.Fq D.Fq2 t
  have hA : algebraMap D.Fq D.Fq2 (1 - 4 * t) = 1 - 4 * T := by
    simp only [map_sub, map_mul, map_one, map_ofNat, T]
  rw [hA] at hX2
  linear_combination R ^ 2 * hX2 + (R + R * X - T * (2 * R + 1)) * h2L

end OddRoot

section EvenProg

/-! ### The program for even `q` -/

/-- Registers `0 … 8`: constants, `t`, `c = F₁^{q−2}`, `c²`, `e = F₀ c²`. -/
def evenPre : List Ins :=
  [.load 0, .load 1, .load 2, .load 3, .load 4, .inp 0, .pow 1, .mul 6 6, .mul 0 7]

def evenBase (i : ℕ) : ℕ := 9 + i * 9

/-- The state registers `(T, A, E, X)` read by block `i`. -/
def evenInit (f : ℕ) : ℕ := if f = 0 then 5 else if f = 1 then 4 else if f = 2 then 8 else 4

def evenOff (f : ℕ) : ℕ := if f = 0 then 5 else if f = 1 then 4 else if f = 2 then 3 else 1

def evenSrc (i f : ℕ) : ℕ := if i = 0 then evenInit f else evenBase i - evenOff f

/-- `T ↦ T²`, `A ↦ T + A`, `E ↦ E²`, `X ↦ X + E A`. -/
def evenBlk (i : ℕ) : List Ins :=
  [.mul (evenSrc i 0) 2, .mul (evenSrc i 1) 2, .mul (evenSrc i 2) 2, .mul (evenSrc i 3) 2,
   .mul (evenBase i) (evenBase i), .add (evenBase i) (evenBase i + 1),
   .mul (evenBase i + 2) (evenBase i + 2), .mul (evenBase i + 2) (evenBase i + 1),
   .add (evenBase i + 3) (evenBase i + 7)]

/-- `(X, A c)`. -/
def evenPost (r : ℕ) : List Ins := [.mul (evenSrc r 3) 2, .mul (evenSrc r 1) 6]

def evenProg (r : ℕ) : List Ins := evenPre ++ (List.range r).flatMap evenBlk ++ evenPost r

lemma evenPre_length : evenPre.length = 9 := rfl

lemma evenBlk_length (i : ℕ) : (evenBlk i).length = 9 := rfl

lemma evenProg_length (r : ℕ) : (evenProg r).length = evenBase r + 2 := by
  rw [evenProg, layout_length _ _ _ 9 evenBlk_length]
  simp [evenPre_length, evenPost, evenBase]

lemma evenProg_pre (r k : ℕ) (hk : k < 9) : (evenProg r)[k]? = evenPre[k]? :=
  layout_pre _ _ _ _ _ hk

lemma evenProg_blk (r : ℕ) {i j : ℕ} (hi : i < r) (hj : j < 9) :
    (evenProg r)[evenBase i + j]? = (evenBlk i)[j]? := by
  have h := layout_blk evenPre (evenPost r) evenBlk 9 evenBlk_length r hi hj
  rw [evenPre_length] at h
  rw [show evenBase i = 9 + i * 9 from rfl]
  exact h

lemma evenProg_post (r j : ℕ) : (evenProg r)[evenBase r + j]? = (evenPost r)[j]? := by
  have h := layout_post evenPre (evenPost r) evenBlk 9 evenBlk_length r j
  rw [evenPre_length] at h
  rw [show evenBase r = 9 + r * 9 from rfl]
  exact h

lemma evenSrc_lt (i f : ℕ) : evenSrc i f < evenBase i := by
  unfold evenSrc evenInit evenOff evenBase
  split_ifs <;> omega

lemma evenSrc_succ (i f : ℕ) :
    evenSrc (i + 1) f = evenBase i +
      (if f = 0 then 4 else if f = 1 then 5 else if f = 2 then 6 else 8) := by
  unfold evenSrc evenOff evenBase
  rw [if_neg (by omega)]
  split_ifs <;> omega

lemma evenProg_wf (r : ℕ) : slpWF 5 1 (evenProg r).length 0 (evenProg r) = true := by
  refine slpWF_of_get? _ fun k ins h => ?_
  rcases layout_cases 9 9 r k (by omega) with hk | ⟨i, j, hi, hj, rfl⟩ | ⟨j, rfl⟩
  · rw [evenProg_pre r k hk] at h
    interval_cases k <;> simp [evenPre] at h <;> subst h <;> rfl
  · have hb : evenBase i = 9 + i * 9 := rfl
    rw [← hb, evenProg_blk r hi hj] at h
    have h0 := evenSrc_lt i 0
    have h1 := evenSrc_lt i 1
    have h2 := evenSrc_lt i 2
    have h3 := evenSrc_lt i 3
    interval_cases j <;> simp [evenBlk] at h <;> subst h <;> simp [insWF] <;> omega
  · have hb : evenBase r = 9 + r * 9 := rfl
    rw [← hb, evenProg_post] at h
    have hj : j < 2 := by
      by_contra hj
      rw [List.getElem?_eq_none (by simp [evenPost]; omega)] at h
      exact absurd h (by simp)
    have h1 := evenSrc_lt r 1
    have h3 := evenSrc_lt r 3
    interval_cases j <;> simp [evenPost] at h <;> subst h <;> simp [insWF] <;> omega

end EvenProg

section EvenSem

variable (D : FieldData) (r : ℕ) (t : D.Fq)

def evenV : ℕ → D.Fq := slpVal (cvOf D) (fun _ => t) (D.q - 2) (evenProg r)

lemma evenV_at {k : ℕ} {ins : Ins} (h : (evenProg r)[k]? = some ins) :
    evenV D r t k = insVal (cvOf D) (fun _ => t) (D.q - 2) (evenV D r t) ins :=
  slpVal_at _ _ _ (evenProg_wf r) h

lemma evenV_pre :
    evenV D r t 0 = D.F.coeff 0 ∧ evenV D r t 1 = D.F.coeff 1 ∧ evenV D r t 2 = 1 ∧
    evenV D r t 4 = 0 ∧ evenV D r t 5 = t ∧ evenV D r t 6 = D.F.coeff 1 ^ (D.q - 2) ∧
    evenV D r t 8 = D.F.coeff 0 * (D.F.coeff 1 ^ (D.q - 2) * D.F.coeff 1 ^ (D.q - 2)) := by
  have g := fun (k : ℕ) (hk : k < 9) (ins : Ins) (h : evenPre[k]? = some ins) =>
    evenV_at D r t (by rw [evenProg_pre r k hk]; exact h)
  have e0 := g 0 (by norm_num) _ rfl
  have e1 := g 1 (by norm_num) _ rfl
  have e2 := g 2 (by norm_num) _ rfl
  have e4 := g 4 (by norm_num) _ rfl
  have e5 := g 5 (by norm_num) _ rfl
  have e6 := g 6 (by norm_num) _ rfl
  have e7 := g 7 (by norm_num) _ rfl
  have e8 := g 8 (by norm_num) _ rfl
  simp [insVal, cvOf] at e0 e1 e2 e4
  simp only [insVal] at e5 e6 e7 e8
  refine ⟨e0, e1, e2, e4, e5, by rw [e6, e1], by rw [e8, e7, e6, e1, e0]⟩

lemma evenV_block (i : ℕ) (hi : i < r) :
    evenV D r t (evenSrc (i + 1) 0) =
      evenV D r t (evenSrc i 0) * evenV D r t (evenSrc i 0) ∧
    evenV D r t (evenSrc (i + 1) 1) = evenV D r t (evenSrc i 0) + evenV D r t (evenSrc i 1) ∧
    evenV D r t (evenSrc (i + 1) 2) =
      evenV D r t (evenSrc i 2) * evenV D r t (evenSrc i 2) ∧
    evenV D r t (evenSrc (i + 1) 3) =
      evenV D r t (evenSrc i 3) + evenV D r t (evenSrc i 2) * evenV D r t (evenSrc i 1) := by
  obtain ⟨-, -, p2, -⟩ := evenV_pre D r t
  have g := fun (j : ℕ) (hj : j < 9) (ins : Ins) (h : (evenBlk i)[j]? = some ins) =>
    evenV_at D r t (by rw [evenProg_blk r hi hj]; exact h)
  have e0 := g 0 (by norm_num) _ rfl
  have e1 := g 1 (by norm_num) _ rfl
  have e2 := g 2 (by norm_num) _ rfl
  have e3 := g 3 (by norm_num) _ rfl
  have e4 := g 4 (by norm_num) _ rfl
  have e5 := g 5 (by norm_num) _ rfl
  have e6 := g 6 (by norm_num) _ rfl
  have e7 := g 7 (by norm_num) _ rfl
  have e8 := g 8 (by norm_num) _ rfl
  simp only [insVal, Nat.add_zero, p2, mul_one] at e0 e1 e2 e3 e4 e5 e6 e7 e8
  have s0 : evenSrc (i + 1) 0 = evenBase i + 4 := by rw [evenSrc_succ]; simp
  have s1 : evenSrc (i + 1) 1 = evenBase i + 5 := by rw [evenSrc_succ]; simp
  have s2 : evenSrc (i + 1) 2 = evenBase i + 6 := by rw [evenSrc_succ]; simp
  have s3 : evenSrc (i + 1) 3 = evenBase i + 8 := by rw [evenSrc_succ]; simp
  rw [s0, s1, s2, s3, e4, e5, e6, e8, e7, e0, e1, e2, e3]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The state of the even program is the Artin–Schreier sequence. -/
lemma evenInv :
    ∀ i, i ≤ r →
      (evenV D r t (evenSrc i 0), evenV D r t (evenSrc i 1), evenV D r t (evenSrc i 2),
        evenV D r t (evenSrc i 3)) =
      asSeq (D.F.coeff 0 * (D.F.coeff 1 ^ (D.q - 2) * D.F.coeff 1 ^ (D.q - 2))) t i := by
  obtain ⟨-, -, -, p4, p5, -, p8⟩ := evenV_pre D r t
  intro i
  induction i with
  | zero =>
    intro _
    have s0 : evenSrc 0 0 = 5 := rfl
    have s1 : evenSrc 0 1 = 4 := rfl
    have s2 : evenSrc 0 2 = 8 := rfl
    have s3 : evenSrc 0 3 = 4 := rfl
    rw [s0, s1, s2, s3, p4, p5, p8]
    rfl
  | succ i ih =>
    intro hi
    have h := ih (by omega)
    obtain ⟨b0, b1, b2, b3⟩ := evenV_block D r t i (by omega)
    rw [b0, b1, b2, b3, asSeq, ← h]

/-- The root computed by the even program. -/
def evenRoot : D.Fq2 := mk D (evenV D r t (evenBase r)) (evenV D r t (evenBase r + 1))

theorem evenRoot_eq (hp : D.p = 2) :
    evenRoot D D.r t ^ 2 - evenRoot D D.r t + algebraMap D.Fq D.Fq2 t = 0 := by
  have := charTwo_Fq D hp
  have h2 : (2 : D.Fq) = 0 := CharP.cast_eq_zero D.Fq 2
  obtain ⟨-, -, p2, -, -, p6, -⟩ := evenV_pre D D.r t
  have g := fun (j : ℕ) (ins : Ins) (h : (evenPost D.r)[j]? = some ins) =>
    evenV_at D D.r t (by rw [evenProg_post D.r j]; exact h)
  have e0 := g 0 _ rfl
  have e1 := g 1 _ rfl
  simp only [insVal, Nat.add_zero, p2, mul_one, p6] at e0 e1
  have hI := evenInv D D.r t D.r le_rfl
  set c1 := D.F.coeff 1
  set c0 := D.F.coeff 0
  set ci := c1 ^ (D.q - 2)
  set e := c0 * (ci * ci) with he
  obtain ⟨-, hE, hA, hX⟩ := asSeq_inv e t D.r
  rw [← hI] at hE hA hX
  dsimp only at hE hA hX
  set X := evenV D D.r t (evenSrc D.r 3)
  set A := evenV D D.r t (evenSrc D.r 1)
  have heq : e ^ 2 ^ D.r = e := by rw [← q_eq_two_pow D hp]; exact pow_q D e
  have htr : (∑ j ∈ Finset.range D.r, e ^ 2 ^ j) = 1 := tr2_e D hp
  rw [heq, ← hA, htr] at hX
  have hA2 : A ^ 2 = A := by rw [hA]; exact tr2_sq D hp t
  have hc1 := F1_ne_zero D hp
  have hinv : ci * c1 = 1 := by
    rw [show ci = c1 ^ (D.q - 2) from rfl, fq_pow_q_sub_two_eq_inv D hc1]
    exact inv_mul_cancel₀ hc1
  have hroot : evenRoot D D.r t = mk D X (A * ci) := by
    unfold evenRoot; rw [e0, e1]
  have hcomb : ∀ a b x y : D.Fq, mk D a b - mk D x y + algebraMap D.Fq D.Fq2 t =
      mk D (a - x + t) (b - y) := by
    intro a b x y; unfold mk; simp only [map_sub, map_add]; ring
  rw [hroot, pow_two, mk_mul', hcomb]
  have hz0 : X * X - A * ci * (A * ci) * c0 - X + t = 0 := by
    linear_combination hX - e * hA2 + A ^ 2 * he + (e * t + t - X) * h2
  have hz1 : X * (A * ci) + A * ci * X - A * ci * (A * ci) * c1 - A * ci = 0 := by
    linear_combination (X * A * ci - A * ci) * h2 - A ^ 2 * ci * hinv - ci * hA2
  rw [hz0, hz1]
  simp [mk]

end EvenSem

end QR

namespace QR

open GL2QFT GL2QFT.Circuits FA

section Select

/-! ### `q − 1 = 2^s (2E + 1)` from the binary digits -/

/-- The number of trailing zero bits of `q − 1`. -/
def sOf (q : ℕ) : ℕ := (q - 1).bits.findIdx id

lemma decodeBits_findIdx :
    ∀ l : List Bool, l.findIdx id < l.length →
      decodeBits l = 2 ^ l.findIdx id * (2 * decodeBits (l.drop (l.findIdx id + 1)) + 1) := by
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons b l ih =>
    intro h
    cases b with
    | true =>
      rw [List.findIdx_cons]
      simp [decodeBits]; ring
    | false =>
      rw [List.findIdx_cons] at h ⊢
      simp only [id_eq, cond_false, List.length_cons] at h ⊢
      rw [decodeBits, ih (by omega), List.drop_succ_cons]
      simp [pow_succ]; ring

lemma decodeBits_eq_zero_of_findIdx :
    ∀ l : List Bool, l.length ≤ l.findIdx id → decodeBits l = 0 := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons b l ih =>
    intro h
    cases b with
    | true =>
      rw [List.findIdx_cons] at h
      simp at h
    | false =>
      rw [List.findIdx_cons] at h
      simp only [id_eq, cond_false, List.length_cons] at h
      simp [decodeBits, ih (by omega)]

/-- For `n > 0`: `n = 2^s (2E + 1)` with `s` the number of trailing zeros. -/
lemma two_adic (n : ℕ) (hn : 0 < n) :
    n.bits.findIdx id < n.bits.length ∧
    n = 2 ^ n.bits.findIdx id * (2 * decodeBits (n.bits.drop (n.bits.findIdx id + 1)) + 1) := by
  have hlt : n.bits.findIdx id < n.bits.length := by
    by_contra h
    have := decodeBits_eq_zero_of_findIdx n.bits (by omega)
    rw [decodeBits_bits] at this
    omega
  refine ⟨hlt, ?_⟩
  conv_lhs => rw [← decodeBits_bits n]
  exact decodeBits_findIdx _ hlt

/-- The exponent `E` with `q − 1 = 2^{s} (2E + 1)`. -/
def EOf (q : ℕ) : ℕ := decodeBits ((q - 1).bits.drop (sOf q + 1))

lemma q_two_adic (D : FieldData) (hp : D.p ≠ 2) :
    D.q - 1 = 2 ^ (sOf D.q - 1 + 1) * (2 * EOf D.q + 1) ∧ 1 ≤ sOf D.q := by
  have hq := D.one_lt_q
  obtain ⟨-, h⟩ := two_adic (D.q - 1) (by omega)
  have hodd := q_odd D hp
  have hs : 1 ≤ sOf D.q := by
    by_contra h0
    have h0' : sOf D.q = 0 := by omega
    unfold sOf at h0'
    rw [h0', pow_zero, one_mul] at h
    omega
  refine ⟨?_, hs⟩
  rw [Nat.sub_add_cancel hs]
  exact h

/-! ### The program, the exponent and the root -/

def progOf (D : FieldData) : List Ins :=
  if D.p = 2 then evenProg D.r else oddProg (sOf D.q - 1)

def expOf (D : FieldData) : List Bool :=
  if D.p = 2 then (D.q - 2).bits else (D.q - 1).bits.drop (sOf D.q + 1)

lemma progOf_wf (D : FieldData) : slpWF 5 1 (progOf D).length 0 (progOf D) = true := by
  unfold progOf
  split_ifs
  · exact evenProg_wf _
  · exact oddProg_wf _

/-- The register values on input `t`. -/
def valOf (D : FieldData) (t : D.Fq) : ℕ → D.Fq :=
  slpVal (cvOf D) (fun _ => t) (decodeBits (expOf D)) (progOf D)

/-- The root: the last two registers. -/
def rootOf (D : FieldData) (t : D.Fq) : D.Fq2 :=
  mk D (valOf D t ((progOf D).length - 2)) (valOf D t ((progOf D).length - 1))

theorem rootOf_eq (D : FieldData) (t : D.Fq) :
    rootOf D t ^ 2 - rootOf D t + algebraMap D.Fq D.Fq2 t = 0 := by
  by_cases hp : D.p = 2
  · have hr : rootOf D t = evenRoot D D.r t := by
      unfold rootOf valOf evenRoot evenV
      simp only [progOf, expOf, if_pos hp, decodeBits_bits, evenProg_length]
      rfl
    rw [hr]
    exact evenRoot_eq D t hp
  · obtain ⟨hq, -⟩ := q_two_adic D hp
    have hr : rootOf D t = oddRoot D (sOf D.q - 1) (EOf D.q) t := by
      unfold rootOf valOf oddRoot oddV EOf
      simp only [progOf, expOf, if_neg hp, oddProg_length]
      rfl
    rw [hr]
    exact oddRoot_eq D (sOf D.q - 1) (EOf D.q) t hp hq

end Select

end QR

namespace QR

open GL2QFT GL2QFT.Circuits GL2QFT.Supplement GL2QFT.Supplement.TotalA
  GL2QFT.Supplement.AGammaGates QAlgorithms QAlgorithms.Complexity FA

section Circuit
open QAlgorithms.LocalHamiltonian OAI.MetricKMedian.Binary
open Automatic

/-! ### The network -/

/-- First wire of the work area: the tagged input (`L + r L` wires) and the two output
coordinates (`2 r L` wires) lie below it. -/
def qrB (r L : ℕ) : ℕ := L + r * L + 2 * (r * L)

/-- Number of wires. -/
def qrW (r L n E : ℕ) : ℕ := qrB r L + n * (r * L) + fqPowScrW E r L

/-- The straight-line program on the work registers; the input `t` is read at wire `L`. -/
def qrComp (fuel negF : List ℕ) (consts : List (List ℕ)) (expBits : List Bool)
    (r M K L : ℕ) (prog : List Ins) : List Op :=
  slpOps fuel negF consts [L] expBits r (qrB r L) prog.length M K L 0 prog

/-- Compute, copy the last two registers to the output, uncompute. -/
def qrOps (fuel negF : List ℕ) (consts : List (List ℕ)) (expBits : List Bool)
    (r M K L : ℕ) (prog : List Ins) : List Op :=
  qrComp fuel negF consts expBits r M K L prog ++
  cnotCopyOps fuel (qrB r L + (prog.length - 2) * (r * L)) (L + r * L) (2 * (r * L)) ++
  (qrComp fuel negF consts expBits r M K L prog).reverse

/-- The constants `F₀, F₁, 1, (p+1)/2, 0` as digit vectors. -/
def qrConsts (D : FieldData) : List (List ℕ) :=
  [digL D (D.F.coeff 0), digL D (D.F.coeff 1), [1], [(D.p + 1) / 2], []]

/-! ### Bit streams -/

lemma packNat_bit' (m W : ℕ) (v : Fin m → ℕ) {j i : ℕ} (hj : j < m) (hi : i < W) :
    toInf (packNat m W v) (j * W + i) = (v ⟨j, hj⟩).testBit i := by
  have hlt : j * W + i < m * W := slot_lt hj hi
  have hd : (j * W + i) / W = j := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, zero_add]
  have hm : (j * W + i) % W = i := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi]
  simp [toInf, hlt, packNat, hd, hm]

lemma fq2_bit (D : FieldData) (z : D.Fq2) {j i : ℕ} (hj : j < 2 * D.r) (hi : i < D.labW) :
    toInf (fq2Code D z) (j * D.labW + i) =
      (if j < D.r then D.digit (co0 D z) j else D.digit (co1 D z) (j - D.r)).testBit i := by
  unfold fq2Code
  rw [packNat_bit' (2 * D.r) D.labW _ hj hi]
  rfl

lemma out_low (D : FieldData) (t : D.Fq) (z : D.Fq2) {k : ℕ} (hk : k < D.labW + D.r * D.labW) :
    toInf (appendCode (fun t : D.Fq => D.tagCode (.inl t)) (fq2Code D) (t, z)) k =
      toInf (D.tagCode (.inl t)) k := by
  have hm : (D.r + 1) * D.labW = D.labW + D.r * D.labW := by ring
  change toInf (Fin.append (D.tagCode (.inl t)) (fq2Code D z)) k = _
  rw [stream_append, if_pos (by omega)]

lemma out_high (D : FieldData) (t : D.Fq) (z : D.Fq2) {k : ℕ}
    (hk : D.labW + D.r * D.labW ≤ k) :
    toInf (appendCode (fun t : D.Fq => D.tagCode (.inl t)) (fq2Code D) (t, z)) k =
      toInf (fq2Code D z) (k - (D.labW + D.r * D.labW)) := by
  have hm : (D.r + 1) * D.labW = D.labW + D.r * D.labW := by ring
  change toInf (Fin.append (D.tagCode (.inl t)) (fq2Code D z)) k = _
  rw [stream_append, if_neg (by omega), hm]

lemma fq2_high (D : FieldData) (z : D.Fq2) {k : ℕ} (hk : 2 * (D.r * D.labW) ≤ k) :
    toInf (fq2Code D z) k = false := by
  have hm : 2 * D.r * D.labW = 2 * (D.r * D.labW) := Nat.mul_assoc _ _ _
  simp only [toInf, dif_neg (by omega : ¬ k < 2 * D.r * D.labW)]

lemma polyEval_single (D : FieldData) (d : ℕ) :
    polyEvalFq D (fun j => ([d] : List ℕ)[j]?.getD 0) = (d : D.Fq) := by
  unfold polyEvalFq
  rw [Finset.sum_eq_single 0]
  · simp
  · intro b _ hb
    have : ([d] : List ℕ)[b]?.getD 0 = 0 := by
      cases b with
      | zero => exact absurd rfl hb
      | succ b => simp
    simp [this]
  · intro h; exact absurd (Finset.mem_range.mpr D.hr) h

lemma polyEval_nil (D : FieldData) :
    polyEvalFq D (fun j => ([] : List ℕ)[j]?.getD 0) = 0 := by
  unfold polyEvalFq; simp

lemma qrConsts_spec (D : FieldData) :
    ∀ c < (qrConsts D).length, (∀ j < D.r, ((qrConsts D)[c]?.getD [])[j]?.getD 0 < D.p) ∧
      polyEvalFq D (fun j => ((qrConsts D)[c]?.getD [])[j]?.getD 0) = cvOf D c := by
  intro c hc
  have hc5 : c < 5 := hc
  have hp2 := D.hp.two_le
  interval_cases c
  · exact ⟨fun j hj => by simpa [qrConsts] using digL_lt D _ j hj,
      by simpa [cvOf, qrConsts] using polyEval_digL D (D.F.coeff 0)⟩
  · exact ⟨fun j hj => by simpa [qrConsts] using digL_lt D _ j hj,
      by simpa [cvOf, qrConsts] using polyEval_digL D (D.F.coeff 1)⟩
  · refine ⟨fun j _ => ?_, by simpa [cvOf, qrConsts] using polyEval_single D 1⟩
    cases j with
    | zero => simp [qrConsts]; omega
    | succ j => simp [qrConsts]; omega
  · refine ⟨fun j _ => ?_, by simpa [cvOf, qrConsts] using polyEval_single D ((D.p + 1) / 2)⟩
    cases j with
    | zero => simp [qrConsts]; omega
    | succ j => simp [qrConsts]; omega
  · exact ⟨fun j _ => by simp [qrConsts]; omega, by simpa [cvOf, qrConsts] using polyEval_nil D⟩

/-! ### Correctness on bit streams -/

set_option maxHeartbeats 1000000 in
lemma qr_stream (D : FieldData) (hq : 2 < D.q) {N : ℕ}
    (hN : max (2 * (D.r * D.labW)) (max (max D.r D.labW) (expOf D).length) ≤ N)
    (t : D.Fq) (i : ℕ) :
    evalOps (qrOps (List.range N) (negFList D) (qrConsts D) (expOf D) D.r D.p
      (2 ^ D.labW - D.p) D.labW (progOf D)) (toInf (D.tagCode (.inl t))) i =
      toInf (appendCode (fun t : D.Fq => D.tagCode (.inl t)) (fq2Code D) (t, rootOf D t)) i := by
  have hL : 1 ≤ D.labW := labW_pos D
  have hr : 1 ≤ D.r := D.hr
  have hML := two_p_lt D hq
  have hNR2 : 2 * (D.r * D.labW) ≤ N := le_trans (le_max_left _ _) hN
  have hNs : max (D.r * D.labW) (max (max D.r D.labW) (expOf D).length) ≤ N :=
    max_le (by omega) (le_trans (le_max_right _ _) hN)
  obtain ⟨len, hlen⟩ : ∃ len, (progOf D).length = len := ⟨_, rfl⟩
  have hlen2 : 2 ≤ len := by
    rw [← hlen]; unfold progOf
    split_ifs
    · rw [evenProg_length]; unfold evenBase; omega
    · rw [oddProg_length]; unfold oddBase; omega
  obtain ⟨s0, hs0⟩ : ∃ s0, toInf (D.tagCode (.inl t)) = s0 := ⟨_, rfl⟩
  rw [hs0]
  have hB0 : ∀ k, qrB D.r D.labW ≤ k → s0 k = false := fun k hk => by
    unfold qrB at hk
    rw [← hs0]; exact tag_high D t k (by omega)
  have ht : Holds s0 D.labW D.r D.labW (D.digit t) := fun j hj i' hi' => by
    rw [← hs0]; exact tag_digit D t j i' hj hi'
  -- run the program
  obtain ⟨vals', hvlen, hI, hsteps⟩ := slp_eval D
    (W := qrW D.r D.labW len (expOf D).length) (N := N) (B := qrB D.r D.labW)
    (K := 2 ^ D.labW - D.p) (L := D.labW) (nreg := len)
    (qrConsts D) [D.labW] (expOf D) (cvOf D) (fun _ => t)
    hNs hL (by unfold qrW; omega) hML rfl (qrConsts_spec D) s0
    (by
      intro i' hi'
      have hi1 : i' < 1 := hi'
      interval_cases i'
      exact ⟨by simp [qrB], D.digit t, fun j _ => digit_lt_p D _ j, by simpa using ht,
        by simpa using polyEvalFq_digits D t⟩)
    (progOf D) [] s0 (RegInv.init hB0) (by rw [hlen.symm]; exact progOf_wf D)
  simp only [List.nil_append, List.length_nil, Nat.zero_add] at hI hsteps
  have hvlen' : vals'.length = len := by rw [hvlen, hlen]
  have hval : ∀ k, k < len → PE D vals' k = valOf D t k := by
    rw [← hlen]
    exact slpVal_unique (cvOf D) (fun _ => t) _ (progOf_wf D) (PE D vals') hsteps
  -- the two output registers
  have hco0 : co0 D (rootOf D t) = valOf D t (len - 2) := by
    rw [← hlen]; exact (co_mk D _ _).1
  have hco1 : co1 D (rootOf D t) = valOf D t (len - 1) := by
    rw [← hlen]; exact (co_mk D _ _).2
  have hdig0 : ∀ j < D.r, (vals'[len - 2]'(by omega)) j = D.digit (co0 D (rootOf D t)) j := by
    intro j hj
    have hlt : len - 2 < vals'.length := by omega
    have h := digit_polyEvalFq D vals'[len - 2] (hI.reg _ hlt).1 j hj
    rw [← PE_lt D vals' hlt, hval _ (by omega)] at h
    rw [hco0, h]
  have hdig1 : ∀ j < D.r, (vals'[len - 2 + 1]'(by omega)) j =
      D.digit (co1 D (rootOf D t)) j := by
    intro j hj
    have hlt : len - 2 + 1 < vals'.length := by omega
    have h := digit_polyEvalFq D vals'[len - 2 + 1] (hI.reg _ hlt).1 j hj
    rw [← PE_lt D vals' hlt, hval _ (by omega)] at h
    have he : valOf D t (len - 1) = valOf D t (len - 2 + 1) := by congr 1; omega
    rw [hco1, he, h]
  -- compute, copy, uncompute
  obtain ⟨comp, hcomp⟩ : ∃ comp, qrComp (List.range N) (negFList D) (qrConsts D) (expOf D)
      D.r D.p (2 ^ D.labW - D.p) D.labW (progOf D) = comp := ⟨_, rfl⟩
  have hIc : RegInv D (qrB D.r D.labW) D.labW s0 (evalOps comp s0) vals' := by
    rw [← hcomp, qrComp, hlen]; exact hI
  have hcompV : ∀ op ∈ comp, ValidOp (qrW D.r D.labW len (expOf D).length) op := by
    rw [← hcomp, qrComp, hlen]
    exact slp_valid (negFList D) _ _ _ hNs hL hr (le_refl _)
      (by
        intro i' hi'
        have hi1 : i' < 1 := hi'
        interval_cases i'; simp [qrB])
      (progOf D) 0 (by rw [← hlen]; exact progOf_wf D)
  have hcompW : ∀ op ∈ comp, opAllWires
      (fun k => ¬ (D.labW + D.r * D.labW ≤ k ∧
        k < D.labW + D.r * D.labW + 2 * (D.r * D.labW))) op := by
    rw [← hcomp, qrComp, hlen]
    exact slp_wires (negFList D) _ _ _ hNs hL hr
      (fun k _ h => by unfold qrB at h; omega)
      (by
        intro i' hi' t' ht' h
        have hi1 : i' < 1 := hi'
        interval_cases i'; simp at h; omega)
      (progOf D) 0 (by rw [← hlen]; exact progOf_wf D)
  have hcopy := cnotCopyOps_eval (src := qrB D.r D.labW + (len - 2) * (D.r * D.labW))
    (dst := D.labW + D.r * D.labW) (len := 2 * (D.r * D.labW)) hNR2
    (Or.inr (by unfold qrB; omega)) (evalOps comp s0)
  have hb := evalOps_bennett_at (W := qrW D.r D.labW len (expOf D).length)
    (fun k => D.labW + D.r * D.labW ≤ k ∧ k < D.labW + D.r * D.labW + 2 * (D.r * D.labW))
    comp (cnotCopyOps (List.range N) (qrB D.r D.labW + (len - 2) * (D.r * D.labW))
      (D.labW + D.r * D.labW) (2 * (D.r * D.labW))) s0
    hcompV hcompW (fun k hk => by rw [hcopy k, if_neg hk])
  have hops : qrOps (List.range N) (negFList D) (qrConsts D) (expOf D) D.r D.p
      (2 ^ D.labW - D.p) D.labW (progOf D) =
      comp ++ cnotCopyOps (List.range N) (qrB D.r D.labW + (len - 2) * (D.r * D.labW))
        (D.labW + D.r * D.labW) (2 * (D.r * D.labW)) ++ comp.reverse := by
    rw [qrOps, hcomp, hlen]
  rw [hops]
  by_cases hi : D.labW + D.r * D.labW ≤ i ∧ i < D.labW + D.r * D.labW + 2 * (D.r * D.labW)
  · -- an output wire
    obtain ⟨jj, i', hjj, hi', hk⟩ := slot_decomp (r := 2 * D.r)
      (off := D.labW + D.r * D.labW) hL hi.1 (by rw [Nat.mul_assoc]; exact hi.2)
    rw [hb.2 i hi, hcopy i, if_pos hi, hIc.low i (by unfold qrB; omega), ← hs0,
      tag_high D t i (by omega), Bool.false_xor, hs0]
    have hout := out_high D t (rootOf D t) (k := i) (by omega)
    rw [show i - (D.labW + D.r * D.labW) = jj * D.labW + i' by omega,
      fq2_bit D _ hjj hi'] at hout
    rw [hout]
    by_cases hj0 : jj < D.r
    · have hsrc : qrB D.r D.labW + (len - 2) * (D.r * D.labW) + (i - (D.labW + D.r * D.labW)) =
          qrB D.r D.labW + (len - 2) * (D.r * D.labW) + jj * D.labW + i' := by omega
      rw [hsrc, (hIc.reg (len - 2) (by omega)).2 jj hj0 i' hi', if_pos hj0, hdig0 jj hj0]
    · have hj' : jj - D.r < D.r := by omega
      have e1 : jj * D.labW = D.r * D.labW + (jj - D.r) * D.labW := by
        rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
      have e2 : (len - 2 + 1) * (D.r * D.labW) = (len - 2) * (D.r * D.labW) + D.r * D.labW := by
        rw [Nat.add_mul, one_mul]
      have hsrc : qrB D.r D.labW + (len - 2) * (D.r * D.labW) + (i - (D.labW + D.r * D.labW)) =
          qrB D.r D.labW + (len - 2 + 1) * (D.r * D.labW) + (jj - D.r) * D.labW + i' := by
        omega
      rw [hsrc, (hIc.reg (len - 2 + 1) (by omega)).2 (jj - D.r) hj' i' hi', if_neg hj0,
        hdig1 (jj - D.r) hj']
  · rw [hb.1 i hi, ← hs0]
    by_cases hlo : i < D.labW + D.r * D.labW
    · exact (out_low D t _ hlo).symm
    · rw [out_high D t _ (by omega), fq2_high D _ (by omega)]
      exact tag_high D t i (by omega)

end Circuit

end QR

namespace QR

open GL2QFT GL2QFT.Circuits GL2QFT.Supplement GL2QFT.Supplement.TotalA
  GL2QFT.Supplement.AGammaGates QAlgorithms QAlgorithms.Complexity FA

section Print
open QAlgorithms.LocalHamiltonian OAI.MetricKMedian.Binary
open Automatic

/-! ### Programs as data, with loops bounded by a fuel list -/

def evenProgT (fuel : List ℕ) (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  evenPre.map encIns ++ (rangeFuel fuel n).flatMap (fun i => (evenBlk i).map encIns) ++
    (evenPost n).map encIns

def chainEntry (c i j : ℕ) : ℕ × ℕ × ℕ :=
  ((4 : ℕ), oddBase c i + 4 + j, if i + j < c then oddBase c i + 4 + j else 2)

def oddChainT (fuel : List ℕ) (c i : ℕ) : List (ℕ × ℕ × ℕ) :=
  (rangeFuel fuel c).map (chainEntry c i)

def oddProgT (fuel : List ℕ) (c : ℕ) : List (ℕ × ℕ × ℕ) :=
  oddPre.map encIns ++
    (rangeFuel fuel (c + 1)).flatMap (fun i => (oddCopies c i).map encIns ++ oddChainT fuel c i ++
      (oddTail (oddBase c i) (oddBase c i + c + 5)).map encIns) ++
    (oddPost c).map encIns

lemma evenProgT_eq {N n : ℕ} (hn : n ≤ N) :
    (evenProgT (List.range N) n).map decIns = evenProg n := by
  have h : evenProgT (List.range N) n = (evenProg n).map encIns := by
    rw [evenProgT, evenProg, rangeFuel_eq_range hn, List.map_append, List.map_append,
      List.map_flatMap]
  rw [h, map_decIns_encIns]

lemma oddProgT_eq {N c : ℕ} (hc : c + 1 ≤ N) :
    (oddProgT (List.range N) c).map decIns = oddProg c := by
  have hch : ∀ i, oddChainT (List.range N) c i = (oddChain c i).map encIns := by
    intro i
    rw [oddChainT, oddChain, rangeFuel_eq_range (by omega), List.map_map]
    rfl
  have h : oddProgT (List.range N) c = (oddProg c).map encIns := by
    rw [oddProgT, oddProg, rangeFuel_eq_range hc, List.map_append, List.map_append,
      List.map_flatMap]
    congr 2
    refine List.flatMap_congr (fun i _ => ?_)
    rw [hch, oddBlk, List.map_append, List.map_append]
  rw [h, map_decIns_encIns]

lemma evenSrcT (i f : ℕ) :
    evenSrc i f = if i = 0 then evenInit f else 9 + i * 9 - evenOff f := rfl

lemma oddSrcT (c i f : ℕ) :
    oddSrc c i f = if i = 0 then oddInit f else 23 + i * (c + 33) - oddOff f := rfl

lemma poly_evenBlkT : Automatic.Poly (fun i : ℕ => (evenBlk i).map encIns) := by
  simp only [evenBlk, List.map_cons, List.map_nil, encIns, evenSrcT, evenBase]
  fun_prop

lemma poly_evenPostT : Automatic.Poly (fun n : ℕ => (evenPost n).map encIns) := by
  simp only [evenPost, List.map_cons, List.map_nil, encIns, evenSrcT, evenBase]
  fun_prop

lemma poly_oddCopiesT : Automatic.Poly (fun p : ℕ × ℕ => (oddCopies p.1 p.2).map encIns) := by
  simp only [oddCopies, List.range_succ, List.range_zero, List.nil_append, List.map_append,
    List.map_cons, List.map_nil, encIns, oddSrcT, List.cons_append, List.nil_append]
  fun_prop

lemma poly_oddTailT : Automatic.Poly (fun p : ℕ × ℕ =>
    (oddTail (oddBase p.1 p.2) (oddBase p.1 p.2 + p.1 + 5)).map encIns) := by
  simp only [oddTail, List.map_cons, List.map_nil, encIns, oddBase]
  fun_prop

lemma poly_oddPostT : Automatic.Poly (fun c : ℕ => (oddPost c).map encIns) := by
  simp only [oddPost, List.map_cons, List.map_nil, encIns, oddBase]
  fun_prop

lemma poly_oddChainBody : Automatic.Poly (fun z : (ℕ × ℕ) × ℕ => chainEntry z.1.1 z.1.2 z.2) := by
  simp only [chainEntry, oddBase]
  fun_prop

lemma poly_evenProgT {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ}
    {n : α → ℕ} (hf : Automatic.Poly fuel) (hn : Automatic.Poly n) :
    Automatic.Poly (fun x => evenProgT (fuel x) (n x)) := by
  unfold evenProgT
  refine poly_append_comp (poly_append_comp (Automatic.Poly.const _) ?_)
    (Automatic.Poly.comp (f := fun n => (evenPost n).map encIns) (g := n) poly_evenPostT hn)
  exact Automatic.Poly.list_flatMap (f := fun _ i => (evenBlk i).map encIns)
    (Automatic.Poly.comp (f := fun i => (evenBlk i).map encIns) (g := fun y : α × ℕ => y.2)
      poly_evenBlkT Automatic.Poly.snd) (poly_rangeFuel_comp hf hn)

lemma poly_oddProgT {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ}
    {c : α → ℕ} (hf : Automatic.Poly fuel) (hc : Automatic.Poly c) :
    Automatic.Poly (fun x => oddProgT (fuel x) (c x)) := by
  unfold oddProgT
  have hpair : Automatic.Poly (fun y : α × ℕ => (c y.1, y.2)) :=
    Automatic.Poly.pair (poly_comp_fst hc) Automatic.Poly.snd
  have hcopy : Automatic.Poly (fun y : α × ℕ => (oddCopies (c y.1) y.2).map encIns) :=
    Automatic.Poly.comp (f := fun p : ℕ × ℕ => (oddCopies p.1 p.2).map encIns)
      (g := fun y : α × ℕ => (c y.1, y.2)) poly_oddCopiesT hpair
  have htail : Automatic.Poly (fun y : α × ℕ =>
      (oddTail (oddBase (c y.1) y.2) (oddBase (c y.1) y.2 + c y.1 + 5)).map encIns) :=
    Automatic.Poly.comp (f := fun p : ℕ × ℕ =>
      (oddTail (oddBase p.1 p.2) (oddBase p.1 p.2 + p.1 + 5)).map encIns)
      (g := fun y : α × ℕ => (c y.1, y.2)) poly_oddTailT hpair
  have hchain : Automatic.Poly (fun y : α × ℕ => oddChainT (fuel y.1) (c y.1) y.2) := by
    have hf1 : Automatic.Poly (fun y : α × ℕ => fuel y.1) := poly_comp_fst hf
    have hc1 : Automatic.Poly (fun y : α × ℕ => c y.1) := poly_comp_fst hc
    have ha : Automatic.Poly (fun y : α × ℕ => rangeFuel (fuel y.1) (c y.1)) :=
      poly_rangeFuel_comp hf1 hc1
    have hzc : Automatic.Poly (fun z : (α × ℕ) × ℕ => c z.1.1) :=
      Automatic.Poly.comp (f := c) (g := fun z : (α × ℕ) × ℕ => z.1.1) hc
        (Automatic.Poly.comp (f := fun y : α × ℕ => y.1) (g := fun z : (α × ℕ) × ℕ => z.1)
          Automatic.Poly.fst Automatic.Poly.fst)
    have hzi : Automatic.Poly (fun z : (α × ℕ) × ℕ => z.1.2) :=
      Automatic.Poly.comp (f := fun y : α × ℕ => y.2) (g := fun z : (α × ℕ) × ℕ => z.1)
        Automatic.Poly.snd Automatic.Poly.fst
    have hzj : Automatic.Poly (fun z : (α × ℕ) × ℕ => z.2) := Automatic.Poly.snd
    have hz : Automatic.Poly (fun z : (α × ℕ) × ℕ => ((c z.1.1, z.1.2), z.2)) :=
      Automatic.Poly.pair (Automatic.Poly.pair hzc hzi) hzj
    have hb : Automatic.Poly (fun z : (α × ℕ) × ℕ => chainEntry (c z.1.1) z.1.2 z.2) :=
      Automatic.Poly.comp (f := fun z : (ℕ × ℕ) × ℕ => chainEntry z.1.1 z.1.2 z.2)
        (g := fun z : (α × ℕ) × ℕ => ((c z.1.1, z.1.2), z.2)) poly_oddChainBody hz
    exact Automatic.Poly.list_map hb ha
  refine poly_append_comp (poly_append_comp (Automatic.Poly.const _) ?_)
    (Automatic.Poly.comp (f := fun c => (oddPost c).map encIns) (g := c) poly_oddPostT hc)
  exact Automatic.Poly.list_flatMap
    (f := fun x i => (oddCopies (c x) i).map encIns ++ oddChainT (fuel x) (c x) i ++
      (oddTail (oddBase (c x) i) (oddBase (c x) i + c x + 5)).map encIns)
    (poly_append_comp (poly_append_comp hcopy hchain) htail)
    (poly_rangeFuel_comp hf (poly_natAdd_comp hc (Automatic.Poly.const 1)))

end Print

end QR

namespace QR

open GL2QFT GL2QFT.Circuits GL2QFT.Supplement GL2QFT.Supplement.TotalA
  GL2QFT.Supplement.AGammaGates QAlgorithms QAlgorithms.Complexity FA

section Final
open QAlgorithms.LocalHamiltonian OAI.MetricKMedian.Binary
open Automatic

/-! ### Validity, size and polynomiality of the network -/

lemma qrOps_valid {N : ℕ} (negF : List ℕ) (consts : List (List ℕ)) (expBits : List Bool)
    {r M K L : ℕ} (prog : List Ins) (hwf : slpWF consts.length 1 prog.length 0 prog = true)
    (hlen2 : 2 ≤ prog.length)
    (hN : max (2 * (r * L)) (max (max r L) expBits.length) ≤ N) (hL : 1 ≤ L) (hr : 1 ≤ r) :
    ∀ op ∈ qrOps (List.range N) negF consts expBits r M K L prog,
      ValidOp (qrW r L prog.length expBits.length) op := by
  have hNs : max (r * L) (max (max r L) expBits.length) ≤ N :=
    max_le (by omega) (le_trans (le_max_right _ _) hN)
  have hNR2 : 2 * (r * L) ≤ N := le_trans (le_max_left _ _) hN
  have hcomp : ∀ op ∈ qrComp (List.range N) negF consts expBits r M K L prog,
      ValidOp (qrW r L prog.length expBits.length) op := by
    unfold qrComp
    exact slp_valid negF consts [L] expBits hNs hL hr (le_refl _)
      (by
        intro i hi
        have hi1 : i < 1 := hi
        interval_cases i; simp [qrB])
      prog 0 hwf
  have e : (prog.length - 2) * (r * L) + 2 * (r * L) = prog.length * (r * L) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hlen2]
  intro op hop
  unfold qrOps at hop
  simp only [List.mem_append, List.mem_reverse] at hop
  rcases hop with (h | h) | h
  · exact hcomp op h
  · exact cnotCopyOps_valid hNR2 (by unfold qrW; omega) (by unfold qrW qrB; omega)
      (Or.inr (by unfold qrB; omega)) op h
  · exact hcomp op h

lemma qrOps_length_le {N : ℕ} (negF : List ℕ) (consts : List (List ℕ)) (expBits : List Bool)
    {r M K L : ℕ} (prog : List Ins)
    (hN : max (2 * (r * L)) (max (max r L) expBits.length) ≤ N) (hL : 1 ≤ L) (hr : 1 ≤ r) :
    (qrOps (List.range N) negF consts expBits r M K L prog).length ≤
      2 * (prog.length * (3810 * (expBits.length + 1) * r * r * L * L)) + 2 * (r * L) := by
  have hNs : max (r * L) (max (max r L) expBits.length) ≤ N :=
    max_le (by omega) (le_trans (le_max_right _ _) hN)
  have hNR2 : 2 * (r * L) ≤ N := le_trans (le_max_left _ _) hN
  have h := slp_length (B := qrB r L) (nreg := prog.length) (M := M) (K := K) negF consts
    [L] expBits hNs hL hr prog 0
  unfold qrOps qrComp
  rw [List.length_append, List.length_append, List.length_reverse, cnotCopyOps_length hNR2]
  omega

lemma poly_qrOps {α : Type} [Automatic.Coding α] [Inhabited α] {fuel negF : α → List ℕ}
    {consts : α → List (List ℕ)} {expBits : α → List Bool} {r M K L : α → ℕ}
    {progT : α → List (ℕ × ℕ × ℕ)}
    (hf : Automatic.Poly fuel) (hnf : Automatic.Poly negF) (hc : Automatic.Poly consts)
    (he : Automatic.Poly expBits) (hr : Automatic.Poly r) (hM : Automatic.Poly M)
    (hK : Automatic.Poly K) (hL : Automatic.Poly L) (hP : Automatic.Poly progT) :
    Automatic.Poly (fun x => qrOps (fuel x) (negF x) (consts x) (expBits x) (r x) (M x) (K x)
      (L x) ((progT x).map decIns)) := by
  have cst : ∀ n : ℕ, Automatic.Poly (fun _ : α => n) := fun n => Automatic.Poly.const n
  have hlen : Automatic.Poly (fun x => ((progT x).map decIns).length) := by
    simp only [List.length_map]
    exact Automatic.Poly.comp (f := List.length) (g := progT) Automatic.Poly.list_length hP
  have hR : Automatic.Poly (fun x => r x * L x) := poly_natMul_comp hr hL
  have hB : Automatic.Poly (fun x => qrB (r x) (L x)) := by
    unfold qrB
    exact poly_natAdd_comp (poly_natAdd_comp hL hR) (poly_natMul_comp (cst 2) hR)
  have hin : Automatic.Poly (fun x => [L x]) :=
    poly_cons_comp hL (Automatic.Poly.const ([] : List ℕ))
  have hcomp : Automatic.Poly (fun x => qrComp (fuel x) (negF x) (consts x) (expBits x) (r x)
      (M x) (K x) (L x) ((progT x).map decIns)) := by
    unfold qrComp
    exact poly_slpOpsT hf hnf hc hin he hr hB hlen hM hK hL hP
  unfold qrOps
  exact poly_append_comp (poly_append_comp hcomp
    (poly_cnotCopyOps_comp hf
      (poly_natAdd_comp hB (poly_natMul_comp (poly_natSub_comp hlen (cst 2)) hR))
      (poly_natAdd_comp hL hR) (poly_natMul_comp (cst 2) hR)))
    (poly_listReverse_comp hcomp)

/-! ### The raw printer -/

/-- `bs.drop k`, written with operations of the polynomial-time library. -/
def dropRaw (bs : List Bool) (k : ℕ) : List Bool :=
  ((List.range bs.length).filter (fun i => decide (i < bs.length - k))).map
    (fun i => bs[k + i]?.getD false)

lemma dropRaw_eq (bs : List Bool) (k : ℕ) : dropRaw bs k = bs.drop k := by
  unfold dropRaw
  rw [filter_range_lt_eq (by omega)]
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_drop]
    simp only [List.length_map, List.length_range] at h1
    rw [List.getElem?_eq_getElem (by omega)]
    rfl

lemma poly_dropRaw {α : Type} [Automatic.Coding α] [Inhabited α] {bs : α → List Bool}
    {k : α → ℕ} (hbs : Automatic.Poly bs) (hk : Automatic.Poly k) :
    Automatic.Poly (fun x => dropRaw (bs x) (k x)) := by
  unfold dropRaw
  have hbs1 : Automatic.Poly (fun y : α × ℕ => bs y.1) := poly_comp_fst hbs
  have hk1 : Automatic.Poly (fun y : α × ℕ => k y.1) := poly_comp_fst hk
  have hlen1 : Automatic.Poly (fun y : α × ℕ => (bs y.1).length) :=
    Automatic.Poly.comp (f := List.length) (g := fun y : α × ℕ => bs y.1)
      Automatic.Poly.list_length hbs1
  have hf : Automatic.Poly (fun y : α × ℕ => decide (y.2 < (bs y.1).length - k y.1)) :=
    Automatic.Poly.nat_lt_comp Automatic.Poly.snd (poly_natSub_comp hlen1 hk1)
  have hfil : Automatic.Poly (fun x => (List.range (bs x).length).filter
      (fun i => decide (i < (bs x).length - k x))) :=
    Automatic.Poly.list_filter hf (poly_list_indices_comp hbs)
  have hg : Automatic.Poly (fun y : α × ℕ => (bs y.1)[k y.1 + y.2]?.getD false) :=
    Automatic.Poly.list_getD_comp false hbs1 (poly_natAdd_comp hk1 Automatic.Poly.snd)
  exact Automatic.Poly.list_map hg hfil

lemma half_bits (n : ℕ) : decodeBits n.bits.tail = n / 2 := by
  have h := decodeBits_bits n
  cases hb : n.bits with
  | nil =>
    rw [hb] at h
    simp [decodeBits] at h
    simp [decodeBits, ← h]
  | cons b rest =>
    rw [hb, decodeBits] at h
    have : b.toNat ≤ 1 := Bool.toNat_le b
    simp only [List.tail_cons]
    omega

def sRaw (xs : List Bool) : ℕ := (qRaw xs - 1).bits.findIdx id

def expRaw (xs : List Bool) : List Bool :=
  if pRaw xs = 2 then (qRaw xs - 2).bits else dropRaw (qRaw xs - 1).bits (sRaw xs + 1)

def progRaw (xs : List Bool) : List (ℕ × ℕ × ℕ) :=
  if pRaw xs = 2 then evenProgT (fuelI xs) (rRaw xs) else oddProgT (fuelI xs) (sRaw xs - 1)

def constsRaw (xs : List Bool) : List (List ℕ) :=
  [constRaw xs 0, constRaw xs 1, [1], [decodeBits (pRaw xs + 1).bits.tail], []]

def qrRaw (xs : List Bool) : List Op :=
  qrOps (fuelI xs) (negFRaw xs) (constsRaw xs) (expRaw xs) (rRaw xs) (pRaw xs)
    (pow2Fuel (fuelI xs) (labWRaw xs) - pRaw xs) (labWRaw xs) ((progRaw xs).map decIns)

def qrWRaw (xs : List Bool) : ℕ :=
  qrW (rRaw xs) (labWRaw xs) (progRaw xs).length (expRaw xs).length

lemma poly_sRaw : Automatic.Poly sRaw := by
  unfold sRaw
  have hb : Automatic.Poly (fun xs : List Bool => (qRaw xs - 1).bits) :=
    poly_natBits_comp (poly_natSub_comp poly_qRaw (Automatic.Poly.const 1))
  exact Automatic.Poly.list_findIdx (f := fun (_ : List Bool) (b : Bool) => b)
    Automatic.Poly.snd hb

lemma poly_expRaw : Automatic.Poly expRaw := by
  unfold expRaw
  exact Automatic.Poly.ite_prop
    (Automatic.Poly.nat_eq_comp poly_pRaw (Automatic.Poly.const 2))
    (poly_natBits_comp (poly_natSub_comp poly_qRaw (Automatic.Poly.const 2)))
    (poly_dropRaw (poly_natBits_comp (poly_natSub_comp poly_qRaw (Automatic.Poly.const 1)))
      (poly_natAdd_comp poly_sRaw (Automatic.Poly.const 1)))

lemma poly_progRaw : Automatic.Poly progRaw := by
  unfold progRaw
  exact Automatic.Poly.ite_prop
    (Automatic.Poly.nat_eq_comp poly_pRaw (Automatic.Poly.const 2))
    (poly_evenProgT poly_fuelI poly_rRaw)
    (poly_oddProgT poly_fuelI (poly_natSub_comp poly_sRaw (Automatic.Poly.const 1)))

lemma poly_constsRaw : Automatic.Poly constsRaw := by
  unfold constsRaw
  have hh : Automatic.Poly (fun xs : List Bool => [decodeBits (pRaw xs + 1).bits.tail]) :=
    poly_cons_comp (poly_decodeBits_comp (Automatic.Poly.comp (f := List.tail)
      (g := fun xs : List Bool => (pRaw xs + 1).bits) Automatic.Poly.list_tail
      (poly_natBits_comp (poly_natAdd_comp poly_pRaw (Automatic.Poly.const 1)))))
      (Automatic.Poly.const ([] : List ℕ))
  exact poly_cons_comp (poly_constRaw 0) (poly_cons_comp (poly_constRaw 1)
    (poly_cons_comp (Automatic.Poly.const [1]) (poly_cons_comp hh
      (poly_cons_comp (Automatic.Poly.const ([] : List ℕ))
        (Automatic.Poly.const ([] : List (List ℕ)))))))

lemma poly_qrRaw : Automatic.Poly qrRaw := by
  unfold qrRaw
  exact poly_qrOps poly_fuelI poly_negFRaw poly_constsRaw poly_expRaw poly_rRaw poly_pRaw
    (poly_natSub_comp (poly_pow2Fuel_comp poly_fuelI poly_labWRaw) poly_pRaw) poly_labWRaw
    poly_progRaw

lemma poly_qrWRaw : Automatic.Poly qrWRaw := by
  have c : ∀ n : ℕ, Automatic.Poly (fun _ : List Bool => n) := fun n => Automatic.Poly.const n
  have hr := poly_rRaw
  have hL := poly_labWRaw
  have hR := poly_natMul_comp hr hL
  have hn : Automatic.Poly (fun xs : List Bool => (progRaw xs).length) :=
    Automatic.Poly.comp (f := List.length) (g := progRaw) Automatic.Poly.list_length poly_progRaw
  have hE : Automatic.Poly (fun xs : List Bool => (expRaw xs).length) :=
    Automatic.Poly.comp (f := List.length) (g := expRaw) Automatic.Poly.list_length poly_expRaw
  unfold qrWRaw qrW qrB fqPowScrW fqMulScrW fqMulXScrW modMulScrW
  exact poly_natAdd_comp
    (poly_natAdd_comp
      (poly_natAdd_comp (poly_natAdd_comp hL hR) (poly_natMul_comp (c 2) hR))
      (poly_natMul_comp hn hR))
    (poly_natAdd_comp
      (poly_natMul_comp (poly_natMul_comp (c 2) (poly_natAdd_comp hE (c 1))) hR)
      (poly_natAdd_comp
        (poly_natMul_comp (poly_natAdd_comp (poly_natMul_comp (c 3) hr) (c 1)) hR)
        (poly_natAdd_comp (poly_natMul_comp (c 3) hR)
          (poly_natAdd_comp
            (poly_natAdd_comp (poly_natMul_comp (poly_natMul_comp (c 3) hL) hL)
              (poly_natMul_comp (c 8) hL)) (c 2)))))

end Final

end QR

namespace QR

open GL2QFT GL2QFT.Circuits GL2QFT.Supplement GL2QFT.Supplement.TotalA
  GL2QFT.Supplement.AGammaGates QAlgorithms QAlgorithms.Complexity FA

section Top
open QAlgorithms.LocalHamiltonian OAI.MetricKMedian.Binary
open Automatic

/-! ### Sizes in terms of `D` -/

lemma two_r_le_labW (D : FieldData) : 2 * D.r ≤ D.labW := by
  have hpow : D.q ^ 2 ≤ 2 ^ D.labW := Nat.le_pow_clog (by decide) _
  have hq : 2 ^ D.r ≤ D.q := Nat.pow_le_pow_left D.hp.two_le D.r
  have h2 : 2 ^ (2 * D.r) ≤ 2 ^ D.labW := by
    calc 2 ^ (2 * D.r) = (2 ^ D.r) ^ 2 := by rw [mul_comm, pow_mul]
      _ ≤ D.q ^ 2 := Nat.pow_le_pow_left hq 2
      _ ≤ 2 ^ D.labW := hpow
  exact (Nat.pow_le_pow_iff_right (by decide)).mp h2

lemma bits_le_labW (D : FieldData) {n : ℕ} (hn : n < D.q) : n.bits.length ≤ D.labW := by
  apply natBits_length_le_iff.mpr
  have hpow : D.q ^ 2 ≤ 2 ^ D.labW := Nat.le_pow_clog (by decide) _
  have hsq : D.q ≤ D.q ^ 2 := Nat.le_self_pow (by decide) _
  omega

lemma expOf_length_le (D : FieldData) : (expOf D).length ≤ D.labW := by
  have hq := D.one_lt_q
  unfold expOf
  split_ifs
  · exact bits_le_labW D (by omega)
  · rw [List.length_drop]
    have := bits_le_labW D (n := D.q - 1) (by omega)
    omega

lemma sOf_le_labW (D : FieldData) : sOf D.q ≤ D.labW := by
  have hq := D.one_lt_q
  obtain ⟨h, -⟩ := two_adic (D.q - 1) (by omega)
  have := bits_le_labW D (n := D.q - 1) (by omega)
  unfold sOf
  omega

lemma progOf_length_le (D : FieldData) :
    2 ≤ (progOf D).length ∧ (progOf D).length ≤ 60 * D.labW * D.labW := by
  have hL := two_r_le_labW D
  have hr := D.hr
  unfold progOf
  split_ifs with hp
  · rw [evenProg_length]
    unfold evenBase
    constructor
    · omega
    · have : D.labW ≤ D.labW * D.labW := Nat.le_mul_self _
      nlinarith
  · rw [oddProg_length]
    unfold oddBase
    have hs := sOf_le_labW D
    have hs1 := (q_two_adic D hp).2
    constructor
    · omega
    · have hc : sOf D.q - 1 + 1 ≤ D.labW := by omega
      have hm : (sOf D.q - 1 + 1) * (sOf D.q - 1 + 33) ≤ D.labW * (D.labW + 32) :=
        Nat.mul_le_mul hc (by omega)
      have : 1 ≤ D.labW := by omega
      nlinarith

lemma encData_length_ge (D : FieldData) : 8 ≤ D.encData.length := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  have hp : 2 ≤ D.p.bits.length := by
    by_contra h
    have := natBits_length_le_iff.mp (show D.p.bits.length ≤ 1 by omega)
    have := D.hp.two_le
    omega
  rw [hsuf, List.length_append, List.length_append, encBin_length, encBin_length]
  omega

/-! ### Numeric bounds -/

lemma qr_fuel_nat {X r L E n : ℕ} (hX : 8 ≤ X) (hr : r ≤ X) (hL : L ≤ 2 * X ^ 2)
    (hE : E ≤ L) (hn : n ≤ 60 * L * L) :
    max (2 * (r * L)) (max (max r L) E) ≤ 262144 * X ^ 16 ∧
    qrW r L n E ≤ 262144 * X ^ 16 ∧
    24 * (2 * (n * (3810 * (E + 1) * r * r * L * L)) + 2 * (r * L)) ≤ 262144 * X ^ 16 ∧
    r ≤ 262144 * X ^ 16 ∧ L ≤ 262144 * X ^ 16 := by
  have hp : ∀ m, m ≤ 16 → X ^ m ≤ X ^ 16 := fun m hm => Nat.pow_le_pow_right (by omega) hm
  have h2 := hp 2 (by norm_num)
  have h3 := hp 3 (by norm_num)
  have h4 := hp 4 (by norm_num)
  have h5 := hp 5 (by norm_num)
  have h7 := hp 7 (by norm_num)
  have hX1 : X ≤ X ^ 16 := by simpa using hp 1 (by norm_num)
  have hX2 : 1 ≤ X ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hrl : r * L ≤ 2 * X ^ 3 := by
    calc r * L ≤ X * (2 * X ^ 2) := Nat.mul_le_mul hr hL
      _ = 2 * X ^ 3 := by ring
  have hn' : n ≤ 240 * X ^ 4 := by
    calc n ≤ 60 * L * L := hn
      _ ≤ 60 * (2 * X ^ 2) * (2 * X ^ 2) := by gcongr
      _ = 240 * X ^ 4 := by ring
  have hE' : E ≤ 2 * X ^ 2 := le_trans hE hL
  refine ⟨max_le (by omega) (max_le (max_le (by omega) (by omega)) (by omega)), ?_, ?_,
    by omega, by omega⟩
  · calc qrW r L n E ≤ qrW X (2 * X ^ 2) (240 * X ^ 4) (2 * X ^ 2) := by
          unfold qrW qrB fqPowScrW fqMulScrW fqMulXScrW modMulScrW
          gcongr
      _ = 480 * X ^ 7 + 8 * X ^ 5 + 18 * X ^ 4 + 18 * X ^ 3 + 18 * X ^ 2 + 2 := by
          unfold qrW qrB fqPowScrW fqMulScrW fqMulXScrW modMulScrW
          ring
      _ ≤ 262144 * X ^ 16 := by omega
  · have hE1 : E + 1 ≤ 3 * X ^ 2 := by omega
    have h8 : 8 ^ 4 ≤ X ^ 4 := Nat.pow_le_pow_left hX 4
    have h12 : 4096 * X ^ 12 ≤ X ^ 16 := by
      calc 4096 * X ^ 12 = 8 ^ 4 * X ^ 12 := by norm_num
        _ ≤ X ^ 4 * X ^ 12 := Nat.mul_le_mul_right _ h8
        _ = X ^ 16 := by ring
    calc 24 * (2 * (n * (3810 * (E + 1) * r * r * L * L)) + 2 * (r * L))
        ≤ 24 * (2 * ((240 * X ^ 4) * (3810 * (3 * X ^ 2) * X * X * (2 * X ^ 2) * (2 * X ^ 2))) +
            2 * (2 * X ^ 3)) := by gcongr
      _ = 526694400 * X ^ 12 + 96 * X ^ 3 := by ring
      _ ≤ 262144 * X ^ 16 := by omega

lemma qr_gate_nat {B r L E n : ℕ} (hB : 2 ≤ B) (hr : r ≤ B) (hL : L ≤ 2 * B) (hE : E ≤ L)
    (hn : n ≤ 60 * L * L) :
    24 * (2 * (n * (3810 * (E + 1) * r * r * L * L)) + 2 * (r * L)) ≤
      600000000 * B ^ 600000000 := by
  have hn' : n ≤ 240 * B ^ 2 := by
    calc n ≤ 60 * L * L := hn
      _ ≤ 60 * (2 * B) * (2 * B) := by gcongr
      _ = 240 * B ^ 2 := by ring
  have hE1 : E + 1 ≤ 3 * B := by omega
  have h27 : B ^ 2 ≤ B ^ 7 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc 24 * (2 * (n * (3810 * (E + 1) * r * r * L * L)) + 2 * (r * L))
      ≤ 24 * (2 * ((240 * B ^ 2) * (3810 * (3 * B) * B * B * (2 * B) * (2 * B))) +
          2 * (B * (2 * B))) := by gcongr
    _ = 526694400 * B ^ 7 + 96 * B ^ 2 := by ring
    _ ≤ 600000000 * B ^ 7 := by omega
    _ ≤ 600000000 * B ^ 600000000 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by norm_num))

lemma qr_fuel (D : FieldData) (k : ℕ) :
    max (2 * (D.r * D.labW)) (max (max D.r D.labW) (expOf D).length) ≤
      (fuelBig (D.encData ++ encNat k)).length ∧
    qrW D.r D.labW (progOf D).length (expOf D).length ≤ (fuelBig (D.encData ++ encNat k)).length ∧
    24 * (2 * ((progOf D).length * (3810 * ((expOf D).length + 1) * D.r * D.r * D.labW *
      D.labW)) + 2 * (D.r * D.labW)) ≤ (fuelBig (D.encData ++ encNat k)).length ∧
    D.r ≤ (fuelBig (D.encData ++ encNat k)).length ∧
    D.labW ≤ (fuelBig (D.encData ++ encNat k)).length := by
  rw [fuelBig_length]
  have hlen : D.encData.length ≤ (D.encData ++ encNat k).length := by
    rw [List.length_append]; omega
  have hrl := encData_length_ge_r D
  have h8 := encData_length_ge D
  have hLb : D.labW ≤ 2 * ((D.encData ++ encNat k).length + 2) ^ 2 :=
    le_trans (labW_le_two_encData_sq D)
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 2))
  exact qr_fuel_nat (by omega) (by omega) hLb (expOf_length_le D) (progOf_length_le D).2

lemma qr_gate_bound (D : FieldData) (k : ℕ) :
    24 * (2 * ((progOf D).length * (3810 * ((expOf D).length + 1) * D.r * D.r * D.labW *
      D.labW)) + 2 * (D.r * D.labW)) ≤ 600000000 * (Nat.log 2 D.q + k + 2) ^ 600000000 := by
  have hrB : D.r ≤ Nat.log 2 D.q + k + 2 := by
    have hr_log : D.r ≤ Nat.log 2 D.q := by
      apply (Nat.le_log_iff_pow_le (by decide) (by have := D.one_lt_q; omega)).mpr
      exact Nat.pow_le_pow_left D.hp.two_le D.r
    omega
  have hlabB : D.labW ≤ 2 * (Nat.log 2 D.q + k + 2) := by
    unfold FieldData.labW
    apply (Nat.clog_le_iff_le_pow (by decide)).mpr
    have hq := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) D.q).le
    calc D.q ^ 2 ≤ (2 ^ (Nat.log 2 D.q + 1)) ^ 2 := Nat.pow_le_pow_left hq 2
      _ = 2 ^ (2 * (Nat.log 2 D.q + 1)) := by rw [← pow_mul]; ring_nf
      _ ≤ 2 ^ (2 * (Nat.log 2 D.q + k + 2)) := Nat.pow_le_pow_right (by decide) (by omega)
  exact qr_gate_nat (by omega) hrB hlabB (expOf_length_le D) (progOf_length_le D).2

/-! ### The printer on encoded inputs -/

lemma sRaw_encData (D : FieldData) (k : ℕ) : sRaw (D.encData ++ encNat k) = sOf D.q := by
  unfold sRaw sOf; rw [qRaw_encData]

lemma expRaw_encData (D : FieldData) (k : ℕ) : expRaw (D.encData ++ encNat k) = expOf D := by
  unfold expRaw expOf
  rw [pRaw_encData, qRaw_encData, sRaw_encData, dropRaw_eq]

lemma progRaw_encData (D : FieldData) (k : ℕ) :
    (progRaw (D.encData ++ encNat k)).map decIns = progOf D := by
  have hf := qr_fuel D k
  have hs := sOf_le_labW D
  unfold progRaw progOf
  rw [pRaw_encData, rRaw_encData, sRaw_encData]
  dsimp only [fuelI]
  split_ifs with hp
  · exact evenProgT_eq hf.2.2.2.1
  · refine oddProgT_eq ?_
    rw [Nat.sub_add_cancel (q_two_adic D hp).2]
    exact le_trans hs hf.2.2.2.2

lemma constsRaw_encData (D : FieldData) (k : ℕ) :
    constsRaw (D.encData ++ encNat k) = qrConsts D := by
  unfold constsRaw qrConsts
  rw [constRaw_F D k 0 (by norm_num), constRaw_F D k 1 (by norm_num), pRaw_encData, half_bits]

lemma qrRaw_eq (D : FieldData) (k : ℕ) :
    qrRaw (D.encData ++ encNat k) =
      qrOps (List.range (fuelBig (D.encData ++ encNat k)).length) (negFList D) (qrConsts D)
        (expOf D) D.r D.p (2 ^ D.labW - D.p) D.labW (progOf D) := by
  unfold qrRaw
  rw [progRaw_encData, constsRaw_encData, expRaw_encData]
  dsimp only [fuelI]
  rw [pRaw_encData, rRaw_encData, labWRaw_encData, negFRaw_encData,
    pow2Fuel_eq (qr_fuel D k).2.2.2.2]

lemma qrWRaw_eq (D : FieldData) (k : ℕ) :
    qrWRaw (D.encData ++ encNat k) = qrW D.r D.labW (progOf D).length (expOf D).length := by
  have h := congrArg List.length (progRaw_encData D k)
  rw [List.length_map] at h
  unfold qrWRaw
  rw [h, expRaw_encData, rRaw_encData, labWRaw_encData]

/-! ### The uniform root oracle -/

theorem root_uniform :
    UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D (t : D.Fq) => D.tagCode (.inl t))
      (fun D => appendCode (fun t : D.Fq => D.tagCode (.inl t)) (fq2Code D))
      (fun D => permMat fun t : D.Fq => (t, rootOf D t)) :=
  ops_uniform (P := fun D => 2 < D.q)
    (fun D (t : D.Fq) => D.tagCode (.inl t))
    (fun D => appendCode (fun t : D.Fq => D.tagCode (.inl t)) (fq2Code D))
    (fun D (t : D.Fq) => (t, rootOf D t))
    (fun D => qrW D.r D.labW (progOf D).length (expOf D).length) qrRaw qrWRaw poly_qrRaw
    poly_qrWRaw 600000000
    (fun D _ k => qrWRaw_eq D k)
    (fun D _ k => (qr_fuel D k).2.1)
    (fun D _ => by
      have hm : (D.r + 1) * D.labW = D.labW + D.r * D.labW := by ring
      unfold qrW qrB
      omega)
    (fun D _ => by
      have hm : (D.r + 1) * D.labW = D.labW + D.r * D.labW := by ring
      have hm2 : 2 * D.r * D.labW = 2 * (D.r * D.labW) := Nat.mul_assoc _ _ _
      unfold qrW qrB
      omega)
    (fun D _ k => by
      rw [qrRaw_eq D k]
      exact qrOps_valid (negFList D) (qrConsts D) (expOf D) (progOf D) (progOf_wf D)
        (progOf_length_le D).1 (qr_fuel D k).1 (labW_pos D) D.hr)
    (fun D _ k => by
      rw [qrRaw_eq D k]
      have h1 := qrOps_length_le (M := D.p) (K := 2 ^ D.labW - D.p) (negFList D) (qrConsts D)
        (expOf D) (progOf D) (qr_fuel D k).1 (labW_pos D) D.hr
      have h2 := (qr_fuel D k).2.2.1
      omega)
    (fun D _ k => by
      rw [qrRaw_eq D k]
      have h1 := qrOps_length_le (M := D.p) (K := 2 ^ D.labW - D.p) (negFList D) (qrConsts D)
        (expOf D) (progOf D) (qr_fuel D k).1 (labW_pos D) D.hr
      have h2 := qr_gate_bound D k
      omega)
    (fun D hD k t i => by
      rw [qrRaw_eq D k]
      exact qr_stream D hD (qr_fuel D k).1 t i)

theorem quadraticRoot_uniform_proof :
    ∃ root : ∀ D : FieldData, D.Fq → D.Fq2,
      (∀ (D : FieldData) (t : D.Fq),
        root D t ^ 2 - root D t + algebraMap D.Fq D.Fq2 t = 0) ∧
      UniformlyImplementsOn (fun D => 2 < D.q)
        (fun D (t : D.Fq) => D.tagCode (.inl t))
        (fun D => appendCode (fun t : D.Fq => D.tagCode (.inl t)) (fq2Code D))
        (fun D => permMat fun t : D.Fq => (t, root D t)) :=
  ⟨rootOf, rootOf_eq, root_uniform⟩

end Top

end QR

open GL2QFT GL2QFT.Circuits

theorem solution :
  ∃ root : ∀ D : FieldData, D.Fq → D.Fq2,
    (∀ (D : FieldData) (t : D.Fq),
      root D t ^ 2 - root D t + algebraMap D.Fq D.Fq2 t = 0) ∧
    UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D (t : D.Fq) => D.tagCode (.inl t))
      (fun D => appendCode (fun t : D.Fq => D.tagCode (.inl t)) (fq2Code D))
      (fun D => permMat fun t : D.Fq => (t, root D t)) :=
  QR.quadraticRoot_uniform_proof
