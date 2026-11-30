-- Prove2me | solution 1 for GL2QFT.Circuits.excOffer_seedLayout
-- status  : ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-11-30T04:52:45.980393+00:00
-- url     : https://prove2.me/submissions/eea7d9f9-c668-48c4-a5c8-d05bcc98baa9

import Definitions.hex_91.hex_8a.Def_GL2QFT_Circuits_ExceptionalCoins
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Theorems.hex_05.hex_4a.Thm_GL2QFT_Circuits_fieldWidths_poly
import Theorems.hex_0b.hex_5c.Thm_GL2QFT_Circuits_uniformlyImplementsOn_frame
import Theorems.hex_24.hex_30.Thm_GL2QFT_Circuits_uniformlyImplementsOn_branch
import Theorems.hex_40.hex_42.Thm_GL2QFT_Circuits_uniformlyImplementsOn_restrict
import Theorems.hex_dd.hex_12.Thm_GL2QFT_Circuits_uniformlyImplementsOn_eq
import Theorems.hex_40.hex_8f.Thm_GL2QFT_Circuits_uniformlyImplementsOn_adjoint
import Theorems.hex_db.hex_0e.Thm_GL2QFT_Circuits_uniformlyImplementsOn_seq

/-! An explicit Clifford+T prefix preparation and uniform coherent multiplexer.
The elementary controlled-H and Toffoli constructions and binary circuit printers
reuse the mission's verified uniformlyImplementsOn_controlled, rfixSort_uniform,
and zeroWordPhase_uniform proofs (Apache-2.0). -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open scoped BigOperators Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace SortToolbox.Engine

lemma ket_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (x y : ι) :
    (ket x).ofLp y = if y = x then 1 else 0 := by
  simp [ket, PiLp.single_apply]

lemma norm_ket {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι) : ‖ket x‖ = 1 := by
  simp [ket]

lemma act_one {ι : Type*} [Fintype ι] (ψ : EuclideanSpace ℂ ι) :
    act (1 : Matrix ι ι ℂ) ψ = ψ := by
  apply WithLp.ofLp_injective
  funext y
  simp [act]

lemma act_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    act (A * B) ψ = act A (act B ψ) := by
  apply WithLp.ofLp_injective
  funext y
  simp [act, Matrix.mulVec_mulVec]

lemma act_add {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (u v : EuclideanSpace ℂ ι) :
    act A (u + v) = act A u + act A v := by
  apply WithLp.ofLp_injective
  funext y
  simp [act, Matrix.mulVec_add]

lemma act_smul {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (c : ℂ) (u : EuclideanSpace ℂ ι) :
    act A (c • u) = c • act A u := by
  apply WithLp.ofLp_injective
  funext y
  simp [act, Matrix.mulVec_smul]

lemma act_sum {ι κ : Type*} [Fintype ι] (s : Finset κ) (A : Matrix ι ι ℂ)
    (f : κ → EuclideanSpace ℂ ι) :
    act A (∑ k ∈ s, f k) = ∑ k ∈ s, act A (f k) := by
  induction s using Finset.induction_on with
  | empty =>
      apply WithLp.ofLp_injective
      funext y
      simp [act]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, act_add, ih, Finset.sum_insert ha]

lemma act_ket {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (x : ι) :
    act A (ket x) = ∑ y : ι, A y x • ket y := by
  apply WithLp.ofLp_injective
  funext z
  simp [act, Matrix.mulVec, dotProduct, ket_apply]

lemma matrix_eq_of_act_ket {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ)
    (h : ∀ x : ι, act A (ket x) = act B (ket x)) : A = B := by
  ext y x
  have hx := congrArg (fun v : EuclideanSpace ℂ ι => v.ofLp y) (h x)
  simpa [act, Matrix.mulVec, dotProduct, ket_apply] using hx

lemma act_permMat {X : Type} [Fintype X] [DecidableEq X] (f : X → X) (x : X) :
    act (permMat f) (ket x) = ket (f x) := by
  rw [act_ket, Finset.sum_eq_single (f x)]
  · simp [permMat]
  · intro y _ hy
    simp [permMat, hy]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma circUnitary_nil {n : ℕ} : circUnitary ([] : List (Instr n)) = 1 := by
  simp [circUnitary, Circuit.unitary]

lemma circUnitary_cons {n : ℕ} (g : Instr n) (c : List (Instr n)) :
    circUnitary (g :: c) = circUnitary c * embedOp (instrApp g).gate.mat (instrApp g).wires := by
  simp [circUnitary, Circuit.unitary]

lemma circUnitary_append {n : ℕ} (c₁ c₂ : List (Instr n)) :
    circUnitary (c₁ ++ c₂) = circUnitary c₂ * circUnitary c₁ := by
  induction c₁ with
  | nil => simp [circUnitary_nil]
  | cons g gs ih =>
      rw [List.cons_append, circUnitary_cons, ih, circUnitary_cons, mul_assoc]

lemma embedOp_one {k n : ℕ} (w : Fin k ↪ Fin n) :
    embedOp (1 : Matrix (Qubits k) (Qubits k) ℂ) w = 1 := by
  ext y z
  by_cases hyz : y = z
  · subst hyz
    simp only [embedOp, Matrix.of_apply, Matrix.one_apply, ↓reduceIte, implies_true]
  · by_cases ha : ∀ a ∉ Set.range w, y a = z a
    · have hweq : y ∘ w ≠ z ∘ w := by
        intro h
        apply hyz
        funext a
        by_cases hmem : a ∈ Set.range w
        · rcases hmem with ⟨i, rfl⟩
          exact congrFun h i
        · exact ha a hmem
      simp only [embedOp, Matrix.of_apply, Matrix.one_apply, hyz, ↓reduceIte, if_pos ha, if_neg hweq]
    · simp only [embedOp, Matrix.of_apply, Matrix.one_apply, hyz, ↓reduceIte, if_neg ha]

lemma embedOp_mul {k n : ℕ} (A B : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp (A * B) w = embedOp A w * embedOp B w := by
  ext y z
  by_cases hout : ∀ a ∉ Set.range w, y a = z a
  · simp only [embedOp, Matrix.of_apply, if_pos hout, Matrix.mul_apply]
    let lift : Qubits k → Qubits n := fun u a =>
      if h : ∃ i, w i = a then u (Classical.choose h) else y a
    have hlift_w : ∀ u : Qubits k, lift u ∘ w = u := by
      intro u
      funext i
      have h : ∃ j, w j = w i := ⟨i, rfl⟩
      simp only [Function.comp_apply, lift, dif_pos h]
      rw [w.injective (Classical.choose_spec h)]
    have hlift_out : ∀ u : Qubits k, ∀ a ∉ Set.range w, lift u a = y a := by
      intro u a ha
      have hnot : ¬ ∃ i, w i = a := fun ⟨i, hi⟩ => ha ⟨i, hi⟩
      simp only [lift, dif_neg hnot]
    have hsum_filt :
        ∑ q : Qubits n,
            (if ∀ a ∉ Set.range w, y a = q a then A (y ∘ w) (q ∘ w) else 0) *
            (if ∀ a ∉ Set.range w, q a = z a then B (q ∘ w) (z ∘ w) else 0) =
          ∑ q ∈ Finset.univ.filter (fun q : Qubits n => ∀ a ∉ Set.range w, q a = y a),
            A (y ∘ w) (q ∘ w) * B (q ∘ w) (z ∘ w) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq : ∀ a ∉ Set.range w, q a = y a
      · have hyq : ∀ a ∉ Set.range w, y a = q a := fun a ha => (hq a ha).symm
        have hqz : ∀ a ∉ Set.range w, q a = z a := fun a ha => (hq a ha).trans (hout a ha)
        simp only [if_pos hq, if_pos hyq, if_pos hqz]
      · have hyq : ¬ (∀ a ∉ Set.range w, y a = q a) := fun h => hq fun a ha => (h a ha).symm
        simp only [if_neg hq, if_neg hyq, zero_mul]
    rw [hsum_filt]
    change ∑ u : Qubits k, A (y ∘ w) u * B u (z ∘ w) = _
    refine Finset.sum_bij (fun u _ => lift u)
      (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlift_out u⟩)
      (fun u₁ _ u₂ _ h => by
        have := congrArg (fun x => x ∘ w) h
        simpa [hlift_w] using this)
      (fun q hq => by
        refine ⟨q ∘ w, Finset.mem_univ _, ?_⟩
        funext a
        have hmem : ∀ a ∉ Set.range w, q a = y a := (Finset.mem_filter.mp hq).2
        by_cases ha : ∃ i, w i = a
        · rcases ha with ⟨i, hi⟩
          have hchoose : Classical.choose (⟨i, hi⟩ : ∃ j, w j = a) = i := by
            apply w.injective
            rw [Classical.choose_spec (⟨i, hi⟩ : ∃ j, w j = a), hi]
          simp only [lift, dif_pos (⟨i, hi⟩ : ∃ j, w j = a), hchoose, Function.comp_apply, hi]
        · have hnot : a ∉ Set.range w := fun ⟨i, hi⟩ => ha ⟨i, hi⟩
          simp only [lift, dif_neg ha, hmem a hnot])
      (fun u _ => by simp only [hlift_w])
  · simp only [embedOp, Matrix.of_apply, if_neg hout, Matrix.mul_apply]
    symm
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases h1 : ∀ a ∉ Set.range w, y a = q a
    · have h2 : ¬ (∀ a ∉ Set.range w, q a = z a) :=
        fun h => hout fun a ha => (h1 a ha).trans (h a ha)
      simp only [if_pos h1, if_neg h2, mul_zero]
    · simp only [if_neg h1, zero_mul]

def mat1 (M : Matrix Bool Bool ℂ) : Matrix (Qubits 1) (Qubits 1) ℂ :=
  M.submatrix (fun b => b 0) (fun b => b 0)

def mat2 (M : Matrix (Bool × Bool) (Bool × Bool) ℂ) : Matrix (Qubits 2) (Qubits 2) ℂ :=
  M.submatrix (fun b => (b 0, b 1)) (fun b => (b 0, b 1))

lemma mat1_conjTranspose (M : Matrix Bool Bool ℂ) :
    (mat1 M).conjTranspose = mat1 M.conjTranspose := rfl

lemma mat1_mul (A B : Matrix Bool Bool ℂ) :
    mat1 (A * B) = mat1 A * mat1 B := by
  let q1E : Qubits 1 ≃ Bool :=
    { toFun := fun q => q 0
      invFun := fun b _ => b
      left_inv := fun q => by funext i; fin_cases i; rfl
      right_inv := fun _ => rfl }
  ext y z
  simp only [mat1, Matrix.submatrix_apply, Matrix.mul_apply]
  exact Fintype.sum_equiv q1E.symm _ _ fun _ => rfl

lemma mat1_one : mat1 (1 : Matrix Bool Bool ℂ) = 1 := by
  ext y z
  have hiff : y 0 = z 0 ↔ y = z := by
    constructor
    · intro h; funext i; fin_cases i; exact h
    · intro h; subst h; rfl
  simp [mat1, Matrix.one_apply, hiff]

lemma mat2_conjTranspose (M : Matrix (Bool × Bool) (Bool × Bool) ℂ) :
    (mat2 M).conjTranspose = mat2 M.conjTranspose := rfl

lemma mat2_mul (A B : Matrix (Bool × Bool) (Bool × Bool) ℂ) :
    mat2 (A * B) = mat2 A * mat2 B := by
  let q2E : Qubits 2 ≃ Bool × Bool :=
    { toFun := fun q => (q 0, q 1)
      invFun := fun p i => if i = 0 then p.1 else p.2
      left_inv := fun q => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  ext y z
  simp only [mat2, Matrix.submatrix_apply, Matrix.mul_apply]
  exact Fintype.sum_equiv q2E.symm _ _ fun _ => rfl

lemma mat2_one : mat2 (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) = 1 := by
  ext y z
  have hiff : (y 0, y 1) = (z 0, z 1) ↔ y = z := by
    constructor
    · intro h
      have h0 : y 0 = z 0 := congrArg Prod.fst h
      have h1 : y 1 = z 1 := congrArg Prod.snd h
      funext i; fin_cases i <;> assumption
    · intro h; subst h; rfl
  simp [mat2, Matrix.one_apply, hiff]

lemma embedOp_embedOp {k m n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ)
    (w : Fin k ↪ Fin m) (e : Fin m ↪ Fin n) :
    embedOp (embedOp M w) e = embedOp M (w.trans e) := by
  ext y z
  by_cases h1 : ∀ a ∉ Set.range (w.trans e), y a = z a
  · have he : ∀ a ∉ Set.range e, y a = z a := by
      intro a ha
      exact h1 a fun ⟨i, hi⟩ => ha ⟨w i, hi⟩
    have hw : ∀ b ∉ Set.range w, (y ∘ e) b = (z ∘ e) b := by
      intro b hb
      exact h1 (e b) fun ⟨i, hi⟩ => hb ⟨i, e.injective hi⟩
    simp only [embedOp, Matrix.of_apply, if_pos h1, if_pos he, if_pos hw]
    rfl
  · by_cases he : ∀ a ∉ Set.range e, y a = z a
    · have hw : ¬ (∀ b ∉ Set.range w, (y ∘ e) b = (z ∘ e) b) := by
        intro hw
        apply h1
        intro a ha
        by_cases hae : a ∈ Set.range e
        · rcases hae with ⟨b, rfl⟩
          exact hw b fun ⟨i, hi⟩ => ha ⟨i, by simp [hi]⟩
        · exact he a hae
      simp only [embedOp, Matrix.of_apply, if_neg h1, if_pos he, if_neg hw]
    · simp only [embedOp, Matrix.of_apply, if_neg h1, if_neg he]

lemma instrApp_mapInstr {m n : ℕ} (e : Fin m ↪ Fin n) (g : Instr m) :
    embedOp (instrApp (mapInstr e g)).gate.mat (instrApp (mapInstr e g)).wires =
      embedOp (embedOp (instrApp g).gate.mat (instrApp g).wires) e := by
  cases g with
  | h i => rw [embedOp_embedOp]; rfl
  | s i => rw [embedOp_embedOp]; rfl
  | t i => rw [embedOp_embedOp]; rfl
  | x i => rw [embedOp_embedOp]; rfl
  | cnot i j hij =>
      rw [embedOp_embedOp]
      have hw : wire2 (e i) (e j) (fun h => hij (e.injective h)) = (wire2 i j hij).trans e := by
        ext a; fin_cases a <;> rfl
      dsimp only [mapInstr, instrApp]
      congr 1

lemma circUnitary_mapCirc {m n : ℕ} (e : Fin m ↪ Fin n) (c : List (Instr m)) :
    circUnitary (mapCirc e c) = embedOp (circUnitary c) e := by
  induction c with
  | nil => simp [mapCirc, circUnitary_nil, embedOp_one]
  | cons g gs ih =>
      simp only [mapCirc, List.map_cons]
      rw [circUnitary_cons]
      change circUnitary (mapCirc e gs) * _ = _
      rw [ih, instrApp_mapInstr, circUnitary_cons, ← embedOp_mul]

lemma euclid_sum_ofLp {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset κ) (f : κ → EuclideanSpace ℂ ι) (y : ι) :
    (∑ k ∈ s, f k).ofLp y = ∑ k ∈ s, (f k).ofLp y := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
/-! ### Part 2a: Elementary Gate Actions, Toffoli (`ccx3`) -/

lemma act_embed1_ket {n : ℕ} (M : Matrix Bool Bool ℂ) (i : Fin n) (q : Qubits n) :
    act (embedOp (mat1 M) (wire1 i)) (ket q) =
      (M false (q i)) • ket (Function.update q i false) +
      (M true (q i)) • ket (Function.update q i true) := by
  rw [act_ket]
  let s : Finset (Qubits n) := {Function.update q i false, Function.update q i true}
  have hne : Function.update q i false ≠ Function.update q i true := by
    intro h; have := congrFun h i; simp at this
  have hrest : ∀ y ∈ (Finset.univ : Finset (Qubits n)), y ∉ s →
      embedOp (mat1 M) (wire1 i) y q • ket y = 0 := by
    intro y _ hy
    have hy0 : y ≠ Function.update q i false := fun h => hy (by simp [s, h])
    have hy1 : y ≠ Function.update q i true := fun h => hy (by simp [s, h])
    have hnot : ¬ ∀ a ∉ Set.range (wire1 i), y a = q a := by
      intro ha
      cases hqi : y i
      · apply hy0; funext a; by_cases hai : a = i
        · subst hai; simp [hqi]
        · simp [hai, ha a (fun ⟨_, hk⟩ => hai hk.symm)]
      · apply hy1; funext a; by_cases hai : a = i
        · subst hai; simp [hqi]
        · simp [hai, ha a (fun ⟨_, hk⟩ => hai hk.symm)]
    simp only [embedOp, Matrix.of_apply, if_neg hnot, zero_smul]
  rw [← Finset.sum_subset (Finset.subset_univ s) hrest, Finset.sum_pair hne]
  have hout0 : ∀ a ∉ Set.range (wire1 i), Function.update q i false a = q a := by
    intro a ha; have hai : a ≠ i := fun h => ha ⟨0, h.symm⟩; simp [hai]
  have hout1 : ∀ a ∉ Set.range (wire1 i), Function.update q i true a = q a := by
    intro a ha; have hai : a ≠ i := fun h => ha ⟨0, h.symm⟩; simp [hai]
  have hw0 : (wire1 i) 0 = i := rfl
  simp only [embedOp, Matrix.of_apply]
  rw [if_pos hout0, if_pos hout1]
  simp only [mat1, Matrix.submatrix_apply, Function.comp_apply, hw0, Function.update_self]

lemma act_h_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary [.h i]) (ket q) =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) •
        (ket (Function.update q i false) + (if q i then (-1 : ℂ) else 1) • ket (Function.update q i true)) := by
  rw [circUnitary_cons, circUnitary_nil, one_mul]
  change act (embedOp (mat1 hadamard) (wire1 i)) (ket q) = _
  rw [act_embed1_ket]
  cases hqi : q i <;> simp [hadamard, smul_add]

lemma act_s_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary [.s i]) (ket q) = (if q i then Complex.I else 1) • ket q := by
  rw [circUnitary_cons, circUnitary_nil, one_mul]
  change act (embedOp (mat1 phaseS) (wire1 i)) (ket q) = _
  rw [act_embed1_ket]
  cases hqi : q i
  · have hupd : Function.update q i false = q := by
      funext a; by_cases hai : a = i <;> simp [hai, hqi]
    simp [phaseS, hupd]
  · have hupd : Function.update q i true = q := by
      funext a; by_cases hai : a = i <;> simp [hai, hqi]
    simp [phaseS, hupd]

lemma act_t_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary [.t i]) (ket q) =
      (if q i then Complex.exp (Complex.I * Real.pi / 4) else 1) • ket q := by
  rw [circUnitary_cons, circUnitary_nil, one_mul]
  change act (embedOp (mat1 gateT) (wire1 i)) (ket q) = _
  rw [act_embed1_ket]
  cases hqi : q i
  · have hupd : Function.update q i false = q := by
      funext a; by_cases hai : a = i <;> simp [hai, hqi]
    simp [gateT, hupd]
  · have hupd : Function.update q i true = q := by
      funext a; by_cases hai : a = i <;> simp [hai, hqi]
    simp [gateT, hupd]

lemma act_x_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary [.x i]) (ket q) = ket (Function.update q i (!q i)) := by
  rw [circUnitary_cons, circUnitary_nil, one_mul]
  change act (embedOp (mat1 pauliX) (wire1 i)) (ket q) = _
  rw [act_embed1_ket]
  cases hqi : q i <;> simp [pauliX]

lemma act_cnot_ket {n : ℕ} (i j : Fin n) (hij : i ≠ j) (q : Qubits n) :
    act (circUnitary [.cnot i j hij]) (ket q) = ket (Function.update q j (xor (q j) (q i))) := by
  let q' := Function.update q j (xor (q j) (q i))
  rw [circUnitary_cons, circUnitary_nil, one_mul]
  change act (embedOp (mat2 cnot) (wire2 i j hij)) (ket q) = ket q'
  rw [act_ket, Finset.sum_eq_single q']
  · have hout : ∀ a ∉ Set.range (wire2 i j hij), q' a = q a := by
      intro a ha
      have hw1 : (wire2 i j hij) 1 = j := rfl
      have haj : a ≠ j := fun h => ha ⟨1, by rw [hw1, h]⟩
      simp [q', haj]
    have hqi : q' i = q i := by simp [q', hij]
    have hqj : q' j = xor (q j) (q i) := by simp [q']
    have hw0 : (wire2 i j hij) 0 = i := rfl
    have hw1 : (wire2 i j hij) 1 = j := rfl
    simp only [embedOp, Matrix.of_apply]
    rw [if_pos hout]
    simp only [mat2, Matrix.submatrix_apply, Function.comp_apply, hw0, hw1, hqi, hqj, cnot,
      Matrix.of_apply, true_and, ↓reduceIte, one_smul]
  · intro y _ hy
    by_cases ha : ∀ a ∉ Set.range (wire2 i j hij), y a = q a
    · have hnot : ¬ (y i = q i ∧ y j = xor (q j) (q i)) := by
        rintro ⟨hyi, hyj⟩
        apply hy
        funext a
        by_cases hai : a = i
        · subst hai; simp [q', hij, hyi]
        · by_cases haj : a = j
          · subst haj; simp [q', hyj]
          · have : a ∉ Set.range (wire2 i j hij) := by
              rintro ⟨b, hb⟩; fin_cases b
              · exact hai hb.symm
              · exact haj hb.symm
            simp [q', haj, ha a this]
      have hw0 : (wire2 i j hij) 0 = i := rfl
      have hw1 : (wire2 i j hij) 1 = j := rfl
      simp only [embedOp, Matrix.of_apply]
      rw [if_pos ha]
      simp only [mat2, Matrix.submatrix_apply, Function.comp_apply, hw0, hw1, cnot,
        Matrix.of_apply, if_neg hnot, zero_smul]
    · simp only [embedOp, Matrix.of_apply, if_neg ha, zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h

def swapInstr {n : ℕ} (i j : Fin n) (hij : i ≠ j) : List (Instr n) :=
  [.cnot i j hij, .cnot j i hij.symm, .cnot i j hij]

private lemma circUnitary_cons_single {n : ℕ} (g : Instr n) (gs : List (Instr n)) :
    circUnitary (g :: gs) = circUnitary gs * circUnitary [g] := by
  rw [circUnitary_cons]
  congr 1
  rw [circUnitary_cons, circUnitary_nil, one_mul]

lemma act_swapInstr_ket {n : ℕ} (i j : Fin n) (hij : i ≠ j) (q : Qubits n) :
    act (circUnitary (swapInstr i j hij)) (ket q) =
      ket (Function.update (Function.update q i (q j)) j (q i)) := by
  have hs : swapInstr i j hij = .cnot i j hij :: .cnot j i hij.symm :: [.cnot i j hij] := rfl
  rw [hs, circUnitary_cons_single, circUnitary_cons_single, act_mul, act_mul,
    act_cnot_ket, act_cnot_ket, act_cnot_ket]
  congr 1
  funext a
  by_cases hai : a = i
  · subst hai
    cases hqa : q a <;> cases hqj : q j <;> simp [hqa, hij, hij.symm]
  · by_cases haj : a = j
    · subst haj
      cases hqi : q i <;> cases hqa : q a <;> simp [hqi, hij, hij.symm]
    · simp [hai, haj]

def tdg {n : ℕ} (i : Fin n) : List (Instr n) := [.s i, .s i, .s i, .t i]

lemma act_tdg_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary (tdg i)) (ket q) =
      (if q i then (-Complex.I) * Complex.exp (Complex.I * Real.pi / 4) else 1) • ket q := by
  let s1 : List (Instr n) := [.s i]
  let t1 : List (Instr n) := [.t i]
  have h : tdg i = s1 ++ s1 ++ s1 ++ t1 := rfl
  rw [h]; simp only [circUnitary_append, act_mul, s1, t1, act_s_ket, act_t_ket, act_smul, smul_smul]
  cases q i
  · simp
  · simp only [↓reduceIte]; congr 1
    calc Complex.I * Complex.I * Complex.I * Complex.exp (Complex.I * ↑Real.pi / 4)
        = (Complex.I * Complex.I) * Complex.I * Complex.exp (Complex.I * ↑Real.pi / 4) := by ring
      _ = (-1) * Complex.I * Complex.exp (Complex.I * ↑Real.pi / 4) := by rw [Complex.I_mul_I]
      _ = -Complex.I * Complex.exp (Complex.I * ↑Real.pi / 4) := by ring

lemma omega_sq :
    Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4) = Complex.I := by
  rw [← Complex.exp_add]
  have harg : Complex.I * Real.pi / 4 + Complex.I * Real.pi / 4 = (Real.pi / 2 : ℂ) * Complex.I := by ring
  rw [harg, Complex.exp_pi_div_two_mul_I]

lemma sqrt2_inv_sq : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
  have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  simpa using congrArg ((↑) : ℝ → ℂ) hr

def q3 (a b c : Bool) : Qubits 3 | 0 => a | 1 => b | 2 => c

@[simp] lemma q3_0 (a b c : Bool) : q3 a b c 0 = a := rfl
@[simp] lemma q3_1 (a b c : Bool) : q3 a b c 1 = b := rfl
@[simp] lemma q3_2 (a b c : Bool) : q3 a b c 2 = c := rfl

lemma q3_eq_iff (q : Qubits 3) : q = q3 (q 0) (q 1) (q 2) := by
  funext i; fin_cases i <;> rfl

lemma update_q3_1 (a b c b' : Bool) : Function.update (q3 a b c) 1 b' = q3 a b' c := by
  funext i; fin_cases i <;> rfl

lemma update_q3_2 (a b c c' : Bool) : Function.update (q3 a b c) 2 c' = q3 a b c' := by
  funext i; fin_cases i <;> rfl

def ket3 (a b : Bool) (α β : ℂ) : EuclideanSpace ℂ (Qubits 3) :=
  α • ket (q3 a b false) + β • ket (q3 a b true)

lemma ket3_h2 (a b : Bool) (α β : ℂ) :
    act (circUnitary [.h 2]) (ket3 a b α β) =
      ket3 a b (((Real.sqrt 2)⁻¹ : ℂ) * (α + β)) (((Real.sqrt 2)⁻¹ : ℂ) * (α - β)) := by
  simp only [ket3, act_add, act_smul, act_h_ket, q3_2, update_q3_2, Bool.false_eq_true, ↓reduceIte,
    one_smul]
  ext y; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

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

lemma act_ccx3Mid_ket (a b c : Bool) :
    act (circUnitary ccx3Mid) (ket (q3 a b c)) =
      (if a && b then -Complex.I else 1) • ket (q3 a b (xor c (a && b))) := by
  set s : ℂ := ((Real.sqrt 2)⁻¹ : ℂ)
  have hs2 : s * s = (2 : ℂ)⁻¹ := sqrt2_inv_sq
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
  have hω2 : ∀ z : ℂ, Complex.exp (Complex.I * Real.pi / 4) * (Complex.exp (Complex.I * Real.pi / 4) * z) = Complex.I * z := by
    intro z
    calc Complex.exp (Complex.I * Real.pi / 4) * (Complex.exp (Complex.I * Real.pi / 4) * z)
        = (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4)) * z := by ring
      _ = Complex.I * z := by rw [omega_sq]
  have hω'2 : ∀ z : ℂ, (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * z) = -Complex.I * z := by
    intro z
    calc (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * z)
        = ((Complex.I * Complex.I) * (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4))) * z := by ring
      _ = ((-1) * Complex.I) * z := by rw [Complex.I_mul_I, omega_sq]
      _ = -Complex.I * z := by ring
  let gh2 : List (Instr 3) := [.h 2]
  let gc12 : List (Instr 3) := [.cnot 1 2 (by decide)]
  let gc02 : List (Instr 3) := [.cnot 0 2 (by decide)]
  let gt2 : List (Instr 3) := [.t 2]
  have hsplit : ccx3Mid =
      gh2 ++ gc12 ++ tdg 2 ++ gc02 ++
      gt2 ++ gc12 ++ tdg 2 ++ gc02 ++
      gt2 ++ gh2 := by
    simp [ccx3Mid, gh2, gc12, gc02, gt2, List.append_assoc]
  set α₀ : ℂ := if c then 0 else 1
  set β₀ : ℂ := if c then 1 else 0
  have hket : ket (q3 a b c) = ket3 a b α₀ β₀ := by cases c <;> simp [ket3, α₀, β₀]
  rw [hsplit, hket]; simp only [circUnitary_append, act_mul]
  change act (circUnitary [.h 2]) (act (circUnitary [.t 2]) (act (circUnitary [.cnot 0 2 (by decide)])
    (act (circUnitary (tdg 2)) (act (circUnitary [.cnot 1 2 (by decide)]) (act (circUnitary [.t 2])
      (act (circUnitary [.cnot 0 2 (by decide)]) (act (circUnitary (tdg 2))
        (act (circUnitary [.cnot 1 2 (by decide)]) (act (circUnitary [.h 2])
          (ket3 a b α₀ β₀)))))))))) = _
  rw [ket3_h2, ket3_cnot12]
  have h12 : ∀ u v : ℂ, s * (s * (u + v) + s * (u - v)) = u ∧ s * (s * (u + v) - s * (u - v)) = v := by
    intro u v; constructor
    · calc s * (s * (u + v) + s * (u - v)) = (s * s) * (2 * u) := by ring
        _ = (2 : ℂ)⁻¹ * (2 * u) := by rw [hs2]
        _ = u := by ring
    · calc s * (s * (u + v) - s * (u - v)) = (s * s) * (2 * v) := by ring
        _ = (2 : ℂ)⁻¹ * (2 * v) := by rw [hs2]
        _ = v := by ring
  cases b
  · rw [if_neg Bool.false_ne_true, ket3_tdg2, ket3_cnot02]
    cases a
    · rw [if_neg Bool.false_ne_true, ket3_t2, hωω', ket3_cnot12, if_neg Bool.false_ne_true,
        ket3_tdg2, ket3_cnot02, if_neg Bool.false_ne_true, ket3_t2, hωω', ket3_h2]
      change ket3 false false _ _ = _
      rw [(h12 α₀ β₀).1, (h12 α₀ β₀).2, ← hket]; simp
    · rw [if_pos rfl, ket3_t2, ket3_cnot12, if_neg Bool.false_ne_true,
        ket3_tdg2, hω'ω, ket3_cnot02, if_pos rfl, ket3_t2, hωω', ket3_h2]
      change ket3 true false _ _ = _
      rw [(h12 α₀ β₀).1, (h12 α₀ β₀).2, ← hket]; simp
  · rw [if_pos rfl, ket3_tdg2, ket3_cnot02]
    cases a
    · rw [if_neg Bool.false_ne_true, ket3_t2, hωω', ket3_cnot12, if_pos rfl,
        ket3_tdg2, ket3_cnot02, if_neg Bool.false_ne_true, ket3_t2, hωω', ket3_h2]
      change ket3 false true _ _ = _
      rw [(h12 α₀ β₀).1, (h12 α₀ β₀).2, ← hket]; simp
    · rw [if_pos rfl, ket3_t2, ket3_cnot12, if_pos rfl,
        ket3_tdg2, hω'2, ket3_cnot02, if_pos rfl, ket3_t2, hω2, ket3_h2]
      have hfin1 : s * (-Complex.I * (s * (α₀ + β₀)) + Complex.I * (s * (α₀ - β₀))) = -Complex.I * β₀ := by
        calc _ = -Complex.I * ((s * s) * (2 * β₀)) := by ring
          _ = -Complex.I * ((2 : ℂ)⁻¹ * (2 * β₀)) := by rw [hs2]
          _ = -Complex.I * β₀ := by ring
      have hfin2 : s * (-Complex.I * (s * (α₀ + β₀)) - Complex.I * (s * (α₀ - β₀))) = -Complex.I * α₀ := by
        calc _ = -Complex.I * ((s * s) * (2 * α₀)) := by ring
          _ = -Complex.I * ((2 : ℂ)⁻¹ * (2 * α₀)) := by rw [hs2]
          _ = -Complex.I * α₀ := by ring
      change ket3 true true _ _ = _
      rw [hfin1, hfin2]
      cases c <;> simp [α₀, β₀, ket3]

lemma act_ccx3_ket (q : Qubits 3) :
    act (circUnitary ccx3) (ket q) =
      ket (Function.update q 2 (xor (q 2) (q 0 && q 1))) := by
  have hq : q = q3 (q 0) (q 1) (q 2) := q3_eq_iff q
  rw [hq]
  set a := q 0; set b := q 1; set c := q 2
  let gt1 : List (Instr 3) := [.t 1]
  let gc01 : List (Instr 3) := [.cnot 0 1 (by decide)]
  let gt0 : List (Instr 3) := [.t 0]
  have hsplit : ccx3 =
      ccx3Mid ++ gt1 ++ gc01 ++ gt0 ++ tdg 1 ++ gc01 := by
    simp [ccx3, gt1, gc01, gt0, List.append_assoc]
  rw [hsplit]
  simp only [circUnitary_append, act_mul, act_ccx3Mid_ket, act_smul, act_t_ket, act_cnot_ket,
    act_tdg_ket, update_q3_1, q3_0, q3_1, q3_2, gt1, gc01, gt0]
  have hup : Function.update (q3 a b c) 2 (xor c (a && b)) = q3 a b (xor c (a && b)) :=
    update_q3_2 a b c _
  rw [hup]
  cases a <;> cases b <;> simp [q3, update_q3_1]
  · rw [smul_smul, ← neg_smul, show -(Complex.exp (Complex.I * Real.pi / 4) * (Complex.I * Complex.exp (Complex.I * Real.pi / 4))) = 1 by
      calc -(Complex.exp (Complex.I * Real.pi / 4) * (Complex.I * Complex.exp (Complex.I * Real.pi / 4)))
          = -(Complex.I * (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4))) := by ring
        _ = -(Complex.I * Complex.I) := by rw [omega_sq]
        _ = 1 := by simp [Complex.I_mul_I], one_smul]
  · rw [smul_smul, ← neg_smul, show -(Complex.exp (Complex.I * Real.pi / 4) * (Complex.I * Complex.exp (Complex.I * Real.pi / 4))) = 1 by
      calc -(Complex.exp (Complex.I * Real.pi / 4) * (Complex.I * Complex.exp (Complex.I * Real.pi / 4)))
          = -(Complex.I * (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4))) := by ring
        _ = -(Complex.I * Complex.I) := by rw [omega_sq]
        _ = 1 := by simp [Complex.I_mul_I], one_smul]
  · rw [smul_smul, smul_smul, ← neg_smul, show -(Complex.I * Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4)) = 1 by
      rw [mul_assoc, omega_sq]; simp [Complex.I_mul_I], one_smul]


/-! ### Part 2b: `RGate`, `BState`, `evalRaw`, `compileRaw`, and Circuit Equivalence -/

def wire3 {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : Fin 3 ↪ Fin n :=
  ⟨![i, j, k], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩

lemma act_ccx_wire3_ket {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (q : Qubits n) :
    act (circUnitary (mapCirc (wire3 i j k hij hik hjk) ccx3)) (ket q) =
      ket (Function.update q k (xor (q k) (q i && q j))) := by
  let e := wire3 i j k hij hik hjk
  let q' := Function.update q k (xor (q k) (q i && q j))
  rw [circUnitary_mapCirc, act_ket, Finset.sum_eq_single q']
  · have hout : ∀ a ∉ Set.range e, q' a = q a := by
      intro a ha
      have hw2 : e 2 = k := rfl
      have hak : a ≠ k := fun h => ha ⟨2, by rw [hw2, h]⟩
      simp [q', hak]
    have hcomp : ∀ u : Fin 3, q' (e u) = Function.update (q ∘ e) 2 (xor ((q ∘ e) 2) ((q ∘ e) 0 && (q ∘ e) 1)) u := by
      intro u
      have hw0 : e 0 = i := rfl
      have hw1 : e 1 = j := rfl
      have hw2 : e 2 = k := rfl
      fin_cases u
      · simp [q', hw0, hik]
      · simp [q', hw1, hjk]
      · simp [q', hw0, hw1, hw2]
    have hqe : q' ∘ e = Function.update (q ∘ e) 2 (xor ((q ∘ e) 2) ((q ∘ e) 0 && (q ∘ e) 1)) :=
      funext hcomp
    have hmat : (circUnitary ccx3) (q' ∘ e) (q ∘ e) = 1 := by
      have hx := congrArg (fun v : EuclideanSpace ℂ (Qubits 3) => v.ofLp (q' ∘ e)) (act_ccx3_ket (q ∘ e))
      rw [act_ket, euclid_sum_ofLp, ← hqe] at hx
      rw [Finset.sum_eq_single (q' ∘ e)] at hx
      · simp only [PiLp.smul_apply, smul_eq_mul, ket_apply, ↓reduceIte, mul_one] at hx
        exact hx
      · intro b _ hb
        simp [ket_apply, if_neg hb.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp only [embedOp, Matrix.of_apply]
    rw [if_pos hout, hmat, one_smul]
  · intro y _ hy
    by_cases ha : ∀ a ∉ Set.range e, y a = q a
    · have hne : y ∘ e ≠ Function.update (q ∘ e) 2 (xor ((q ∘ e) 2) ((q ∘ e) 0 && (q ∘ e) 1)) := by
        intro h
        apply hy
        funext a
        by_cases hai : a = i
        · have := congrFun h 0
          have hw0 : e 0 = i := rfl
          rw [hai]
          simpa [Function.comp_apply, hw0, q', hik] using this
        · by_cases haj : a = j
          · have := congrFun h 1
            have hw1 : e 1 = j := rfl
            rw [haj]
            simpa [Function.comp_apply, hw1, q', hjk] using this
          · by_cases hak : a = k
            · have := congrFun h 2
              have hw0 : e 0 = i := rfl
              have hw1 : e 1 = j := rfl
              have hw2 : e 2 = k := rfl
              rw [hak]
              simpa [Function.comp_apply, hw0, hw1, hw2, q'] using this
            · have hae : a ∉ Set.range e := by
                rintro ⟨u, hu⟩; fin_cases u
                · exact hai hu.symm
                · exact haj hu.symm
                · exact hak hu.symm
              simp [q', hak, ha a hae]
      have hmat0 : (circUnitary ccx3) (y ∘ e) (q ∘ e) = 0 := by
        have hx := congrArg (fun v : EuclideanSpace ℂ (Qubits 3) => v.ofLp (y ∘ e)) (act_ccx3_ket (q ∘ e))
        rw [act_ket, euclid_sum_ofLp] at hx
        rw [Finset.sum_eq_single (y ∘ e)] at hx
        · simp only [PiLp.smul_apply, smul_eq_mul, ket_apply, if_neg hne, ↓reduceIte, mul_one] at hx
          exact hx
        · intro b _ hb
          simp [ket_apply, if_neg hb.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp only [embedOp, Matrix.of_apply]
      rw [if_pos ha, hmat0, zero_smul]
    · simp only [embedOp, Matrix.of_apply]
      rw [if_neg ha, zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h

abbrev RGate := ℕ × ℕ × ℕ × ℕ
abbrev BState := ℕ × List RGate

def rgX (i : ℕ) : RGate := (0, i, 0, 0)
def rgCnot (i j : ℕ) : RGate := (1, i, j, 0)
def rgCcx (i j k : ℕ) : RGate := (2, i, j, k)

def RGate.eval (g : RGate) (σ : ℕ → Bool) : ℕ → Bool :=
  if g.1 = 0 then Function.update σ g.2.1 (!σ g.2.1)
  else if g.1 = 1 then Function.update σ g.2.2.1 (xor (σ g.2.2.1) (σ g.2.1))
  else if g.1 = 2 then Function.update σ g.2.2.2 (xor (σ g.2.2.2) (σ g.2.1 && σ g.2.2.1))
  else σ

def evalRaw (gs : List RGate) (σ : ℕ → Bool) : ℕ → Bool :=
  gs.foldl (fun s g => g.eval s) σ

def RGate.Valid (n s₀ : ℕ) (g : RGate) : Prop :=
  (g.1 = 0 ∧ s₀ ≤ g.2.1 ∧ g.2.1 < n) ∨
  (g.1 = 1 ∧ g.2.1 < n ∧ s₀ ≤ g.2.2.1 ∧ g.2.2.1 < n ∧ g.2.1 ≠ g.2.2.1) ∨
  (g.1 = 2 ∧ g.2.1 < n ∧ g.2.2.1 < n ∧ s₀ ≤ g.2.2.2 ∧ g.2.2.2 < n ∧
    g.2.1 ≠ g.2.2.1 ∧ g.2.1 ≠ g.2.2.2 ∧ g.2.2.1 ≠ g.2.2.2)

lemma RGate.Valid_mono {n n' s₀ s₀' : ℕ} {g : RGate} (hg : g.Valid n s₀)
    (hn : n ≤ n') (hs : s₀' ≤ s₀) : g.Valid n' s₀' := by
  rcases hg with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  · exact Or.inl ⟨h0, hs.trans h1, lt_of_lt_of_le h2 hn⟩
  · exact Or.inr (Or.inl ⟨h0, lt_of_lt_of_le h1 hn, hs.trans h2, lt_of_lt_of_le h3 hn, h4⟩)
  · exact Or.inr (Or.inr ⟨h0, lt_of_lt_of_le h1 hn, lt_of_lt_of_le h2 hn,
      hs.trans h3, lt_of_lt_of_le h4 hn, h5, h6, h7⟩)

lemma RGate.eval_involutive {n : ℕ} {g : RGate} (hg : g.Valid n 0) (σ : ℕ → Bool) :
    g.eval (g.eval σ) = σ := by
  rcases hg with ⟨h0, _, _⟩ | ⟨h0, _, _, _, hne⟩ | ⟨h0, _, _, _, _, _, h13, h23⟩
  · funext a; simp only [RGate.eval, if_pos h0]
    by_cases ha : a = g.2.1
    · subst ha; simp
    · simp [ha]
  · funext a; simp only [RGate.eval, show g.1 ≠ 0 by omega, ↓reduceIte, if_pos h0]
    by_cases ha : a = g.2.2.1
    · subst ha; simp [hne]
    · simp [ha]
  · funext a; simp only [RGate.eval, show g.1 ≠ 0 by omega, show g.1 ≠ 1 by omega, ↓reduceIte,
      if_pos h0]
    by_cases ha : a = g.2.2.2
    · subst ha; simp [h13, h23]
    · simp [ha]

lemma RGate.eval_lt {n s₀ : ℕ} {g : RGate} (hg : g.Valid n s₀) (σ : ℕ → Bool)
    {i : ℕ} (hi : i < s₀) : g.eval σ i = σ i := by
  rcases hg with ⟨h0, hlo, _⟩ | ⟨h0, _, hlo, _, _⟩ | ⟨h0, _, _, hlo, _, _, _, _⟩
  · simp [RGate.eval, h0, show i ≠ g.2.1 by omega]
  · simp [RGate.eval, show g.1 ≠ 0 by omega, h0, show i ≠ g.2.2.1 by omega]
  · simp [RGate.eval, show g.1 ≠ 0 by omega, show g.1 ≠ 1 by omega, h0, show i ≠ g.2.2.2 by omega]

lemma RGate.eval_ge {n s₀ : ℕ} {g : RGate} (hg : g.Valid n s₀) (σ : ℕ → Bool)
    {i : ℕ} (hi : n ≤ i) : g.eval σ i = σ i := by
  rcases hg with ⟨h0, _, hhi⟩ | ⟨h0, _, _, hhi, _⟩ | ⟨h0, _, _, _, hhi, _, _, _⟩
  · simp [RGate.eval, h0, show i ≠ g.2.1 by omega]
  · simp [RGate.eval, show g.1 ≠ 0 by omega, h0, show i ≠ g.2.2.1 by omega]
  · simp [RGate.eval, show g.1 ≠ 0 by omega, show g.1 ≠ 1 by omega, h0, show i ≠ g.2.2.2 by omega]

lemma RGate.eval_congr_lt {n s₀ : ℕ} {g : RGate} (hg : g.Valid n s₀) (σ₁ σ₂ : ℕ → Bool)
    (h : ∀ i, i < n → σ₁ i = σ₂ i) :
    ∀ i, i < n → g.eval σ₁ i = g.eval σ₂ i := by
  intro i hi
  rcases hg with ⟨h0, _, h1⟩ | ⟨h0, h1, _, h2, _⟩ | ⟨h0, h1, h2, _, h3, _, _, _⟩
  · simp only [RGate.eval, if_pos h0]
    by_cases hai : i = g.2.1
    · rw [hai]; simp [h g.2.1 h1]
    · simp [hai, h i hi]
  · simp only [RGate.eval, show g.1 ≠ 0 by omega, ↓reduceIte, if_pos h0]
    by_cases hai : i = g.2.2.1
    · rw [hai]; simp [h _ h1, h _ h2]
    · simp [hai, h i hi]
  · simp only [RGate.eval, show g.1 ≠ 0 by omega, show g.1 ≠ 1 by omega, ↓reduceIte, if_pos h0]
    by_cases hai : i = g.2.2.2
    · rw [hai]; simp [h _ h1, h _ h2, h _ h3]
    · simp [hai, h i hi]

lemma evalRaw_nil (σ : ℕ → Bool) : evalRaw [] σ = σ := rfl
lemma evalRaw_cons (g : RGate) (gs : List RGate) (σ : ℕ → Bool) :
    evalRaw (g :: gs) σ = evalRaw gs (g.eval σ) := rfl
lemma evalRaw_append (gs₁ gs₂ : List RGate) (σ : ℕ → Bool) :
    evalRaw (gs₁ ++ gs₂) σ = evalRaw gs₂ (evalRaw gs₁ σ) := by
  simp [evalRaw, List.foldl_append]

lemma evalRaw_reverse {n : ℕ} (gs : List RGate) (h : ∀ g ∈ gs, g.Valid n 0) (σ : ℕ → Bool) :
    evalRaw gs.reverse (evalRaw gs σ) = σ := by
  induction gs generalizing σ with
  | nil => rfl
  | cons g gs ih =>
      rw [List.reverse_cons, evalRaw_cons, evalRaw_append,
        ih (fun x hx => h x (List.mem_cons_of_mem g hx)), evalRaw_cons, evalRaw_nil,
        RGate.eval_involutive (h g List.mem_cons_self)]

lemma evalRaw_lt {n s₀ : ℕ} (gs : List RGate) (h : ∀ g ∈ gs, g.Valid n s₀) (σ : ℕ → Bool)
    {i : ℕ} (hi : i < s₀) : evalRaw gs σ i = σ i := by
  induction gs generalizing σ with
  | nil => rfl
  | cons g gs ih =>
      rw [evalRaw_cons, ih (fun x hx => h x (List.mem_cons_of_mem g hx)),
        RGate.eval_lt (h g List.mem_cons_self) σ hi]

lemma evalRaw_ge {n s₀ : ℕ} (gs : List RGate) (h : ∀ g ∈ gs, g.Valid n s₀) (σ : ℕ → Bool)
    {i : ℕ} (hi : n ≤ i) : evalRaw gs σ i = σ i := by
  induction gs generalizing σ with
  | nil => rfl
  | cons g gs ih =>
      rw [evalRaw_cons, ih (fun x hx => h x (List.mem_cons_of_mem g hx)),
        RGate.eval_ge (h g List.mem_cons_self) σ hi]

lemma evalRaw_congr_lt {n : ℕ} (gs : List RGate) (h : ∀ g ∈ gs, g.Valid n 0)
    (σ₁ σ₂ : ℕ → Bool) (hσ : ∀ i, i < n → σ₁ i = σ₂ i) :
    ∀ i, i < n → evalRaw gs σ₁ i = evalRaw gs σ₂ i := by
  induction gs generalizing σ₁ σ₂ with
  | nil => exact hσ
  | cons g gs ih =>
      rw [evalRaw_cons, evalRaw_cons]
      exact ih (fun x hx => h x (List.mem_cons_of_mem g hx)) _ _
        (RGate.eval_congr_lt (h g List.mem_cons_self) σ₁ σ₂ hσ)

def RGate.toInstr (n : ℕ) (g : RGate) : List (Instr n) :=
  if h0 : g.1 = 0 then
    if hi : g.2.1 < n then [.x ⟨g.2.1, hi⟩] else []
  else if h1 : g.1 = 1 then
    if hij : g.2.1 < n ∧ g.2.2.1 < n ∧ g.2.1 ≠ g.2.2.1 then
      [.cnot ⟨g.2.1, hij.1⟩ ⟨g.2.2.1, hij.2.1⟩ (fun h => hij.2.2 (congrArg Fin.val h))]
    else []
  else if h2 : g.1 = 2 then
    if hijk : g.2.1 < n ∧ g.2.2.1 < n ∧ g.2.2.2 < n ∧
        g.2.1 ≠ g.2.2.1 ∧ g.2.1 ≠ g.2.2.2 ∧ g.2.2.1 ≠ g.2.2.2 then
      mapCirc (wire3 ⟨g.2.1, hijk.1⟩ ⟨g.2.2.1, hijk.2.1⟩ ⟨g.2.2.2, hijk.2.2.1⟩
        (fun h => hijk.2.2.2.1 (congrArg Fin.val h))
        (fun h => hijk.2.2.2.2.1 (congrArg Fin.val h))
        (fun h => hijk.2.2.2.2.2 (congrArg Fin.val h))) ccx3
    else []
  else []

def compileRaw (n : ℕ) (gs : List RGate) : List (Instr n) :=
  gs.flatMap (RGate.toInstr n)

lemma compileRaw_append (n : ℕ) (gs₁ gs₂ : List RGate) :
    compileRaw n (gs₁ ++ gs₂) = compileRaw n gs₁ ++ compileRaw n gs₂ := by
  simp [compileRaw, List.flatMap_append]

lemma toInstr_length_le (n : ℕ) (g : RGate) : (RGate.toInstr n g).length ≤ ccx3.length := by
  unfold RGate.toInstr
  split_ifs <;> simp [ccx3, ccx3Mid, tdg, mapCirc]

lemma compileRaw_length_le (n : ℕ) (gs : List RGate) :
    (compileRaw n gs).length ≤ ccx3.length * gs.length := by
  induction gs with
  | nil => simp [compileRaw]
  | cons g gs ih =>
      simp only [compileRaw, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
      have h1 := toInstr_length_le n g
      rw [Nat.mul_succ]
      omega

def extendQ {n : ℕ} (q : Qubits n) (a : ℕ) : Bool :=
  if h : a < n then q ⟨a, h⟩ else false

def restrictQ (n : ℕ) (σ : ℕ → Bool) : Qubits n :=
  fun i => σ i.val

lemma restrictQ_update {n : ℕ} (q : Qubits n) (k : Fin n) (b : Bool) :
    restrictQ n (Function.update (extendQ q) k.val b) = Function.update q k b := by
  funext i
  by_cases hik : i = k
  · subst hik; simp [restrictQ]
  · have hne : i.val ≠ k.val := fun h => hik (Fin.ext h)
    simp [restrictQ, extendQ, i.isLt, hne, hik]

lemma act_toInstr_ket {n : ℕ} (g : RGate) (hg : g.Valid n 0) (q : Qubits n) :
    act (circUnitary (RGate.toInstr n g)) (ket q) = ket (restrictQ n (g.eval (extendQ q))) := by
  rcases hg with ⟨h0, _, hi⟩ | ⟨h0, h1, _, h2, hne⟩ | ⟨h0, h1, h2, _, h3, h12, h13, h23⟩
  · simp only [RGate.toInstr, dif_pos h0, dif_pos hi, act_x_ket, RGate.eval, if_pos h0]
    congr 1; symm
    have heq : extendQ q g.2.1 = q ⟨g.2.1, hi⟩ := by simp [extendQ, hi]
    rw [heq]
    exact restrictQ_update q ⟨g.2.1, hi⟩ (!q ⟨g.2.1, hi⟩)
  · have hne0 : g.1 ≠ 0 := by omega
    have hij : g.2.1 < n ∧ g.2.2.1 < n ∧ g.2.1 ≠ g.2.2.1 := ⟨h1, h2, hne⟩
    simp only [RGate.toInstr, dif_neg hne0, dif_pos h0, dif_pos hij, act_cnot_ket,
      RGate.eval, if_neg hne0, if_pos h0]
    congr 1; symm
    have heq1 : extendQ q g.2.1 = q ⟨g.2.1, h1⟩ := by simp [extendQ, h1]
    have heq2 : extendQ q g.2.2.1 = q ⟨g.2.2.1, h2⟩ := by simp [extendQ, h2]
    rw [heq1, heq2]
    exact restrictQ_update q ⟨g.2.2.1, h2⟩ (xor (q ⟨g.2.2.1, h2⟩) (q ⟨g.2.1, h1⟩))
  · have hne0 : g.1 ≠ 0 := by omega
    have hne1 : g.1 ≠ 1 := by omega
    have hijk : g.2.1 < n ∧ g.2.2.1 < n ∧ g.2.2.2 < n ∧
        g.2.1 ≠ g.2.2.1 ∧ g.2.1 ≠ g.2.2.2 ∧ g.2.2.1 ≠ g.2.2.2 := ⟨h1, h2, h3, h12, h13, h23⟩
    simp only [RGate.toInstr, dif_neg hne0, dif_neg hne1, dif_pos h0, dif_pos hijk,
      act_ccx_wire3_ket, RGate.eval, if_neg hne0, if_neg hne1, if_pos h0]
    congr 1; symm
    have heq1 : extendQ q g.2.1 = q ⟨g.2.1, h1⟩ := by simp [extendQ, h1]
    have heq2 : extendQ q g.2.2.1 = q ⟨g.2.2.1, h2⟩ := by simp [extendQ, h2]
    have heq3 : extendQ q g.2.2.2 = q ⟨g.2.2.2, h3⟩ := by simp [extendQ, h3]
    rw [heq1, heq2, heq3]
    exact restrictQ_update q ⟨g.2.2.2, h3⟩ (xor (q ⟨g.2.2.2, h3⟩) (q ⟨g.2.1, h1⟩ && q ⟨g.2.2.1, h2⟩))

lemma act_compileRaw_ket {n : ℕ} (gs : List RGate) (h : ∀ g ∈ gs, g.Valid n 0) (q : Qubits n) :
    act (circUnitary (compileRaw n gs)) (ket q) = ket (restrictQ n (evalRaw gs (extendQ q))) := by
  induction gs generalizing q with
  | nil =>
      have hact1 : act (circUnitary ([] : List (Instr n))) (ket q) = ket q := by
        rw [circUnitary_nil]; apply WithLp.ofLp_injective; funext y; simp [act]
      simp only [compileRaw, List.flatMap_nil, evalRaw_nil]
      rw [hact1]
      congr 1
      funext i; simp [restrictQ, extendQ, i.isLt]
  | cons g gs ih =>
      have hcomp : compileRaw n (g :: gs) = RGate.toInstr n g ++ compileRaw n gs := rfl
      rw [hcomp, circUnitary_append, act_mul, act_toInstr_ket g (h g List.mem_cons_self) q,
        ih (fun x hx => h x (List.mem_cons_of_mem g hx))]
      congr 1
      funext i
      simp only [restrictQ, evalRaw_cons]
      exact evalRaw_congr_lt gs (fun x hx => h x (List.mem_cons_of_mem g hx))
        (extendQ (restrictQ n (g.eval (extendQ q)))) (g.eval (extendQ q))
        (fun a ha => by simp [extendQ, ha, restrictQ]) i.val i.isLt

lemma circUnitary_compileRaw {n : ℕ} (gs : List RGate) (h : ∀ g ∈ gs, g.Valid n 0) :
    circUnitary (compileRaw n gs) = permMat (fun q : Qubits n => restrictQ n (evalRaw gs (extendQ q))) := by
  apply matrix_eq_of_act_ket
  intro q
  rw [act_compileRaw_ket gs h q, act_permMat]

/-! ### Part 3a: `bitsVal`, `BInv`, and Reversible Logic/Arithmetic Primitives -/

def bitsVal (σ : ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | w :: ws => (if σ w then 1 else 0) + 2 * bitsVal σ ws

lemma bitsVal_nil (σ : ℕ → Bool) : bitsVal σ [] = 0 := rfl

lemma bitsVal_cons (σ : ℕ → Bool) (w : ℕ) (ws : List ℕ) :
    bitsVal σ (w :: ws) = (if σ w then 1 else 0) + 2 * bitsVal σ ws := rfl

lemma bitsVal_lt (σ : ℕ → Bool) (ws : List ℕ) : bitsVal σ ws < 2 ^ ws.length := by
  induction ws with
  | nil => simp [bitsVal]
  | cons w ws ih =>
      simp only [bitsVal, List.length_cons, pow_succ']
      cases σ w <;> simp <;> omega

lemma bitsVal_congr {σ₁ σ₂ : ℕ → Bool} {ws : List ℕ} (h : ∀ w ∈ ws, σ₁ w = σ₂ w) :
    bitsVal σ₁ ws = bitsVal σ₂ ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      simp only [bitsVal]
      rw [h w List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem w hx))]

lemma bitsVal_append (σ : ℕ → Bool) (xs ys : List ℕ) :
    bitsVal σ (xs ++ ys) = bitsVal σ xs + 2 ^ xs.length * bitsVal σ ys := by
  induction xs with
  | nil => simp [bitsVal]
  | cons x xs ih =>
      simp only [List.cons_append, bitsVal, List.length_cons, pow_succ', ih]
      ring

lemma bitsVal_take (σ : ℕ → Bool) (k : ℕ) (ws : List ℕ) :
    bitsVal σ (ws.take k) = bitsVal σ ws % 2 ^ k := by
  induction k generalizing ws with
  | zero => simp [bitsVal, Nat.mod_one]
  | succ k ih =>
      cases ws with
      | nil => simp [bitsVal]
      | cons w ws =>
          simp only [List.take_succ_cons, bitsVal_cons, ih, pow_succ']
          have hdiv := Nat.div_add_mod (bitsVal σ ws) (2 ^ k)
          have hrem : bitsVal σ ws % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
          have hb : (if σ w then 1 else 0) < 2 := by cases σ w <;> simp
          have hsum : (if σ w then 1 else 0) + 2 * (2 ^ k * (bitsVal σ ws / 2 ^ k) + bitsVal σ ws % 2 ^ k) =
              ((if σ w then 1 else 0) + 2 * (bitsVal σ ws % 2 ^ k)) + (bitsVal σ ws / 2 ^ k) * (2 * 2 ^ k) := by ring
          conv_rhs => rw [← hdiv, hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

lemma bitsVal_drop (σ : ℕ → Bool) (k : ℕ) (ws : List ℕ) :
    bitsVal σ (ws.drop k) = bitsVal σ ws / 2 ^ k := by
  induction k generalizing ws with
  | zero => simp [bitsVal]
  | succ k ih =>
      cases ws with
      | nil => simp [bitsVal]
      | cons w ws =>
          simp only [List.drop_succ_cons, bitsVal_cons, ih, pow_succ', ← Nat.div_div_eq_div_mul]
          cases σ w <;> simp
          · rw [show (1 + 2 * bitsVal σ ws) / 2 = bitsVal σ ws by omega]

def boolsVal : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * boolsVal bs

lemma boolsVal_lt (bs : List Bool) : boolsVal bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [boolsVal]
  | cons b bs ih =>
      simp only [boolsVal, List.length_cons, pow_succ']
      cases b <;> simp <;> omega

def natToBools (cap : List Bool) (n : ℕ) : List Bool :=
  (cap.foldl (fun (st : ℕ × List Bool) (_ : Bool) => (st.1 / 2, (st.1 % 2 = 1) :: st.2)) (n, [])).2.reverse

lemma natToBools_length (cap : List Bool) (n : ℕ) :
    (natToBools cap n).length = cap.length := by
  unfold natToBools
  suffices h : ∀ (l : List Bool) (m : ℕ) (acc : List Bool),
      ((l.foldl (fun (st : ℕ × List Bool) (_ : Bool) => (st.1 / 2, (st.1 % 2 = 1) :: st.2)) (m, acc)).2).length =
        acc.length + l.length by
    simpa using h cap n []
  intro l
  induction l with
  | nil => intro m acc; simp
  | cons _ l ih =>
      intro m acc
      simp only [List.foldl_cons, List.length_cons, ih]
      omega

lemma boolsVal_natToBools (cap : List Bool) (n : ℕ) :
    boolsVal (natToBools cap n) = n % 2 ^ cap.length := by
  unfold natToBools
  suffices h : ∀ (l : List Bool) (m : ℕ) (acc : List Bool),
      boolsVal ((l.foldl (fun (st : ℕ × List Bool) (_ : Bool) =>
        (st.1 / 2, (st.1 % 2 = 1) :: st.2)) (m, acc)).2.reverse) =
        boolsVal acc.reverse + 2 ^ acc.length * (m % 2 ^ l.length) by
    simpa [boolsVal] using h cap n []
  intro l
  induction l with
  | nil => intro m acc; simp [boolsVal, Nat.mod_one]
  | cons _ l ih =>
      intro m acc
      simp only [List.foldl_cons, ih, List.reverse_cons, List.length_cons]
      have happ : ∀ xs ys : List Bool, boolsVal (xs ++ ys) = boolsVal xs + 2 ^ xs.length * boolsVal ys := by
        intro xs ys; induction xs with
        | nil => simp [boolsVal]
        | cons x xs ihx => simp only [List.cons_append, boolsVal, List.length_cons, pow_succ', ihx]; ring
      rw [happ, List.length_reverse]
      have hb : boolsVal [decide (m % 2 = 1)] = m % 2 := by
        rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm, boolsVal]
      rw [hb]
      have hm2 : m = m % 2 + 2 * (m / 2) := by omega
      have hm2d : m / 2 = 2 ^ l.length * (m / 2 / 2 ^ l.length) + (m / 2 % 2 ^ l.length) :=
        (Nat.div_add_mod (m / 2) (2 ^ l.length)).symm
      have hmrem : m % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have hlrem : m / 2 % 2 ^ l.length < 2 ^ l.length := Nat.mod_lt _ (by positivity)
      have hmod : m % 2 ^ (l.length + 1) = m % 2 + 2 * (m / 2 % 2 ^ l.length) := by
        have hstep : m = (m % 2 + 2 * (m / 2 % 2 ^ l.length)) + (m / 2 / 2 ^ l.length) * 2 ^ (l.length + 1) := by
          rw [pow_succ']
          conv_lhs => rw [hm2, hm2d]
          ring
        conv_lhs => rw [hstep]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by rw [pow_succ']; omega)]
      rw [hmod, pow_succ']
      ring

def BInv (st₀ st₁ : BState) (Q : (ℕ → Bool) → (ℕ → Bool) → Prop) : Prop :=
  st₀.1 ≤ st₁.1 ∧
  ∃ δ : List RGate, st₁.2 = δ.reverse ++ st₀.2 ∧
    (∀ g ∈ δ, g.Valid st₁.1 st₀.1) ∧
    ∀ σ : ℕ → Bool, (∀ i, st₀.1 ≤ i → σ i = false) →
      (∀ i, i < st₀.1 → evalRaw δ σ i = σ i) ∧
      (∀ i, st₁.1 ≤ i → evalRaw δ σ i = false) ∧
      Q σ (evalRaw δ σ)

lemma BInv_refl (st : BState) : BInv st st (fun _ _ => True) := by
  refine ⟨le_rfl, [], by simp, by simp, fun σ hzero => ⟨fun _ _ => rfl, hzero, trivial⟩⟩

lemma BInv_refl_eq (st : BState) : BInv st st (fun σ σ' => σ' = σ) := by
  refine ⟨le_rfl, [], by simp, by simp, fun σ hzero => ⟨fun _ _ => rfl, hzero, rfl⟩⟩

lemma BInv_weaken {st₀ st₁ : BState} {Q₁ Q₂ : (ℕ → Bool) → (ℕ → Bool) → Prop}
    (h : BInv st₀ st₁ Q₁) (himp : ∀ σ σ', Q₁ σ σ' → Q₂ σ σ') :
    BInv st₀ st₁ Q₂ := by
  rcases h with ⟨hle, δ, heq, hval, hsem⟩
  refine ⟨hle, δ, heq, hval, fun σ hz => ?_⟩
  rcases hsem σ hz with ⟨hlt, hge, hq⟩
  exact ⟨hlt, hge, himp σ (evalRaw δ σ) hq⟩

lemma BInv_trans {st₀ st₁ st₂ : BState} {Q₁ Q₂ : (ℕ → Bool) → (ℕ → Bool) → Prop}
    (h₁ : BInv st₀ st₁ Q₁) (h₂ : BInv st₁ st₂ Q₂) :
    BInv st₀ st₂ (fun σ σ₂ => ∃ σ₁,
      (∀ i, i < st₀.1 → σ₁ i = σ i) ∧
      (∀ i, st₁.1 ≤ i → σ₁ i = false) ∧
      (∀ i, i < st₁.1 → σ₂ i = σ₁ i) ∧
      Q₁ σ σ₁ ∧ Q₂ σ₁ σ₂) := by
  rcases h₁ with ⟨hle1, δ₁, heq1, hval1, hsem1⟩
  rcases h₂ with ⟨hle2, δ₂, heq2, hval2, hsem2⟩
  refine ⟨hle1.trans hle2, δ₁ ++ δ₂, ?_, ?_, fun σ hz => ?_⟩
  · rw [heq2, heq1, List.reverse_append, List.append_assoc]
  · intro g hg
    rcases List.mem_append.mp hg with hg1 | hg2
    · exact RGate.Valid_mono (hval1 g hg1) hle2 le_rfl
    · exact RGate.Valid_mono (hval2 g hg2) le_rfl hle1
  · rcases hsem1 σ hz with ⟨hlt1, hge1, hq1⟩
    rcases hsem2 (evalRaw δ₁ σ) hge1 with ⟨hlt2, hge2, hq2⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      rw [evalRaw_append, hlt2 i (lt_of_lt_of_le hi hle1), hlt1 i hi]
    · intro i hi
      rw [evalRaw_append]; exact hge2 i hi
    · rw [evalRaw_append]
      exact ⟨evalRaw δ₁ σ, hlt1, hge1, hlt2, hq1, hq2⟩

def constBit (b : Bool) (st : BState) : ℕ × BState :=
  (st.1, (st.1 + 1, if b then rgX st.1 :: st.2 else st.2))

lemma constBit_spec (b : Bool) (st : BState) :
    (constBit b st).1 < (constBit b st).2.1 ∧
    BInv st (constBit b st).2 (fun _ σ' => σ' (constBit b st).1 = b) := by
  dsimp only [constBit]
  refine ⟨Nat.lt_succ_self _, Nat.le_succ _, if b then [rgX st.1] else [], ?_, ?_, fun σ hz => ?_⟩
  · cases b <;> simp
  · cases b <;> simp [rgX, RGate.Valid]
  · cases b
    · refine ⟨fun _ _ => rfl, fun i hi => hz i (by omega), ?_⟩
      simp [evalRaw, hz st.1 le_rfl]
    · refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
      · simp [evalRaw, RGate.eval, rgX, show i ≠ st.1 by omega]
      · simp [evalRaw, RGate.eval, rgX, show i ≠ st.1 by omega, hz i (by omega)]
      · simp [evalRaw, RGate.eval, rgX, hz st.1 le_rfl]

def notBit (a : ℕ) (st : BState) : ℕ × BState :=
  (st.1, (st.1 + 1, rgX st.1 :: rgCnot a st.1 :: st.2))

lemma notBit_spec {a : ℕ} {st : BState} (ha : a < st.1) :
    (notBit a st).1 < (notBit a st).2.1 ∧
    BInv st (notBit a st).2 (fun σ σ' => σ' (notBit a st).1 = !σ a) := by
  dsimp only [notBit]
  refine ⟨Nat.lt_succ_self _, Nat.le_succ _, [rgCnot a st.1, rgX st.1],
    by simp, ?_, fun σ hz => ?_⟩
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact Or.inr (Or.inl ⟨rfl, Nat.lt_succ_of_lt ha, le_rfl, Nat.lt_succ_self _, ha.ne⟩)
    · rcases List.mem_singleton.mp hg with rfl
      exact Or.inl ⟨rfl, le_rfl, Nat.lt_succ_self _⟩
  · refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
    · simp [evalRaw, RGate.eval, rgCnot, rgX, show i ≠ st.1 by omega]
    · simp [evalRaw, RGate.eval, rgCnot, rgX, show i ≠ st.1 by omega, hz i (by omega)]
    · simp [evalRaw, RGate.eval, rgCnot, rgX, hz st.1 le_rfl]

def xorBit (a b : ℕ) (st : BState) : ℕ × BState :=
  (st.1, (st.1 + 1, rgCnot b st.1 :: rgCnot a st.1 :: st.2))

lemma xorBit_spec {a b : ℕ} {st : BState} (ha : a < st.1) (hb : b < st.1) :
    (xorBit a b st).1 < (xorBit a b st).2.1 ∧
    BInv st (xorBit a b st).2 (fun σ σ' => σ' (xorBit a b st).1 = xor (σ a) (σ b)) := by
  dsimp only [xorBit]
  refine ⟨Nat.lt_succ_self _, Nat.le_succ _, [rgCnot a st.1, rgCnot b st.1],
    by simp, ?_, fun σ hz => ?_⟩
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact Or.inr (Or.inl ⟨rfl, Nat.lt_succ_of_lt ha, le_rfl, Nat.lt_succ_self _, ha.ne⟩)
    · rcases List.mem_singleton.mp hg with rfl
      exact Or.inr (Or.inl ⟨rfl, Nat.lt_succ_of_lt hb, le_rfl, Nat.lt_succ_self _, hb.ne⟩)
  · refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
    · simp [evalRaw, RGate.eval, rgCnot, show i ≠ st.1 by omega]
    · simp [evalRaw, RGate.eval, rgCnot, show i ≠ st.1 by omega, hz i (by omega)]
    · simp [evalRaw, RGate.eval, rgCnot, hb.ne, hz st.1 le_rfl, Bool.xor_comm]

def andBit (a b : ℕ) (st : BState) : ℕ × BState :=
  if a = b then (st.1, (st.1 + 1, rgCnot a st.1 :: st.2))
  else (st.1, (st.1 + 1, rgCcx a b st.1 :: st.2))

lemma andBit_spec {a b : ℕ} {st : BState} (ha : a < st.1) (hb : b < st.1) :
    (andBit a b st).1 < (andBit a b st).2.1 ∧
    BInv st (andBit a b st).2 (fun σ σ' => σ' (andBit a b st).1 = (σ a && σ b)) := by
  by_cases hab : a = b
  · subst hab
    have heq : andBit a a st = (st.1, (st.1 + 1, rgCnot a st.1 :: st.2)) := by simp [andBit]
    rw [heq]
    refine ⟨Nat.lt_succ_self _, Nat.le_succ _, [rgCnot a st.1], by simp, ?_, fun σ hz => ?_⟩
    · intro g hg
      rcases List.mem_singleton.mp hg with rfl
      exact Or.inr (Or.inl ⟨rfl, Nat.lt_succ_of_lt ha, le_rfl, Nat.lt_succ_self _, ha.ne⟩)
    · refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
      · simp [evalRaw, RGate.eval, rgCnot, show i ≠ st.1 by omega]
      · dsimp at hi; simp [evalRaw, RGate.eval, rgCnot, show i ≠ st.1 by omega, hz i (by omega)]
      · simp [evalRaw, RGate.eval, rgCnot, hz st.1 le_rfl]
  · have heq : andBit a b st = (st.1, (st.1 + 1, rgCcx a b st.1 :: st.2)) := by simp [andBit, hab]
    rw [heq]
    refine ⟨Nat.lt_succ_self _, Nat.le_succ _, [rgCcx a b st.1], by simp, ?_, fun σ hz => ?_⟩
    · intro g hg
      rcases List.mem_singleton.mp hg with rfl
      exact Or.inr (Or.inr ⟨rfl, Nat.lt_succ_of_lt ha, Nat.lt_succ_of_lt hb, le_rfl,
        Nat.lt_succ_self _, hab, ha.ne, hb.ne⟩)
    · refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
      · simp [evalRaw, RGate.eval, rgCcx, show i ≠ st.1 by omega]
      · dsimp at hi; simp [evalRaw, RGate.eval, rgCcx, show i ≠ st.1 by omega, hz i (by omega)]
      · simp [evalRaw, RGate.eval, rgCcx, hz st.1 le_rfl]

def muxBit (sel a b : ℕ) (st : BState) : ℕ × BState :=
  let p1 := xorBit a b st
  let p2 := andBit sel p1.1 p1.2
  xorBit b p2.1 p2.2

lemma muxBit_spec {sel a b : ℕ} {st : BState} (hs : sel < st.1) (ha : a < st.1) (hb : b < st.1) :
    (muxBit sel a b st).1 < (muxBit sel a b st).2.1 ∧
    BInv st (muxBit sel a b st).2 (fun σ σ' => σ' (muxBit sel a b st).1 = if σ sel then σ a else σ b) := by
  dsimp only [muxBit]
  obtain ⟨hd, hinv1⟩ := xorBit_spec (st := st) ha hb
  obtain ⟨hsd, hinv2⟩ := andBit_spec (st := (xorBit a b st).2) (lt_of_lt_of_le hs hinv1.1) hd
  obtain ⟨hw, hinv3⟩ := xorBit_spec (st := (andBit sel (xorBit a b st).1 (xorBit a b st).2).2)
    (lt_of_lt_of_le hb (hinv1.1.trans hinv2.1)) hsd
  refine ⟨hw, BInv_weaken (BInv_trans (BInv_trans hinv1 hinv2) hinv3) ?_⟩
  rintro σ σ₃ ⟨σ₂, hlt₁₂, _, h23, ⟨σ₁, hlt₀₁, _, h12, hq1, hq2⟩, hq3⟩
  have hsel1 : σ₁ sel = σ sel := hlt₀₁ sel hs
  have hb1 : σ₁ b = σ b := hlt₀₁ b hb
  have hb2 : σ₂ b = σ₁ b := h12 b (lt_of_lt_of_le hb hinv1.1)
  rw [hq3, hq2, hq1, hb2, hsel1, hb1]
  cases σ sel <;> cases σ a <;> cases σ b <;> rfl

def fullAdder (a b cin : ℕ) (st : BState) : (ℕ × ℕ) × BState :=
  let p1 := xorBit a b st
  let p2 := xorBit p1.1 cin p1.2
  let p3 := andBit a b p2.2
  let p4 := andBit p1.1 cin p3.2
  let p5 := xorBit p3.1 p4.1 p4.2
  ((p2.1, p5.1), p5.2)

lemma fullAdder_spec {a b cin : ℕ} {st : BState}
    (ha : a < st.1) (hb : b < st.1) (hc : cin < st.1) :
    (fullAdder a b cin st).1.1 < (fullAdder a b cin st).2.1 ∧
    (fullAdder a b cin st).1.2 < (fullAdder a b cin st).2.1 ∧
    BInv st (fullAdder a b cin st).2 (fun σ σ' =>
      (if σ' (fullAdder a b cin st).1.1 then 1 else 0) +
      2 * (if σ' (fullAdder a b cin st).1.2 then 1 else 0) =
        (if σ a then 1 else 0) + (if σ b then 1 else 0) + (if σ cin then 1 else 0)) := by
  let p1 := xorBit a b st
  obtain ⟨haxb, hi1⟩ := xorBit_spec (st := st) ha hb
  let p2 := xorBit p1.1 cin p1.2
  obtain ⟨hs, hi2⟩ := xorBit_spec (st := p1.2) haxb (lt_of_lt_of_le hc hi1.1)
  let p3 := andBit a b p2.2
  obtain ⟨hc1, hi3⟩ := andBit_spec (st := p2.2)
    (lt_of_lt_of_le ha (hi1.1.trans hi2.1)) (lt_of_lt_of_le hb (hi1.1.trans hi2.1))
  let p4 := andBit p1.1 cin p3.2
  obtain ⟨hc2, hi4⟩ := andBit_spec (st := p3.2)
    (lt_of_lt_of_le haxb (hi2.1.trans hi3.1)) (lt_of_lt_of_le hc (hi1.1.trans (hi2.1.trans hi3.1)))
  let p5 := xorBit p3.1 p4.1 p4.2
  obtain ⟨hcout, hi5⟩ := xorBit_spec (st := p4.2) (lt_of_lt_of_le hc1 hi4.1) hc2
  refine ⟨lt_of_lt_of_le hs (hi3.1.trans (hi4.1.trans hi5.1)), hcout, ?_⟩
  refine BInv_weaken (BInv_trans (BInv_trans (BInv_trans (BInv_trans hi1 hi2) hi3) hi4) hi5) ?_
  rintro σ σ₅ ⟨σ₄, _, _, h45, ⟨σ₃, _, _, h34, ⟨σ₂, _, _, h23, ⟨σ₁, h01, _, h12, hq1, hq2⟩, hq3⟩, hq4⟩, hq5⟩
  have hs_eq : σ₅ p2.1 = σ₂ p2.1 := by
    rw [h45 _ (lt_of_lt_of_le hs (hi3.1.trans hi4.1)), h34 _ (lt_of_lt_of_le hs hi3.1), h23 _ hs]
  have hc1_eq : σ₄ p3.1 = σ₃ p3.1 := h34 _ hc1
  have ha2 : σ₂ a = σ a := by rw [h12 a (lt_of_lt_of_le ha hi1.1), h01 a ha]
  have hb2 : σ₂ b = σ b := by rw [h12 b (lt_of_lt_of_le hb hi1.1), h01 b hb]
  have ha3 : σ₃ a = σ a := by rw [h23 a (lt_of_lt_of_le ha (hi1.1.trans hi2.1)), ha2]
  have hb3 : σ₃ b = σ b := by rw [h23 b (lt_of_lt_of_le hb (hi1.1.trans hi2.1)), hb2]
  have haxb1 : σ₁ p1.1 = xor (σ a) (σ b) := hq1
  have haxb2 : σ₂ p1.1 = xor (σ a) (σ b) := by rw [h12 _ haxb, haxb1]
  have haxb3 : σ₃ p1.1 = xor (σ a) (σ b) := by rw [h23 _ (lt_of_lt_of_le haxb hi2.1), haxb2]
  have hc1' : σ₁ cin = σ cin := h01 cin hc
  have hc2' : σ₂ cin = σ cin := by rw [h12 cin (lt_of_lt_of_le hc hi1.1), hc1']
  have hc3' : σ₃ cin = σ cin := by rw [h23 cin (lt_of_lt_of_le hc (hi1.1.trans hi2.1)), hc2']
  have hb_sum : σ₅ (fullAdder a b cin st).1.1 = xor (xor (σ a) (σ b)) (σ cin) := by
    dsimp only [fullAdder]
    rw [hs_eq, hq2, haxb1, hc1']
  have hb_cout : σ₅ (fullAdder a b cin st).1.2 =
      xor (σ a && σ b) (xor (σ a) (σ b) && σ cin) := by
    dsimp only [fullAdder]
    rw [hq5, hc1_eq, hq4, hq3, ha2, hb2, haxb3, hc3']
  have hite : ∀ x y : Bool, x = y → (if x = true then (1 : ℕ) else 0) = if y = true then 1 else 0 := by
    rintro _ _ rfl; rfl
  rw [hite _ _ hb_sum, hite _ _ hb_cout]
  cases σ a <;> cases σ b <;> cases σ cin <;> decide

/-! ### Part 3b: Multi-bit Combinators (`constBits`, `notBits`, `addBitsAux`, `subLtBits`, `muxBits`) -/

def constBitsStep (acc : List ℕ × BState) (b : Bool) : List ℕ × BState :=
  let p := constBit b acc.2
  (p.1 :: acc.1, p.2)

def constBits (bs : List Bool) (st : BState) : List ℕ × BState :=
  let r := bs.foldl constBitsStep ([], st)
  (r.1.reverse, r.2)

lemma foldl_constBitsStep_shift (bs acc : List ℕ) (l : List Bool) (st : BState) :
    let r0 := l.foldl constBitsStep ([], st)
    let rp := l.foldl constBitsStep (acc, st)
    rp.1 = r0.1 ++ acc ∧ rp.2 = r0.2 := by
  induction l generalizing acc st with
  | nil => simp
  | cons b l ih =>
      simp only [List.foldl_cons, constBitsStep]
      have h1 := ih [((constBit b st).1)] (constBit b st).2
      have h2 := ih ((constBit b st).1 :: acc) (constBit b st).2
      refine ⟨?_, ?_⟩
      · rw [h2.1, h1.1, List.append_assoc]; rfl
      · rw [h2.2, h1.2]

lemma constBits_cons (b : Bool) (bs : List Bool) (st : BState) :
    constBits (b :: bs) st =
      let p := constBit b st
      let r := constBits bs p.2
      (p.1 :: r.1, r.2) := by
  simp only [constBits, List.foldl_cons, constBitsStep]
  have h := foldl_constBitsStep_shift [] [(constBit b st).1] bs (constBit b st).2
  dsimp only at h
  rw [h.1, h.2, List.reverse_append, List.reverse_singleton, List.singleton_append]

lemma constBits_spec (bs : List Bool) (st : BState) :
    (constBits bs st).1.length = bs.length ∧
    (∀ w ∈ (constBits bs st).1, w < (constBits bs st).2.1) ∧
    BInv st (constBits bs st).2 (fun _ σ' => bitsVal σ' (constBits bs st).1 = boolsVal bs) := by
  induction bs generalizing st with
  | nil =>
      refine ⟨rfl, by simp [constBits], BInv_weaken (BInv_refl st) fun _ _ _ => rfl⟩
  | cons b bs ih =>
      rw [constBits_cons]
      obtain ⟨hw, hi1⟩ := constBit_spec b st
      obtain ⟨hlen, hmem, hi2⟩ := ih (constBit b st).2
      refine ⟨by simp [hlen], ?_, BInv_weaken (BInv_trans hi1 hi2) ?_⟩
      · intro w hwm
        rcases List.mem_cons.mp hwm with rfl | hwm
        · exact lt_of_lt_of_le hw hi2.1
        · exact hmem w hwm
      · rintro σ σ₂ ⟨σ₁, _, _, h12, hq1, hq2⟩
        simp only [bitsVal, boolsVal]
        rw [h12 _ hw, hq1, hq2]

def notBitsStep (acc : List ℕ × BState) (x : ℕ) : List ℕ × BState :=
  let p := notBit x acc.2
  (p.1 :: acc.1, p.2)

def notBits (xs : List ℕ) (st : BState) : List ℕ × BState :=
  let r := xs.foldl notBitsStep ([], st)
  (r.1.reverse, r.2)

lemma foldl_notBitsStep_shift (acc : List ℕ) (l : List ℕ) (st : BState) :
    let r0 := l.foldl notBitsStep ([], st)
    let rp := l.foldl notBitsStep (acc, st)
    rp.1 = r0.1 ++ acc ∧ rp.2 = r0.2 := by
  induction l generalizing acc st with
  | nil => simp
  | cons x l ih =>
      simp only [List.foldl_cons, notBitsStep]
      have h1 := ih [((notBit x st).1)] (notBit x st).2
      have h2 := ih ((notBit x st).1 :: acc) (notBit x st).2
      refine ⟨?_, ?_⟩
      · rw [h2.1, h1.1, List.append_assoc]; rfl
      · rw [h2.2, h1.2]

lemma notBits_cons (x : ℕ) (xs : List ℕ) (st : BState) :
    notBits (x :: xs) st =
      let p := notBit x st
      let r := notBits xs p.2
      (p.1 :: r.1, r.2) := by
  simp only [notBits, List.foldl_cons, notBitsStep]
  have h := foldl_notBitsStep_shift [(notBit x st).1] xs (notBit x st).2
  dsimp only at h
  rw [h.1, h.2, List.reverse_append, List.reverse_singleton, List.singleton_append]

lemma notBits_spec (xs : List ℕ) (st : BState) (hxs : ∀ x ∈ xs, x < st.1) :
    (notBits xs st).1.length = xs.length ∧
    (∀ w ∈ (notBits xs st).1, w < (notBits xs st).2.1) ∧
    BInv st (notBits xs st).2 (fun σ σ' =>
      bitsVal σ' (notBits xs st).1 = 2 ^ xs.length - 1 - bitsVal σ xs) := by
  induction xs generalizing st with
  | nil =>
      refine ⟨rfl, by simp [notBits], BInv_weaken (BInv_refl st) fun _ _ _ => by simp [notBits, bitsVal]⟩
  | cons x xs ih =>
      rw [notBits_cons]
      have hx : x < st.1 := hxs x List.mem_cons_self
      obtain ⟨hw, hi1⟩ := notBit_spec (st := st) hx
      obtain ⟨hlen, hmem, hi2⟩ := ih (notBit x st).2
        (fun y hy => lt_of_lt_of_le (hxs y (List.mem_cons_of_mem x hy)) hi1.1)
      refine ⟨by simp [hlen], ?_, BInv_weaken (BInv_trans hi1 hi2) ?_⟩
      · intro w hwm
        rcases List.mem_cons.mp hwm with rfl | hwm
        · exact lt_of_lt_of_le hw hi2.1
        · exact hmem w hwm
      · rintro σ σ₂ ⟨σ₁, h01, _, h12, hq1, hq2⟩
        have hxs_eq : bitsVal σ₁ xs = bitsVal σ xs :=
          bitsVal_congr fun y hy => h01 y (hxs y (List.mem_cons_of_mem x hy))
        rw [bitsVal_cons, h12 _ hw, hq1, hq2, hxs_eq, bitsVal_cons]
        have hlt := bitsVal_lt σ xs
        simp only [List.length_cons, pow_succ']
        cases σ x <;> simp <;> omega

def addBitsStep (acc : (List ℕ × List ℕ × ℕ) × BState) (x : ℕ) : (List ℕ × List ℕ × ℕ) × BState :=
  let y := acc.1.2.1.head?.getD 0
  let ys' := acc.1.2.1.drop 1
  let c := acc.1.2.2
  let p := fullAdder x y c acc.2
  ((p.1.1 :: acc.1.1, ys', p.1.2), p.2)

def addBitsAux (xs ys : List ℕ) (cin : ℕ) (st : BState) : (List ℕ × ℕ) × BState :=
  let r := xs.foldl addBitsStep (([], ys, cin), st)
  ((r.1.1.reverse, r.1.2.2), r.2)

lemma foldl_addBitsStep_shift (pref : List ℕ) (xs ys : List ℕ) (cin : ℕ) (st : BState) :
    let r0 := xs.foldl addBitsStep (([], ys, cin), st)
    let rp := xs.foldl addBitsStep ((pref, ys, cin), st)
    rp.1.1 = r0.1.1 ++ pref ∧ rp.1.2 = r0.1.2 ∧ rp.2 = r0.2 := by
  induction xs generalizing pref ys cin st with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, addBitsStep]
      set p := fullAdder x (ys.head?.getD 0) cin st
      have h1 := ih [p.1.1] (ys.drop 1) p.1.2 p.2
      have h2 := ih (p.1.1 :: pref) (ys.drop 1) p.1.2 p.2
      refine ⟨?_, ?_, ?_⟩
      · rw [h2.1, h1.1, List.append_assoc]; rfl
      · rw [h2.2.1, h1.2.1]
      · rw [h2.2.2, h1.2.2]

lemma addBitsAux_cons (x : ℕ) (xs : List ℕ) (y : ℕ) (ys : List ℕ) (cin : ℕ) (st : BState) :
    addBitsAux (x :: xs) (y :: ys) cin st =
      let p := fullAdder x y cin st
      let r := addBitsAux xs ys p.1.2 p.2
      ((p.1.1 :: r.1.1, r.1.2), r.2) := by
  simp only [addBitsAux, List.foldl_cons, addBitsStep]
  change (let r1 := xs.foldl addBitsStep (([(fullAdder x y cin st).1.1], ys, (fullAdder x y cin st).1.2),
      (fullAdder x y cin st).2); ((r1.1.1.reverse, r1.1.2.2), r1.2)) = _
  have h := foldl_addBitsStep_shift [(fullAdder x y cin st).1.1] xs ys
    (fullAdder x y cin st).1.2 (fullAdder x y cin st).2
  dsimp only at h
  dsimp only
  rw [h.1, h.2.2]
  have hcout : (xs.foldl addBitsStep (([(fullAdder x y cin st).1.1], ys, (fullAdder x y cin st).1.2),
      (fullAdder x y cin st).2)).1.2.2 =
      (xs.foldl addBitsStep (([], ys, (fullAdder x y cin st).1.2),
      (fullAdder x y cin st).2)).1.2.2 := congrArg Prod.snd h.2.1
  rw [hcout, List.reverse_append, List.reverse_singleton, List.singleton_append]

lemma addBitsAux_spec (xs ys : List ℕ) (cin : ℕ) (st : BState)
    (hlen : xs.length = ys.length)
    (hxs : ∀ x ∈ xs, x < st.1) (hys : ∀ y ∈ ys, y < st.1) (hc : cin < st.1) :
    (addBitsAux xs ys cin st).1.1.length = xs.length ∧
    (∀ w ∈ (addBitsAux xs ys cin st).1.1, w < (addBitsAux xs ys cin st).2.1) ∧
    (addBitsAux xs ys cin st).1.2 < (addBitsAux xs ys cin st).2.1 ∧
    BInv st (addBitsAux xs ys cin st).2 (fun σ σ' =>
      bitsVal σ' (addBitsAux xs ys cin st).1.1 +
      2 ^ xs.length * (if σ' (addBitsAux xs ys cin st).1.2 then 1 else 0) =
        bitsVal σ xs + bitsVal σ ys + (if σ cin then 1 else 0)) := by
  induction xs generalizing ys cin st with
  | nil =>
      cases ys with
      | nil =>
          refine ⟨rfl, by simp [addBitsAux], hc, le_rfl, [], by simp [addBitsAux], by simp,
            fun σ hz => ⟨fun _ _ => rfl, hz, by simp [addBitsAux, bitsVal, evalRaw]; rfl⟩⟩
      | cons _ _ => simp at hlen
  | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          rw [addBitsAux_cons]
          have hx : x < st.1 := hxs x List.mem_cons_self
          have hy : y < st.1 := hys y List.mem_cons_self
          obtain ⟨hs0, hc0, hi1⟩ := fullAdder_spec (st := st) hx hy hc
          obtain ⟨hl, hmem, hcout, hi2⟩ := ih ys (fullAdder x y cin st).1.2 (fullAdder x y cin st).2 hlen
            (fun a ha => lt_of_lt_of_le (hxs a (List.mem_cons_of_mem x ha)) hi1.1)
            (fun b hb => lt_of_lt_of_le (hys b (List.mem_cons_of_mem y hb)) hi1.1) hc0
          refine ⟨by simp [hl], ?_, hcout, BInv_weaken (BInv_trans hi1 hi2) ?_⟩
          · intro w hwm
            rcases List.mem_cons.mp hwm with rfl | hwm
            · exact lt_of_lt_of_le hs0 hi2.1
            · exact hmem w hwm
          · rintro σ σ₂ ⟨σ₁, h01, _, h12, hq1, hq2⟩
            have hxs1 : bitsVal σ₁ xs = bitsVal σ xs :=
              bitsVal_congr fun a ha => h01 a (hxs a (List.mem_cons_of_mem x ha))
            have hys1 : bitsVal σ₁ ys = bitsVal σ ys :=
              bitsVal_congr fun b hb => h01 b (hys b (List.mem_cons_of_mem y hb))
            rw [bitsVal_cons, h12 _ hs0]
            simp only [List.length_cons, pow_succ']
            rw [bitsVal_cons, bitsVal_cons]
            linarith [hq1, hq2, hxs1, hys1]

def subLtBits (xs ys : List ℕ) (st : BState) : (List ℕ × ℕ) × BState :=
  let p1 := notBits ys st
  let p2 := constBit true p1.2
  let p3 := addBitsAux xs p1.1 p2.1 p2.2
  let p4 := notBit p3.1.2 p3.2
  ((p3.1.1, p4.1), p4.2)

lemma subLtBits_spec (xs ys : List ℕ) (st : BState)
    (hlen : xs.length = ys.length)
    (hxs : ∀ x ∈ xs, x < st.1) (hys : ∀ y ∈ ys, y < st.1) :
    (subLtBits xs ys st).1.1.length = xs.length ∧
    (∀ w ∈ (subLtBits xs ys st).1.1, w < (subLtBits xs ys st).2.1) ∧
    (subLtBits xs ys st).1.2 < (subLtBits xs ys st).2.1 ∧
    BInv st (subLtBits xs ys st).2 (fun σ σ' =>
      σ' (subLtBits xs ys st).1.2 = decide (bitsVal σ xs < bitsVal σ ys) ∧
      (bitsVal σ ys ≤ bitsVal σ xs →
        bitsVal σ' (subLtBits xs ys st).1.1 = bitsVal σ xs - bitsVal σ ys)) := by
  dsimp only [subLtBits]
  set p1 := notBits ys st
  obtain ⟨hnlen, hnmem, hi1⟩ := notBits_spec ys st hys
  set p2 := constBit true p1.2
  obtain ⟨hone, hi2⟩ := constBit_spec true p1.2
  set p3 := addBitsAux xs p1.1 p2.1 p2.2
  obtain ⟨hal, hamem, hacout, hi3⟩ := addBitsAux_spec xs p1.1 p2.1 p2.2 (hlen.trans hnlen.symm)
    (fun x hx => lt_of_lt_of_le (hxs x hx) (hi1.1.trans hi2.1))
    (fun w hw => lt_of_lt_of_le (hnmem w hw) hi2.1) hone
  set p4 := notBit p3.1.2 p3.2
  obtain ⟨hlt, hi4⟩ := notBit_spec (st := p3.2) hacout
  refine ⟨hal, fun w hw => lt_of_lt_of_le (hamem w hw) hi4.1, hlt, ?_⟩
  refine BInv_weaken (BInv_trans (BInv_trans (BInv_trans hi1 hi2) hi3) hi4) ?_
  rintro σ σ₄ ⟨σ₃, _, _, h34, ⟨σ₂, _, _, h23, ⟨σ₁, h01, _, h12, hq1, hq2⟩, hq3⟩, hq4⟩
  have hxs1 : bitsVal σ₁ xs = bitsVal σ xs :=
    bitsVal_congr fun x hx => h01 x (hxs x hx)
  have hxs2 : bitsVal σ₂ xs = bitsVal σ xs := by
    rw [← hxs1]; exact bitsVal_congr fun x hx => h12 x (lt_of_lt_of_le (hxs x hx) hi1.1)
  have hnys2 : bitsVal σ₂ p1.1 = bitsVal σ₁ p1.1 :=
    bitsVal_congr fun w hw => h12 w (hnmem w hw)
  have hdiff4 : bitsVal σ₄ p3.1.1 = bitsVal σ₃ p3.1.1 :=
    bitsVal_congr fun w hw => h34 w (hamem w hw)
  have hys_lt : bitsVal σ ys < 2 ^ xs.length := by rw [hlen]; exact bitsVal_lt σ ys
  have hdiff_lt : bitsVal σ₃ p3.1.1 < 2 ^ xs.length := by
    rw [← hal]; exact bitsVal_lt σ₃ p3.1.1
  have hsum_eq :
      bitsVal σ₃ p3.1.1 + 2 ^ xs.length * (if σ₃ p3.1.2 then 1 else 0) =
        2 ^ xs.length + bitsVal σ xs - bitsVal σ ys := by
    rw [hq3, hxs2, hnys2, hq1, hq2, ← hlen]
    simp only [if_true]
    have hpow : 1 ≤ 2 ^ xs.length := Nat.one_le_two_pow
    have hys_sub : bitsVal σ ys ≤ 2 ^ xs.length + bitsVal σ xs := by omega
    have hys_sub1 : bitsVal σ ys ≤ 2 ^ xs.length - 1 := by omega
    zify [hpow, hys_lt.le, hys_sub, hys_sub1]
    ring
  rw [hq4, hdiff4]
  constructor
  · by_cases hlt_nat : bitsVal σ xs < bitsVal σ ys
    · have hc3 : σ₃ (addBitsAux xs p1.1 p2.1 p2.2).1.2 = false := by
        cases h : σ₃ (addBitsAux xs p1.1 p2.1 p2.2).1.2
        · rfl
        · have h' : σ₃ p3.1.2 = true := h
          rw [h'] at hsum_eq; simp at hsum_eq; omega
      simp [hc3, hlt_nat]
    · have hc3 : σ₃ (addBitsAux xs p1.1 p2.1 p2.2).1.2 = true := by
        cases h : σ₃ (addBitsAux xs p1.1 p2.1 p2.2).1.2
        · have h' : σ₃ p3.1.2 = false := h
          rw [h'] at hsum_eq; simp at hsum_eq; omega
        · rfl
      simp [hc3, hlt_nat]
  · intro hle
    have hc3 : σ₃ p3.1.2 = true := by
      cases h : σ₃ p3.1.2
      · rw [h] at hsum_eq; simp at hsum_eq; omega
      · rfl
    simp only [hc3, ↓reduceIte, mul_one] at hsum_eq
    omega

def muxBitsStep (sel : ℕ) (acc : (List ℕ × List ℕ) × BState) (x : ℕ) : (List ℕ × List ℕ) × BState :=
  let y := acc.1.2.head?.getD 0
  let ys' := acc.1.2.drop 1
  let p := muxBit sel x y acc.2
  ((p.1 :: acc.1.1, ys'), p.2)

def muxBits (sel : ℕ) (xs ys : List ℕ) (st : BState) : List ℕ × BState :=
  let r := xs.foldl (muxBitsStep sel) (([], ys), st)
  (r.1.1.reverse, r.2)

lemma foldl_muxBitsStep_shift (sel : ℕ) (pref xs ys : List ℕ) (st : BState) :
    let r0 := xs.foldl (muxBitsStep sel) (([], ys), st)
    let rp := xs.foldl (muxBitsStep sel) ((pref, ys), st)
    rp.1.1 = r0.1.1 ++ pref ∧ rp.1.2 = r0.1.2 ∧ rp.2 = r0.2 := by
  induction xs generalizing pref ys st with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, muxBitsStep]
      set p := muxBit sel x (ys.head?.getD 0) st
      have h1 := ih [p.1] (ys.drop 1) p.2
      have h2 := ih (p.1 :: pref) (ys.drop 1) p.2
      refine ⟨?_, ?_, ?_⟩
      · rw [h2.1, h1.1, List.append_assoc]; rfl
      · rw [h2.2.1, h1.2.1]
      · rw [h2.2.2, h1.2.2]

lemma muxBits_cons (sel x : ℕ) (xs : List ℕ) (y : ℕ) (ys : List ℕ) (st : BState) :
    muxBits sel (x :: xs) (y :: ys) st =
      let p := muxBit sel x y st
      let r := muxBits sel xs ys p.2
      (p.1 :: r.1, r.2) := by
  simp only [muxBits, List.foldl_cons, muxBitsStep, List.head?_cons, Option.getD_some,
    List.drop_one, List.tail_cons]
  have h := foldl_muxBitsStep_shift sel [(muxBit sel x y st).1] xs ys (muxBit sel x y st).2
  dsimp only at h
  rw [h.1, h.2.2, List.reverse_append, List.reverse_singleton, List.singleton_append]

lemma muxBits_spec (sel : ℕ) (xs ys : List ℕ) (st : BState)
    (hlen : xs.length = ys.length) (hs : sel < st.1)
    (hxs : ∀ x ∈ xs, x < st.1) (hys : ∀ y ∈ ys, y < st.1) :
    (muxBits sel xs ys st).1.length = xs.length ∧
    (∀ w ∈ (muxBits sel xs ys st).1, w < (muxBits sel xs ys st).2.1) ∧
    BInv st (muxBits sel xs ys st).2 (fun σ σ' =>
      bitsVal σ' (muxBits sel xs ys st).1 = if σ sel then bitsVal σ xs else bitsVal σ ys) := by
  induction xs generalizing ys st with
  | nil =>
      cases ys with
      | nil =>
          refine ⟨rfl, by simp [muxBits], BInv_weaken (BInv_refl st) fun σ _ _ => by simp [muxBits, bitsVal]⟩
      | cons _ _ => simp at hlen
  | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          rw [muxBits_cons]
          have hx : x < st.1 := hxs x List.mem_cons_self
          have hy : y < st.1 := hys y List.mem_cons_self
          obtain ⟨hw, hi1⟩ := muxBit_spec hs hx hy
          obtain ⟨hl, hmem, hi2⟩ := ih ys (muxBit sel x y st).2 hlen (lt_of_lt_of_le hs hi1.1)
            (fun a ha => lt_of_lt_of_le (hxs a (List.mem_cons_of_mem x ha)) hi1.1)
            (fun b hb => lt_of_lt_of_le (hys b (List.mem_cons_of_mem y hb)) hi1.1)
          refine ⟨by simp [hl], ?_, BInv_weaken (BInv_trans hi1 hi2) ?_⟩
          · intro w hwm
            rcases List.mem_cons.mp hwm with rfl | hwm
            · exact lt_of_lt_of_le hw hi2.1
            · exact hmem w hwm
          · rintro σ σ₂ ⟨σ₁, h01, _, h12, hq1, hq2⟩
            have hxs1 : bitsVal σ₁ xs = bitsVal σ xs :=
              bitsVal_congr fun a ha => h01 a (hxs a (List.mem_cons_of_mem x ha))
            have hys1 : bitsVal σ₁ ys = bitsVal σ ys :=
              bitsVal_congr fun b hb => h01 b (hys b (List.mem_cons_of_mem y hb))
            have hsel1 : σ₁ sel = σ sel := h01 sel hs
            rw [bitsVal_cons, h12 _ hw, hq1, hq2, hxs1, hys1, hsel1, bitsVal_cons, bitsVal_cons]
            cases σ sel <;> simp

/-! ### Part 3c: Arithmetic Circuits (`mulBits`, `divModConstBits`, `roundDivConstBits`, `phaseDivBits`, `shiftModConstBits`) & Reversible Combinators -/

lemma bitsVal_append' (σ : ℕ → Bool) (xs ys : List ℕ) :
    bitsVal σ (xs ++ ys) = bitsVal σ xs + 2 ^ xs.length * bitsVal σ ys := by
  induction xs with
  | nil => simp [bitsVal]
  | cons x xs ih =>
      simp only [List.cons_append, bitsVal_cons, List.length_cons, pow_succ', ih]
      ring

lemma bitsVal_replicate_false (σ : ℕ → Bool) (z : ℕ) (hz : σ z = false) (k : ℕ) :
    bitsVal σ (List.replicate k z) = 0 := by
  induction k with
  | zero => simp [bitsVal]
  | succ k ih => simp [List.replicate_succ, bitsVal_cons, hz, ih]

lemma bitsVal_rev_append_singleton (σ : ℕ → Bool) (xs : List ℕ) (x : ℕ) :
    bitsVal σ (xs ++ [x]).reverse = (if σ x then 1 else 0) + 2 * bitsVal σ xs.reverse := by
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, bitsVal_cons]

lemma bitsVal_take' (σ : ℕ → Bool) (xs : List ℕ) (k : ℕ) :
    bitsVal σ (xs.take k) = bitsVal σ xs % 2 ^ k := by
  by_cases hk : xs.length ≤ k
  · rw [List.take_of_length_le hk]
    exact (Nat.mod_eq_of_lt (lt_of_lt_of_le (bitsVal_lt σ xs)
      (Nat.pow_le_pow_right (by norm_num) hk))).symm
  · have hlt : k ≤ xs.length := Nat.le_of_not_ge hk
    have heq := congrArg (bitsVal σ) (List.take_append_drop k xs)
    rw [bitsVal_append', List.length_take_of_le hlt] at heq
    rw [← heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
    simpa [List.length_take_of_le hlt] using bitsVal_lt σ (xs.take k)

lemma bitsVal_take_eq_of_lt (σ : ℕ → Bool) (xs : List ℕ) (k : ℕ)
    (hlt : bitsVal σ xs < 2 ^ k) : bitsVal σ (xs.take k) = bitsVal σ xs := by
  rw [bitsVal_take', Nat.mod_eq_of_lt hlt]

lemma boolsVal_append (xs ys : List Bool) :
    boolsVal (xs ++ ys) = boolsVal xs + 2 ^ xs.length * boolsVal ys := by
  induction xs with
  | nil => simp [boolsVal]
  | cons x xs ih =>
      simp only [List.cons_append, boolsVal, List.length_cons, pow_succ', ih]
      ring

lemma boolsVal_replicate_false (k : ℕ) : boolsVal (List.replicate k false) = 0 := by
  induction k with
  | zero => simp [boolsVal]
  | succ k ih => simp [List.replicate_succ, boolsVal, ih]

lemma bitsVal_take_cons_eq {σ : ℕ → Bool} {z : ℕ} {xs : List ℕ} {k : ℕ}
    (hz : σ z = false) (_ : 1 ≤ k) :
    bitsVal σ (z :: xs.take (k - 1)) = 2 * bitsVal σ (xs.take (k - 1)) := by
  rw [bitsVal_cons, hz]; simp

lemma BState_bound_constBit (b : Bool) (st : BState) :
    (constBit b st).2.1 = st.1 + 1 ∧ (constBit b st).2.2.length ≤ st.2.length + 1 := by
  cases b <;> simp [constBit]

lemma BState_bound_notBit (a : ℕ) (st : BState) :
    (notBit a st).2.1 = st.1 + 1 ∧ (notBit a st).2.2.length = st.2.length + 2 := by
  simp [notBit]

lemma BState_bound_xorBit (a b : ℕ) (st : BState) :
    (xorBit a b st).2.1 = st.1 + 1 ∧ (xorBit a b st).2.2.length = st.2.length + 2 := by
  simp [xorBit]

lemma BState_bound_andBit (a b : ℕ) (st : BState) :
    (andBit a b st).2.1 = st.1 + 1 ∧ (andBit a b st).2.2.length = st.2.length + 1 := by
  simp only [andBit]; split_ifs <;> exact ⟨rfl, rfl⟩

lemma BState_bound_muxBit (sel a b : ℕ) (st : BState) :
    (muxBit sel a b st).2.1 = st.1 + 3 ∧ (muxBit sel a b st).2.2.length = st.2.length + 5 := by
  dsimp only [muxBit]
  have h1 := BState_bound_xorBit a b st
  have h2 := BState_bound_andBit sel (xorBit a b st).1 (xorBit a b st).2
  have h3 := BState_bound_xorBit b (andBit sel (xorBit a b st).1 (xorBit a b st).2).1
    (andBit sel (xorBit a b st).1 (xorBit a b st).2).2
  omega

lemma BState_bound_fullAdder (a b cin : ℕ) (st : BState) :
    (fullAdder a b cin st).2.1 = st.1 + 5 ∧ (fullAdder a b cin st).2.2.length = st.2.length + 8 := by
  dsimp only [fullAdder]
  have h1 := BState_bound_xorBit a b st
  have h2 := BState_bound_xorBit (xorBit a b st).1 cin (xorBit a b st).2
  have h3 := BState_bound_andBit a b (xorBit (xorBit a b st).1 cin (xorBit a b st).2).2
  have h4 := BState_bound_andBit (xorBit a b st).1 cin
    (andBit a b (xorBit (xorBit a b st).1 cin (xorBit a b st).2).2).2
  have h5 := BState_bound_xorBit
    (andBit a b (xorBit (xorBit a b st).1 cin (xorBit a b st).2).2).1
    (andBit (xorBit a b st).1 cin (andBit a b (xorBit (xorBit a b st).1 cin (xorBit a b st).2).2).2).1
    (andBit (xorBit a b st).1 cin (andBit a b (xorBit (xorBit a b st).1 cin (xorBit a b st).2).2).2).2
  omega

lemma BState_bound_constBits (bs : List Bool) (st : BState) :
    (constBits bs st).2.1 = st.1 + bs.length ∧ (constBits bs st).2.2.length ≤ st.2.length + bs.length := by
  induction bs generalizing st with
  | nil => simp [constBits]
  | cons b bs ih =>
      rw [constBits_cons]; dsimp only
      have h1 := BState_bound_constBit b st
      have h2 := ih (constBit b st).2
      simp only [List.length_cons] at *
      omega

lemma notBits_length (xs : List ℕ) (st : BState) : (notBits xs st).1.length = xs.length := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih => rw [notBits_cons]; exact congrArg Nat.succ (ih _)

lemma BState_bound_notBits (xs : List ℕ) (st : BState) :
    (notBits xs st).2.1 = st.1 + xs.length ∧ (notBits xs st).2.2.length = st.2.length + 2 * xs.length := by
  induction xs generalizing st with
  | nil => simp [notBits]
  | cons x xs ih =>
      rw [notBits_cons]; dsimp only
      have h1 := BState_bound_notBit x st
      have h2 := ih (notBit x st).2
      simp only [List.length_cons] at *
      omega

lemma BState_bound_addBitsAux (xs ys : List ℕ) (cin : ℕ) (st : BState) (h : xs.length = ys.length) :
    (addBitsAux xs ys cin st).2.1 = st.1 + 5 * xs.length ∧
    (addBitsAux xs ys cin st).2.2.length = st.2.length + 8 * xs.length := by
  induction xs generalizing ys cin st with
  | nil => cases ys with
      | nil => simp [addBitsAux]
      | cons _ _ => simp at h
  | cons x xs ih => cases ys with
      | nil => simp at h
      | cons y ys =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at h
          rw [addBitsAux_cons]; dsimp only
          have h1 := BState_bound_fullAdder x y cin st
          have h2 := ih ys (fullAdder x y cin st).1.2 (fullAdder x y cin st).2 h
          simp only [List.length_cons] at *
          omega

lemma BState_bound_subLtBits (xs ys : List ℕ) (st : BState) (h : xs.length = ys.length) :
    (subLtBits xs ys st).2.1 = st.1 + 6 * xs.length + 2 ∧
    (subLtBits xs ys st).2.2.length ≤ st.2.length + 10 * xs.length + 3 := by
  dsimp only [subLtBits]
  have h1 := BState_bound_notBits ys st
  have h2 := BState_bound_constBit true (notBits ys st).2
  have hn : (notBits ys st).1.length = ys.length := notBits_length ys st
  have h3 := BState_bound_addBitsAux xs (notBits ys st).1 (constBit true (notBits ys st).2).1
    (constBit true (notBits ys st).2).2 (h.trans hn.symm)
  have h4 := BState_bound_notBit (addBitsAux xs (notBits ys st).1 (constBit true (notBits ys st).2).1
    (constBit true (notBits ys st).2).2).1.2 (addBitsAux xs (notBits ys st).1
      (constBit true (notBits ys st).2).1 (constBit true (notBits ys st).2).2).2
  omega

lemma BState_bound_muxBits (sel : ℕ) (xs ys : List ℕ) (st : BState) (h : xs.length = ys.length) :
    (muxBits sel xs ys st).2.1 = st.1 + 3 * xs.length ∧
    (muxBits sel xs ys st).2.2.length = st.2.length + 5 * xs.length := by
  induction xs generalizing ys st with
  | nil => cases ys with
      | nil => simp [muxBits]
      | cons _ _ => simp at h
  | cons x xs ih => cases ys with
      | nil => simp at h
      | cons y ys =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at h
          rw [muxBits_cons]; dsimp only
          have h1 := BState_bound_muxBit sel x y st
          have h2 := ih ys (muxBit sel x y st).2 h
          simp only [List.length_cons] at *
          omega

/-! `mulBits` -/

def mulBitsStep (z0 : ℕ) (ysPad : List ℕ) (acc : List ℕ × BState) (x : ℕ) : List ℕ × BState :=
  let L := ysPad.length
  let shifted := z0 :: acc.1.take (L - 1)
  let added := addBitsAux shifted ysPad z0 acc.2
  muxBits x added.1.1 shifted added.2

def mulBits (xs ys : List ℕ) (st : BState) : List ℕ × BState :=
  if xs.isEmpty then
    let cz := constBit false st
    (List.replicate ys.length cz.1, cz.2)
  else
    let cz := constBit false st
    let z0 := cz.1
    let ysPad := ys ++ List.replicate xs.length z0
    let acc0 := List.replicate ysPad.length z0
    xs.reverse.foldl (mulBitsStep z0 ysPad) (acc0, cz.2)

lemma mulBits_spec (xs ys : List ℕ) (st : BState)
    (hxs : ∀ x ∈ xs, x < st.1) (hys : ∀ y ∈ ys, y < st.1) :
    (mulBits xs ys st).1.length = xs.length + ys.length ∧
    (∀ w ∈ (mulBits xs ys st).1, w < (mulBits xs ys st).2.1) ∧
    (mulBits xs ys st).2.1 ≤ st.1 + 1 + 8 * xs.length * (xs.length + ys.length) ∧
    (mulBits xs ys st).2.2.length ≤ st.2.length + 1 + 13 * xs.length * (xs.length + ys.length) ∧
    BInv st (mulBits xs ys st).2 (fun σ σ' =>
      bitsVal σ' (mulBits xs ys st).1 = bitsVal σ xs * bitsVal σ ys) := by
  by_cases hnil : xs = []
  · subst hnil
    simp only [mulBits, List.isEmpty_nil, ↓reduceIte]
    obtain ⟨hz, hcz⟩ := constBit_spec false st
    have hb := BState_bound_constBit false st
    refine ⟨by simp, fun w hw => ?_, by simp [hb.1], by simp [hb.2],
      BInv_weaken hcz fun σ σ' hq => ?_⟩
    · rw [List.mem_replicate] at hw; exact hw.2 ▸ hz
    · rw [bitsVal_replicate_false _ _ hq, bitsVal_nil, zero_mul]
  · have hxs_pos : 1 ≤ xs.length := List.length_pos_of_ne_nil hnil
    set cz := constBit false st
    set z0 := cz.1
    set ysPad := ys ++ List.replicate xs.length z0
    set L := ysPad.length
    set acc0 := List.replicate L z0
    have hL_eq : L = xs.length + ys.length := by
      dsimp only [L, ysPad]; simp [List.length_replicate, add_comm]
    have h1L : 1 ≤ L := by omega
    obtain ⟨hz0_lt, hcz⟩ := constBit_spec false st
    have hcz_bnd := BState_bound_constBit false st
    have hfold : ∀ (ls : List ℕ), ls.length ≤ xs.length → (∀ x ∈ ls, x < st.1) →
        let res := ls.foldl (mulBitsStep z0 ysPad) (acc0, cz.2)
        res.1.length = L ∧
        (∀ w ∈ res.1, w < res.2.1) ∧
        res.2.1 = cz.2.1 + 8 * L * ls.length ∧
        res.2.2.length = cz.2.2.length + 13 * L * ls.length ∧
        BInv cz.2 res.2 (fun σ σ' =>
          σ z0 = false →
          (∀ y ∈ ys, σ y = σ y) →
          bitsVal σ' res.1 = bitsVal σ ls.reverse * bitsVal σ ys) := by
      intro ls
      induction ls using List.reverseRecOn with
      | nil =>
          intro _ _
          refine ⟨by simp [acc0], fun w hw => ?_, by simp, by simp,
            BInv_weaken (BInv_refl_eq cz.2) ?_⟩
          · simp only [List.foldl_nil] at hw
            rw [List.mem_replicate] at hw; rw [hw.2]; exact hz0_lt
          · rintro σ σ' rfl hz0 _
            simp only [List.foldl_nil, acc0]
            rw [bitsVal_replicate_false _ z0 hz0, List.reverse_nil, bitsVal_nil, zero_mul]
      | append_singleton ls x ih =>
          intro hlen hmem
          have hlen_pre : ls.length ≤ xs.length := by simp at hlen; omega
          have hmem_pre : ∀ a ∈ ls, a < st.1 := fun a ha => hmem a (List.mem_append_left [x] ha)
          have hx_lt : x < st.1 := hmem x (List.mem_append_right ls (List.mem_singleton_self x))
          obtain ⟨hl_pre, hm_pre, hw_pre, hg_pre, hi_pre⟩ := ih hlen_pre hmem_pre
          set r_pre := ls.foldl (mulBitsStep z0 ysPad) (acc0, cz.2)
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          dsimp only [mulBitsStep]
          set shifted := z0 :: r_pre.1.take (L - 1)
          have hsh_len : shifted.length = L := by
            dsimp only [shifted]; rw [List.length_cons, List.length_take_of_le (by omega)]; omega
          have hsh_mem : ∀ w ∈ shifted, w < r_pre.2.1 := by
            intro w hw
            rcases List.mem_cons.mp hw with rfl | hw
            · exact lt_of_lt_of_le hz0_lt hi_pre.1
            · exact hm_pre w (List.mem_of_mem_take hw)
          have hyp_mem : ∀ w ∈ ysPad, w < r_pre.2.1 := by
            intro w hw
            rcases List.mem_append.mp hw with hw | hw
            · exact lt_of_lt_of_le (lt_of_lt_of_le (hys w hw) hcz.1) hi_pre.1
            · rw [List.mem_replicate] at hw; exact hw.2 ▸ lt_of_lt_of_le hz0_lt hi_pre.1
          have hz0_pre : z0 < r_pre.2.1 := lt_of_lt_of_le hz0_lt hi_pre.1
          have hx_pre : x < r_pre.2.1 := lt_of_lt_of_le (lt_of_lt_of_le hx_lt hcz.1) hi_pre.1
          set added := addBitsAux shifted ysPad z0 r_pre.2
          obtain ⟨ha_len, ha_mem, _, hi_add⟩ :=
            addBitsAux_spec shifted ysPad z0 r_pre.2 hsh_len hsh_mem hyp_mem hz0_pre
          have hb_add := BState_bound_addBitsAux shifted ysPad z0 r_pre.2 hsh_len
          set muxed := muxBits x added.1.1 shifted added.2
          obtain ⟨hm_len, hm_mem, hi_mux⟩ := muxBits_spec x added.1.1 shifted added.2
            ha_len (lt_of_lt_of_le hx_pre hi_add.1) ha_mem
            (fun w hw => lt_of_lt_of_le (hsh_mem w hw) hi_add.1)
          have hb_mux := BState_bound_muxBits x added.1.1 shifted added.2 ha_len
          refine ⟨hm_len.trans (ha_len.trans hsh_len), hm_mem, ?_, ?_, ?_⟩
          · rw [hb_mux.1, hb_add.1, ha_len, hsh_len, hw_pre, List.length_append, List.length_singleton]
            ring
          · rw [hb_mux.2, hb_add.2, ha_len, hsh_len, hg_pre, List.length_append, List.length_singleton]
            ring
          · refine BInv_weaken (BInv_trans (BInv_trans hi_pre hi_add) hi_mux) ?_
            rintro σ₁ σ₃ ⟨σ₂, h12, _, h23, ⟨σm, h0m, _, hm2, hqm, hq_add⟩, hq_mux⟩ hz0₁ _
            have hz0m : σm z0 = false := by rw [h0m z0 hz0_lt]; exact hz0₁
            have hx_m : σm x = σ₁ x := h0m x (lt_of_lt_of_le hx_lt hcz.1)
            have hx_2 : σ₂ x = σ₁ x := by rw [hm2 x hx_pre]; exact hx_m
            have hsh_m : bitsVal σm shifted = 2 * bitsVal σm r_pre.1 := by
              have hval_lt : bitsVal σm r_pre.1 < 2 ^ (L - 1) := by
                rw [hqm hz0₁ (fun _ _ => rfl)]
                have hls_len : ls.length ≤ xs.length - 1 := by simp at hlen; omega
                have hrev_lt : bitsVal σ₁ ls.reverse < 2 ^ (xs.length - 1) :=
                  lt_of_lt_of_le (by simpa [List.length_reverse] using bitsVal_lt σ₁ ls.reverse)
                    (Nat.pow_le_pow_right (by norm_num) hls_len)
                have hys_lt : bitsVal σ₁ ys < 2 ^ ys.length := bitsVal_lt σ₁ ys
                have hmul := Nat.mul_lt_mul_of_lt_of_lt hrev_lt hys_lt
                rw [← pow_add, show xs.length - 1 + ys.length = L - 1 by rw [hL_eq]; omega] at hmul
                exact hmul
              dsimp only [shifted]
              rw [bitsVal_take_cons_eq hz0m h1L, bitsVal_take_eq_of_lt σm r_pre.1 (L - 1) hval_lt]
            have hsh_2 : bitsVal σ₂ shifted = bitsVal σm shifted :=
              bitsVal_congr fun w hw => hm2 w (hsh_mem w hw)
            have hys_m : bitsVal σm ysPad = bitsVal σ₁ ys := by
              dsimp only [ysPad]
              rw [bitsVal_append', bitsVal_replicate_false _ z0 hz0m, mul_zero, add_zero]
              exact bitsVal_congr fun y hy => h0m y (lt_of_lt_of_le (hys y hy) hcz.1)
            have hadd_2 : bitsVal σ₂ added.1.1 = bitsVal σm shifted + bitsVal σ₁ ys := by
              have hlt_L : bitsVal σm shifted + bitsVal σ₁ ys < 2 ^ L := by
                rw [hsh_m, hqm hz0₁ (fun _ _ => rfl)]
                have hls_len : ls.length + 1 ≤ xs.length := by simp at hlen; omega
                have hrev_lt : bitsVal σ₁ ls.reverse ≤ 2 ^ ls.length - 1 := by
                  have := bitsVal_lt σ₁ ls.reverse; rw [List.length_reverse] at this; omega
                have hys_lt : bitsVal σ₁ ys ≤ 2 ^ ys.length - 1 := by
                  have := bitsVal_lt σ₁ ys; omega
                have hle : (2 * bitsVal σ₁ ls.reverse + 1) * bitsVal σ₁ ys ≤
                    (2 ^ (ls.length + 1) - 1) * (2 ^ ys.length - 1) := by
                  apply Nat.mul_le_mul
                  · have : 1 ≤ 2 ^ ls.length := Nat.one_le_two_pow
                    rw [pow_succ']; omega
                  · exact hys_lt
                have hlt1 : (2 ^ (ls.length + 1) - 1) * (2 ^ ys.length - 1) <
                    2 ^ (ls.length + 1) * 2 ^ ys.length :=
                  Nat.mul_lt_mul_of_lt_of_lt
                    (by have : 1 ≤ 2 ^ (ls.length + 1) := Nat.one_le_two_pow; omega)
                    (by have : 1 ≤ 2 ^ ys.length := Nat.one_le_two_pow; omega)
                rw [← pow_add] at hlt1
                have hpow_le : 2 ^ (ls.length + 1 + ys.length) ≤ 2 ^ L :=
                  Nat.pow_le_pow_right (by norm_num) (by rw [hL_eq]; omega)
                have hmul_eq : 2 * (bitsVal σ₁ ls.reverse * bitsVal σ₁ ys) + bitsVal σ₁ ys =
                    (2 * bitsVal σ₁ ls.reverse + 1) * bitsVal σ₁ ys := by ring
                omega
              have hcarry : σ₂ added.1.2 = false := by
                by_contra hnt
                have hct : σ₂ added.1.2 = true := Bool.eq_true_of_not_eq_false hnt
                have hq_eq : bitsVal σ₂ added.1.1 + 2 ^ L = bitsVal σm shifted + bitsVal σ₁ ys := by
                  have h1 := hq_add
                  rw [hsh_len, hys_m, hz0m, hct] at h1
                  simpa using h1
                omega
              rw [hsh_len, hys_m, hz0m, hcarry] at hq_add
              simpa using hq_add
            rw [hq_mux, hx_2, hadd_2, hsh_2, hsh_m, hqm hz0₁ (fun _ _ => rfl),
              bitsVal_rev_append_singleton]
            cases σ₁ x <;> simp <;> ring
    have hrev_len : xs.reverse.length ≤ xs.length := by simp
    have hrev_mem : ∀ x ∈ xs.reverse, x < st.1 := fun x hx => hxs x (List.mem_reverse.mp hx)
    obtain ⟨hl_f, hm_f, hw_f, hg_f, hi_f⟩ := hfold xs.reverse hrev_len hrev_mem
    have hmul_eq : mulBits xs ys st = xs.reverse.foldl (mulBitsStep z0 ysPad) (acc0, cz.2) := by
      dsimp only [mulBits]; rw [if_neg (by simp [hnil])]
    rw [hmul_eq]
    refine ⟨hl_f.trans hL_eq, hm_f, ?_, ?_, BInv_weaken (BInv_trans hcz hi_f) ?_⟩
    · have hcz_w : cz.2.1 = st.1 + 1 := hcz_bnd.1
      have hcomm : 8 * (xs.length + ys.length) * xs.length = 8 * xs.length * (xs.length + ys.length) := by ring
      rw [hw_f, hcz_w, hL_eq, List.length_reverse, hcomm]
    · have hcz_g : cz.2.2.length ≤ st.2.length + 1 := hcz_bnd.2
      have hcomm : 13 * (xs.length + ys.length) * xs.length = 13 * xs.length * (xs.length + ys.length) := by ring
      rw [hg_f, hL_eq, List.length_reverse, hcomm]
      omega
    · rintro σ σ₂ ⟨σ₁, h01, _, h12, hq1, hq2⟩
      have hxs1 : bitsVal σ₁ xs = bitsVal σ xs := bitsVal_congr fun x hx => h01 x (hxs x hx)
      have hys1 : bitsVal σ₁ ys = bitsVal σ ys := bitsVal_congr fun y hy => h01 y (hys y hy)
      have hres := hq2 hq1 (fun _ _ => rfl)
      simp only [List.reverse_reverse] at hres
      rw [hres, hxs1, hys1]

/-! `divModConstBits` (returns `(qBits, rBits)` with `q = A / N`, `r = A % N`) -/

def divModStep (z0 : ℕ) (nExt : List ℕ) (acc : (List ℕ × List ℕ) × BState) (b : ℕ) :
    (List ℕ × List ℕ) × BState :=
  let W := nExt.length - 1
  let remExt := b :: acc.1.2
  let sub := subLtBits remExt nExt acc.2
  let rem := muxBits sub.1.2 (remExt.take W) (sub.1.1.take W) sub.2
  let qbit := notBit sub.1.2 rem.2
  ((qbit.1 :: acc.1.1, rem.1), qbit.2)

def divModConstBits (aBits : List ℕ) (nBits : List Bool) (st : BState) : (List ℕ × List ℕ) × BState :=
  let cz := constBit false st
  let z0 := cz.1
  let nConst := constBits nBits cz.2
  let nExt := nConst.1 ++ [z0]
  let rem0 := List.replicate nBits.length z0
  aBits.reverse.foldl (divModStep z0 nExt) (([], rem0), nConst.2)

lemma divModConstBits_spec (aBits : List ℕ) (nBits : List Bool) (st : BState)
    (hN_pos : 1 ≤ boolsVal nBits) (ha : ∀ a ∈ aBits, a < st.1) :
    let res := divModConstBits aBits nBits st
    res.1.1.length = aBits.length ∧
    res.1.2.length = nBits.length ∧
    (∀ q ∈ res.1.1, q < res.2.1) ∧
    (∀ r ∈ res.1.2, r < res.2.1) ∧
    res.2.1 ≤ st.1 + 1 + nBits.length + aBits.length * (9 * nBits.length + 9) ∧
    res.2.2.length ≤ st.2.length + 1 + nBits.length + aBits.length * (15 * nBits.length + 15) ∧
    BInv st res.2 (fun σ σ' =>
      bitsVal σ' res.1.1 = bitsVal σ aBits / boolsVal nBits ∧
      bitsVal σ' res.1.2 = bitsVal σ aBits % boolsVal nBits) := by
  set W := nBits.length
  set N := boolsVal nBits
  have hN_lt : N < 2 ^ W := boolsVal_lt nBits
  set cz := constBit false st
  set z0 := cz.1
  obtain ⟨hz0_lt, hcz⟩ := constBit_spec false st
  have hcz_b := BState_bound_constBit false st
  set nConst := constBits nBits cz.2
  obtain ⟨hn_len, hn_mem, hn_inv⟩ := constBits_spec nBits cz.2
  have hn_b := BState_bound_constBits nBits cz.2
  set nExt := nConst.1 ++ [z0]
  have hnExt_len : nExt.length = W + 1 := by
    dsimp only [nExt, W]; rw [List.length_append, List.length_singleton, hn_len]
  have hnExt_mem : ∀ w ∈ nExt, w < nConst.2.1 := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact hn_mem w hw
    · rw [List.mem_singleton] at hw; exact hw ▸ lt_of_lt_of_le hz0_lt hn_inv.1
  set rem0 := List.replicate W z0
  have hfold : ∀ (ls : List ℕ), (∀ a ∈ ls, a < st.1) →
      let res := ls.foldl (divModStep z0 nExt) (([], rem0), nConst.2)
      res.1.1.length = ls.length ∧
      res.1.2.length = W ∧
      (∀ q ∈ res.1.1, q < res.2.1) ∧
      (∀ r ∈ res.1.2, r < res.2.1) ∧
      res.2.1 = nConst.2.1 + ls.length * (9 * W + 9) ∧
      res.2.2.length ≤ nConst.2.2.length + ls.length * (15 * W + 15) ∧
      BInv nConst.2 res.2 (fun σ σ' =>
        σ z0 = false →
        bitsVal σ nConst.1 = N →
        bitsVal σ' res.1.2 < N ∧
        bitsVal σ ls.reverse = bitsVal σ' res.1.1 * N + bitsVal σ' res.1.2) := by
    intro ls
    induction ls using List.reverseRecOn with
    | nil =>
        intro _
        refine ⟨rfl, by simp [rem0], by simp, fun r hr => ?_, by simp, by simp,
          BInv_weaken (BInv_refl_eq nConst.2) ?_⟩
        · simp only [List.foldl_nil] at hr
          rw [List.mem_replicate] at hr; rw [hr.2]; exact lt_of_lt_of_le hz0_lt hn_inv.1
        · rintro σ σ' rfl hz0 _
          simp only [List.foldl_nil, rem0, bitsVal_nil, zero_mul, zero_add]
          rw [bitsVal_replicate_false _ z0 hz0]
          exact ⟨hN_pos, rfl⟩
    | append_singleton ls b ih =>
        intro hmem
        have hmem_pre : ∀ a ∈ ls, a < st.1 := fun a ha => hmem a (List.mem_append_left [b] ha)
        have hb_lt : b < st.1 := hmem b (List.mem_append_right ls (List.mem_singleton_self b))
        obtain ⟨hl_q, hl_r, hm_q, hm_r, hw_pre, hg_pre, hi_pre⟩ := ih hmem_pre
        set r_pre := ls.foldl (divModStep z0 nExt) (([], rem0), nConst.2)
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp only [divModStep]
        have hW_eq : nExt.length - 1 = W := by rw [hnExt_len]; omega
        set remExt := b :: r_pre.1.2
        have hremExt_len : remExt.length = nExt.length := by
          simp [remExt, hl_r, hnExt_len]
        have hremExt_mem : ∀ w ∈ remExt, w < r_pre.2.1 := by
          intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · exact lt_of_lt_of_le (lt_of_lt_of_le hb_lt (hcz.1.trans hn_inv.1)) hi_pre.1
          · exact hm_r w hw
        have hnExt_mem_pre : ∀ w ∈ nExt, w < r_pre.2.1 :=
          fun w hw => lt_of_lt_of_le (hnExt_mem w hw) hi_pre.1
        set sub := subLtBits remExt nExt r_pre.2
        obtain ⟨hs_len, hs_mem, hlt_lt, hi_sub⟩ :=
          subLtBits_spec remExt nExt r_pre.2 hremExt_len hremExt_mem hnExt_mem_pre
        have hb_sub := BState_bound_subLtBits remExt nExt r_pre.2 hremExt_len
        have htake1_len : (remExt.take (nExt.length - 1)).length = W := by
          rw [hW_eq, List.length_take_of_le (by rw [hremExt_len, hnExt_len]; omega)]
        have htake2_len : (sub.1.1.take (nExt.length - 1)).length = W := by
          rw [hW_eq, List.length_take_of_le (by rw [hs_len, hremExt_len, hnExt_len]; omega)]
        set rem := muxBits sub.1.2 (remExt.take (nExt.length - 1)) (sub.1.1.take (nExt.length - 1)) sub.2
        obtain ⟨hmux_len, hmux_mem, hi_mux⟩ := muxBits_spec sub.1.2
          (remExt.take (nExt.length - 1)) (sub.1.1.take (nExt.length - 1)) sub.2
          (htake1_len.trans htake2_len.symm) hlt_lt
          (fun w hw => lt_of_lt_of_le (hremExt_mem w (List.mem_of_mem_take hw)) hi_sub.1)
          (fun w hw => hs_mem w (List.mem_of_mem_take hw))
        have hb_mux := BState_bound_muxBits sub.1.2 (remExt.take (nExt.length - 1))
          (sub.1.1.take (nExt.length - 1)) sub.2 (htake1_len.trans htake2_len.symm)
        set qbit := notBit sub.1.2 rem.2
        obtain ⟨hqbit_lt, hi_qbit⟩ := notBit_spec (st := rem.2) (lt_of_lt_of_le hlt_lt hi_mux.1)
        have hb_qbit := BState_bound_notBit sub.1.2 rem.2
        refine ⟨by rw [List.length_cons, hl_q, List.length_append, List.length_singleton],
          hmux_len.trans htake1_len, ?_, ?_, ?_, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact hqbit_lt
          · exact lt_of_lt_of_le (hm_q q hq) (hi_sub.1.trans (hi_mux.1.trans hi_qbit.1))
        · intro r hr
          exact lt_of_lt_of_le (hmux_mem r hr) hi_qbit.1
        · rw [hb_qbit.1, hb_mux.1, htake1_len, hb_sub.1, hremExt_len, hnExt_len, hw_pre,
            List.length_append, List.length_singleton]
          ring
        · have hb_s2 : sub.2.2.length ≤ r_pre.2.2.length + 10 * remExt.length + 3 := hb_sub.2
          have hdist : (ls.length + 1) * (15 * W + 15) = ls.length * (15 * W + 15) + (15 * W + 15) := by ring
          rw [hb_qbit.2, hb_mux.2, htake1_len]
          rw [hremExt_len, hnExt_len] at hb_s2
          rw [List.length_append, List.length_singleton, hdist]
          omega
        · refine BInv_weaken (BInv_trans (BInv_trans (BInv_trans hi_pre hi_sub) hi_mux) hi_qbit) ?_
          rintro σ₁ σ₄ ⟨σ₃, h13, _, h34, ⟨σ₂, h12, _, h23, ⟨σm, h0m, _, hm2, hqm, hq_sub⟩, hq_mux⟩, hq_qbit⟩
            hz0₁ hnConst₁
          obtain ⟨hrem_lt, hdiv_pre⟩ := hqm hz0₁ hnConst₁
          have hz0m : σm z0 = false := by rw [h0m z0 (lt_of_lt_of_le hz0_lt hn_inv.1)]; exact hz0₁
          have hnExt_val : bitsVal σm nExt = N := by
            dsimp only [nExt]
            rw [bitsVal_append', bitsVal_cons, bitsVal_nil, hz0m]
            simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
            rw [← hnConst₁]
            exact bitsVal_congr fun w hw => h0m w (hn_mem w hw)
          have hremExt_val : bitsVal σm remExt = (if σ₁ b then 1 else 0) + 2 * bitsVal σm r_pre.1.2 := by
            dsimp only [remExt]
            rw [bitsVal_cons, h0m b (lt_of_lt_of_le hb_lt (hcz.1.trans hn_inv.1))]
          have hlt2_m : σ₂ sub.1.2 = decide (bitsVal σm remExt < N) := by
            rw [hq_sub.1, hnExt_val]
          have hlt3_2 : σ₃ sub.1.2 = σ₂ sub.1.2 := h23 sub.1.2 hlt_lt
          have hb_4 : σ₄ qbit.1 = !σ₂ sub.1.2 := by rw [hq_qbit, hlt3_2]
          have hrem4 : bitsVal σ₄ rem.1 = bitsVal σ₃ rem.1 :=
            bitsVal_congr fun r hr => h34 r (hmux_mem r hr)
          have hrem3 : bitsVal σ₃ rem.1 =
              if σ₂ sub.1.2 then bitsVal σ₂ (remExt.take (nExt.length - 1))
              else bitsVal σ₂ (sub.1.1.take (nExt.length - 1)) := hq_mux
          have htake1_2 : bitsVal σ₂ (remExt.take (nExt.length - 1)) =
              bitsVal σm (remExt.take (nExt.length - 1)) :=
            bitsVal_congr fun w hw => hm2 w (hremExt_mem w (List.mem_of_mem_take hw))
          have hq4_list : bitsVal σ₄ (qbit.1 :: r_pre.1.1) =
              (if σ₄ qbit.1 then 1 else 0) + 2 * bitsVal σm r_pre.1.1 := by
            rw [bitsVal_cons]
            congr 1; congr 1
            exact bitsVal_congr fun q hq => by
              rw [h34 q (lt_of_lt_of_le (hm_q q hq) (hi_sub.1.trans hi_mux.1)),
                  h23 q (lt_of_lt_of_le (hm_q q hq) hi_sub.1),
                  hm2 q (hm_q q hq)]
          have hrev_b : bitsVal σ₁ (ls ++ [b]).reverse =
              (if σ₁ b then 1 else 0) + 2 * bitsVal σ₁ ls.reverse :=
            bitsVal_rev_append_singleton σ₁ ls b
          rw [hrem4, hrem3, htake1_2, hq4_list, hb_4, hlt2_m]
          by_cases hcmp : bitsVal σm remExt < N
          · have htake_eq : bitsVal σm (remExt.take (nExt.length - 1)) = bitsVal σm remExt := by
              rw [hW_eq]
              exact bitsVal_take_eq_of_lt σm remExt W (lt_of_lt_of_le hcmp hN_lt.le)
            simp only [hcmp, decide_true, Bool.not_true, ↓reduceIte, Bool.false_eq_true, zero_add]
            rw [hrev_b, htake_eq, hremExt_val, hdiv_pre]
            exact ⟨by rwa [hremExt_val] at hcmp, by ring⟩
          · have hge : N ≤ bitsVal σm remExt := Nat.le_of_not_lt hcmp
            have hdiff_eq : bitsVal σ₂ sub.1.1 = bitsVal σm remExt - N := by
              have h := hq_sub.2 (by rw [hnExt_val]; exact hge)
              rwa [hnExt_val] at h
            have hdiff_lt : bitsVal σ₂ sub.1.1 < 2 ^ W := by
              rw [hdiff_eq]
              have : bitsVal σm remExt < 2 * N := by rw [hremExt_val]; cases σ₁ b <;> simp <;> omega
              omega
            have htake_eq : bitsVal σ₂ (sub.1.1.take (nExt.length - 1)) = bitsVal σ₂ sub.1.1 := by
              rw [hW_eq]
              exact bitsVal_take_eq_of_lt σ₂ sub.1.1 W hdiff_lt
            simp only [hcmp, decide_false, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
            rw [hrev_b, htake_eq, hdiff_eq, hremExt_val, hdiv_pre]
            have hsub_lt' : (if σ₁ b then 1 else 0) + 2 * bitsVal σm r_pre.1.2 - N < N := by
              rw [hremExt_val] at hcmp; cases σ₁ b <;> simp at hcmp ⊢ <;> omega
            refine ⟨hsub_lt', ?_⟩
            rw [hremExt_val] at hge
            cases hb : σ₁ b <;> simp only [hb, Bool.false_eq_true, ↓reduceIte, zero_add] at hge ⊢
            · have hmul2 : (1 + 2 * bitsVal σm r_pre.1.1) * N = N + 2 * (bitsVal σm r_pre.1.1 * N) := by ring
              rw [mul_add, hmul2]; omega
            · have hmul2 : (1 + 2 * bitsVal σm r_pre.1.1) * N = N + 2 * (bitsVal σm r_pre.1.1 * N) := by ring
              rw [mul_add, hmul2]; omega
  have hrev_mem : ∀ a ∈ aBits.reverse, a < st.1 := fun a h => ha a (List.mem_reverse.mp h)
  obtain ⟨hl_q, hl_r, hm_q, hm_r, hw_f, hg_f, hi_f⟩ := hfold aBits.reverse hrev_mem
  have hdiv_eq : divModConstBits aBits nBits st =
      aBits.reverse.foldl (divModStep z0 nExt) (([], rem0), nConst.2) := rfl
  rw [hdiv_eq]
  refine ⟨by rw [hl_q, List.length_reverse], hl_r, hm_q, hm_r, ?_, ?_,
    BInv_weaken (BInv_trans (BInv_trans hcz hn_inv) hi_f) ?_⟩
  · have hczw : cz.2.1 = st.1 + 1 := hcz_b.1
    have hnw : nConst.2.1 = cz.2.1 + nBits.length := hn_b.1
    rw [hw_f, hnw, hczw, List.length_reverse]
  · have hczg : cz.2.2.length ≤ st.2.length + 1 := hcz_b.2
    have hng : nConst.2.2.length ≤ cz.2.2.length + nBits.length := hn_b.2
    have hfin : (aBits.reverse.foldl (divModStep z0 nExt) (([], rem0), nConst.2)).2.2.length ≤
        nConst.2.2.length + aBits.length * (15 * nBits.length + 15) := by
      rw [← @List.length_reverse _ aBits]; exact hg_f
    exact Nat.le_trans hfin (Nat.add_le_add_right (by omega) _)
  · rintro σ σ₃ ⟨σ₂, h02, _, h23, ⟨σ₁, h01, _, h12, hq1, hq2⟩, hq3⟩
    have hz02 : σ₂ z0 = false := by rw [h12 z0 hz0_lt]; exact hq1
    have ha2 : bitsVal σ₂ aBits = bitsVal σ aBits :=
      bitsVal_congr fun a h => by rw [h12 a (lt_of_lt_of_le (ha a h) hcz.1), h01 a (ha a h)]
    obtain ⟨hr_lt, hmul_eq⟩ := hq3 hz02 hq2
    simp only [List.reverse_reverse, ha2] at hmul_eq
    have hdiv : bitsVal σ aBits / N = bitsVal σ₃ (aBits.reverse.foldl (divModStep z0 nExt) (([], rem0), nConst.2)).1.1 := by
      rw [hmul_eq, mul_comm, Nat.mul_add_div hN_pos, Nat.div_eq_of_lt hr_lt, add_zero]
    have hmod : bitsVal σ aBits % N = bitsVal σ₃ (aBits.reverse.foldl (divModStep z0 nExt) (([], rem0), nConst.2)).1.2 := by
      rw [hmul_eq, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
    exact ⟨hdiv.symm, hmod.symm⟩

/-! `roundDivConstBits`: computes `((a * N + 2^(t-1)) / 2^t) % 2^W` in `W` bits -/

/-! `shiftModConstBits`: computes `if y < N then (y ± (j % N)) % N else y` in `W` bits -/

def shiftRGate (d : ℕ) (g : RGate) : RGate :=
  (g.1, g.2.1 + d, g.2.2.1 + d, g.2.2.2 + d)

lemma RGate.Valid_shift {n s₀ d : ℕ} {g : RGate} (hg : g.Valid n s₀) :
    (shiftRGate d g).Valid (n + d) (s₀ + d) := by
  simp only [shiftRGate, RGate.Valid] at hg ⊢
  rcases hg with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  · exact Or.inl ⟨h0, by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨h0, by omega, by omega, by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨h0, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩)

lemma shiftRGate_eval_add (d : ℕ) (g : RGate) (σ : ℕ → Bool) (i : ℕ) :
    (shiftRGate d g).eval σ (i + d) = g.eval (fun j => σ (j + d)) i := by
  dsimp only [RGate.eval, shiftRGate]
  split_ifs with h0 h1 h2
  · by_cases hai : i = g.2.1
    · subst hai; simp
    · simp [hai, show i + d ≠ g.2.1 + d by omega]
  · by_cases hai : i = g.2.2.1
    · subst hai; simp [add_comm]
    · simp [hai, show i + d ≠ g.2.2.1 + d by omega]
  · by_cases hai : i = g.2.2.2
    · subst hai; simp [add_comm]
    · simp [hai, show i + d ≠ g.2.2.2 + d by omega]
  · rfl

lemma shiftRGate_eval_lt (d : ℕ) (g : RGate) (σ : ℕ → Bool) {i : ℕ} (hi : i < d) :
    (shiftRGate d g).eval σ i = σ i := by
  dsimp only [RGate.eval, shiftRGate]
  split_ifs <;> simp [show i ≠ g.2.1 + d by omega, show i ≠ g.2.2.1 + d by omega,
    show i ≠ g.2.2.2 + d by omega]

lemma evalRaw_shift_add (d : ℕ) (gs : List RGate) (σ : ℕ → Bool) (i : ℕ) :
    evalRaw (gs.map (shiftRGate d)) σ (i + d) = evalRaw gs (fun j => σ (j + d)) i := by
  induction gs generalizing σ with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.map_cons, evalRaw_cons, ih]
      congr 1; funext j; exact shiftRGate_eval_add d g σ j

lemma evalRaw_shift_lt (d : ℕ) (gs : List RGate) (σ : ℕ → Bool) {i : ℕ} (hi : i < d) :
    evalRaw (gs.map (shiftRGate d)) σ i = σ i := by
  induction gs generalizing σ with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.map_cons, evalRaw_cons, ih, shiftRGate_eval_lt d g σ hi]

lemma evalRaw_zipWith_cnot {out tgt : List ℕ} (hlen : out.length = tgt.length)
    (hnodup : tgt.Nodup) (hdisj : ∀ o ∈ out, ∀ t ∈ tgt, o ≠ t) (σ : ℕ → Bool) :
    (∀ k (hk : k < tgt.length),
      evalRaw (List.zipWith rgCnot out tgt) σ tgt[k] =
        xor (σ tgt[k]) (σ (out[k]'(hlen ▸ hk)))) ∧
    (∀ i, i ∉ tgt → evalRaw (List.zipWith rgCnot out tgt) σ i = σ i) := by
  induction out generalizing tgt σ with
  | nil =>
      cases tgt with
      | nil => simp [evalRaw]
      | cons _ _ => simp at hlen
  | cons o out ih =>
      cases tgt with
      | nil => simp at hlen
      | cons t tgt =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          have hnodup' : tgt.Nodup := (List.nodup_cons.mp hnodup).2
          have ht_not : t ∉ tgt := (List.nodup_cons.mp hnodup).1
          have hdisj' : ∀ o' ∈ out, ∀ t' ∈ tgt, o' ≠ t' :=
            fun o' ho t' ht => hdisj o' (List.mem_cons_of_mem o ho) t' (List.mem_cons_of_mem t ht)
          have heval1 : ∀ i, (rgCnot o t).eval σ i = if i = t then xor (σ t) (σ o) else σ i := by
            intro i; simp [RGate.eval, rgCnot]; split_ifs with h <;> simp [h]
          rw [List.zipWith_cons_cons, evalRaw_cons]
          obtain ⟨ih_k, ih_not⟩ := ih hlen hnodup' hdisj' ((rgCnot o t).eval σ)
          constructor
          · intro k hk
            cases k with
            | zero =>
                simp only [List.getElem_cons_zero]
                rw [ih_not t ht_not, heval1 t, if_pos rfl]
            | succ k =>
                have hk' : k < tgt.length := by simp at hk; omega
                simp only [List.getElem_cons_succ]
                rw [ih_k k hk']
                have htk_ne : tgt[k] ≠ t := fun heq => ht_not (heq ▸ List.getElem_mem hk')
                have hok_ne : out[k]'(hlen ▸ hk') ≠ t :=
                  hdisj _ (List.mem_cons_of_mem o (List.getElem_mem (hlen ▸ hk'))) t List.mem_cons_self
                rw [heval1 tgt[k], heval1 (out[k]'(hlen ▸ hk')), if_neg htk_ne, if_neg hok_ne]
          · intro i hi
            have hi_ne : i ≠ t := fun heq => hi (heq ▸ List.mem_cons_self)
            have hi_not : i ∉ tgt := fun hm => hi (List.mem_cons_of_mem t hm)
            rw [ih_not i hi_not, heval1 i, if_neg hi_ne]

lemma valid_zipWith_cnot {n : ℕ} {out tgt : List ℕ}
    (hout : ∀ o ∈ out, o < n) (htgt : ∀ t ∈ tgt, t < n)
    (hdisj : ∀ o ∈ out, ∀ t ∈ tgt, o ≠ t) :
    ∀ g ∈ List.zipWith rgCnot out tgt, g.Valid n 0 := by
  intro g hg
  rcases List.mem_iff_getElem.mp hg with ⟨k, hk, rfl⟩
  have hko : k < out.length := by simp at hk; exact hk.1
  have hkt : k < tgt.length := by simp at hk; exact hk.2
  simp only [List.getElem_zipWith, rgCnot]
  have ho_mem : out[k] ∈ out := List.getElem_mem hko
  have ht_mem : tgt[k] ∈ tgt := List.getElem_mem hkt
  exact Or.inr (Or.inl ⟨rfl, hout _ ho_mem, Nat.zero_le _, htgt _ ht_mem, hdisj _ ho_mem _ ht_mem⟩)

def swapPairGates (a b : ℕ) : List RGate :=
  [rgCnot a b, rgCnot b a, rgCnot a b]

def swapPairsRaw (xs ys : List ℕ) : List RGate :=
  (List.zipWith swapPairGates xs ys).flatten

lemma valid_swapPairsRaw {n : ℕ} {xs ys : List ℕ}
    (hxs : ∀ x ∈ xs, x < n) (hys : ∀ y ∈ ys, y < n)
    (hdisj : ∀ x ∈ xs, ∀ y ∈ ys, x ≠ y) :
    ∀ g ∈ swapPairsRaw xs ys, g.Valid n 0 := by
  intro g hg
  rw [swapPairsRaw, List.mem_flatten] at hg
  rcases hg with ⟨l, hl, hg⟩
  rcases List.mem_iff_getElem.mp hl with ⟨k, hk, rfl⟩
  have hkx : k < xs.length := by simp at hk; exact hk.1
  have hky : k < ys.length := by simp at hk; exact hk.2
  have hx_mem : xs[k] ∈ xs := List.getElem_mem hkx
  have hy_mem : ys[k] ∈ ys := List.getElem_mem hky
  have hne : xs[k] ≠ ys[k] := hdisj _ hx_mem _ hy_mem
  have hx := hxs _ hx_mem
  have hy := hys _ hy_mem
  simp only [List.getElem_zipWith, swapPairGates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact Or.inr (Or.inl ⟨rfl, hx, Nat.zero_le _, hy, hne⟩)
  · exact Or.inr (Or.inl ⟨rfl, hy, Nat.zero_le _, hx, hne.symm⟩)
  · exact Or.inr (Or.inl ⟨rfl, hx, Nat.zero_le _, hy, hne⟩)

lemma swapPairGates_length (xs ys : List ℕ) (h : xs.length = ys.length) :
    (swapPairsRaw xs ys).length = 3 * xs.length := by
  induction xs generalizing ys with
  | nil => cases ys with
      | nil => simp [swapPairsRaw]
      | cons _ _ => simp at h
  | cons x xs ih => cases ys with
      | nil => simp at h
      | cons y ys =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at h
          have hi := ih ys h
          simp only [swapPairsRaw, List.zipWith_cons_cons, List.flatten_cons, List.length_append,
            swapPairGates, List.length_cons, List.length_nil] at hi ⊢
          omega

lemma evalRaw_swapPairGates {a b : ℕ} (hne : a ≠ b) (σ : ℕ → Bool) :
    (evalRaw (swapPairGates a b) σ a = σ b) ∧
    (evalRaw (swapPairGates a b) σ b = σ a) ∧
    (∀ i, i ≠ a → i ≠ b → evalRaw (swapPairGates a b) σ i = σ i) := by
  simp only [swapPairGates, evalRaw_cons, evalRaw_nil, RGate.eval, rgCnot]
  refine ⟨?_, ?_, ?_⟩
  · simp [hne, hne.symm]; cases σ a <;> cases σ b <;> decide
  · simp [hne, hne.symm]
  · intro i hia hib; simp [hia, hib]

lemma evalRaw_swapPairsRaw {xs ys : List ℕ} (hlen : xs.length = ys.length)
    (hnx : xs.Nodup) (hny : ys.Nodup) (hdisj : ∀ x ∈ xs, ∀ y ∈ ys, x ≠ y) (σ : ℕ → Bool) :
    (∀ k (hk : k < xs.length),
      evalRaw (swapPairsRaw xs ys) σ xs[k] = σ (ys[k]'(hlen ▸ hk)) ∧
      evalRaw (swapPairsRaw xs ys) σ (ys[k]'(hlen ▸ hk)) = σ xs[k]) ∧
    (∀ i, i ∉ xs → i ∉ ys → evalRaw (swapPairsRaw xs ys) σ i = σ i) := by
  induction xs generalizing ys σ with
  | nil =>
      cases ys with
      | nil => simp [swapPairsRaw, evalRaw]
      | cons _ _ => simp at hlen
  | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          have hnx' := (List.nodup_cons.mp hnx).2
          have hx_not := (List.nodup_cons.mp hnx).1
          have hny' := (List.nodup_cons.mp hny).2
          have hy_not := (List.nodup_cons.mp hny).1
          have hdisj' : ∀ x' ∈ xs, ∀ y' ∈ ys, x' ≠ y' :=
            fun x' hx y' hy => hdisj x' (List.mem_cons_of_mem x hx) y' (List.mem_cons_of_mem y hy)
          have hxy : x ≠ y := hdisj x List.mem_cons_self y List.mem_cons_self
          have hx_ny : x ∉ ys := fun h => absurd rfl (hdisj x List.mem_cons_self x (List.mem_cons_of_mem y h))
          have hy_nx : y ∉ xs := fun h => absurd rfl (hdisj y (List.mem_cons_of_mem x h) y List.mem_cons_self)
          have happ : swapPairsRaw (x :: xs) (y :: ys) = swapPairGates x y ++ swapPairsRaw xs ys := rfl
          rw [happ, evalRaw_append]
          obtain ⟨hsp_x, hsp_y, hsp_other⟩ := evalRaw_swapPairGates hxy σ
          obtain ⟨ih_k, ih_not⟩ := ih hlen hnx' hny' hdisj' (evalRaw (swapPairGates x y) σ)
          constructor
          · intro k hk
            cases k with
            | zero =>
                simp only [List.getElem_cons_zero]
                rw [ih_not x hx_not hx_ny, ih_not y hy_nx hy_not, hsp_x, hsp_y]
                exact ⟨rfl, rfl⟩
            | succ k =>
                have hk' : k < xs.length := by simp at hk; omega
                simp only [List.getElem_cons_succ]
                obtain ⟨h1, h2⟩ := ih_k k hk'
                have hxk_nx : xs[k] ≠ x := fun h => hx_not (h ▸ List.getElem_mem hk')
                have hxk_ny : xs[k] ≠ y := hdisj _ (List.mem_cons_of_mem x (List.getElem_mem hk')) y List.mem_cons_self
                have hyk_nx : ys[k]'(hlen ▸ hk') ≠ x :=
                  (hdisj x List.mem_cons_self _ (List.mem_cons_of_mem y (List.getElem_mem (hlen ▸ hk')))).symm
                have hyk_ny : ys[k]'(hlen ▸ hk') ≠ y := fun h => hy_not (h ▸ List.getElem_mem (hlen ▸ hk'))
                rw [h1, h2, hsp_other _ hxk_nx hxk_ny, hsp_other _ hyk_nx hyk_ny]
                exact ⟨rfl, rfl⟩
          · intro i hix hiy
            have hix' : i ∉ xs := fun h => hix (List.mem_cons_of_mem x h)
            have hiy' : i ∉ ys := fun h => hiy (List.mem_cons_of_mem y h)
            have hix_ne : i ≠ x := fun h => hix (h ▸ List.mem_cons_self)
            have hiy_ne : i ≠ y := fun h => hiy (h ▸ List.mem_cons_self)
            rw [ih_not i hix' hiy', hsp_other i hix_ne hiy_ne]

/-! `xorComputeShifted`: XORs `d`-shifted `gs₀` outputs into `tgt < d` and uncomputes scratch ≥ d -/

def bennettCircuit (inWires gsF_out : List ℕ) (gsF : List RGate)
    (gsFinv_out : List ℕ) (gsFinv : List RGate) (M : ℕ) : List RGate :=
  let tmp := (List.range inWires.length).map (· + M)
  (gsF ++ List.zipWith rgCnot gsF_out tmp ++ gsF.reverse) ++
  swapPairsRaw inWires tmp ++
  (gsFinv ++ List.zipWith rgCnot gsFinv_out tmp ++ gsFinv.reverse)

lemma valid_bennettCircuit {s₀ M : ℕ} {inWires outF outFinv : List ℕ} {gsF gsFinv : List RGate}
    (hs₀ : s₀ ≤ M) (hin : ∀ w ∈ inWires, w < s₀)
    (hgsF : ∀ g ∈ gsF, g.Valid M s₀) (houtF : ∀ o ∈ outF, o < M)
    (hgsFinv : ∀ g ∈ gsFinv, g.Valid M s₀) (houtFinv : ∀ o ∈ outFinv, o < M) :
    ∀ g ∈ bennettCircuit inWires outF gsF outFinv gsFinv M, g.Valid (M + inWires.length) 0 := by
  intro g hg
  set tmp := (List.range inWires.length).map (· + M)
  have htmp_mem : ∀ w ∈ tmp, M ≤ w ∧ w < M + inWires.length := by
    intro w hw; rcases List.mem_map.mp hw with ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk; omega
  have hMle : M ≤ M + inWires.length := Nat.le_add_right M _
  have hdisj_in_tmp : ∀ x ∈ inWires, ∀ y ∈ tmp, x ≠ y := by
    intro x hx y hy; have := hin x hx; have := (htmp_mem y hy).1; omega
  have hdisj_outF_tmp : ∀ o ∈ outF, ∀ y ∈ tmp, o ≠ y := by
    intro o ho y hy; have := houtF o ho; have := (htmp_mem y hy).1; omega
  have hdisj_outFi_tmp : ∀ o ∈ outFinv, ∀ y ∈ tmp, o ≠ y := by
    intro o ho y hy; have := houtFinv o ho; have := (htmp_mem y hy).1; omega
  simp only [bennettCircuit, List.mem_append, List.mem_reverse] at hg
  rcases hg with ((hg | hg) | hg)
  · rcases hg with (hg | hg) | hg
    · exact RGate.Valid_mono (hgsF g hg) hMle (Nat.zero_le _)
    · exact valid_zipWith_cnot (fun o ho => lt_of_lt_of_le (houtF o ho) hMle)
        (fun y hy => (htmp_mem y hy).2) hdisj_outF_tmp g hg
    · exact RGate.Valid_mono (hgsF g hg) hMle (Nat.zero_le _)
  · exact valid_swapPairsRaw (fun x hx => lt_of_lt_of_le (hin x hx) (hs₀.trans hMle))
      (fun y hy => (htmp_mem y hy).2) hdisj_in_tmp g hg
  · rcases hg with (hg | hg) | hg
    · exact RGate.Valid_mono (hgsFinv g hg) hMle (Nat.zero_le _)
    · exact valid_zipWith_cnot (fun o ho => lt_of_lt_of_le (houtFinv o ho) hMle)
        (fun y hy => (htmp_mem y hy).2) hdisj_outFi_tmp g hg
    · exact RGate.Valid_mono (hgsFinv g hg) hMle (Nat.zero_le _)

lemma evalRaw_stage_xor_uncompute {s₀ M : ℕ} (_ : s₀ ≤ M)
    {gs : List RGate} (hgs : ∀ g ∈ gs, g.Valid M s₀)
    {out tmp : List ℕ} (hlen : out.length = tmp.length) (hnodup : tmp.Nodup)
    (hout : ∀ o ∈ out, o < M) (htmp : ∀ t ∈ tmp, M ≤ t)
    (σ : ℕ → Bool) :
    let stage := gs ++ List.zipWith rgCnot out tmp ++ gs.reverse
    (∀ i, i < M → evalRaw stage σ i = σ i) ∧
    (∀ k (hk : k < tmp.length), evalRaw stage σ tmp[k] = xor (σ tmp[k]) (evalRaw gs σ (out[k]'(hlen ▸ hk)))) ∧
    (∀ i, M ≤ i → i ∉ tmp → evalRaw stage σ i = σ i) := by
  dsimp only
  rw [evalRaw_append, evalRaw_append]
  set σ₁ := evalRaw gs σ
  set σ₂ := evalRaw (List.zipWith rgCnot out tmp) σ₁
  have hgs0 : ∀ g ∈ gs, g.Valid M 0 := fun g hg => RGate.Valid_mono (hgs g hg) le_rfl (Nat.zero_le _)
  have hdisj : ∀ o ∈ out, ∀ t ∈ tmp, o ≠ t :=
    fun o ho t ht => by have := hout o ho; have := htmp t ht; omega
  obtain ⟨hcnot_k, hcnot_not⟩ := evalRaw_zipWith_cnot hlen hnodup hdisj σ₁
  have hσ₂_ltM : ∀ i, i < M → σ₂ i = σ₁ i :=
    fun i hi => hcnot_not i (fun ht => by have := htmp i ht; omega)
  have hrev_congr : ∀ i, i < M → evalRaw gs.reverse σ₂ i = σ i := by
    intro i hi
    have h_eq := evalRaw_congr_lt gs.reverse (fun g hg => hgs0 g (List.mem_reverse.mp hg)) σ₂ σ₁ hσ₂_ltM i hi
    rw [h_eq, evalRaw_reverse gs hgs0]
  have hrev_ge : ∀ i, M ≤ i → evalRaw gs.reverse σ₂ i = σ₂ i :=
    fun i hi => evalRaw_ge gs.reverse (fun g hg => hgs0 g (List.mem_reverse.mp hg)) σ₂ hi
  refine ⟨hrev_congr, ?_, ?_⟩
  · intro k hk
    have htk : M ≤ tmp[k] := htmp _ (List.getElem_mem hk)
    rw [hrev_ge _ htk]
    have htk_eq : σ₁ tmp[k] = σ tmp[k] := evalRaw_ge gs hgs0 σ htk
    dsimp only [σ₂]
    rw [hcnot_k k hk, htk_eq]
  · intro i hi hnot
    have hge1 : σ₁ i = σ i := evalRaw_ge gs hgs0 σ hi
    rw [hrev_ge i hi]
    dsimp only [σ₂]
    rw [hcnot_not i hnot, hge1]

lemma evalRaw_bennettCircuit (Good : (ℕ → Bool) → Prop) {s₀ M : ℕ} (hs₀ : s₀ ≤ M)
    {inWires outF outFinv : List ℕ} {gsF gsFinv : List RGate}
    (hin : ∀ w ∈ inWires, w < s₀) (hnodup : inWires.Nodup)
    (hF : ∀ g ∈ gsF, g.Valid M s₀) (houtF : ∀ o ∈ outF, o < M) (hlenF : outF.length = inWires.length)
    (hFi : ∀ g ∈ gsFinv, g.Valid M s₀) (houtFi : ∀ o ∈ outFinv, o < M) (hlenFi : outFinv.length = inWires.length)
    (f : (ℕ → Bool) → List Bool)
    (hf_len : ∀ σ, (f σ).length = inWires.length)
    (hF_sem : ∀ σ, Good σ → (∀ i, s₀ ≤ i → σ i = false) →
      ∀ k (hk : k < inWires.length),
        evalRaw gsF σ (outF[k]'(hlenF ▸ hk)) = (f σ)[k]'(by rw [hf_len]; exact hk))
    (hFi_sem : ∀ σ, (∀ i, s₀ ≤ i → σ i = false) →
      ∀ (σ₀ : ℕ → Bool), Good σ₀ → (∀ i, s₀ ≤ i → σ₀ i = false) →
      (∀ i, i < s₀ → i ∉ inWires → σ i = σ₀ i) →
      (∀ k (hk : k < inWires.length), σ inWires[k] = (f σ₀)[k]'(by rw [hf_len]; exact hk)) →
      ∀ k (hk : k < inWires.length),
        evalRaw gsFinv σ (outFinv[k]'(hlenFi ▸ hk)) = σ₀ inWires[k])
    (σ : ℕ → Bool) (hg : Good σ) (hzero : ∀ i, s₀ ≤ i → σ i = false) :
    (∀ k (hk : k < inWires.length),
      evalRaw (bennettCircuit inWires outF gsF outFinv gsFinv M) σ inWires[k] =
        (f σ)[k]'(by rw [hf_len]; exact hk)) ∧
    (∀ i, i < s₀ → i ∉ inWires →
      evalRaw (bennettCircuit inWires outF gsF outFinv gsFinv M) σ i = σ i) ∧
    (∀ i, s₀ ≤ i →
      evalRaw (bennettCircuit inWires outF gsF outFinv gsFinv M) σ i = false) := by
  set tmp := (List.range inWires.length).map (· + M)
  have htmp_len : tmp.length = inWires.length := by simp [tmp]
  have htmp_nodup : tmp.Nodup :=
    List.Nodup.map (fun a b h => by omega) List.nodup_range
  have htmp_ge : ∀ t ∈ tmp, M ≤ t := by
    intro t ht; rcases List.mem_map.mp ht with ⟨k, _, rfl⟩; omega
  have hdisj_in_tmp : ∀ x ∈ inWires, ∀ y ∈ tmp, x ≠ y :=
    fun x hx y hy => by have := hin x hx; have := htmp_ge y hy; omega
  set σ₁ := evalRaw (gsF ++ List.zipWith rgCnot outF tmp ++ gsF.reverse) σ
  set σ₂ := evalRaw (swapPairsRaw inWires tmp) σ₁
  set σ₃ := evalRaw (gsFinv ++ List.zipWith rgCnot outFinv tmp ++ gsFinv.reverse) σ₂
  have hben_eq : evalRaw (bennettCircuit inWires outF gsF outFinv gsFinv M) σ = σ₃ := by
    dsimp only [bennettCircuit, σ₃, σ₂, σ₁, tmp]
    rw [evalRaw_append]; congr 1; rw [evalRaw_append]
  obtain ⟨h1_lt, h1_tmp, h1_ge⟩ := evalRaw_stage_xor_uncompute hs₀ hF
    (hlenF.trans htmp_len.symm) htmp_nodup houtF htmp_ge σ
  obtain ⟨h2_sw, h2_other⟩ := evalRaw_swapPairsRaw htmp_len.symm hnodup htmp_nodup hdisj_in_tmp σ₁
  obtain ⟨h3_lt, h3_tmp, h3_ge⟩ := evalRaw_stage_xor_uncompute hs₀ hFi
    (hlenFi.trans htmp_len.symm) htmp_nodup houtFi htmp_ge σ₂
  have hσ₂_zero : ∀ i, s₀ ≤ i → i ∉ tmp → σ₂ i = false := by
    intro i hi hnot
    have hin_not : i ∉ inWires := fun hm => absurd (hin i hm) (not_lt.mpr hi)
    dsimp only [σ₂]; rw [h2_other i hin_not hnot]
    by_cases hiM : i < M
    · exact (h1_lt i hiM).trans (hzero i hi)
    · exact (h1_ge i (Nat.le_of_not_lt hiM) hnot).trans (hzero i hi)
  set σ₂' : ℕ → Bool := fun i => if i < M then σ₂ i else false
  have hσ₂'_zero : ∀ i, s₀ ≤ i → σ₂' i = false := by
    intro i hi
    dsimp only [σ₂']
    split_ifs with hM
    · refine hσ₂_zero i hi (fun ht => by have := htmp_ge i ht; omega)
    · rfl
  have hσ₂_eq_ltM : ∀ i, i < M → σ₂ i = σ₂' i := fun i hi => by simp [σ₂', hi]
  have hgsFi0 : ∀ g ∈ gsFinv, g.Valid M 0 :=
    fun g hg => RGate.Valid_mono (hFi g hg) le_rfl (Nat.zero_le _)
  have hσ₂_other : ∀ i, i < s₀ → i ∉ inWires → σ₂' i = σ i := by
    intro i hi hnot
    have hiM : i < M := lt_of_lt_of_le hi hs₀
    have hnt : i ∉ tmp := fun ht => by have := htmp_ge i ht; omega
    simp only [σ₂', if_pos hiM]
    dsimp only [σ₂]; rw [h2_other i hnot hnt]
    exact h1_lt i hiM
  have hσ₂_in : ∀ k (hk : k < inWires.length),
      σ₂' inWires[k] = (f σ)[k]'(by rw [hf_len]; exact hk) := by
    intro k hk
    have hiM : inWires[k] < M := lt_of_lt_of_le (hin _ (List.getElem_mem hk)) hs₀
    simp only [σ₂', if_pos hiM]
    have hk_tmp : k < tmp.length := htmp_len.symm ▸ hk
    dsimp only [σ₂]; rw [(h2_sw k hk).1]
    dsimp only [σ₁]; rw [h1_tmp k hk_tmp]
    have htmp0 : σ tmp[k] = false := hzero _ (hs₀.trans (htmp_ge _ (List.getElem_mem hk_tmp)))
    rw [htmp0, Bool.false_xor]
    exact hF_sem σ hg hzero k hk
  rw [hben_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    have hiM : inWires[k] < M := lt_of_lt_of_le (hin _ (List.getElem_mem hk)) hs₀
    dsimp only [σ₃]; rw [h3_lt _ hiM, hσ₂_eq_ltM _ hiM]
    exact hσ₂_in k hk
  · intro i hi hnot
    have hiM : i < M := lt_of_lt_of_le hi hs₀
    dsimp only [σ₃]; rw [h3_lt i hiM, hσ₂_eq_ltM i hiM, hσ₂_other i hi hnot]
  · intro i hi
    by_cases htmp_mem : i ∈ tmp
    · rcases List.mem_iff_getElem.mp htmp_mem with ⟨k, hk, rfl⟩
      have hk_in : k < inWires.length := htmp_len ▸ hk
      dsimp only [σ₃]; rw [h3_tmp k hk]
      have h_congr := evalRaw_congr_lt gsFinv hgsFi0 σ₂ σ₂' hσ₂_eq_ltM _ (houtFi _ (List.getElem_mem (hlenFi ▸ hk_in)))
      rw [h_congr, hFi_sem σ₂' hσ₂'_zero σ hg hzero hσ₂_other hσ₂_in k hk_in]
      dsimp only [σ₂]; rw [(h2_sw k hk_in).2]
      dsimp only [σ₁]; rw [h1_lt _ (lt_of_lt_of_le (hin _ (List.getElem_mem hk_in)) hs₀), Bool.xor_self]
    · by_cases hiM : i < M
      · dsimp only [σ₃]; rw [h3_lt i hiM, hσ₂_eq_ltM i hiM, hσ₂'_zero i hi]
      · have hMle : M ≤ i := Nat.le_of_not_lt hiM
        dsimp only [σ₃]; rw [h3_ge i hMle htmp_mem, hσ₂_zero i hi htmp_mem]

lemma bitsVal_getElem_eq_testBit (σ : ℕ → Bool) (ws : List ℕ) (k : ℕ) (hk : k < ws.length) :
    σ ws[k] = Nat.testBit (bitsVal σ ws) k := by
  induction ws generalizing k with
  | nil => simp at hk
  | cons w ws ih =>
      rw [bitsVal_cons]
      cases k with
      | zero =>
          simp only [List.getElem_cons_zero, Nat.testBit_zero]
          cases hσ : σ w <;> simp [Nat.add_mod, Nat.mul_mod]
      | succ k' =>
          simp only [List.getElem_cons_succ, Nat.testBit_succ]
          have hdiv : ((if σ w then 1 else 0) + 2 * bitsVal σ ws) / 2 = bitsVal σ ws := by
            cases hσ : σ w <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte] <;> omega
          rw [hdiv]
          exact ih k' (by simpa using hk)

lemma bitsVal_eq_of_testBit (σ : ℕ → Bool) (ws : List ℕ) (v : ℕ) (hv : v < 2 ^ ws.length)
    (h : ∀ k (hk : k < ws.length), σ ws[k] = Nat.testBit v k) :
    bitsVal σ ws = v := by
  induction ws generalizing v with
  | nil => simp at hv; simp [bitsVal, hv]
  | cons w ws ih =>
      rw [bitsVal_cons]
      have hv2 : v / 2 < 2 ^ ws.length := by
        simp only [List.length_cons, pow_succ'] at hv; omega
      have ih' := ih (v / 2) hv2 fun k hk => by
        rw [← Nat.testBit_succ]
        exact h (k + 1) (Nat.succ_lt_succ hk)
      have h0 := h 0 (Nat.zero_lt_succ _)
      simp only [List.getElem_cons_zero, Nat.testBit_zero] at h0
      rw [ih']
      rcases Nat.mod_two_eq_zero_or_one v with hm | hm
      · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte] at h0
        simp [h0]; omega
      · simp only [hm, decide_true, ↓reduceIte] at h0
        simp [h0]; omega


end SortToolbox.Engine
end

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open scoped BigOperators Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace SortToolbox
section Part5_PolyHelpers
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open Polynomial

@[fun_prop] theorem nat_div : Poly (fun x : ℕ × ℕ => x.1 / x.2) := ⟨PolyProgram.natDiv⟩
@[fun_prop] theorem nat_mod : Poly (fun x : ℕ × ℕ => x.1 % x.2) := ⟨PolyProgram.natMod⟩
@[fun_prop] theorem list_reverse {α : Type} [Coding α] [Inhabited α] :
    Poly (List.reverse : List α → List α) := ⟨PolyProgram.listReverse enc default⟩
@[fun_prop] theorem list_drop {α : Type} [Coding α] [Inhabited α] :
    Poly (fun x : List α × ℕ => x.1.drop x.2) := ⟨PolyProgram.listDrop enc default⟩
@[fun_prop] theorem list_take {α : Type} [Coding α] [Inhabited α] :
    Poly (fun x : List α × ℕ => x.1.take x.2) := ⟨PolyProgram.listTake enc default⟩
@[fun_prop] theorem word_value_poly : Poly Word.value := ⟨BooleanLists.valueProgram⟩
@[fun_prop] theorem nat_asList_poly : Poly Nat.bits := ⟨PolyProgram.natAsList⟩
@[fun_prop] theorem nat_add : Poly (fun x : ℕ × ℕ => x.1 + x.2) := ⟨PolyProgram.natAdd⟩
@[fun_prop] theorem nat_sub : Poly (fun x : ℕ × ℕ => x.1 - x.2) := ⟨PolyProgram.natSub⟩
@[fun_prop] theorem nat_mul : Poly (fun x : ℕ × ℕ => x.1 * x.2) := ⟨PolyProgram.natMul⟩
@[fun_prop] theorem nat_lt : Poly (fun x : ℕ × ℕ => decide (x.1 < x.2)) := ⟨PolyProgram.natLT⟩
@[fun_prop] theorem nat_eq : Poly (fun x : ℕ × ℕ => decide (x.1 = x.2)) := ⟨PolyProgram.natEQ⟩

@[fun_prop] theorem nat_lt_comp {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide (f x < g x)) := Poly.comp nat_lt (Poly.pair hf hg)

@[fun_prop] theorem nat_le_comp {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide (f x ≤ g x)) := by
  have h : (fun x => decide (f x ≤ g x)) = fun x => !(decide (g x < f x)) := by
    funext x; by_cases hlt : f x ≤ g x
    · simp [hlt, not_lt.mpr hlt]
    · simp [hlt, not_le.mp hlt]
  rw [h]; exact Poly.comp Poly.bool_not (nat_lt_comp hg hf)

@[fun_prop] theorem nat_eq_comp {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide (f x = g x)) := Poly.comp nat_eq (Poly.pair hf hg)

@[fun_prop] theorem list_cons {α : Type} [Coding α] :
    Poly (fun x : α × List α => x.1 :: x.2) := ⟨PolyProgram.listCons enc⟩

@[fun_prop] theorem list_headD {α : Type} [Coding α] [Inhabited α] :
    Poly (fun xs : List α => xs.head?.getD default) := ⟨PolyProgram.listHead enc default⟩

@[fun_prop] theorem list_isEmpty {α : Type} [Coding α] :
    Poly (fun xs : List α => xs.isEmpty) := ⟨PolyProgram.listIsEmpty enc⟩

@[fun_prop] theorem bool_and : Poly (fun x : Bool × Bool => x.1 && x.2) := ⟨PolyProgram.boolAnd⟩
@[fun_prop] theorem bool_or : Poly (fun x : Bool × Bool => x.1 || x.2) := ⟨PolyProgram.boolOr⟩

@[fun_prop] theorem list_cons_comp {α β : Type} [Coding α] [Coding β] {a : α → β} {xs : α → List β}
    (ha : Poly a) (hxs : Poly xs) : Poly (fun x => a x :: xs x) :=
  Poly.comp list_cons (Poly.pair ha hxs)

@[fun_prop] theorem list_take_comp {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {xs : α → List β} {n : α → ℕ} (hxs : Poly xs) (hn : Poly n) :
    Poly (fun x => (xs x).take (n x)) :=
  Poly.comp list_take (Poly.pair hxs hn)

@[fun_prop] theorem list_drop_comp {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {xs : α → List β} {n : α → ℕ} (hxs : Poly xs) (hn : Poly n) :
    Poly (fun x => (xs x).drop (n x)) :=
  Poly.comp list_drop (Poly.pair hxs hn)

@[fun_prop] theorem list_reverse_comp {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {xs : α → List β} (hxs : Poly xs) :
    Poly (fun x => (xs x).reverse) :=
  Poly.comp list_reverse hxs

@[fun_prop] theorem nat_add_comp {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x + g x) := Poly.comp nat_add (Poly.pair hf hg)

@[fun_prop] theorem nat_sub_comp {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x - g x) := Poly.comp nat_sub (Poly.pair hf hg)

@[fun_prop] theorem nat_mul_comp {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x * g x) := Poly.comp nat_mul (Poly.pair hf hg)

def pow2Cap (capList : List Bool) (m : ℕ) : ℕ :=
  (capList.take m).foldl (fun acc _ => 2 * acc) 1

noncomputable def pow2FoldProg :
    PolyProgram (encodePair (encodeList encodeBool) Nat.bits) Nat.bits
      (fun x : List Bool × ℕ => x.1.foldl (fun acc _ => 2 * acc) x.2) := by
  have hstep : Poly (fun x : ℕ × Bool => 2 * x.1) := by fun_prop
  refine PolyProgram.listFoldLinear hstep.program false 5 (fun n b => ?_)
  change (2 * n).bits.length ≤ n.bits.length + 5 * (2 * (enc b).length + 1)
  have hle : (2 * n).bits.length ≤ n.bits.length + 1 := by
    have : 2 * n = n + n := by omega
    rw [this]; have := NatBinary.add_length n n; omega
  have hb : (enc b).length = 1 := rfl
  omega

@[fun_prop] theorem pow2Fold_poly :
    Poly (fun x : List Bool × ℕ => x.1.foldl (fun acc _ => 2 * acc) x.2) :=
  ⟨pow2FoldProg⟩

@[fun_prop] theorem pow2Fold_poly_comp {α : Type} [Coding α]
    {xs : α → List Bool} {init : α → ℕ} (hxs : Poly xs) (hinit : Poly init) :
    Poly (fun x => (xs x).foldl (fun acc _ => 2 * acc) (init x)) :=
  Poly.comp pow2Fold_poly (Poly.pair hxs hinit)

@[fun_prop] theorem pow2Cap_poly : Poly (fun x : List Bool × ℕ => pow2Cap x.1 x.2) := by
  unfold pow2Cap; fun_prop

lemma pow2Cap_eq {capList : List Bool} {m : ℕ} (hm : m ≤ capList.length) :
    pow2Cap capList m = 2 ^ m := by
  have hlen : (capList.take m).length = m := List.length_take_of_le hm
  have hfold : ∀ ls : List Bool, ∀ acc : ℕ,
      ls.foldl (fun a _ => 2 * a) acc = acc * 2 ^ ls.length := by
    intro ls
    induction ls with
    | nil => intro acc; simp
    | cons _ ls ih =>
        intro acc
        simp only [List.foldl_cons, List.length_cons, ih, pow_succ']
        ring
  unfold pow2Cap
  rw [hfold, hlen, one_mul]
@[fun_prop] theorem nat_div_comp {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x / g x) := Poly.comp nat_div (Poly.pair hf hg)
@[fun_prop] theorem nat_mod_comp {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x % g x) := Poly.comp nat_mod (Poly.pair hf hg)
@[fun_prop] theorem nat_asList_comp {α : Type} [Coding α] {f : α → ℕ} (hf : Poly f) :
    Poly (fun x => (f x).bits) := Poly.comp nat_asList_poly hf
@[fun_prop] theorem bool_and_comp {α : Type} [Coding α] {f g : α → Bool} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x && g x) := Poly.comp bool_and (Poly.pair hf hg)
@[fun_prop] theorem bool_or_comp {α : Type} [Coding α] {f g : α → Bool} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x || g x) := Poly.comp bool_or (Poly.pair hf hg)
@[fun_prop] theorem bool_not_comp {α : Type} [Coding α] {f : α → Bool} (hf : Poly f) :
    Poly (fun x => !(f x)) := Poly.comp Poly.bool_not hf
@[fun_prop] theorem list_tail_comp {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {xs : α → List β} (hxs : Poly xs) : Poly (fun x => (xs x).tail) :=
  Poly.comp (Poly.list_tail (α := β)) hxs
@[fun_prop] theorem list_isEmpty_comp {α β : Type} [Coding α] [Coding β]
    {xs : α → List β} (hxs : Poly xs) : Poly (fun x => (xs x).isEmpty) :=
  Poly.comp (list_isEmpty (α := β)) hxs
@[fun_prop] theorem list_length_comp {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {xs : α → List β} (hxs : Poly xs) : Poly (fun x => (xs x).length) :=
  Poly.comp (Poly.list_length (α := β)) hxs
@[fun_prop] theorem list_append_comp {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {xs ys : α → List β} (hxs : Poly xs) (hys : Poly ys) : Poly (fun x => xs x ++ ys x) :=
  Poly.comp (Poly.list_append (α := β)) (Poly.pair hxs hys)
@[fun_prop] theorem list_headD_comp {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {xs : α → List β} (hxs : Poly xs) : Poly (fun x => (xs x).head?.getD default) :=
  Poly.comp (list_headD (α := β)) hxs
@[fun_prop] theorem nat_max_comp {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => max (f x) (g x)) := by
  have h : (fun x => max (f x) (g x)) = fun x => if decide (f x ≤ g x) then g x else f x := by
    funext x
    by_cases hle : f x ≤ g x
    · simp [hle]
    · simp [hle, Nat.le_of_not_ge hle]
  rw [h]
  exact Poly.ite (nat_le_comp hf hg) hg hf
@[fun_prop] theorem pow2Cap_poly_comp {α : Type} [Coding α]
    {cs : α → List Bool} {m : α → ℕ} (hcs : Poly cs) (hm : Poly m) :
    Poly (fun x => pow2Cap (cs x) (m x)) := by
  change Poly (fun x => (fun p : List Bool × ℕ => pow2Cap p.1 p.2) (cs x, m x))
  exact Automatic.Poly.comp (f := fun p : List Bool × ℕ => pow2Cap p.1 p.2) pow2Cap_poly (Automatic.Poly.pair hcs hm)

end Part5_PolyHelpers
section Part5_CircPoly
open Engine
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open Polynomial

private lemma foldl_with_ctx {α β S : Type*} (step : α → S → β → S) (a : α) (xs : List β) (s : S) :
    xs.foldl (step a) s = (xs.foldl (fun p b => (p.1, step p.1 p.2 b)) (a, s)).2 := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons]; exact ih _

private lemma enc_list_nat_le (ls : List ℕ) (B : ℕ) (hB : ∀ x ∈ ls, x.bits.length ≤ B) :
    (encodeList Nat.bits ls).length ≤ ls.length * (2 * B + 1) :=
  EncodedList.length_bound Nat.bits ls B hB

private lemma enc_rgate_le (g : RGate) (B : ℕ)
    (h1 : g.1 ≤ 4) (h2 : g.2.1.bits.length ≤ B) (h3 : g.2.2.1.bits.length ≤ B) (h4 : g.2.2.2.bits.length ≤ B) :
    (enc g).length ≤ 5 * B + 10 := by
  have h4b : g.1.bits.length ≤ 3 := (NatBinary.length_mono h1).trans (by decide)
  change (encodePair Nat.bits (encodePair Nat.bits (encodePair Nat.bits Nat.bits)) g).length ≤ 5 * B + 10
  simp only [encodePair_length]
  omega

private lemma enc_list_nat_member_bits {ls : List ℕ} {x : ℕ} (hx : x ∈ ls) :
    x.bits.length ≤ (encodeList Nat.bits ls).length :=
  EncodedList.member_length Nat.bits ls x hx

private lemma enc_list_rgate_member {gs : List RGate} {g : RGate} (hg : g ∈ gs) :
    (enc g).length ≤ (encodeList (enc (α := RGate)) gs).length :=
  EncodedList.member_length (enc (α := RGate)) gs g hg

private lemma bits_len_le_self (n : ℕ) : n.bits.length ≤ n := by
  induction n using Nat.binaryRec with
  | zero => simp
  | bit b n ih =>
      rcases eq_or_ne n 0 with rfl | hn
      · cases b <;> simp
      · have hbl := NatBinary.bit_length b n
        have h2n : n + 1 ≤ Nat.bit b n := by cases b <;> simp [Nat.bit] <;> omega
        omega

private lemma andBit_bound (a b : ℕ) (st : BState) (B : ℕ)
    (ha : a.bits.length ≤ B ∨ a < st.1) (hb : b.bits.length ≤ B ∨ b < st.1) :
    let r := andBit a b st
    r.2.1 = st.1 + 1 ∧ r.2.2.length = st.2.length + 1 ∧ r.1 = st.1 ∧
    ∀ g ∈ r.2.2, g ∈ st.2 ∨
      (g.1 ≤ 4 ∧ (g.2.1 < st.1 + 1 ∨ g.2.1.bits.length ≤ B) ∧
       (g.2.2.1 < st.1 + 1 ∨ g.2.2.1.bits.length ≤ B) ∧
       (g.2.2.2 < st.1 + 1 ∨ g.2.2.2.bits.length ≤ B)) := by
  have ha' : a < st.1 + 1 ∨ a.bits.length ≤ B := by rcases ha with h | h <;> [exact Or.inr h; exact Or.inl (by omega)]
  have hb' : b < st.1 + 1 ∨ b.bits.length ≤ B := by rcases hb with h | h <;> [exact Or.inr h; exact Or.inl (by omega)]
  dsimp only [andBit]
  split_ifs with h
  · simp only [rgCnot]
    refine ⟨by simp, by simp, by simp, fun g hg => ?_⟩
    rcases List.mem_cons.mp hg with rfl | hg0
    · exact Or.inr ⟨by norm_num, ha', Or.inl (by simp only; omega), Or.inl (by simp only; omega)⟩
    · exact Or.inl hg0
  · simp only [rgCcx]
    refine ⟨by simp, by simp, by simp, fun g hg => ?_⟩
    rcases List.mem_cons.mp hg with rfl | hg0
    · exact Or.inr ⟨by norm_num, ha', hb', Or.inl (by simp only; omega)⟩
    · exact Or.inl hg0

private lemma muxBit_bound (sel a b : ℕ) (st : BState) (B : ℕ)
    (hs : sel.bits.length ≤ B ∨ sel < st.1) (ha : a.bits.length ≤ B ∨ a < st.1) (hb : b.bits.length ≤ B ∨ b < st.1) :
    let r := muxBit sel a b st
    r.2.1 = st.1 + 3 ∧ r.2.2.length = st.2.length + 5 ∧ r.1 = st.1 + 2 ∧
    ∀ g ∈ r.2.2, g ∈ st.2 ∨
      (g.1 ≤ 4 ∧ (g.2.1 < st.1 + 3 ∨ g.2.1.bits.length ≤ B) ∧
       (g.2.2.1 < st.1 + 3 ∨ g.2.2.1.bits.length ≤ B) ∧
       (g.2.2.2 < st.1 + 3 ∨ g.2.2.2.bits.length ≤ B)) := by
  have hs' : sel < st.1 + 3 ∨ sel.bits.length ≤ B := by rcases hs with h | h <;> [exact Or.inr h; exact Or.inl (by omega)]
  have ha' : a < st.1 + 3 ∨ a.bits.length ≤ B := by rcases ha with h | h <;> [exact Or.inr h; exact Or.inl (by omega)]
  have hb' : b < st.1 + 3 ∨ b.bits.length ≤ B := by rcases hb with h | h <;> [exact Or.inr h; exact Or.inl (by omega)]
  dsimp only [muxBit]
  set x1 := xorBit a b st
  have hx1_1 : x1.1 = st.1 := rfl
  have hx1_s : x1.2.1 = st.1 + 1 := rfl
  have hx1_g : x1.2.2 = rgCnot b st.1 :: rgCnot a st.1 :: st.2 := rfl
  have hand := andBit_bound sel x1.1 x1.2 B
    (by rcases hs with h | h <;> [exact Or.inl h; exact Or.inr (by omega)])
    (Or.inr (by rw [hx1_1, hx1_s]; omega))
  dsimp only at hand
  set x2 := andBit sel x1.1 x1.2
  have hx2_1 : x2.1 = st.1 + 1 := by rw [hand.2.2.1, hx1_s]
  have hx2_s : x2.2.1 = st.1 + 2 := by rw [hand.1, hx1_s]
  have hx2_len : x2.2.2.length = st.2.length + 3 := by rw [hand.2.1, hx1_g]; simp
  set x3 := xorBit b x2.1 x2.2
  refine ⟨by simp [x3, xorBit, hx2_s], by simp [x3, xorBit, hx2_len], by simp [x3, xorBit, hx2_s], fun g hg => ?_⟩
  simp only [x3, xorBit, rgCnot] at hg
  rcases List.mem_cons.mp hg with rfl | hg1
  · exact Or.inr ⟨by simp only; norm_num, Or.inl (by simp only; rw [hx2_1]; omega), Or.inl (by simp only; rw [hx2_s]; omega), Or.inl (by simp only; omega)⟩
  · rcases List.mem_cons.mp hg1 with rfl | hg2
    · exact Or.inr ⟨by simp only; norm_num, hb', Or.inl (by simp only; rw [hx2_s]; omega), Or.inl (by simp only; omega)⟩
    · rcases hand.2.2.2 g hg2 with hg3 | ⟨g1, g2, g3, g4⟩
      · rw [hx1_g] at hg3
        rcases List.mem_cons.mp hg3 with rfl | hg4
        · exact Or.inr ⟨by norm_num [rgCnot], hb', Or.inl (by simp only [rgCnot]; omega), Or.inl (by simp only [rgCnot]; omega)⟩
        · rcases List.mem_cons.mp hg4 with rfl | hg5
          · exact Or.inr ⟨by norm_num [rgCnot], ha', Or.inl (by simp only [rgCnot]; omega), Or.inl (by simp only [rgCnot]; omega)⟩
          · exact Or.inl hg5
      · exact Or.inr ⟨g1,
          by rcases g2 with h | h <;> [exact Or.inl (by omega); exact Or.inr h],
          by rcases g3 with h | h <;> [exact Or.inl (by omega); exact Or.inr h],
          by rcases g4 with h | h <;> [exact Or.inl (by omega); exact Or.inr h]⟩

private lemma fullAdder_bound (a b cin : ℕ) (st : BState) (B : ℕ)
    (ha : a.bits.length ≤ B ∨ a < st.1) (hb : b.bits.length ≤ B ∨ b < st.1) (hc : cin.bits.length ≤ B ∨ cin < st.1) :
    let r := fullAdder a b cin st
    r.2.1 = st.1 + 5 ∧ r.2.2.length = st.2.length + 8 ∧
    st.1 ≤ r.1.1 ∧ r.1.1 < st.1 + 5 ∧ st.1 ≤ r.1.2 ∧ r.1.2 < st.1 + 5 ∧
    ∀ g ∈ r.2.2, g ∈ st.2 ∨
      (g.1 ≤ 4 ∧ (g.2.1 < st.1 + 5 ∨ g.2.1.bits.length ≤ B) ∧
       (g.2.2.1 < st.1 + 5 ∨ g.2.2.1.bits.length ≤ B) ∧
       (g.2.2.2 < st.1 + 5 ∨ g.2.2.2.bits.length ≤ B)) := by
  have ha' : a < st.1 + 5 ∨ a.bits.length ≤ B := by rcases ha with h | h <;> [exact Or.inr h; exact Or.inl (by omega)]
  have hb' : b < st.1 + 5 ∨ b.bits.length ≤ B := by rcases hb with h | h <;> [exact Or.inr h; exact Or.inl (by omega)]
  have hc' : cin < st.1 + 5 ∨ cin.bits.length ≤ B := by rcases hc with h | h <;> [exact Or.inr h; exact Or.inl (by omega)]
  dsimp only [fullAdder]
  set p1 := xorBit a b st
  set p2 := xorBit p1.1 cin p1.2
  have hp1_1 : p1.1 = st.1 := rfl
  have hp1_s : p1.2.1 = st.1 + 1 := rfl
  have hp2_1 : p2.1 = st.1 + 1 := rfl
  have hp2_s : p2.2.1 = st.1 + 2 := rfl
  have ha3 := andBit_bound a b p2.2 B
    (by rcases ha with h | h <;> [exact Or.inl h; exact Or.inr (by omega)])
    (by rcases hb with h | h <;> [exact Or.inl h; exact Or.inr (by omega)])
  dsimp only at ha3
  set p3 := andBit a b p2.2
  have hp3_1 : p3.1 = st.1 + 2 := by rw [ha3.2.2.1, hp2_s]
  have hp3_s : p3.2.1 = st.1 + 3 := by rw [ha3.1, hp2_s]
  have ha4 := andBit_bound p1.1 cin p3.2 B
    (Or.inr (by rw [hp1_1, hp3_s]; omega))
    (by rcases hc with h | h <;> [exact Or.inl h; exact Or.inr (by omega)])
  dsimp only at ha4
  set p4 := andBit p1.1 cin p3.2
  have hp4_1 : p4.1 = st.1 + 3 := by rw [ha4.2.2.1, hp3_s]
  have hp4_s : p4.2.1 = st.1 + 4 := by rw [ha4.1, hp3_s]
  set p5 := xorBit p3.1 p4.1 p4.2
  have hp2_g : p2.2.2 = rgCnot cin (st.1 + 1) :: rgCnot st.1 (st.1 + 1) :: rgCnot b st.1 :: rgCnot a st.1 :: st.2 := rfl
  refine ⟨by simp [p5, xorBit, hp4_s], by simp [p5, xorBit, ha4.2.1, ha3.2.1, hp2_g],
    by simp [hp2_1], by simp [hp2_1], by simp [p5, xorBit, hp4_s], by simp [p5, xorBit, hp4_s], fun g hg => ?_⟩
  simp only [p5, xorBit, rgCnot] at hg
  rcases List.mem_cons.mp hg with rfl | hg1
  · exact Or.inr ⟨by simp only; norm_num, Or.inl (by simp only; rw [hp4_1]; omega), Or.inl (by simp only; rw [hp4_s]; omega), Or.inl (by simp only; omega)⟩
  · rcases List.mem_cons.mp hg1 with rfl | hg2
    · exact Or.inr ⟨by simp only; norm_num, Or.inl (by simp only; rw [hp3_1]; omega), Or.inl (by simp only; rw [hp4_s]; omega), Or.inl (by simp only; omega)⟩
    · rcases ha4.2.2.2 g hg2 with hg3 | ⟨g1, g2, g3, g4⟩
      · rcases ha3.2.2.2 g hg3 with hg4 | ⟨g1, g2, g3, g4⟩
        · rw [hp2_g] at hg4
          rcases List.mem_cons.mp hg4 with rfl | hg5
          · exact Or.inr ⟨by norm_num [rgCnot], hc', Or.inl (by simp only [rgCnot]; omega), Or.inl (by simp only [rgCnot]; omega)⟩
          · rcases List.mem_cons.mp hg5 with rfl | hg6
            · exact Or.inr ⟨by norm_num [rgCnot], Or.inl (by simp only [rgCnot]; omega), Or.inl (by simp only [rgCnot]; omega), Or.inl (by simp only [rgCnot]; omega)⟩
            · rcases List.mem_cons.mp hg6 with rfl | hg7
              · exact Or.inr ⟨by norm_num [rgCnot], hb', Or.inl (by simp only [rgCnot]; omega), Or.inl (by simp only [rgCnot]; omega)⟩
              · rcases List.mem_cons.mp hg7 with rfl | hg8
                · exact Or.inr ⟨by norm_num [rgCnot], ha', Or.inl (by simp only [rgCnot]; omega), Or.inl (by simp only [rgCnot]; omega)⟩
                · exact Or.inl hg8
        · exact Or.inr ⟨g1,
            by rcases g2 with h | h <;> [exact Or.inl (by omega); exact Or.inr h],
            by rcases g3 with h | h <;> [exact Or.inl (by omega); exact Or.inr h],
            by rcases g4 with h | h <;> [exact Or.inl (by omega); exact Or.inr h]⟩
      · exact Or.inr ⟨g1,
          by rcases g2 with h | h <;> [exact Or.inl (by omega); exact Or.inr h],
          by rcases g3 with h | h <;> [exact Or.inl (by omega); exact Or.inr h],
          by rcases g4 with h | h <;> [exact Or.inl (by omega); exact Or.inr h]⟩

@[fun_prop] theorem rgX_poly : Poly rgX := by unfold rgX; fun_prop
@[fun_prop] theorem rgX_poly_comp {α : Type} [Coding α] {i : α → ℕ} (hi : Poly i) :
    Poly (fun x => rgX (i x)) := Poly.comp (f := rgX) rgX_poly hi

@[fun_prop] theorem rgCnot_poly : Poly (fun x : ℕ × ℕ => rgCnot x.1 x.2) := by unfold rgCnot; fun_prop
@[fun_prop] theorem rgCnot_poly_comp {α : Type} [Coding α] {i j : α → ℕ} (hi : Poly i) (hj : Poly j) :
    Poly (fun x => rgCnot (i x) (j x)) :=
  Poly.comp (f := fun x : ℕ × ℕ => rgCnot x.1 x.2) rgCnot_poly (Poly.pair hi hj)

@[fun_prop] theorem rgCcx_poly : Poly (fun x : ℕ × (ℕ × ℕ) => rgCcx x.1 x.2.1 x.2.2) := by unfold rgCcx; fun_prop
@[fun_prop] theorem rgCcx_poly_comp {α : Type} [Coding α] {i j k : α → ℕ}
    (hi : Poly i) (hj : Poly j) (hk : Poly k) :
    Poly (fun x => rgCcx (i x) (j x) (k x)) :=
  Poly.comp (f := fun x : ℕ × (ℕ × ℕ) => rgCcx x.1 x.2.1 x.2.2) rgCcx_poly (Poly.pair hi (Poly.pair hj hk))

@[fun_prop] theorem constBit_poly : Poly (fun x : Bool × BState => constBit x.1 x.2) := by
  unfold constBit; fun_prop
@[fun_prop] theorem constBit_poly_comp {α : Type} [Coding α] {b : α → Bool} {st : α → BState}
    (hb : Poly b) (hst : Poly st) : Poly (fun x => constBit (b x) (st x)) :=
  Poly.comp (f := fun x : Bool × BState => constBit x.1 x.2) constBit_poly (Poly.pair hb hst)

@[fun_prop] theorem notBit_poly : Poly (fun x : ℕ × BState => notBit x.1 x.2) := by
  unfold notBit; fun_prop
@[fun_prop] theorem notBit_poly_comp {α : Type} [Coding α] {a : α → ℕ} {st : α → BState}
    (ha : Poly a) (hst : Poly st) : Poly (fun x => notBit (a x) (st x)) :=
  Poly.comp (f := fun x : ℕ × BState => notBit x.1 x.2) notBit_poly (Poly.pair ha hst)

@[fun_prop] theorem xorBit_poly : Poly (fun x : ℕ × (ℕ × BState) => xorBit x.1 x.2.1 x.2.2) := by
  unfold xorBit; fun_prop
@[fun_prop] theorem xorBit_poly_comp {α : Type} [Coding α] {a b : α → ℕ} {st : α → BState}
    (ha : Poly a) (hb : Poly b) (hst : Poly st) : Poly (fun x => xorBit (a x) (b x) (st x)) :=
  Poly.comp (f := fun x : ℕ × (ℕ × BState) => xorBit x.1 x.2.1 x.2.2) xorBit_poly (Poly.pair ha (Poly.pair hb hst))

@[fun_prop] theorem andBit_poly : Poly (fun x : ℕ × (ℕ × BState) => andBit x.1 x.2.1 x.2.2) := by
  unfold andBit; fun_prop
@[fun_prop] theorem andBit_poly_comp {α : Type} [Coding α] {a b : α → ℕ} {st : α → BState}
    (ha : Poly a) (hb : Poly b) (hst : Poly st) : Poly (fun x => andBit (a x) (b x) (st x)) :=
  Poly.comp (f := fun x : ℕ × (ℕ × BState) => andBit x.1 x.2.1 x.2.2) andBit_poly (Poly.pair ha (Poly.pair hb hst))

@[fun_prop] theorem muxBit_poly : Poly (fun x : ℕ × (ℕ × (ℕ × BState)) => muxBit x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold muxBit; fun_prop
@[fun_prop] theorem muxBit_poly_comp {α : Type} [Coding α] {sel a b : α → ℕ} {st : α → BState}
    (hs : Poly sel) (ha : Poly a) (hb : Poly b) (hst : Poly st) :
    Poly (fun x => muxBit (sel x) (a x) (b x) (st x)) :=
  Poly.comp (f := fun x : ℕ × (ℕ × (ℕ × BState)) => muxBit x.1 x.2.1 x.2.2.1 x.2.2.2)
    muxBit_poly (Poly.pair hs (Poly.pair ha (Poly.pair hb hst)))

@[fun_prop] theorem fullAdder_poly :
    Poly (fun x : ℕ × (ℕ × (ℕ × BState)) => fullAdder x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold fullAdder; fun_prop
@[fun_prop] theorem fullAdder_poly_comp {α : Type} [Coding α] {a b cin : α → ℕ} {st : α → BState}
    (ha : Poly a) (hb : Poly b) (hc : Poly cin) (hst : Poly st) :
    Poly (fun x => fullAdder (a x) (b x) (cin x) (st x)) :=
  Poly.comp (f := fun x : ℕ × (ℕ × (ℕ × BState)) => fullAdder x.1 x.2.1 x.2.2.1 x.2.2.2)
    fullAdder_poly (Poly.pair ha (Poly.pair hb (Poly.pair hc hst)))

@[fun_prop] theorem constBitsStep_poly :
    Poly (fun x : (List ℕ × BState) × Bool => constBitsStep x.1 x.2) := by
  unfold constBitsStep; fun_prop

noncomputable def constBitsFoldProg :
    PolyProgram (encodePair (encodeList encodeBool) (enc (α := List ℕ × BState)))
      (enc (α := List ℕ × BState))
      (fun x : List Bool × (List ℕ × BState) => x.1.foldl constBitsStep x.2) := by
  refine PolyProgram.listFold constBitsStep_poly.program false (50 * X ^ 2 + 200 * X + 50) (fun as acc pre _ he => ?_)
  set L := (enc (as, acc)).length
  have hpre_le : pre.length ≤ L := by
    have h1 : pre.length ≤ as.length := by rw [he, List.length_append]; omega
    exact h1.trans ((EncodedList.length_le encodeBool as).trans (by
      simp only [L, enc, Coding.encode, encodePair_length]; omega))
  have hacc_len : (encodePair (encodeList Nat.bits) (encodePair Nat.bits (encodeList (enc (α := RGate)))) acc).length ≤ L := by
    simp only [L, enc, Coding.encode, encodePair_length]; omega
  have ha1_enc : (encodeList Nat.bits acc.1).length ≤ L := by
    simp only [encodePair_length] at hacc_len; omega
  have ha2_enc : (encodeList (enc (α := RGate)) acc.2.2).length ≤ L := by
    simp only [encodePair_length] at hacc_len; omega
  have hinv : ∀ (ls : List Bool) (a : List ℕ × BState),
      let r := ls.foldl constBitsStep a
      r.2.1 = a.2.1 + ls.length ∧
      r.1.length ≤ a.1.length + ls.length ∧
      r.2.2.length ≤ a.2.2.length + ls.length ∧
      (∀ w ∈ r.1, w ∈ a.1 ∨ (a.2.1 ≤ w ∧ w < a.2.1 + ls.length)) ∧
      (∀ g ∈ r.2.2, g ∈ a.2.2 ∨ (g.1 ≤ 4 ∧ g.2.1 < a.2.1 + ls.length ∧ g.2.2.1 = 0 ∧ g.2.2.2 = 0)) := by
    intro ls
    induction ls with
    | nil => intro a; exact ⟨rfl, le_rfl, le_rfl, fun _ h => Or.inl h, fun _ h => Or.inl h⟩
    | cons b ls ih =>
        intro a
        simp only [List.foldl_cons, List.length_cons]
        have hstep : (constBitsStep a b).2.1 = a.2.1 + 1 ∧
            (constBitsStep a b).1.length ≤ a.1.length + 1 ∧
            (constBitsStep a b).2.2.length ≤ a.2.2.length + 1 ∧
            (∀ w ∈ (constBitsStep a b).1, w ∈ a.1 ∨ w = a.2.1) ∧
            (∀ g ∈ (constBitsStep a b).2.2, g ∈ a.2.2 ∨ (g.1 ≤ 4 ∧ g.2.1 = a.2.1 ∧ g.2.2.1 = 0 ∧ g.2.2.2 = 0)) := by
          cases b
          · simp only [constBitsStep, constBit, Bool.false_eq_true, ↓reduceIte]
            refine ⟨by simp, by simp, Nat.le_succ _, fun w hw => ?_, fun g hg => Or.inl hg⟩
            rcases List.mem_cons.mp hw with rfl | hw <;> [exact Or.inr rfl; exact Or.inl hw]
          · simp only [constBitsStep, constBit, ↓reduceIte, rgX]
            refine ⟨by simp, by simp, by simp, fun w hw => ?_, fun g hg => ?_⟩
            · rcases List.mem_cons.mp hw with rfl | hw <;> [exact Or.inr rfl; exact Or.inl hw]
            · rcases List.mem_cons.mp hg with rfl | hg <;> [exact Or.inr ⟨by norm_num, rfl, rfl, rfl⟩; exact Or.inl hg]
        obtain ⟨r1, r2, r3, r4, r5⟩ := ih (constBitsStep a b)
        refine ⟨by omega, by omega, by omega, fun w hw => ?_, fun g hg => ?_⟩
        · rcases r4 w hw with hw1 | ⟨hw2, hw3⟩
          · rcases hstep.2.2.2.1 w hw1 with ha | rfl
            · exact Or.inl ha
            · exact Or.inr ⟨le_rfl, by omega⟩
          · exact Or.inr ⟨by omega, by omega⟩
        · rcases r5 g hg with hg1 | ⟨g1, g2, g3, g4⟩
          · rcases hstep.2.2.2.2 g hg1 with ha | ⟨h1, h2, h3, h4⟩
            · exact Or.inl ha
            · exact Or.inr ⟨h1, by omega, h3, h4⟩
          · exact Or.inr ⟨g1, by omega, g3, g4⟩
  obtain ⟨r1, r2, r3, r4, r5⟩ := hinv pre acc
  set res := pre.foldl constBitsStep acc
  have hs0_bits : acc.2.1.bits.length ≤ L := by
    simp only [encodePair_length] at hacc_len; omega
  have hpre_bits : pre.length.bits.length ≤ L := (bits_len_le_self pre.length).trans hpre_le
  have hmax_bits : ∀ w, w < acc.2.1 + pre.length → w.bits.length ≤ L + 1 := fun w hw => by
    have := NatBinary.length_mono hw.le
    exact this.trans ((NatBinary.add_length acc.2.1 pre.length).trans (by omega))
  have ha1_len : acc.1.length ≤ L := (EncodedList.length_le Nat.bits acc.1).trans ha1_enc
  have ha2_len : acc.2.2.length ≤ L := (EncodedList.length_le (enc (α := RGate)) acc.2.2).trans ha2_enc
  have hr1_enc : (encodeList Nat.bits res.1).length ≤ (2 * L) * (2 * (L + 1) + 1) := by
    refine (enc_list_nat_le res.1 (L + 1) (fun w hw => ?_)).trans (Nat.mul_le_mul_right _ (by omega))
    rcases r4 w hw with hw1 | ⟨_, hw2⟩
    · exact (enc_list_nat_member_bits hw1).trans (by omega)
    · exact hmax_bits w hw2
  have hrg_len : ∀ g ∈ res.2.2, (enc g).length ≤ 5 * (L + 1) + 10 := fun g hg => by
    rcases r5 g hg with hg1 | ⟨g1, g2, g3, g4⟩
    · exact (enc_list_rgate_member hg1).trans (by omega)
    · refine enc_rgate_le g (L + 1) g1 (hmax_bits g.2.1 g2) (by simp [g3]) (by simp [g4])
  have hr2_enc : (encodeList (enc (α := RGate)) res.2.2).length ≤ (2 * L) * (2 * (5 * (L + 1) + 10) + 1) :=
    (EncodedList.length_bound (enc (α := RGate)) res.2.2 (5 * (L + 1) + 10) hrg_len).trans
      (Nat.mul_le_mul_right _ (by omega))
  have hr21_bits : res.2.1.bits.length ≤ L + 1 := by
    rw [r1]; exact (NatBinary.add_length acc.2.1 pre.length).trans (by omega)
  change (encodePair (encodeList Nat.bits) (encodePair Nat.bits (encodeList (enc (α := RGate)))) res).length ≤
      (50 * X ^ 2 + 200 * X + 50).eval L
  simp only [encodePair_length, eval_add, eval_mul, eval_pow, eval_ofNat, eval_X]
  nlinarith

@[fun_prop] theorem constBitsFold_poly :
    Poly (fun x : List Bool × (List ℕ × BState) => x.1.foldl constBitsStep x.2) :=
  ⟨constBitsFoldProg⟩

@[fun_prop] theorem constBitsFold_poly_comp {α : Type} [Coding α]
    {xs : α → List Bool} {init : α → List ℕ × BState}
    (hxs : Poly xs) (hinit : Poly init) :
    Poly (fun x => (xs x).foldl constBitsStep (init x)) :=
  Poly.comp (f := fun p : List Bool × (List ℕ × BState) => p.1.foldl constBitsStep p.2)
    constBitsFold_poly (Poly.pair hxs hinit)

@[fun_prop] theorem constBits_poly :
    Poly (fun x : List Bool × BState => constBits x.1 x.2) := by
  unfold constBits; fun_prop
@[fun_prop] theorem constBits_poly_comp {α : Type} [Coding α] {bs : α → List Bool} {st : α → BState}
    (hbs : Poly bs) (hst : Poly st) : Poly (fun x => constBits (bs x) (st x)) :=
  Poly.comp (f := fun p : List Bool × BState => constBits p.1 p.2) constBits_poly (Poly.pair hbs hst)

@[fun_prop] theorem notBitsStep_poly :
    Poly (fun x : (List ℕ × BState) × ℕ => notBitsStep x.1 x.2) := by
  unfold notBitsStep; fun_prop

noncomputable def notBitsFoldProg :
    PolyProgram (encodePair (encodeList Nat.bits) (enc (α := List ℕ × BState)))
      (enc (α := List ℕ × BState))
      (fun x : List ℕ × (List ℕ × BState) => x.1.foldl notBitsStep x.2) := by
  refine PolyProgram.listFold notBitsStep_poly.program 0 (50 * X ^ 2 + 200 * X + 50) (fun as acc pre _ he => ?_)
  set L := (enc (as, acc)).length
  have hpre_le : pre.length ≤ L := by
    have h1 : pre.length ≤ as.length := by rw [he, List.length_append]; omega
    exact h1.trans ((EncodedList.length_le Nat.bits as).trans (by
      simp only [L, enc, Coding.encode, encodePair_length]; omega))
  have has_bits : ∀ x ∈ pre, x.bits.length ≤ L := fun x hx => by
    have hmem : x ∈ as := by rw [he]; exact List.mem_append.mpr (Or.inl hx)
    exact (enc_list_nat_member_bits hmem).trans (by simp [L, enc, Coding.encode, encodePair_length]; omega)
  have hacc_len : (encodePair (encodeList Nat.bits) (encodePair Nat.bits (encodeList (enc (α := RGate)))) acc).length ≤ L := by
    simp only [L, enc, Coding.encode, encodePair_length]; omega
  have ha1_enc : (encodeList Nat.bits acc.1).length ≤ L := by
    simp only [encodePair_length] at hacc_len; omega
  have ha2_enc : (encodeList (enc (α := RGate)) acc.2.2).length ≤ L := by
    simp only [encodePair_length] at hacc_len; omega
  have hinv : ∀ (ls : List ℕ) (a : List ℕ × BState),
      (∀ x ∈ ls, x.bits.length ≤ L) →
      let r := ls.foldl notBitsStep a
      r.2.1 = a.2.1 + ls.length ∧
      r.1.length ≤ a.1.length + ls.length ∧
      r.2.2.length ≤ a.2.2.length + 2 * ls.length ∧
      (∀ w ∈ r.1, w ∈ a.1 ∨ (a.2.1 ≤ w ∧ w < a.2.1 + ls.length)) ∧
      (∀ g ∈ r.2.2, g ∈ a.2.2 ∨
        (g.1 ≤ 4 ∧ (g.2.1 < a.2.1 + ls.length ∨ g.2.1.bits.length ≤ L) ∧
         g.2.2.1 < a.2.1 + ls.length ∧ g.2.2.2 = 0)) := by
    intro ls
    induction ls with
    | nil => intro a _; exact ⟨rfl, le_rfl, le_rfl, fun _ h => Or.inl h, fun _ h => Or.inl h⟩
    | cons x ls ih =>
        intro a hls
        simp only [List.foldl_cons, List.length_cons]
        have hx : x.bits.length ≤ L := hls x List.mem_cons_self
        have hstep : (notBitsStep a x).2.1 = a.2.1 + 1 ∧
            (notBitsStep a x).1.length ≤ a.1.length + 1 ∧
            (notBitsStep a x).2.2.length ≤ a.2.2.length + 2 ∧
            (∀ w ∈ (notBitsStep a x).1, w ∈ a.1 ∨ w = a.2.1) ∧
            (∀ g ∈ (notBitsStep a x).2.2, g ∈ a.2.2 ∨
              (g.1 ≤ 4 ∧ (g.2.1 < a.2.1 + 1 ∨ g.2.1.bits.length ≤ L) ∧
               g.2.2.1 < a.2.1 + 1 ∧ g.2.2.2 = 0)) := by
          simp only [notBitsStep, notBit, rgX, rgCnot]
          refine ⟨by simp, by simp, by simp, fun w hw => ?_, fun g hg => ?_⟩
          · rcases List.mem_cons.mp hw with rfl | hw' <;> [exact Or.inr rfl; exact Or.inl hw']
          · rcases List.mem_cons.mp hg with rfl | hg1
            · exact Or.inr ⟨by norm_num, Or.inl (by simp only; omega), by simp only; omega, rfl⟩
            · rcases List.mem_cons.mp hg1 with rfl | hg2
              · exact Or.inr ⟨by norm_num, Or.inr hx, by simp only; omega, rfl⟩
              · exact Or.inl hg2
        obtain ⟨r1, r2, r3, r4, r5⟩ := ih (notBitsStep a x) (fun y hy => hls y (List.mem_cons_of_mem _ hy))
        refine ⟨by omega, by omega, by omega, fun w hw => ?_, fun g hg => ?_⟩
        · rcases r4 w hw with hw1 | ⟨hw2, hw3⟩
          · rcases hstep.2.2.2.1 w hw1 with ha | rfl
            · exact Or.inl ha
            · exact Or.inr ⟨le_rfl, by omega⟩
          · exact Or.inr ⟨by omega, by omega⟩
        · rcases r5 g hg with hg1 | ⟨g1, g2, g3, g4⟩
          · rcases hstep.2.2.2.2 g hg1 with ha | ⟨h1, h2, h3, h4⟩
            · exact Or.inl ha
            · exact Or.inr ⟨h1, by rcases h2 with h2 | h2 <;> [exact Or.inl (by omega); exact Or.inr h2], by omega, h4⟩
          · exact Or.inr ⟨g1, by rcases g2 with g2 | g2 <;> [exact Or.inl (by omega); exact Or.inr g2], by omega, g4⟩
  obtain ⟨r1, r2, r3, r4, r5⟩ := hinv pre acc has_bits
  set res := pre.foldl notBitsStep acc
  have ha1_enc : (encodeList Nat.bits acc.1).length ≤ L := by
    simp only [encodePair_length] at hacc_len; omega
  have ha2_enc : (encodeList (enc (α := RGate)) acc.2.2).length ≤ L := by
    simp only [encodePair_length] at hacc_len; omega
  have hs0_bits : acc.2.1.bits.length ≤ L := by
    simp only [encodePair_length] at hacc_len; omega
  have hpre_bits : pre.length.bits.length ≤ L := (bits_len_le_self pre.length).trans hpre_le
  have hmax_bits : ∀ w, w < acc.2.1 + pre.length → w.bits.length ≤ L + 1 := fun w hw =>
    (NatBinary.length_mono hw.le).trans ((NatBinary.add_length acc.2.1 pre.length).trans (by omega))
  have ha1_len : acc.1.length ≤ L := (EncodedList.length_le Nat.bits acc.1).trans ha1_enc
  have ha2_len : acc.2.2.length ≤ L := (EncodedList.length_le (enc (α := RGate)) acc.2.2).trans ha2_enc
  have hr1_enc : (encodeList Nat.bits res.1).length ≤ (2 * L) * (2 * (L + 1) + 1) := by
    refine (enc_list_nat_le res.1 (L + 1) (fun w hw => ?_)).trans (Nat.mul_le_mul_right _ (by omega))
    rcases r4 w hw with hw1 | ⟨_, hw2⟩
    · exact (enc_list_nat_member_bits hw1).trans (by omega)
    · exact hmax_bits w hw2
  have hrg_len : ∀ g ∈ res.2.2, (enc g).length ≤ 5 * (L + 1) + 10 := fun g hg => by
    rcases r5 g hg with hg1 | ⟨g1, g2, g3, g4⟩
    · exact (enc_list_rgate_member hg1).trans (by omega)
    · have hg2 : g.2.1.bits.length ≤ L + 1 := by
        rcases g2 with h | h <;> [exact hmax_bits _ h; omega]
      exact enc_rgate_le g (L + 1) g1 hg2 (hmax_bits _ g3) (by simp [g4])
  have hr2_enc : (encodeList (enc (α := RGate)) res.2.2).length ≤ (3 * L) * (2 * (5 * (L + 1) + 10) + 1) :=
    (EncodedList.length_bound (enc (α := RGate)) res.2.2 (5 * (L + 1) + 10) hrg_len).trans
      (Nat.mul_le_mul_right _ (by omega))
  have hr21_bits : res.2.1.bits.length ≤ L + 1 := by
    rw [r1]; exact (NatBinary.add_length acc.2.1 pre.length).trans (by omega)
  change (encodePair (encodeList Nat.bits) (encodePair Nat.bits (encodeList (enc (α := RGate)))) res).length ≤
      (50 * X ^ 2 + 200 * X + 50).eval L
  simp only [encodePair_length, eval_add, eval_mul, eval_pow, eval_ofNat, eval_X]
  nlinarith

@[fun_prop] theorem notBitsFold_poly :
    Poly (fun x : List ℕ × (List ℕ × BState) => x.1.foldl notBitsStep x.2) :=
  ⟨notBitsFoldProg⟩

@[fun_prop] theorem notBitsFold_poly_comp {α : Type} [Coding α]
    {xs : α → List ℕ} {init : α → List ℕ × BState}
    (hxs : Poly xs) (hinit : Poly init) :
    Poly (fun x => (xs x).foldl notBitsStep (init x)) :=
  Poly.comp (f := fun p : List ℕ × (List ℕ × BState) => p.1.foldl notBitsStep p.2)
    notBitsFold_poly (Poly.pair hxs hinit)

@[fun_prop] theorem notBits_poly :
    Poly (fun x : List ℕ × BState => notBits x.1 x.2) := by
  unfold notBits; fun_prop
@[fun_prop] theorem notBits_poly_comp {α : Type} [Coding α] {xs : α → List ℕ} {st : α → BState}
    (hxs : Poly xs) (hst : Poly st) : Poly (fun x => notBits (xs x) (st x)) :=
  Poly.comp (f := fun p : List ℕ × BState => notBits p.1 p.2) notBits_poly (Poly.pair hxs hst)

@[fun_prop] theorem addBitsStep_poly :
    Poly (fun x : ((List ℕ × List ℕ × ℕ) × BState) × ℕ => addBitsStep x.1 x.2) := by
  simp only [addBitsStep, List.drop_one]; fun_prop

noncomputable def addBitsFoldProg :
    PolyProgram (encodePair (encodeList Nat.bits) (enc (α := (List ℕ × List ℕ × ℕ) × BState)))
      (enc (α := (List ℕ × List ℕ × ℕ) × BState))
      (fun x : List ℕ × ((List ℕ × List ℕ × ℕ) × BState) => x.1.foldl addBitsStep x.2) := by
  refine PolyProgram.listFold addBitsStep_poly.program 0 (200 * X ^ 2 + 800 * X + 100) (fun as acc pre _ he => ?_)
  set L := (enc (as, acc)).length
  have hpre_le : pre.length ≤ L := by
    have h1 : pre.length ≤ as.length := by rw [he, List.length_append]; omega
    exact h1.trans ((EncodedList.length_le Nat.bits as).trans (by
      simp only [L, enc, Coding.encode, encodePair_length]; omega))
  have has_bits : ∀ x ∈ pre, x.bits.length ≤ L := fun x hx => by
    have hmem : x ∈ as := by rw [he]; exact List.mem_append.mpr (Or.inl hx)
    exact (enc_list_nat_member_bits hmem).trans (by simp [L, enc, Coding.encode, encodePair_length]; omega)
  have hacc_len : (encodePair (encodePair (encodeList Nat.bits) (encodePair (encodeList Nat.bits) Nat.bits))
      (encodePair Nat.bits (encodeList (enc (α := RGate)))) acc).length ≤ L := by
    simp only [L, enc, Coding.encode, encodePair_length]; omega
  have ha11_enc : (encodeList Nat.bits acc.1.1).length ≤ L := by
    simp only [encodePair_length] at hacc_len; omega
  have ha12_enc : (encodeList Nat.bits acc.1.2.1).length ≤ L := by
    simp only [encodePair_length] at hacc_len; omega
  have ha22_enc : (encodeList (enc (α := RGate)) acc.2.2).length ≤ L := by
    simp only [encodePair_length] at hacc_len; omega
  have hs0_bits : acc.2.1.bits.length ≤ L := by
    simp only [encodePair_length] at hacc_len; omega
  have hc0_bits : acc.1.2.2.bits.length ≤ L := by
    simp only [encodePair_length] at hacc_len; omega
  have hy0_bits : ∀ y ∈ acc.1.2.1, y.bits.length ≤ L := fun y hy =>
    (enc_list_nat_member_bits hy).trans ha12_enc
  have hpre_bits : pre.length.bits.length ≤ L := (bits_len_le_self pre.length).trans hpre_le
  have h5_bits : (5 * pre.length).bits.length ≤ L + 3 := by
    have hm := NatBinary.mul_length 5 pre.length
    have h5 : (5 : ℕ).bits.length = 3 := rfl
    omega
  have hmax_bits : ∀ w, w < acc.2.1 + 5 * pre.length → w.bits.length ≤ L + 4 := fun w hw =>
    (NatBinary.length_mono hw.le).trans ((NatBinary.add_length acc.2.1 (5 * pre.length)).trans (by omega))
  have hinv : ∀ (ls : List ℕ) (a : (List ℕ × List ℕ × ℕ) × BState),
      (∀ x ∈ ls, x.bits.length ≤ L) →
      (∀ y ∈ a.1.2.1, y.bits.length ≤ L) →
      a.1.2.2.bits.length ≤ L ∨ a.1.2.2 < a.2.1 →
      let r := ls.foldl addBitsStep a
      r.2.1 ≤ a.2.1 + 5 * ls.length ∧
      r.1.1.length ≤ a.1.1.length + ls.length ∧
      r.1.2.1.length ≤ a.1.2.1.length ∧
      r.2.2.length ≤ a.2.2.length + 8 * ls.length ∧
      (∀ y ∈ r.1.2.1, y ∈ a.1.2.1) ∧
      (r.1.2.2 = a.1.2.2 ∨ (a.2.1 ≤ r.1.2.2 ∧ r.1.2.2 < a.2.1 + 5 * ls.length)) ∧
      (∀ w ∈ r.1.1, w ∈ a.1.1 ∨ (a.2.1 ≤ w ∧ w < a.2.1 + 5 * ls.length)) ∧
      (∀ g ∈ r.2.2, g ∈ a.2.2 ∨
        (g.1 ≤ 4 ∧
         (g.2.1 < a.2.1 + 5 * ls.length ∨ g.2.1.bits.length ≤ L) ∧
         (g.2.2.1 < a.2.1 + 5 * ls.length ∨ g.2.2.1.bits.length ≤ L) ∧
         (g.2.2.2 < a.2.1 + 5 * ls.length ∨ g.2.2.2.bits.length ≤ L))) := by
    intro ls
    induction ls with
    | nil =>
        intro a _ _ _
        simp only [List.foldl_nil, List.length_nil]
        exact ⟨by omega, le_rfl, le_rfl, le_rfl, fun _ h => h, Or.inl trivial, fun _ h => Or.inl h, fun _ h => Or.inl h⟩
    | cons x ls ih =>
        intro a hls hay hacin
        simp only [List.foldl_cons, List.length_cons]
        have hx : x.bits.length ≤ L := hls x List.mem_cons_self
        have hy_bits : (a.1.2.1.head?.getD 0).bits.length ≤ L := by
          cases hys : a.1.2.1 with
          | nil => simp
          | cons y ys => exact hay y (hys ▸ List.mem_cons_self)
        have hfa := fullAdder_bound x (a.1.2.1.head?.getD 0) a.1.2.2 a.2 L (Or.inl hx) (Or.inl hy_bits) hacin
        dsimp only at hfa
        have hstep : (addBitsStep a x).2.1 ≤ a.2.1 + 5 ∧
            (addBitsStep a x).1.1.length ≤ a.1.1.length + 1 ∧
            (addBitsStep a x).1.2.1.length ≤ a.1.2.1.length ∧
            (addBitsStep a x).2.2.length ≤ a.2.2.length + 8 ∧
            (∀ y ∈ (addBitsStep a x).1.2.1, y ∈ a.1.2.1) ∧
            ((addBitsStep a x).1.2.2 = a.1.2.2 ∨ (a.2.1 ≤ (addBitsStep a x).1.2.2 ∧ (addBitsStep a x).1.2.2 < a.2.1 + 5)) ∧
            (∀ w ∈ (addBitsStep a x).1.1, w ∈ a.1.1 ∨ (a.2.1 ≤ w ∧ w < a.2.1 + 5)) ∧
            (∀ g ∈ (addBitsStep a x).2.2, g ∈ a.2.2 ∨
              (g.1 ≤ 4 ∧
               (g.2.1 < a.2.1 + 5 ∨ g.2.1.bits.length ≤ L) ∧
               (g.2.2.1 < a.2.1 + 5 ∨ g.2.2.1.bits.length ≤ L) ∧
               (g.2.2.2 < a.2.1 + 5 ∨ g.2.2.2.bits.length ≤ L))) := by
          dsimp only [addBitsStep]
          refine ⟨hfa.1.le, by simp, by simp [List.length_drop], hfa.2.1.le,
            fun y hy => List.mem_of_mem_drop hy,
            Or.inr ⟨hfa.2.2.2.2.1, hfa.2.2.2.2.2.1⟩, fun w hw => ?_, hfa.2.2.2.2.2.2⟩
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact Or.inr ⟨hfa.2.2.1, hfa.2.2.2.1⟩
          · exact Or.inl hw'
        have hay' : ∀ y ∈ (addBitsStep a x).1.2.1, y.bits.length ≤ L := fun y hy => hay y (hstep.2.2.2.2.1 y hy)
        have hacin' : (addBitsStep a x).1.2.2.bits.length ≤ L ∨ (addBitsStep a x).1.2.2 < (addBitsStep a x).2.1 := by
          rcases hstep.2.2.2.2.2.1 with heq | ⟨_, hlt⟩
          · rw [heq]; rcases hacin with h | h
            · exact Or.inl h
            · right; exact lt_of_lt_of_le h (by dsimp only [addBitsStep]; omega)
          · right; exact lt_of_lt_of_le hlt (by dsimp only [addBitsStep]; omega)
        obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ :=
          ih (addBitsStep a x) (fun z hz => hls z (List.mem_cons_of_mem _ hz)) hay' hacin'
        have ha_mono : a.2.1 ≤ (addBitsStep a x).2.1 := by dsimp only [addBitsStep]; omega
        refine ⟨by omega, by omega, by omega, by omega,
          fun y hy => hstep.2.2.2.2.1 y (r5 y hy), ?_, fun w hw => ?_, fun g hg => ?_⟩
        · rcases r6 with heq | ⟨ha1, ha2⟩
          · rw [heq]; rcases hstep.2.2.2.2.2.1 with h0 | ⟨h1, h2⟩
            · exact Or.inl h0
            · exact Or.inr ⟨h1, by omega⟩
          · exact Or.inr ⟨le_trans ha_mono ha1, by omega⟩
        · rcases r7 w hw with hw1 | ⟨hw2, hw3⟩
          · rcases hstep.2.2.2.2.2.2.1 w hw1 with ha | ⟨h1, h2⟩
            · exact Or.inl ha
            · exact Or.inr ⟨h1, by omega⟩
          · exact Or.inr ⟨le_trans ha_mono hw2, by omega⟩
        · rcases r8 g hg with hg1 | ⟨g1, g2, g3, g4⟩
          · rcases hstep.2.2.2.2.2.2.2 g hg1 with ha | ⟨h1, h2, h3, h4⟩
            · exact Or.inl ha
            · exact Or.inr ⟨h1,
                by rcases h2 with h2 | h2 <;> [exact Or.inl (by omega); exact Or.inr h2],
                by rcases h3 with h3 | h3 <;> [exact Or.inl (by omega); exact Or.inr h3],
                by rcases h4 with h4 | h4 <;> [exact Or.inl (by omega); exact Or.inr h4]⟩
          · exact Or.inr ⟨g1,
              by rcases g2 with g2 | g2 <;> [exact Or.inl (by omega); exact Or.inr g2],
              by rcases g3 with g3 | g3 <;> [exact Or.inl (by omega); exact Or.inr g3],
              by rcases g4 with g4 | g4 <;> [exact Or.inl (by omega); exact Or.inr g4]⟩
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := hinv pre acc has_bits hy0_bits (Or.inl hc0_bits)
  set res := pre.foldl addBitsStep acc
  have ha11_len : acc.1.1.length ≤ L := (EncodedList.length_le Nat.bits acc.1.1).trans ha11_enc
  have ha12_len : acc.1.2.1.length ≤ L := (EncodedList.length_le Nat.bits acc.1.2.1).trans ha12_enc
  have ha22_len : acc.2.2.length ≤ L := (EncodedList.length_le (enc (α := RGate)) acc.2.2).trans ha22_enc
  have hr11_enc : (encodeList Nat.bits res.1.1).length ≤ (2 * L) * (2 * (L + 4) + 1) := by
    refine (enc_list_nat_le res.1.1 (L + 4) (fun w hw => ?_)).trans (Nat.mul_le_mul_right _ (by omega))
    rcases r7 w hw with hw1 | ⟨_, hw2⟩
    · exact (enc_list_nat_member_bits hw1).trans (by omega)
    · exact hmax_bits w hw2
  have hr12_enc : (encodeList Nat.bits res.1.2.1).length ≤ L * (2 * L + 1) :=
    (enc_list_nat_le res.1.2.1 L (fun y hy => hy0_bits y (r5 y hy))).trans (Nat.mul_le_mul_right _ (r3.trans ha12_len))
  have hr1c_bits : res.1.2.2.bits.length ≤ L + 4 := by
    rcases r6 with heq | ⟨_, hlt⟩
    · rw [heq]; omega
    · exact hmax_bits _ hlt
  have hrg_len : ∀ g ∈ res.2.2, (enc g).length ≤ 5 * (L + 4) + 10 := fun g hg => by
    rcases r8 g hg with hg1 | ⟨g1, g2, g3, g4⟩
    · exact (enc_list_rgate_member hg1).trans (by omega)
    · have ha : g.2.1.bits.length ≤ L + 4 := by rcases g2 with h | h <;> [exact hmax_bits _ h; omega]
      have hb : g.2.2.1.bits.length ≤ L + 4 := by rcases g3 with h | h <;> [exact hmax_bits _ h; omega]
      have hc : g.2.2.2.bits.length ≤ L + 4 := by rcases g4 with h | h <;> [exact hmax_bits _ h; omega]
      exact enc_rgate_le g (L + 4) g1 ha hb hc
  have hr22_enc : (encodeList (enc (α := RGate)) res.2.2).length ≤ (9 * L) * (2 * (5 * (L + 4) + 10) + 1) :=
    (EncodedList.length_bound (enc (α := RGate)) res.2.2 (5 * (L + 4) + 10) hrg_len).trans
      (Nat.mul_le_mul_right _ (by omega))
  have hr21_bits : res.2.1.bits.length ≤ L + 4 :=
    (NatBinary.length_mono r1).trans ((NatBinary.add_length acc.2.1 (5 * pre.length)).trans (by omega))
  change (encodePair (encodePair (encodeList Nat.bits) (encodePair (encodeList Nat.bits) Nat.bits))
      (encodePair Nat.bits (encodeList (enc (α := RGate)))) res).length ≤
      (200 * X ^ 2 + 800 * X + 100).eval L
  simp only [encodePair_length, eval_add, eval_mul, eval_pow, eval_ofNat, eval_X]
  nlinarith

@[fun_prop] theorem addBitsFold_poly :
    Poly (fun x : List ℕ × ((List ℕ × List ℕ × ℕ) × BState) => x.1.foldl addBitsStep x.2) :=
  ⟨addBitsFoldProg⟩

@[fun_prop] theorem addBitsFold_poly_comp {α : Type} [Coding α]
    {xs : α → List ℕ} {init : α → (List ℕ × List ℕ × ℕ) × BState}
    (hxs : Poly xs) (hinit : Poly init) :
    Poly (fun x => (xs x).foldl addBitsStep (init x)) :=
  Poly.comp (f := fun p : List ℕ × ((List ℕ × List ℕ × ℕ) × BState) => p.1.foldl addBitsStep p.2)
    addBitsFold_poly (Poly.pair hxs hinit)

@[fun_prop] theorem addBitsAux_poly :
    Poly (fun x : List ℕ × (List ℕ × (ℕ × BState)) => addBitsAux x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold addBitsAux; fun_prop
@[fun_prop] theorem addBitsAux_poly_comp {α : Type} [Coding α]
    {xs ys : α → List ℕ} {cin : α → ℕ} {st : α → BState}
    (hxs : Poly xs) (hys : Poly ys) (hc : Poly cin) (hst : Poly st) :
    Poly (fun x => addBitsAux (xs x) (ys x) (cin x) (st x)) :=
  Poly.comp (f := fun p : List ℕ × (List ℕ × (ℕ × BState)) => addBitsAux p.1 p.2.1 p.2.2.1 p.2.2.2)
    addBitsAux_poly (Poly.pair hxs (Poly.pair hys (Poly.pair hc hst)))

@[fun_prop] theorem subLtBits_poly :
    Poly (fun x : List ℕ × (List ℕ × BState) => subLtBits x.1 x.2.1 x.2.2) := by
  unfold subLtBits; fun_prop
@[fun_prop] theorem subLtBits_poly_comp {α : Type} [Coding α]
    {xs ys : α → List ℕ} {st : α → BState}
    (hxs : Poly xs) (hys : Poly ys) (hst : Poly st) :
    Poly (fun x => subLtBits (xs x) (ys x) (st x)) :=
  Poly.comp (f := fun p : List ℕ × (List ℕ × BState) => subLtBits p.1 p.2.1 p.2.2)
    subLtBits_poly (Poly.pair hxs (Poly.pair hys hst))

@[fun_prop] theorem muxBitsStep_poly :
    Poly (fun x : ℕ × (((List ℕ × List ℕ) × BState) × ℕ) => muxBitsStep x.1 x.2.1 x.2.2) := by
  simp only [muxBitsStep, List.drop_one]; fun_prop

noncomputable def muxBitsFoldProg :
    PolyProgram (encodePair (encodeList Nat.bits) (enc (α := ℕ × ((List ℕ × List ℕ) × BState))))
      (enc (α := ℕ × ((List ℕ × List ℕ) × BState)))
      (fun x : List ℕ × (ℕ × ((List ℕ × List ℕ) × BState)) =>
        x.1.foldl (fun p b => (p.1, muxBitsStep p.1 p.2 b)) x.2) := by
  have hstep : Poly (fun x : (ℕ × ((List ℕ × List ℕ) × BState)) × ℕ => (x.1.1, muxBitsStep x.1.1 x.1.2 x.2)) := by
    fun_prop
  refine PolyProgram.listFold hstep.program 0 (150 * X ^ 2 + 600 * X + 100) (fun as acc pre _ he => ?_)
  set L := (enc (as, acc)).length
  have hpre_le : pre.length ≤ L := by
    have h1 : pre.length ≤ as.length := by rw [he, List.length_append]; omega
    exact h1.trans ((EncodedList.length_le Nat.bits as).trans (by
      simp only [L, enc, Coding.encode, encodePair_length]; omega))
  have has_bits : ∀ x ∈ pre, x.bits.length ≤ L := fun x hx => by
    have hmem : x ∈ as := by rw [he]; exact List.mem_append.mpr (Or.inl hx)
    exact (enc_list_nat_member_bits hmem).trans (by simp [L, enc, Coding.encode, encodePair_length]; omega)
  have hacc_len : (encodePair Nat.bits (encodePair (encodePair (encodeList Nat.bits) (encodeList Nat.bits))
      (encodePair Nat.bits (encodeList (enc (α := RGate))))) acc).length ≤ L := by
    simp only [L, enc, Coding.encode, encodePair_length]; omega
  have ha11_enc : (encodeList Nat.bits acc.2.1.1).length ≤ L := by
    simp only [encodePair_length] at hacc_len; omega
  have ha12_enc : (encodeList Nat.bits acc.2.1.2).length ≤ L := by
    simp only [encodePair_length] at hacc_len; omega
  have ha22_enc : (encodeList (enc (α := RGate)) acc.2.2.2).length ≤ L := by
    simp only [encodePair_length] at hacc_len; omega
  have hsel_bits : acc.1.bits.length ≤ L := by
    simp only [encodePair_length] at hacc_len; omega
  have hs0_bits : acc.2.2.1.bits.length ≤ L := by
    simp only [encodePair_length] at hacc_len; omega
  have hy0_bits : ∀ y ∈ acc.2.1.2, y.bits.length ≤ L := fun y hy =>
    (enc_list_nat_member_bits hy).trans ha12_enc
  have hpre_bits : pre.length.bits.length ≤ L := (bits_len_le_self pre.length).trans hpre_le
  have h3_bits : (3 * pre.length).bits.length ≤ L + 2 := by
    have hm := NatBinary.mul_length 3 pre.length
    have h3 : (3 : ℕ).bits.length = 2 := rfl
    omega
  have hmax_bits : ∀ w, w < acc.2.2.1 + 3 * pre.length → w.bits.length ≤ L + 3 := fun w hw =>
    (NatBinary.length_mono hw.le).trans ((NatBinary.add_length acc.2.2.1 (3 * pre.length)).trans (by omega))
  have hinv : ∀ (ls : List ℕ) (a : ℕ × ((List ℕ × List ℕ) × BState)),
      a.1.bits.length ≤ L →
      (∀ x ∈ ls, x.bits.length ≤ L) →
      (∀ y ∈ a.2.1.2, y.bits.length ≤ L) →
      let r := ls.foldl (fun p b => (p.1, muxBitsStep p.1 p.2 b)) a
      r.1 = a.1 ∧
      r.2.2.1 ≤ a.2.2.1 + 3 * ls.length ∧
      r.2.1.1.length ≤ a.2.1.1.length + ls.length ∧
      r.2.1.2.length ≤ a.2.1.2.length ∧
      r.2.2.2.length ≤ a.2.2.2.length + 5 * ls.length ∧
      (∀ y ∈ r.2.1.2, y ∈ a.2.1.2) ∧
      (∀ w ∈ r.2.1.1, w ∈ a.2.1.1 ∨ (a.2.2.1 ≤ w ∧ w < a.2.2.1 + 3 * ls.length)) ∧
      (∀ g ∈ r.2.2.2, g ∈ a.2.2.2 ∨
        (g.1 ≤ 4 ∧
         (g.2.1 < a.2.2.1 + 3 * ls.length ∨ g.2.1.bits.length ≤ L) ∧
         (g.2.2.1 < a.2.2.1 + 3 * ls.length ∨ g.2.2.1.bits.length ≤ L) ∧
         (g.2.2.2 < a.2.2.1 + 3 * ls.length ∨ g.2.2.2.bits.length ≤ L))) := by
    intro ls
    induction ls with
    | nil =>
        intro a _ _ _
        simp only [List.foldl_nil, List.length_nil]
        exact ⟨trivial, by omega, le_rfl, le_rfl, le_rfl, fun _ h => h, fun _ h => Or.inl h, fun _ h => Or.inl h⟩
    | cons x ls ih =>
        intro a ha1 hls hay
        simp only [List.foldl_cons, List.length_cons]
        have hx : x.bits.length ≤ L := hls x List.mem_cons_self
        have hy_bits : (a.2.1.2.head?.getD 0).bits.length ≤ L := by
          cases hys : a.2.1.2 with
          | nil => simp
          | cons y ys => exact hay y (hys ▸ List.mem_cons_self)
        have hmb := muxBit_bound a.1 x (a.2.1.2.head?.getD 0) a.2.2 L (Or.inl ha1) (Or.inl hx) (Or.inl hy_bits)
        dsimp only at hmb
        have hstep : (muxBitsStep a.1 a.2 x).2.1 ≤ a.2.2.1 + 3 ∧
            (muxBitsStep a.1 a.2 x).1.1.length ≤ a.2.1.1.length + 1 ∧
            (muxBitsStep a.1 a.2 x).1.2.length ≤ a.2.1.2.length ∧
            (muxBitsStep a.1 a.2 x).2.2.length ≤ a.2.2.2.length + 5 ∧
            (∀ y ∈ (muxBitsStep a.1 a.2 x).1.2, y ∈ a.2.1.2) ∧
            (∀ w ∈ (muxBitsStep a.1 a.2 x).1.1, w ∈ a.2.1.1 ∨ (a.2.2.1 ≤ w ∧ w < a.2.2.1 + 3)) ∧
            (∀ g ∈ (muxBitsStep a.1 a.2 x).2.2, g ∈ a.2.2.2 ∨
              (g.1 ≤ 4 ∧
               (g.2.1 < a.2.2.1 + 3 ∨ g.2.1.bits.length ≤ L) ∧
               (g.2.2.1 < a.2.2.1 + 3 ∨ g.2.2.1.bits.length ≤ L) ∧
               (g.2.2.2 < a.2.2.1 + 3 ∨ g.2.2.2.bits.length ≤ L))) := by
          dsimp only [muxBitsStep]
          refine ⟨hmb.1.le, by simp, by simp [List.length_drop], hmb.2.1.le,
            fun y hy => List.mem_of_mem_drop hy, fun w hw => ?_, hmb.2.2.2⟩
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact Or.inr ⟨by rw [hmb.2.2.1]; omega, by rw [hmb.2.2.1]; omega⟩
          · exact Or.inl hw'
        obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩ :=
          ih (a.1, muxBitsStep a.1 a.2 x) ha1 (fun z hz => hls z (List.mem_cons_of_mem _ hz))
            (fun y hy => hay y (hstep.2.2.2.2.1 y hy))
        dsimp only at r0 r1 r2 r3 r4 r5 r6 r7
        have ha_mono : a.2.2.1 ≤ (muxBitsStep a.1 a.2 x).2.1 := by dsimp only [muxBitsStep]; omega
        have hdist3 : 3 * (ls.length + 1) = 3 + 3 * ls.length := by ring
        have hdist5 : 5 * (ls.length + 1) = 5 + 5 * ls.length := by ring
        refine ⟨r0, by rw [hdist3]; omega, by omega, by omega, by rw [hdist5]; omega,
          fun y hy => hstep.2.2.2.2.1 y (r5 y hy), fun w hw => ?_, fun g hg => ?_⟩
        · rcases r6 w hw with hw1 | ⟨hw2, hw3⟩
          · rcases hstep.2.2.2.2.2.1 w hw1 with ha | ⟨h1, h2⟩
            · exact Or.inl ha
            · exact Or.inr ⟨h1, by rw [hdist3]; omega⟩
          · exact Or.inr ⟨le_trans ha_mono hw2, by rw [hdist3]; omega⟩
        · rcases r7 g hg with hg1 | ⟨g1, g2, g3, g4⟩
          · rcases hstep.2.2.2.2.2.2 g hg1 with ha | ⟨h1, h2, h3, h4⟩
            · exact Or.inl ha
            · exact Or.inr ⟨h1,
                by rcases h2 with h2 | h2 <;> [exact Or.inl (by rw [hdist3]; omega); exact Or.inr h2],
                by rcases h3 with h3 | h3 <;> [exact Or.inl (by rw [hdist3]; omega); exact Or.inr h3],
                by rcases h4 with h4 | h4 <;> [exact Or.inl (by rw [hdist3]; omega); exact Or.inr h4]⟩
          · exact Or.inr ⟨g1,
              by rcases g2 with g2 | g2 <;> [exact Or.inl (by rw [hdist3]; omega); exact Or.inr g2],
              by rcases g3 with g3 | g3 <;> [exact Or.inl (by rw [hdist3]; omega); exact Or.inr g3],
              by rcases g4 with g4 | g4 <;> [exact Or.inl (by rw [hdist3]; omega); exact Or.inr g4]⟩
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩ := hinv pre acc hsel_bits has_bits hy0_bits
  set res := pre.foldl (fun p b => (p.1, muxBitsStep p.1 p.2 b)) acc
  have ha11_len : acc.2.1.1.length ≤ L := (EncodedList.length_le Nat.bits acc.2.1.1).trans ha11_enc
  have ha12_len : acc.2.1.2.length ≤ L := (EncodedList.length_le Nat.bits acc.2.1.2).trans ha12_enc
  have ha22_len : acc.2.2.2.length ≤ L := (EncodedList.length_le (enc (α := RGate)) acc.2.2.2).trans ha22_enc
  have hr11_enc : (encodeList Nat.bits res.2.1.1).length ≤ (2 * L) * (2 * (L + 3) + 1) := by
    refine (enc_list_nat_le res.2.1.1 (L + 3) (fun w hw => ?_)).trans (Nat.mul_le_mul_right _ (by omega))
    rcases r6 w hw with hw1 | ⟨_, hw2⟩
    · exact (enc_list_nat_member_bits hw1).trans (by omega)
    · exact hmax_bits w hw2
  have hr12_enc : (encodeList Nat.bits res.2.1.2).length ≤ L * (2 * L + 1) :=
    (enc_list_nat_le res.2.1.2 L (fun y hy => hy0_bits y (r5 y hy))).trans (Nat.mul_le_mul_right _ (r3.trans ha12_len))
  have hrg_len : ∀ g ∈ res.2.2.2, (enc g).length ≤ 5 * (L + 3) + 10 := fun g hg => by
    rcases r7 g hg with hg1 | ⟨g1, g2, g3, g4⟩
    · exact (enc_list_rgate_member hg1).trans (by omega)
    · have ha : g.2.1.bits.length ≤ L + 3 := by rcases g2 with h | h <;> [exact hmax_bits _ h; omega]
      have hb : g.2.2.1.bits.length ≤ L + 3 := by rcases g3 with h | h <;> [exact hmax_bits _ h; omega]
      have hc : g.2.2.2.bits.length ≤ L + 3 := by rcases g4 with h | h <;> [exact hmax_bits _ h; omega]
      exact enc_rgate_le g (L + 3) g1 ha hb hc
  have hr22_enc : (encodeList (enc (α := RGate)) res.2.2.2).length ≤ (6 * L) * (2 * (5 * (L + 3) + 10) + 1) :=
    (EncodedList.length_bound (enc (α := RGate)) res.2.2.2 (5 * (L + 3) + 10) hrg_len).trans
      (Nat.mul_le_mul_right _ (by omega))
  have hr21_bits : res.2.2.1.bits.length ≤ L + 3 :=
    (NatBinary.length_mono r1).trans ((NatBinary.add_length acc.2.2.1 (3 * pre.length)).trans (by omega))
  have hr0_bits : res.1.bits.length ≤ L := by rw [r0]; exact hsel_bits
  change (encodePair Nat.bits (encodePair (encodePair (encodeList Nat.bits) (encodeList Nat.bits))
      (encodePair Nat.bits (encodeList (enc (α := RGate))))) res).length ≤
      (150 * X ^ 2 + 600 * X + 100).eval L
  simp only [encodePair_length, eval_add, eval_mul, eval_pow, eval_ofNat, eval_X]
  nlinarith

@[fun_prop] theorem muxBitsFold_poly :
    Poly (fun x : List ℕ × (ℕ × ((List ℕ × List ℕ) × BState)) =>
      x.1.foldl (fun p b => (p.1, muxBitsStep p.1 p.2 b)) x.2) :=
  ⟨muxBitsFoldProg⟩

@[fun_prop] theorem muxBitsFold_poly_comp {α : Type} [Coding α]
    {xs : α → List ℕ} {init : α → ℕ × ((List ℕ × List ℕ) × BState)}
    (hxs : Poly xs) (hinit : Poly init) :
    Poly (fun x => (xs x).foldl (fun p b => (p.1, muxBitsStep p.1 p.2 b)) (init x)) :=
  Poly.comp (f := fun p : List ℕ × (ℕ × ((List ℕ × List ℕ) × BState)) =>
      p.1.foldl (fun p b => (p.1, muxBitsStep p.1 p.2 b)) p.2)
    muxBitsFold_poly (Poly.pair hxs hinit)

@[fun_prop] theorem muxBits_poly :
    Poly (fun x : ℕ × (List ℕ × (List ℕ × BState)) => muxBits x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  have h : (fun x : ℕ × (List ℕ × (List ℕ × BState)) => muxBits x.1 x.2.1 x.2.2.1 x.2.2.2) =
      fun x =>
        let r := (x.2.1.foldl (fun p b => (p.1, muxBitsStep p.1 p.2 b)) (x.1, (([], x.2.2.1), x.2.2.2))).2
        (r.1.1.reverse, r.2) := by
    funext x
    simp only [muxBits, ← foldl_with_ctx]
  rw [h]; fun_prop
@[fun_prop] theorem muxBits_poly_comp {α : Type} [Coding α]
    {sel : α → ℕ} {xs ys : α → List ℕ} {st : α → BState}
    (hs : Poly sel) (hxs : Poly xs) (hys : Poly ys) (hst : Poly st) :
    Poly (fun x => muxBits (sel x) (xs x) (ys x) (st x)) :=
  Poly.comp (f := fun p : ℕ × (List ℕ × (List ℕ × BState)) => muxBits p.1 p.2.1 p.2.2.1 p.2.2.2)
    muxBits_poly (Poly.pair hs (Poly.pair hxs (Poly.pair hys hst)))

def natToBoolsStep (st : ℕ × List Bool) (_ : Bool) : ℕ × List Bool :=
  (st.1 / 2, decide (st.1 % 2 = 1) :: st.2)

@[fun_prop] theorem natToBoolsStep_poly :
    Poly (fun x : (ℕ × List Bool) × Bool => natToBoolsStep x.1 x.2) := by
  unfold natToBoolsStep; fun_prop

noncomputable def natToBoolsFoldProg :
    PolyProgram (encodePair (encodeList encodeBool) (enc (α := ℕ × List Bool)))
      (enc (α := ℕ × List Bool))
      (fun x : List Bool × (ℕ × List Bool) => x.1.foldl natToBoolsStep x.2) := by
  refine PolyProgram.listFoldLinear natToBoolsStep_poly.program false 1 (fun st b => ?_)
  change (enc (natToBoolsStep st b)).length ≤ (enc st).length + 1 * (2 * (enc b).length + 1)
  have hdiv : (st.1 / 2).bits.length ≤ st.1.bits.length := NatBinary.length_mono (Nat.div_le_self _ _)
  have hb : (enc b).length = 1 := rfl
  simp only [natToBoolsStep, enc, Coding.encode, encodePair_length, EncodedList.cons_length, encodeBool,
    List.length_cons, List.length_nil] at *
  omega

@[fun_prop] theorem natToBoolsFold_poly :
    Poly (fun x : List Bool × (ℕ × List Bool) => x.1.foldl natToBoolsStep x.2) :=
  ⟨natToBoolsFoldProg⟩

@[fun_prop] theorem natToBoolsFold_poly_comp {α : Type} [Coding α]
    {xs : α → List Bool} {init : α → ℕ × List Bool}
    (hxs : Poly xs) (hinit : Poly init) :
    Poly (fun x => (xs x).foldl natToBoolsStep (init x)) :=
  Poly.comp (f := fun p : List Bool × (ℕ × List Bool) => p.1.foldl natToBoolsStep p.2)
    natToBoolsFold_poly (Poly.pair hxs hinit)

@[fun_prop] theorem natToBools_poly :
    Poly (fun x : List Bool × ℕ => natToBools x.1 x.2) := by
  have h : (fun x : List Bool × ℕ => natToBools x.1 x.2) =
      fun x => (x.1.foldl natToBoolsStep (x.2, [])).2.reverse := by
    funext x; rfl
  rw [h]; fun_prop
@[fun_prop] theorem natToBools_poly_comp {α : Type} [Coding α] {cap : α → List Bool} {n : α → ℕ}
    (hc : Poly cap) (hn : Poly n) : Poly (fun x => natToBools (cap x) (n x)) :=
  Poly.comp (f := fun p : List Bool × ℕ => natToBools p.1 p.2) natToBools_poly (Poly.pair hc hn)

lemma natToBools_congr_length :
    ∀ (c1 c2 : List Bool) (n : ℕ), c1.length = c2.length → natToBools c1 n = natToBools c2 n := by
  have hfold : ∀ (c1 c2 : List Bool) (st : ℕ × List Bool), c1.length = c2.length →
      c1.foldl (fun st _ => (st.1 / 2, decide (st.1 % 2 = 1) :: st.2)) st =
      c2.foldl (fun st _ => (st.1 / 2, decide (st.1 % 2 = 1) :: st.2)) st := by
    intro c1
    induction c1 with
    | nil =>
        intro c2 st hlen
        cases c2 with
        | nil => rfl
        | cons _ _ => simp at hlen
    | cons _ c1 ih =>
        intro c2 st hlen
        cases c2 with
        | nil => simp at hlen
        | cons _ c2 =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            simp only [List.foldl_cons]
            exact ih c2 _ hlen
  intro c1 c2 n hlen
  unfold natToBools
  rw [hfold c1 c2 (n, []) hlen]

private lemma notBits_bound_any (xs : List ℕ) (st : BState) (B : ℕ)
    (hxs : ∀ x ∈ xs, x.bits.length ≤ B ∨ x < st.1) :
    let r := notBits xs st
    r.1.length = xs.length ∧
    r.2.1 = st.1 + xs.length ∧
    r.2.2.length = st.2.length + 2 * xs.length ∧
    (∀ w ∈ r.1, st.1 ≤ w ∧ w < st.1 + xs.length) ∧
    (∀ g ∈ r.2.2, g ∈ st.2 ∨
      (g.1 ≤ 4 ∧
       (g.2.1 < st.1 + xs.length ∨ g.2.1.bits.length ≤ B) ∧
       (g.2.2.1 < st.1 + xs.length ∨ g.2.2.1.bits.length ≤ B) ∧
       (g.2.2.2 < st.1 + xs.length ∨ g.2.2.2.bits.length ≤ B))) := by
  have hfold : ∀ (ls : List ℕ) (a : List ℕ × BState),
      (∀ x ∈ ls, x.bits.length ≤ B ∨ x < a.2.1) →
      let r := ls.foldl notBitsStep a
      r.1.length = a.1.length + ls.length ∧
      r.2.1 = a.2.1 + ls.length ∧
      r.2.2.length = a.2.2.length + 2 * ls.length ∧
      (∀ w ∈ r.1, w ∈ a.1 ∨ (a.2.1 ≤ w ∧ w < a.2.1 + ls.length)) ∧
      (∀ g ∈ r.2.2, g ∈ a.2.2 ∨
        (g.1 ≤ 4 ∧
         (g.2.1 < a.2.1 + ls.length ∨ g.2.1.bits.length ≤ B) ∧
         (g.2.2.1 < a.2.1 + ls.length ∨ g.2.2.1.bits.length ≤ B) ∧
         (g.2.2.2 < a.2.1 + ls.length ∨ g.2.2.2.bits.length ≤ B))) := by
    intro ls
    induction ls with
    | nil => intro a _; exact ⟨rfl, rfl, rfl, fun _ h => Or.inl h, fun _ h => Or.inl h⟩
    | cons x ls ih =>
        intro a hls
        simp only [List.foldl_cons, List.length_cons]
        have hx := hls x List.mem_cons_self
        have ha_mono : a.2.1 ≤ (notBitsStep a x).2.1 := by dsimp only [notBitsStep, notBit]; omega
        have hstep : (notBitsStep a x).1.length = a.1.length + 1 ∧
            (notBitsStep a x).2.1 = a.2.1 + 1 ∧
            (notBitsStep a x).2.2.length = a.2.2.length + 2 ∧
            (∀ w ∈ (notBitsStep a x).1, w ∈ a.1 ∨ w = a.2.1) ∧
            (∀ g ∈ (notBitsStep a x).2.2, g ∈ a.2.2 ∨
              (g.1 ≤ 4 ∧
               (g.2.1 < a.2.1 + 1 ∨ g.2.1.bits.length ≤ B) ∧
               (g.2.2.1 < a.2.1 + 1 ∨ g.2.2.1.bits.length ≤ B) ∧
               (g.2.2.2 < a.2.1 + 1 ∨ g.2.2.2.bits.length ≤ B))) := by
          simp only [notBitsStep, notBit, rgX, rgCnot]
          refine ⟨by simp, by simp, by simp, fun w hw => ?_, fun g hg => ?_⟩
          · rcases List.mem_cons.mp hw with rfl | hw' <;> [exact Or.inr rfl; exact Or.inl hw']
          · rcases List.mem_cons.mp hg with rfl | hg1
            · exact Or.inr ⟨by norm_num, Or.inl (by simp only; omega), Or.inl (by simp only; omega), Or.inr (by simp)⟩
            · rcases List.mem_cons.mp hg1 with rfl | hg2
              · exact Or.inr ⟨by norm_num,
                  by rcases hx with h | h <;> [exact Or.inr h; exact Or.inl (by simp only; omega)],
                  Or.inl (by simp only; omega), Or.inr (by simp)⟩
              · exact Or.inl hg2
        obtain ⟨r1, r2, r3, r4, r5⟩ := ih (notBitsStep a x) (fun y hy => by
          rcases hls y (List.mem_cons_of_mem _ hy) with h | h
          · exact Or.inl h
          · exact Or.inr (lt_of_lt_of_le h ha_mono))
        refine ⟨by omega, by omega, by omega, fun w hw => ?_, fun g hg => ?_⟩
        · rcases r4 w hw with hw1 | ⟨hw2, hw3⟩
          · rcases hstep.2.2.2.1 w hw1 with ha | rfl
            · exact Or.inl ha
            · exact Or.inr ⟨le_rfl, by omega⟩
          · exact Or.inr ⟨by omega, by omega⟩
        · rcases r5 g hg with hg1 | ⟨g1, g2, g3, g4⟩
          · rcases hstep.2.2.2.2 g hg1 with ha | ⟨h1, h2, h3, h4⟩
            · exact Or.inl ha
            · exact Or.inr ⟨h1,
                by rcases h2 with h2 | h2 <;> [exact Or.inl (by omega); exact Or.inr h2],
                by rcases h3 with h3 | h3 <;> [exact Or.inl (by omega); exact Or.inr h3],
                by rcases h4 with h4 | h4 <;> [exact Or.inl (by omega); exact Or.inr h4]⟩
          · exact Or.inr ⟨g1,
              by rcases g2 with g2 | g2 <;> [exact Or.inl (by omega); exact Or.inr g2],
              by rcases g3 with g3 | g3 <;> [exact Or.inl (by omega); exact Or.inr g3],
              by rcases g4 with g4 | g4 <;> [exact Or.inl (by omega); exact Or.inr g4]⟩
  obtain ⟨r1, r2, r3, r4, r5⟩ := hfold xs ([], st) hxs
  dsimp only [notBits]
  refine ⟨by simp [r1], r2, r3, fun w hw => ?_, r5⟩
  rcases r4 w (List.mem_reverse.mp hw) with h | ⟨h1, h2⟩
  · cases h
  · exact ⟨h1, h2⟩

private lemma addBitsAux_bound_any (xs ys : List ℕ) (cin : ℕ) (st : BState) (B : ℕ)
    (hxs : ∀ x ∈ xs, x.bits.length ≤ B ∨ x < st.1)
    (hys : ∀ y ∈ ys, y.bits.length ≤ B ∨ y < st.1)
    (hc : cin.bits.length ≤ B ∨ cin < st.1) :
    let r := addBitsAux xs ys cin st
    r.1.1.length = xs.length ∧
    r.2.1 = st.1 + 5 * xs.length ∧
    r.2.2.length ≤ st.2.length + 8 * xs.length ∧
    (∀ w ∈ r.1.1, st.1 ≤ w ∧ w < st.1 + 5 * xs.length) ∧
    (r.1.2 = cin ∨ (st.1 ≤ r.1.2 ∧ r.1.2 < st.1 + 5 * xs.length)) ∧
    (∀ g ∈ r.2.2, g ∈ st.2 ∨
      (g.1 ≤ 4 ∧
       (g.2.1 < st.1 + 5 * xs.length ∨ g.2.1.bits.length ≤ B) ∧
       (g.2.2.1 < st.1 + 5 * xs.length ∨ g.2.2.1.bits.length ≤ B) ∧
       (g.2.2.2 < st.1 + 5 * xs.length ∨ g.2.2.2.bits.length ≤ B))) := by
  have hfold : ∀ (ls : List ℕ) (a : (List ℕ × List ℕ × ℕ) × BState),
      (∀ x ∈ ls, x.bits.length ≤ B ∨ x < a.2.1) →
      (∀ y ∈ a.1.2.1, y.bits.length ≤ B ∨ y < a.2.1) →
      a.1.2.2.bits.length ≤ B ∨ a.1.2.2 < a.2.1 →
      let r := ls.foldl addBitsStep a
      r.2.1 = a.2.1 + 5 * ls.length ∧
      r.1.1.length = a.1.1.length + ls.length ∧
      r.2.2.length ≤ a.2.2.length + 8 * ls.length ∧
      (r.1.2.2 = a.1.2.2 ∨ (a.2.1 ≤ r.1.2.2 ∧ r.1.2.2 < a.2.1 + 5 * ls.length)) ∧
      (∀ w ∈ r.1.1, w ∈ a.1.1 ∨ (a.2.1 ≤ w ∧ w < a.2.1 + 5 * ls.length)) ∧
      (∀ g ∈ r.2.2, g ∈ a.2.2 ∨
        (g.1 ≤ 4 ∧
         (g.2.1 < a.2.1 + 5 * ls.length ∨ g.2.1.bits.length ≤ B) ∧
         (g.2.2.1 < a.2.1 + 5 * ls.length ∨ g.2.2.1.bits.length ≤ B) ∧
         (g.2.2.2 < a.2.1 + 5 * ls.length ∨ g.2.2.2.bits.length ≤ B))) := by
    intro ls
    induction ls with
    | nil =>
        intro a _ _ _
        simp only [List.foldl_nil, List.length_nil]
        exact ⟨rfl, rfl, le_rfl, Or.inl trivial, fun _ h => Or.inl h, fun _ h => Or.inl h⟩
    | cons x ls ih =>
        intro a hls hay hacin
        simp only [List.foldl_cons, List.length_cons]
        have hx := hls x List.mem_cons_self
        have hy_b : (a.1.2.1.head?.getD 0).bits.length ≤ B ∨ a.1.2.1.head?.getD 0 < a.2.1 := by
          cases hys' : a.1.2.1 with
          | nil => exact Or.inl (by simp)
          | cons y ys => exact hay y (hys' ▸ List.mem_cons_self)
        have hfa := fullAdder_bound x (a.1.2.1.head?.getD 0) a.1.2.2 a.2 B hx hy_b hacin
        dsimp only at hfa
        have ha_mono : a.2.1 ≤ (addBitsStep a x).2.1 := by dsimp only [addBitsStep]; omega
        have hay' : ∀ y ∈ (addBitsStep a x).1.2.1, y.bits.length ≤ B ∨ y < (addBitsStep a x).2.1 := by
          intro y hy
          rcases hay y (List.mem_of_mem_drop hy) with h | h
          · exact Or.inl h
          · exact Or.inr (lt_of_lt_of_le h ha_mono)
        have hacin' : (addBitsStep a x).1.2.2.bits.length ≤ B ∨ (addBitsStep a x).1.2.2 < (addBitsStep a x).2.1 := by
          dsimp only [addBitsStep]
          exact Or.inr (lt_of_lt_of_le hfa.2.2.2.2.2.1 hfa.1.symm.le)
        obtain ⟨r1, r2, r3, r4, r5, r6⟩ :=
          ih (addBitsStep a x) (fun z hz => by
            rcases hls z (List.mem_cons_of_mem _ hz) with h | h
            · exact Or.inl h
            · exact Or.inr (lt_of_lt_of_le h ha_mono)) hay' hacin'
        dsimp only [addBitsStep] at r1 r2 r3 r4 r5 r6 ha_mono ⊢
        have hdist5 : 5 * (ls.length + 1) = 5 + 5 * ls.length := by ring
        have hdist8 : 8 * (ls.length + 1) = 8 + 8 * ls.length := by ring
        refine ⟨by rw [hdist5]; omega, by rw [r2]; simp; omega, by rw [hdist8]; omega, ?_, fun w hw => ?_, fun g hg => ?_⟩
        · rcases r4 with heq | ⟨ha1, ha2⟩
          · rw [heq]; exact Or.inr ⟨hfa.2.2.2.2.1, by rw [hdist5]; omega⟩
          · exact Or.inr ⟨le_trans ha_mono ha1, by rw [hdist5]; omega⟩
        · rcases r5 w hw with hw1 | ⟨hw2, hw3⟩
          · rcases List.mem_cons.mp hw1 with rfl | hw'
            · exact Or.inr ⟨hfa.2.2.1, by rw [hdist5]; omega⟩
            · exact Or.inl hw'
          · exact Or.inr ⟨le_trans ha_mono hw2, by rw [hdist5]; omega⟩
        · rcases r6 g hg with hg1 | ⟨g1, g2, g3, g4⟩
          · rcases hfa.2.2.2.2.2.2 g hg1 with ha | ⟨h1, h2, h3, h4⟩
            · exact Or.inl ha
            · exact Or.inr ⟨h1,
                by rcases h2 with h2 | h2 <;> [exact Or.inl (by rw [hdist5]; omega); exact Or.inr h2],
                by rcases h3 with h3 | h3 <;> [exact Or.inl (by rw [hdist5]; omega); exact Or.inr h3],
                by rcases h4 with h4 | h4 <;> [exact Or.inl (by rw [hdist5]; omega); exact Or.inr h4]⟩
          · exact Or.inr ⟨g1,
              by rcases g2 with g2 | g2 <;> [exact Or.inl (by rw [hdist5]; omega); exact Or.inr g2],
              by rcases g3 with g3 | g3 <;> [exact Or.inl (by rw [hdist5]; omega); exact Or.inr g3],
              by rcases g4 with g4 | g4 <;> [exact Or.inl (by rw [hdist5]; omega); exact Or.inr g4]⟩
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hfold xs (([], ys, cin), st) hxs hys hc
  dsimp only [addBitsAux]
  refine ⟨by simp [r2], r1, r3, fun w hw => ?_, r4, r6⟩
  rcases r5 w (List.mem_reverse.mp hw) with h | ⟨h1, h2⟩
  · cases h
  · exact ⟨h1, h2⟩

private lemma muxBits_bound_any (sel : ℕ) (xs ys : List ℕ) (st : BState) (B : ℕ)
    (hs : sel.bits.length ≤ B ∨ sel < st.1)
    (hxs : ∀ x ∈ xs, x.bits.length ≤ B ∨ x < st.1)
    (hys : ∀ y ∈ ys, y.bits.length ≤ B ∨ y < st.1) :
    let r := muxBits sel xs ys st
    r.1.length = xs.length ∧
    r.2.1 = st.1 + 3 * xs.length ∧
    r.2.2.length = st.2.length + 5 * xs.length ∧
    (∀ w ∈ r.1, st.1 ≤ w ∧ w < st.1 + 3 * xs.length) ∧
    (∀ g ∈ r.2.2, g ∈ st.2 ∨
      (g.1 ≤ 4 ∧
       (g.2.1 < st.1 + 3 * xs.length ∨ g.2.1.bits.length ≤ B) ∧
       (g.2.2.1 < st.1 + 3 * xs.length ∨ g.2.2.1.bits.length ≤ B) ∧
       (g.2.2.2 < st.1 + 3 * xs.length ∨ g.2.2.2.bits.length ≤ B))) := by
  have hfold : ∀ (ls : List ℕ) (a : (List ℕ × List ℕ) × BState),
      (sel.bits.length ≤ B ∨ sel < a.2.1) →
      (∀ x ∈ ls, x.bits.length ≤ B ∨ x < a.2.1) →
      (∀ y ∈ a.1.2, y.bits.length ≤ B ∨ y < a.2.1) →
      let r := ls.foldl (muxBitsStep sel) a
      r.2.1 = a.2.1 + 3 * ls.length ∧
      r.1.1.length = a.1.1.length + ls.length ∧
      r.2.2.length = a.2.2.length + 5 * ls.length ∧
      (∀ w ∈ r.1.1, w ∈ a.1.1 ∨ (a.2.1 ≤ w ∧ w < a.2.1 + 3 * ls.length)) ∧
      (∀ g ∈ r.2.2, g ∈ a.2.2 ∨
        (g.1 ≤ 4 ∧
         (g.2.1 < a.2.1 + 3 * ls.length ∨ g.2.1.bits.length ≤ B) ∧
         (g.2.2.1 < a.2.1 + 3 * ls.length ∨ g.2.2.1.bits.length ≤ B) ∧
         (g.2.2.2 < a.2.1 + 3 * ls.length ∨ g.2.2.2.bits.length ≤ B))) := by
    intro ls
    induction ls with
    | nil =>
        intro a _ _ _
        simp only [List.foldl_nil, List.length_nil]
        exact ⟨rfl, rfl, rfl, fun _ h => Or.inl h, fun _ h => Or.inl h⟩
    | cons x ls ih =>
        intro a hsel hls hay
        simp only [List.foldl_cons, List.length_cons]
        have hx := hls x List.mem_cons_self
        have hy_b : (a.1.2.head?.getD 0).bits.length ≤ B ∨ a.1.2.head?.getD 0 < a.2.1 := by
          cases hys' : a.1.2 with
          | nil => exact Or.inl (by simp)
          | cons y ys => exact hay y (hys' ▸ List.mem_cons_self)
        have hmb := muxBit_bound sel x (a.1.2.head?.getD 0) a.2 B hsel hx hy_b
        dsimp only at hmb
        have ha_mono : a.2.1 ≤ (muxBitsStep sel a x).2.1 := by dsimp only [muxBitsStep]; omega
        have hay' : ∀ y ∈ (muxBitsStep sel a x).1.2, y.bits.length ≤ B ∨ y < (muxBitsStep sel a x).2.1 := by
          intro y hy
          rcases hay y (List.mem_of_mem_drop hy) with h | h
          · exact Or.inl h
          · exact Or.inr (lt_of_lt_of_le h ha_mono)
        obtain ⟨r1, r2, r3, r4, r5⟩ := ih (muxBitsStep sel a x)
          (by rcases hsel with h | h <;> [exact Or.inl h; exact Or.inr (lt_of_lt_of_le h ha_mono)])
          (fun z hz => by
            rcases hls z (List.mem_cons_of_mem _ hz) with h | h
            · exact Or.inl h
            · exact Or.inr (lt_of_lt_of_le h ha_mono)) hay'
        dsimp only [muxBitsStep] at r1 r2 r3 r4 r5 ha_mono ⊢
        have hdist3 : 3 * (ls.length + 1) = 3 + 3 * ls.length := by ring
        have hdist5 : 5 * (ls.length + 1) = 5 + 5 * ls.length := by ring
        refine ⟨by rw [hdist3]; omega, by rw [r2]; simp; omega, by rw [hdist5]; omega, fun w hw => ?_, fun g hg => ?_⟩
        · rcases r4 w hw with hw1 | ⟨hw2, hw3⟩
          · rcases List.mem_cons.mp hw1 with rfl | hw'
            · exact Or.inr ⟨by omega, by rw [hdist3]; omega⟩
            · exact Or.inl hw'
          · exact Or.inr ⟨le_trans ha_mono hw2, by rw [hdist3]; omega⟩
        · rcases r5 g hg with hg1 | ⟨g1, g2, g3, g4⟩
          · rcases hmb.2.2.2 g hg1 with ha | ⟨h1, h2, h3, h4⟩
            · exact Or.inl ha
            · exact Or.inr ⟨h1,
                by rcases h2 with h2 | h2 <;> [exact Or.inl (by rw [hdist3]; omega); exact Or.inr h2],
                by rcases h3 with h3 | h3 <;> [exact Or.inl (by rw [hdist3]; omega); exact Or.inr h3],
                by rcases h4 with h4 | h4 <;> [exact Or.inl (by rw [hdist3]; omega); exact Or.inr h4]⟩
          · exact Or.inr ⟨g1,
              by rcases g2 with g2 | g2 <;> [exact Or.inl (by rw [hdist3]; omega); exact Or.inr g2],
              by rcases g3 with g3 | g3 <;> [exact Or.inl (by rw [hdist3]; omega); exact Or.inr g3],
              by rcases g4 with g4 | g4 <;> [exact Or.inl (by rw [hdist3]; omega); exact Or.inr g4]⟩
  obtain ⟨r1, r2, r3, r4, r5⟩ := hfold xs (([], ys), st) hs hxs hys
  dsimp only [muxBits]
  refine ⟨by rw [List.length_reverse, r2]; simp, r1, r3, fun w hw => ?_, r5⟩
  rcases r4 w (List.mem_reverse.mp hw) with h | ⟨h1, h2⟩
  · cases h
  · exact ⟨h1, h2⟩

private lemma subLtBits_bound_any (xs ys : List ℕ) (st : BState) (B : ℕ)
    (hxs : ∀ x ∈ xs, x.bits.length ≤ B ∨ x < st.1)
    (hys : ∀ y ∈ ys, y.bits.length ≤ B ∨ y < st.1) :
    let r := subLtBits xs ys st
    r.1.1.length = xs.length ∧
    r.2.1 = st.1 + ys.length + 5 * xs.length + 2 ∧
    r.2.2.length ≤ st.2.length + 2 * ys.length + 8 * xs.length + 3 ∧
    (∀ w ∈ r.1.1, st.1 ≤ w ∧ w < st.1 + ys.length + 5 * xs.length + 2) ∧
    (st.1 ≤ r.1.2 ∧ r.1.2 < st.1 + ys.length + 5 * xs.length + 2) ∧
    (∀ g ∈ r.2.2, g ∈ st.2 ∨
      (g.1 ≤ 4 ∧
       (g.2.1 < st.1 + ys.length + 5 * xs.length + 2 ∨ g.2.1.bits.length ≤ B) ∧
       (g.2.2.1 < st.1 + ys.length + 5 * xs.length + 2 ∨ g.2.2.1.bits.length ≤ B) ∧
       (g.2.2.2 < st.1 + ys.length + 5 * xs.length + 2 ∨ g.2.2.2.bits.length ≤ B))) := by
  dsimp only [subLtBits]
  set p1 := notBits ys st
  have h1 := notBits_bound_any ys st B hys
  dsimp only at h1
  set p2 := constBit true p1.2
  have hp2_1 : p2.1 = p1.2.1 := rfl
  have hp2_s : p2.2.1 = p1.2.1 + 1 := rfl
  have hp2_g : p2.2.2 = rgX p1.2.1 :: p1.2.2 := rfl
  have hp2_gl : p2.2.2.length = p1.2.2.length + 1 := rfl
  have hxs' : ∀ x ∈ xs, x.bits.length ≤ B ∨ x < p2.2.1 := fun x hx => by
    rcases hxs x hx with h | h <;> [exact Or.inl h; exact Or.inr (by rw [hp2_s, h1.2.1]; omega)]
  have hp1' : ∀ y ∈ p1.1, y.bits.length ≤ B ∨ y < p2.2.1 := fun y hy =>
    Or.inr (by have := (h1.2.2.2.1 y hy).2; rw [hp2_s, h1.2.1]; omega)
  have h3 := addBitsAux_bound_any xs p1.1 p2.1 p2.2 B hxs' hp1' (Or.inr (by rw [hp2_1, hp2_s]; omega))
  dsimp only at h3
  set p3 := addBitsAux xs p1.1 p2.1 p2.2
  set p4 := notBit p3.1.2 p3.2
  have hp4_1 : p4.1 = p3.2.1 := rfl
  have hp4_s : p4.2.1 = p3.2.1 + 1 := rfl
  have hp4_g : p4.2.2 = rgX p3.2.1 :: rgCnot p3.1.2 p3.2.1 :: p3.2.2 := rfl
  have hp3_s_eq : p3.2.1 = st.1 + ys.length + 5 * xs.length + 1 := by rw [h3.2.1, hp2_s, h1.2.1]; ring
  have hb0 : (0 : ℕ).bits.length = 0 := rfl
  refine ⟨h3.1, by simp [p4, notBit]; omega, by simp [hp4_g]; linarith [h3.2.2.1, hp2_gl, h1.2.2.1],
    fun w hw => ?_, ?_, fun g hg => ?_⟩
  · have := h3.2.2.2.1 w hw; rw [hp2_s, h1.2.1] at this; omega
  · simp only [hp4_1]; omega
  · rw [hp4_g] at hg
    rcases List.mem_cons.mp hg with rfl | hg1
    · exact Or.inr ⟨by norm_num [rgX], Or.inl (by simp only [rgX]; omega),
        Or.inr (by simp [rgX, hb0]), Or.inr (by simp [rgX, hb0])⟩
    · rcases List.mem_cons.mp hg1 with rfl | hg2
      · refine Or.inr ⟨by norm_num [rgCnot], Or.inl ?_, Or.inl (by simp only [rgCnot]; omega), Or.inr (by simp [rgCnot, hb0])⟩
        rcases h3.2.2.2.2.1 with heq | ⟨_, hlt⟩
        · rw [rgCnot]; dsimp only; rw [heq, hp2_1, h1.2.1]; omega
        · simp only [rgCnot]; rw [hp2_s, h1.2.1] at hlt; omega
      · rcases h3.2.2.2.2.2 g hg2 with hp2m | ⟨g1, g2, g3, g4⟩
        · rw [hp2_g] at hp2m
          rcases List.mem_cons.mp hp2m with rfl | hp1m
          · exact Or.inr ⟨by norm_num [rgX], Or.inl (by simp only [rgX, h1.2.1]; omega),
              Or.inr (by simp [rgX, hb0]), Or.inr (by simp [rgX, hb0])⟩
          · rcases h1.2.2.2.2 g hp1m with hst | ⟨g1, g2, g3, g4⟩
            · exact Or.inl hst
            · exact Or.inr ⟨g1,
                by rcases g2 with h | h <;> [exact Or.inl (by omega); exact Or.inr h],
                by rcases g3 with h | h <;> [exact Or.inl (by omega); exact Or.inr h],
                by rcases g4 with h | h <;> [exact Or.inl (by omega); exact Or.inr h]⟩
        · exact Or.inr ⟨g1,
            by rcases g2 with h | h <;> [exact Or.inl (by rw [hp2_s, h1.2.1] at h; omega); exact Or.inr h],
            by rcases g3 with h | h <;> [exact Or.inl (by rw [hp2_s, h1.2.1] at h; omega); exact Or.inr h],
            by rcases g4 with h | h <;> [exact Or.inl (by rw [hp2_s, h1.2.1] at h; omega); exact Or.inr h]⟩

@[fun_prop] theorem divModStep_poly :
    Poly (fun x : (ℕ × List ℕ) × (((List ℕ × List ℕ) × BState) × ℕ) =>
      divModStep x.1.1 x.1.2 x.2.1 x.2.2) := by
  unfold divModStep; fun_prop

private lemma divModStep_unfold (z0 : ℕ) (nExt : List ℕ) (acc : (List ℕ × List ℕ) × BState) (b : ℕ) :
    divModStep z0 nExt acc b =
      let W := nExt.length - 1
      let remExt := b :: acc.1.2
      let sub := subLtBits remExt nExt acc.2
      let rem := muxBits sub.1.2 (remExt.take W) (sub.1.1.take W) sub.2
      let qbit := notBit sub.1.2 rem.2
      ((qbit.1 :: acc.1.1, rem.1), qbit.2) := rfl

attribute [local irreducible] divModStep

private lemma divModFold_step_poly :
    Poly (fun x : ((ℕ × List ℕ) × ((List ℕ × List ℕ) × BState)) × ℕ =>
      (x.1.1, divModStep x.1.1.1 x.1.1.2 x.1.2 x.2)) :=
  Poly.pair (Poly.comp Poly.fst Poly.fst)
    (Poly.comp (f := fun p : (ℕ × List ℕ) × (((List ℕ × List ℕ) × BState) × ℕ) =>
        divModStep p.1.1 p.1.2 p.2.1 p.2.2)
      divModStep_poly (Poly.pair (Poly.pair (Poly.comp Poly.fst (Poly.comp Poly.fst Poly.fst))
        (Poly.comp Poly.snd (Poly.comp Poly.fst Poly.fst)))
        (Poly.pair (Poly.comp Poly.snd Poly.fst) Poly.snd)))

private lemma divModFold_inv (L : ℕ) (z0 : ℕ) (nExt : List ℕ) (ls : List ℕ) (a : (List ℕ × List ℕ) × BState)
    (hz0_bits : z0.bits.length ≤ L) (hn_len : nExt.length ≤ L) (hn_bits : ∀ y ∈ nExt, y.bits.length ≤ L)
    (hls : ∀ x ∈ ls, x.bits.length ≤ L) (ha12 : a.1.2.length ≤ L)
    (ha12b : ∀ w ∈ a.1.2, w.bits.length ≤ L ∨ w < a.2.1) :
    let M := L + 1
    let r := ls.foldl (fun p b => (p.1, divModStep p.1.1 p.1.2 p.2 b)) ((z0, nExt), a)
    r.1 = (z0, nExt) ∧
    r.2.2.1 ≤ a.2.1 + 10 * M * ls.length ∧
    r.2.1.1.length ≤ a.1.1.length + ls.length ∧
    r.2.1.2.length ≤ L ∧
    r.2.2.2.length ≤ a.2.2.length + 16 * M * ls.length ∧
    (∀ w ∈ r.2.1.1, w ∈ a.1.1 ∨ (a.2.1 ≤ w ∧ w < a.2.1 + 10 * M * ls.length)) ∧
    (∀ w ∈ r.2.1.2, w ∈ a.1.2 ∨ (a.2.1 ≤ w ∧ w < a.2.1 + 10 * M * ls.length)) ∧
    (∀ g ∈ r.2.2.2, g ∈ a.2.2 ∨
      (g.1 ≤ 4 ∧
       (g.2.1 < a.2.1 + 10 * M * ls.length ∨ g.2.1.bits.length ≤ L) ∧
       (g.2.2.1 < a.2.1 + 10 * M * ls.length ∨ g.2.2.1.bits.length ≤ L) ∧
       (g.2.2.2 < a.2.1 + 10 * M * ls.length ∨ g.2.2.2.bits.length ≤ L))) := by
  set W := nExt.length - 1
  set M := L + 1
  induction ls generalizing a with
  | nil =>
      simp only [List.foldl_nil, List.length_nil]
      exact ⟨trivial, le_rfl, le_rfl, ha12, le_rfl, fun _ h => Or.inl h, fun _ h => Or.inl h, fun _ h => Or.inl h⟩
  | cons b ls ih =>
      simp only [List.foldl_cons, List.length_cons]
      have hb : b.bits.length ≤ L := hls b List.mem_cons_self
      set remExt := b :: a.1.2
      have hremExt_len : remExt.length ≤ M := by simp [remExt, M]; omega
      have hremExt_b : ∀ w ∈ remExt, w.bits.length ≤ L ∨ w < a.2.1 := fun w hw => by
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact Or.inl hb
        · exact ha12b w hw'
      have hsub := subLtBits_bound_any remExt nExt a.2 L hremExt_b (fun y hy => Or.inl (hn_bits y hy))
      dsimp only at hsub
      set sub := subLtBits remExt nExt a.2
      have hsub_s_eq : sub.2.1 = a.2.1 + nExt.length + 5 * remExt.length + 2 := hsub.2.1
      have hsub_s_ge : a.2.1 ≤ sub.2.1 := by omega
      have htake1_b : ∀ w ∈ remExt.take W, w.bits.length ≤ L ∨ w < sub.2.1 := fun w hw => by
        rcases hremExt_b w (List.mem_of_mem_take hw) with h | h
        · exact Or.inl h
        · exact Or.inr (lt_of_lt_of_le h hsub_s_ge)
      have htake2_b : ∀ w ∈ sub.1.1.take W, w.bits.length ≤ L ∨ w < sub.2.1 := fun w hw =>
        Or.inr ((hsub.2.2.2.1 w (List.mem_of_mem_take hw)).2.trans_le hsub_s_eq.symm.le)
      have hsub_lt_b : sub.1.2.bits.length ≤ L ∨ sub.1.2 < sub.2.1 :=
        Or.inr (hsub.2.2.2.2.1.2.trans_le hsub_s_eq.symm.le)
      have hm := muxBits_bound_any sub.1.2 (remExt.take W) (sub.1.1.take W) sub.2 L hsub_lt_b htake1_b htake2_b
      dsimp only at hm
      set rem := muxBits sub.1.2 (remExt.take W) (sub.1.1.take W) sub.2
      have hrem_len : rem.1.length ≤ L := by
        rw [hm.1]; exact (List.length_take_le W remExt).trans (by omega)
      set qbit := notBit sub.1.2 rem.2
      have hqbit_1 : qbit.1 = rem.2.1 := rfl
      have hqbit_s : qbit.2.1 = rem.2.1 + 1 := rfl
      have hqbit_g : qbit.2.2 = rgX rem.2.1 :: rgCnot sub.1.2 rem.2.1 :: rem.2.2 := rfl
      have hstep_s : qbit.2.1 ≤ a.2.1 + 10 * M := by
        have hw_le : (remExt.take W).length ≤ M := (List.length_take_le W remExt).trans (by omega)
        rw [hqbit_s, hm.2.1, hsub_s_eq]
        omega
      have hstep_g : qbit.2.2.length ≤ a.2.2.length + 16 * M := by
        have hw_le : (remExt.take W).length ≤ M := (List.length_take_le W remExt).trans (by omega)
        rw [hqbit_g]; simp only [List.length_cons]; omega
      have hrem_b : ∀ w ∈ rem.1, w.bits.length ≤ L ∨ w < qbit.2.1 := fun w hw =>
        Or.inr (by have := (hm.2.2.2.1 w hw).2; omega)
      obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩ := ih ((qbit.1 :: a.1.1, rem.1), qbit.2)
        (fun z hz => hls z (List.mem_cons_of_mem _ hz)) hrem_len hrem_b
      dsimp only at r1 r2 r4 r5 r6 r7
      have ha_qbit : a.2.1 ≤ qbit.2.1 := by omega
      have hdist10 : 10 * M * (ls.length + 1) = 10 * M + 10 * M * ls.length := by ring
      have hdist16 : 16 * M * (ls.length + 1) = 16 * M + 16 * M * ls.length := by ring
      have hb0 : (0 : ℕ).bits.length = 0 := rfl
      have hdm : divModStep z0 nExt a b = ((qbit.1 :: a.1.1, rem.1), qbit.2) :=
        divModStep_unfold z0 nExt a b
      simp_rw [hdm]
      refine ⟨r0, by rw [hdist10]; omega, by simp at r2; omega, r3, by rw [hdist16]; omega,
        fun w hw => ?_, fun w hw => ?_, fun g hg => ?_⟩
      · rcases r5 w hw with hw1 | ⟨hw2, hw3⟩
        · rcases List.mem_cons.mp hw1 with rfl | hw'
          · exact Or.inr ⟨by omega, by rw [hqbit_1, hdist10]; omega⟩
          · exact Or.inl hw'
        · exact Or.inr ⟨le_trans ha_qbit hw2, by rw [hdist10]; omega⟩
      · rcases r6 w hw with hw1 | ⟨hw2, hw3⟩
        · exact Or.inr ⟨le_trans hsub_s_ge (hm.2.2.2.1 w hw1).1, by
            have := (hm.2.2.2.1 w hw1).2; rw [hdist10]; omega⟩
        · exact Or.inr ⟨le_trans ha_qbit hw2, by rw [hdist10]; omega⟩
      · rcases r7 g hg with hg1 | ⟨g1, g2, g3, g4⟩
        · rw [hqbit_g] at hg1
          rcases List.mem_cons.mp hg1 with rfl | hg2
          · exact Or.inr ⟨by norm_num [rgX], Or.inl (by simp only [rgX]; rw [hdist10]; omega),
              Or.inr (by simp [rgX, hb0]), Or.inr (by simp [rgX, hb0])⟩
          · rcases List.mem_cons.mp hg2 with rfl | hg3
            · exact Or.inr ⟨by norm_num [rgCnot], Or.inl (by simp only [rgCnot]; rw [hdist10]; omega),
                Or.inl (by simp only [rgCnot]; rw [hdist10]; omega), Or.inr (by simp [rgCnot, hb0])⟩
            · rcases hm.2.2.2.2 g hg3 with hrem_g | ⟨h1, h2, h3, h4⟩
              · rcases hsub.2.2.2.2.2 g hrem_g with hsub_g | ⟨k1, k2, k3, k4⟩
                · exact Or.inl hsub_g
                · exact Or.inr ⟨k1,
                    by rcases k2 with k2 | k2 <;> [exact Or.inl (by rw [hdist10]; omega); exact Or.inr k2],
                    by rcases k3 with k3 | k3 <;> [exact Or.inl (by rw [hdist10]; omega); exact Or.inr k3],
                    by rcases k4 with k4 | k4 <;> [exact Or.inl (by rw [hdist10]; omega); exact Or.inr k4]⟩
              · exact Or.inr ⟨h1,
                  by rcases h2 with h2 | h2 <;> [exact Or.inl (by rw [hdist10]; omega); exact Or.inr h2],
                  by rcases h3 with h3 | h3 <;> [exact Or.inl (by rw [hdist10]; omega); exact Or.inr h3],
                  by rcases h4 with h4 | h4 <;> [exact Or.inl (by rw [hdist10]; omega); exact Or.inr h4]⟩
        · exact Or.inr ⟨g1,
            by rcases g2 with g2 | g2 <;> [exact Or.inl (by rw [hdist10]; omega); exact Or.inr g2],
            by rcases g3 with g3 | g3 <;> [exact Or.inl (by rw [hdist10]; omega); exact Or.inr g3],
            by rcases g4 with g4 | g4 <;> [exact Or.inl (by rw [hdist10]; omega); exact Or.inr g4]⟩

noncomputable def divModFoldProg :
    PolyProgram (encodePair (encodeList Nat.bits) (enc (α := (ℕ × List ℕ) × ((List ℕ × List ℕ) × BState))))
      (enc (α := (ℕ × List ℕ) × ((List ℕ × List ℕ) × BState)))
      (fun x : List ℕ × ((ℕ × List ℕ) × ((List ℕ × List ℕ) × BState)) =>
        x.1.foldl (fun p b => (p.1, divModStep p.1.1 p.1.2 p.2 b)) x.2) := by
  refine PolyProgram.listFold divModFold_step_poly.program 0 (2000 * X ^ 3 + 6000 * X ^ 2 + 4000 * X + 500)
    (fun as acc pre _ he => ?_)
  set L := (enc (as, acc)).length
  have hpre_le : pre.length ≤ L := by
    have h1 : pre.length ≤ as.length := by rw [he, List.length_append]; omega
    exact h1.trans ((EncodedList.length_le Nat.bits as).trans (by
      simp only [L, enc, Coding.encode, encodePair_length]; omega))
  have has_bits : ∀ x ∈ pre, x.bits.length ≤ L := fun x hx => by
    have hmem : x ∈ as := by rw [he]; exact List.mem_append.mpr (Or.inl hx)
    exact (enc_list_nat_member_bits hmem).trans (by simp [L, enc, Coding.encode, encodePair_length]; omega)
  have hacc_len : (encodePair (encodePair Nat.bits (encodeList Nat.bits))
      (encodePair (encodePair (encodeList Nat.bits) (encodeList Nat.bits))
        (encodePair Nat.bits (encodeList (enc (α := RGate))))) acc).length ≤ L := by
    simp only [L, enc, Coding.encode, encodePair_length]; omega
  have hz0_bits : acc.1.1.bits.length ≤ L := by simp only [encodePair_length] at hacc_len; omega
  have hn_enc : (encodeList Nat.bits acc.1.2).length ≤ L := by simp only [encodePair_length] at hacc_len; omega
  have hq0_enc : (encodeList Nat.bits acc.2.1.1).length ≤ L := by simp only [encodePair_length] at hacc_len; omega
  have hr0_enc : (encodeList Nat.bits acc.2.1.2).length ≤ L := by simp only [encodePair_length] at hacc_len; omega
  have hs0_bits : acc.2.2.1.bits.length ≤ L := by simp only [encodePair_length] at hacc_len; omega
  have ha2_enc : (encodeList (enc (α := RGate)) acc.2.2.2).length ≤ L := by
    simp only [encodePair_length] at hacc_len; omega
  have hn_len : acc.1.2.length ≤ L := (EncodedList.length_le Nat.bits acc.1.2).trans hn_enc
  have hq0_len : acc.2.1.1.length ≤ L := (EncodedList.length_le Nat.bits acc.2.1.1).trans hq0_enc
  have hr0_len : acc.2.1.2.length ≤ L := (EncodedList.length_le Nat.bits acc.2.1.2).trans hr0_enc
  have ha2_len : acc.2.2.2.length ≤ L := (EncodedList.length_le (enc (α := RGate)) acc.2.2.2).trans ha2_enc
  have hn_bits : ∀ y ∈ acc.1.2, y.bits.length ≤ L := fun y hy => (enc_list_nat_member_bits hy).trans hn_enc
  have hq0_bits : ∀ y ∈ acc.2.1.1, y.bits.length ≤ L := fun y hy => (enc_list_nat_member_bits hy).trans hq0_enc
  have hr0_bits : ∀ y ∈ acc.2.1.2, y.bits.length ≤ L := fun y hy => (enc_list_nat_member_bits hy).trans hr0_enc
  set M := L + 1
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩ :=
    divModFold_inv L acc.1.1 acc.1.2 pre acc.2 hz0_bits hn_len hn_bits has_bits hr0_len
      (fun w hw => Or.inl (hr0_bits w hw))
  have hacc_eta : (acc.1, acc.2) = acc := Prod.mk.eta
  have h1_eta : (acc.1.1, acc.1.2) = acc.1 := Prod.mk.eta
  rw [h1_eta, hacc_eta] at r0 r1 r2 r3 r4 r5 r6 r7
  set res := pre.foldl (fun p b => (p.1, divModStep p.1.1 p.1.2 p.2 b)) acc
  have hpre_bits : pre.length.bits.length ≤ L := (bits_len_le_self pre.length).trans hpre_le
  have hL1 : 1 ≤ L := by
    simp only [L, enc, Coding.encode, encodePair_length]; omega
  have hM_bits : M.bits.length ≤ L + 1 :=
    (NatBinary.add_length L 1).trans (by
      have h1 : (1 : ℕ).bits.length = 1 := rfl
      have hLn : L.bits.length ≤ L := bits_len_le_self L
      omega)
  have hmul_bits : (10 * M * pre.length).bits.length ≤ 2 * L + 5 := by
    have h10 : (10 : ℕ).bits.length = 4 := rfl
    have hm1 := NatBinary.mul_length 10 M
    have hm2 := NatBinary.mul_length (10 * M) pre.length
    omega
  have hmax_bits : ∀ w, w < acc.2.2.1 + 10 * M * pre.length → w.bits.length ≤ 2 * L + 6 := fun w hw =>
    (NatBinary.length_mono hw.le).trans ((NatBinary.add_length acc.2.2.1 (10 * M * pre.length)).trans (by omega))
  have hrq_enc : (encodeList Nat.bits res.2.1.1).length ≤ (2 * L) * (2 * (2 * L + 6) + 1) := by
    refine (enc_list_nat_le res.2.1.1 (2 * L + 6) (fun w hw => ?_)).trans
      (Nat.mul_le_mul_right _ (by omega))
    rcases r5 w hw with hw1 | ⟨_, hw2⟩
    · exact (hq0_bits w hw1).trans (by omega)
    · exact hmax_bits w hw2
  have hrr_enc : (encodeList Nat.bits res.2.1.2).length ≤ L * (2 * (2 * L + 6) + 1) := by
    refine (enc_list_nat_le res.2.1.2 (2 * L + 6) (fun w hw => ?_)).trans
      (Nat.mul_le_mul_right _ r3)
    rcases r6 w hw with hw1 | ⟨_, hw2⟩
    · exact (hr0_bits w hw1).trans (by omega)
    · exact hmax_bits w hw2
  have hrg_len : ∀ g ∈ res.2.2.2, (enc g).length ≤ 5 * (2 * L + 6) + 10 := fun g hg => by
    rcases r7 g hg with hg1 | ⟨g1, g2, g3, g4⟩
    · exact (enc_list_rgate_member hg1).trans (by omega)
    · have ga : g.2.1.bits.length ≤ 2 * L + 6 := by rcases g2 with h | h <;> [exact hmax_bits _ h; omega]
      have gb : g.2.2.1.bits.length ≤ 2 * L + 6 := by rcases g3 with h | h <;> [exact hmax_bits _ h; omega]
      have gc : g.2.2.2.bits.length ≤ 2 * L + 6 := by rcases g4 with h | h <;> [exact hmax_bits _ h; omega]
      exact enc_rgate_le g (2 * L + 6) g1 ga gb gc
  have hr222_enc : (encodeList (enc (α := RGate)) res.2.2.2).length ≤
      (L + 16 * (L + 1) * L) * (2 * (5 * (2 * L + 6) + 10) + 1) := by
    refine (EncodedList.length_bound (enc (α := RGate)) res.2.2.2 (5 * (2 * L + 6) + 10) hrg_len).trans
      (Nat.mul_le_mul_right _ ?_)
    exact r4.trans (Nat.add_le_add ha2_len (Nat.mul_le_mul (Nat.mul_le_mul_left 16 (le_refl _)) hpre_le))
  have hr221_bits : res.2.2.1.bits.length ≤ 2 * L + 6 :=
    (NatBinary.length_mono r1).trans ((NatBinary.add_length acc.2.2.1 (10 * M * pre.length)).trans (by omega))
  have hr1_enc : (encodePair Nat.bits (encodeList Nat.bits) res.1).length ≤ L := by
    rw [r0]; simp only [encodePair_length] at hacc_len ⊢; omega
  have hr1_len' := hr1_enc
  simp only [encodePair_length] at hr1_len'
  change (encodePair (encodePair Nat.bits (encodeList Nat.bits))
      (encodePair (encodePair (encodeList Nat.bits) (encodeList Nat.bits))
        (encodePair Nat.bits (encodeList (enc (α := RGate))))) res).length ≤
      (2000 * X ^ 3 + 6000 * X ^ 2 + 4000 * X + 500).eval L
  simp only [encodePair_length, eval_add, eval_mul, eval_pow, eval_ofNat, eval_X]
  nlinarith

private lemma map_const_eq_replicate {β : Type*} (xs : List β) (z : ℕ) :
    xs.map (fun _ => z) = List.replicate xs.length z := by
  simp [List.map_const']

private lemma foldl_with_ctx2 {α₁ α₂ β S : Type*} (step : α₁ → α₂ → S → β → S)
    (a₁ : α₁) (a₂ : α₂) (xs : List β) (s : S) :
    xs.foldl (step a₁ a₂) s = (xs.foldl (fun p b => (p.1, step p.1.1 p.1.2 p.2 b)) ((a₁, a₂), s)).2 := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons]; exact ih _

@[fun_prop] theorem divModFold_poly :
    Poly (fun x : List ℕ × ((ℕ × List ℕ) × ((List ℕ × List ℕ) × BState)) =>
      x.1.foldl (fun p b => (p.1, divModStep p.1.1 p.1.2 p.2 b)) x.2) :=
  ⟨divModFoldProg⟩

@[fun_prop] theorem divModFold_poly_comp {α : Type} [Coding α]
    {xs : α → List ℕ} {init : α → (ℕ × List ℕ) × ((List ℕ × List ℕ) × BState)}
    (hxs : Poly xs) (hinit : Poly init) :
    Poly (fun x => (xs x).foldl (fun p b => (p.1, divModStep p.1.1 p.1.2 p.2 b)) (init x)) :=
  Poly.comp (f := fun p : List ℕ × ((ℕ × List ℕ) × ((List ℕ × List ℕ) × BState)) =>
      p.1.foldl (fun p b => (p.1, divModStep p.1.1 p.1.2 p.2 b)) p.2)
    divModFold_poly (Poly.pair hxs hinit)

@[fun_prop] theorem divModConstBits_poly :
    Poly (fun x : List ℕ × (List Bool × BState) => divModConstBits x.1 x.2.1 x.2.2) := by
  have h : (fun x : List ℕ × (List Bool × BState) => divModConstBits x.1 x.2.1 x.2.2) =
      fun x =>
        let cz := constBit false x.2.2
        let z0 := cz.1
        let nConst := constBits x.2.1 cz.2
        let nExt := nConst.1 ++ [z0]
        let rem0 := x.2.1.map (fun _ => z0)
        (x.1.reverse.foldl (fun p b => (p.1, divModStep p.1.1 p.1.2 p.2 b)) ((z0, nExt), (([], rem0), nConst.2))).2 := by
    funext x
    unfold divModConstBits
    simp_rw [map_const_eq_replicate, foldl_with_ctx2]
  rw [h]; fun_prop
attribute [local irreducible] divModConstBits
@[fun_prop] theorem divModConstBits_poly_comp {α : Type} [Coding α]
    {xs : α → List ℕ} {nBits : α → List Bool} {st : α → BState}
    (hxs : Poly xs) (hn : Poly nBits) (hst : Poly st) :
    Poly (fun x => divModConstBits (xs x) (nBits x) (st x)) :=
  Poly.comp (f := fun p : List ℕ × (List Bool × BState) => divModConstBits p.1 p.2.1 p.2.2)
    divModConstBits_poly (Poly.pair hxs (Poly.pair hn hst))
private lemma mulBitsStep_unfold (z0 : ℕ) (ysPad : List ℕ) (acc : List ℕ × BState) (x : ℕ) :
    mulBitsStep z0 ysPad acc x =
      let L := ysPad.length
      let shifted := z0 :: acc.1.take (L - 1)
      let added := addBitsAux shifted ysPad z0 acc.2
      muxBits x added.1.1 shifted added.2 := rfl

@[fun_prop] theorem mulBitsStep_poly :
    Poly (fun x : (ℕ × List ℕ) × ((List ℕ × BState) × ℕ) => mulBitsStep x.1.1 x.1.2 x.2.1 x.2.2) := by
  unfold mulBitsStep; fun_prop
attribute [local irreducible] mulBitsStep

noncomputable def mulBitsFoldProg :
    PolyProgram (encodePair (encodeList Nat.bits) (enc (α := (ℕ × List ℕ) × (List ℕ × BState))))
      (enc (α := (ℕ × List ℕ) × (List ℕ × BState)))
      (fun x : List ℕ × ((ℕ × List ℕ) × (List ℕ × BState)) =>
        x.1.foldl (fun p b => (p.1, mulBitsStep p.1.1 p.1.2 p.2 b)) x.2) := by
  have hstep : Poly (fun x : ((ℕ × List ℕ) × (List ℕ × BState)) × ℕ =>
      (x.1.1, mulBitsStep x.1.1.1 x.1.1.2 x.1.2 x.2)) :=
    Poly.pair (Poly.comp Poly.fst Poly.fst)
      (Poly.comp (f := fun p : (ℕ × List ℕ) × ((List ℕ × BState) × ℕ) => mulBitsStep p.1.1 p.1.2 p.2.1 p.2.2)
        mulBitsStep_poly (Poly.pair (Poly.pair (Poly.comp Poly.fst (Poly.comp Poly.fst Poly.fst))
          (Poly.comp Poly.snd (Poly.comp Poly.fst Poly.fst)))
          (Poly.pair (Poly.comp Poly.snd Poly.fst) Poly.snd)))
  refine PolyProgram.listFold hstep.program 0 (1000 * X ^ 3 + 4000 * X ^ 2 + 2000 * X + 500)
    (fun as acc pre _ he => ?_)
  set L := (enc (as, acc)).length
  have hpre_le : pre.length ≤ L := by
    have h1 : pre.length ≤ as.length := by rw [he, List.length_append]; omega
    exact h1.trans ((EncodedList.length_le Nat.bits as).trans (by
      simp only [L, enc, Coding.encode, encodePair_length]; omega))
  have has_bits : ∀ x ∈ pre, x.bits.length ≤ L := fun x hx => by
    have hmem : x ∈ as := by rw [he]; exact List.mem_append.mpr (Or.inl hx)
    exact (enc_list_nat_member_bits hmem).trans (by simp [L, enc, Coding.encode, encodePair_length]; omega)
  have hacc_len : (encodePair (encodePair Nat.bits (encodeList Nat.bits))
      (encodePair (encodeList Nat.bits) (encodePair Nat.bits (encodeList (enc (α := RGate))))) acc).length ≤ L := by
    simp only [L, enc, Coding.encode, encodePair_length]; omega
  have hz0_bits : acc.1.1.bits.length ≤ L := by simp only [encodePair_length] at hacc_len; omega
  have hyp_enc : (encodeList Nat.bits acc.1.2).length ≤ L := by simp only [encodePair_length] at hacc_len; omega
  have ha1_enc : (encodeList Nat.bits acc.2.1).length ≤ L := by simp only [encodePair_length] at hacc_len; omega
  have hs0_bits : acc.2.2.1.bits.length ≤ L := by simp only [encodePair_length] at hacc_len; omega
  have ha2_enc : (encodeList (enc (α := RGate)) acc.2.2.2).length ≤ L := by
    simp only [encodePair_length] at hacc_len; omega
  have hyp_len : acc.1.2.length ≤ L := (EncodedList.length_le Nat.bits acc.1.2).trans hyp_enc
  have ha1_len : acc.2.1.length ≤ L := (EncodedList.length_le Nat.bits acc.2.1).trans ha1_enc
  have ha2_len : acc.2.2.2.length ≤ L := (EncodedList.length_le (enc (α := RGate)) acc.2.2.2).trans ha2_enc
  have hyp_bits : ∀ y ∈ acc.1.2, y.bits.length ≤ L := fun y hy => (enc_list_nat_member_bits hy).trans hyp_enc
  have ha1_bits : ∀ w ∈ acc.2.1, w.bits.length ≤ L := fun w hw => (enc_list_nat_member_bits hw).trans ha1_enc
  set M := acc.1.2.length + 1
  have hM_le : M ≤ L + 1 := by omega
  have hinv : ∀ (ls : List ℕ) (a : List ℕ × BState),
      (∀ x ∈ ls, x.bits.length ≤ L) →
      (∀ w ∈ a.1, w.bits.length ≤ L ∨ w < a.2.1) →
      let r := ls.foldl (fun p b => (p.1, mulBitsStep p.1.1 p.1.2 p.2 b)) (acc.1, a)
      r.1 = acc.1 ∧
      r.2.2.1 ≤ a.2.1 + 8 * M * ls.length ∧
      r.2.1.length ≤ max a.1.length M ∧
      r.2.2.2.length ≤ a.2.2.length + 13 * M * ls.length ∧
      (∀ w ∈ r.2.1, w ∈ a.1 ∨ (a.2.1 ≤ w ∧ w < a.2.1 + 8 * M * ls.length)) ∧
      (∀ g ∈ r.2.2.2, g ∈ a.2.2 ∨
        (g.1 ≤ 4 ∧
         (g.2.1 < a.2.1 + 8 * M * ls.length ∨ g.2.1.bits.length ≤ L) ∧
         (g.2.2.1 < a.2.1 + 8 * M * ls.length ∨ g.2.2.1.bits.length ≤ L) ∧
         (g.2.2.2 < a.2.1 + 8 * M * ls.length ∨ g.2.2.2.bits.length ≤ L))) := by
    intro ls
    induction ls with
    | nil =>
        intro a _ _
        simp only [List.foldl_nil, List.length_nil]
        exact ⟨trivial, by omega, le_max_left _ _, by omega, fun _ h => Or.inl h, fun _ h => Or.inl h⟩
    | cons x ls ih =>
        intro a hls ha1
        simp only [List.foldl_cons, List.length_cons]
        have hx : x.bits.length ≤ L := hls x List.mem_cons_self
        set shifted := acc.1.1 :: a.1.take (acc.1.2.length - 1)
        have hsh_len : shifted.length ≤ M := by
          simp only [shifted, M, List.length_cons]
          have := List.length_take_le (acc.1.2.length - 1) a.1
          omega
        have hsh_mem : ∀ w ∈ shifted, w.bits.length ≤ L ∨ w < a.2.1 := fun w hw => by
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact Or.inl hz0_bits
          · exact ha1 w (List.mem_of_mem_take hw')
        have hadd := addBitsAux_bound_any shifted acc.1.2 acc.1.1 a.2 L hsh_mem
          (fun y hy => Or.inl (hyp_bits y hy)) (Or.inl hz0_bits)
        dsimp only at hadd
        set added := addBitsAux shifted acc.1.2 acc.1.1 a.2
        have hadd_s_eq : added.2.1 = a.2.1 + 5 * shifted.length := hadd.2.1
        have hadd_s_ge : a.2.1 ≤ added.2.1 := by omega
        have hsh_add : ∀ w ∈ shifted, w.bits.length ≤ L ∨ w < added.2.1 := fun w hw => by
          rcases hsh_mem w hw with h | h <;> [exact Or.inl h; exact Or.inr (lt_of_lt_of_le h hadd_s_ge)]
        have hadd_w : ∀ w ∈ added.1.1, w.bits.length ≤ L ∨ w < added.2.1 := fun w hw =>
          Or.inr ((hadd.2.2.2.1 w hw).2.trans_le hadd_s_eq.symm.le)
        have hm := muxBits_bound_any x added.1.1 shifted added.2 L
          (Or.inl hx) hadd_w hsh_add
        dsimp only at hm
        set muxed := muxBits x added.1.1 shifted added.2
        have hm_s_ge : added.2.1 ≤ muxed.2.1 := by omega
        have ha_mux : a.2.1 ≤ muxed.2.1 := le_trans hadd_s_ge hm_s_ge
        have hstep_s : muxed.2.1 ≤ a.2.1 + 8 * M := by
          have : added.1.1.length ≤ M := hadd.1.trans_le hsh_len
          omega
        have hstep_len : muxed.1.length ≤ M := by
          rw [hm.1, hadd.1]; exact hsh_len
        have hstep_g : muxed.2.2.length ≤ a.2.2.length + 13 * M := by
          have : added.1.1.length ≤ M := hadd.1.trans_le hsh_len
          omega
        have hstep_w : ∀ w ∈ muxed.1, w.bits.length ≤ L ∨ w < muxed.2.1 := fun w hw =>
          Or.inr (by have := (hm.2.2.2.1 w hw).2; omega)
        obtain ⟨r0, r1, r2, r3, r4, r5⟩ := ih muxed
          (fun z hz => hls z (List.mem_cons_of_mem _ hz)) hstep_w
        have hmx : mulBitsStep acc.1.1 acc.1.2 a x = muxed :=
          mulBitsStep_unfold acc.1.1 acc.1.2 a x
        simp_rw [hmx]
        have hdist8 : 8 * M * (ls.length + 1) = 8 * M + 8 * M * ls.length := by ring
        have hdist13 : 13 * M * (ls.length + 1) = 13 * M + 13 * M * ls.length := by ring
        refine ⟨r0, by omega, by omega, by omega, fun w hw => ?_, fun g hg => ?_⟩
        · rcases r4 w hw with hw1 | ⟨hw2, hw3⟩
          · exact Or.inr ⟨le_trans hadd_s_ge (hm.2.2.2.1 w hw1).1, by
              have := (hm.2.2.2.1 w hw1).2; rw [hdist8]; omega⟩
          · exact Or.inr ⟨le_trans ha_mux hw2, by rw [hdist8]; omega⟩
        · rcases r5 g hg with hg1 | ⟨g1, g2, g3, g4⟩
          · rcases hm.2.2.2.2 g hg1 with ha_g | ⟨h1, h2, h3, h4⟩
            · rcases hadd.2.2.2.2.2 g ha_g with ha0 | ⟨k1, k2, k3, k4⟩
              · exact Or.inl ha0
              · exact Or.inr ⟨k1,
                  by rcases k2 with k2 | k2 <;> [exact Or.inl (by rw [hdist8]; omega); exact Or.inr k2],
                  by rcases k3 with k3 | k3 <;> [exact Or.inl (by rw [hdist8]; omega); exact Or.inr k3],
                  by rcases k4 with k4 | k4 <;> [exact Or.inl (by rw [hdist8]; omega); exact Or.inr k4]⟩
            · exact Or.inr ⟨h1,
                by rcases h2 with h2 | h2 <;> [exact Or.inl (by rw [hdist8]; omega); exact Or.inr h2],
                by rcases h3 with h3 | h3 <;> [exact Or.inl (by rw [hdist8]; omega); exact Or.inr h3],
                by rcases h4 with h4 | h4 <;> [exact Or.inl (by rw [hdist8]; omega); exact Or.inr h4]⟩
          · exact Or.inr ⟨g1,
              by rcases g2 with g2 | g2 <;> [exact Or.inl (by rw [hdist8]; omega); exact Or.inr g2],
              by rcases g3 with g3 | g3 <;> [exact Or.inl (by rw [hdist8]; omega); exact Or.inr g3],
              by rcases g4 with g4 | g4 <;> [exact Or.inl (by rw [hdist8]; omega); exact Or.inr g4]⟩
  obtain ⟨r0, r1, r2, r3, r4, r5⟩ := hinv pre acc.2 has_bits (fun w hw => Or.inl (ha1_bits w hw))
  have hacc_eta : (acc.1, acc.2) = acc := Prod.mk.eta
  rw [hacc_eta] at r0 r1 r2 r3 r4 r5
  set res := pre.foldl (fun p b => (p.1, mulBitsStep p.1.1 p.1.2 p.2 b)) acc
  have hpre_bits : pre.length.bits.length ≤ L := (bits_len_le_self pre.length).trans hpre_le
  have hL1 : 1 ≤ L := by
    simp only [L, enc, Coding.encode, encodePair_length]; omega
  have hM_bits : M.bits.length ≤ L + 1 :=
    (NatBinary.length_mono hM_le).trans
      ((NatBinary.add_length L 1).trans (by
        have h1 : (1 : ℕ).bits.length = 1 := rfl
        have hLn : L.bits.length ≤ L := bits_len_le_self L
        omega))
  have hmul_bits : (8 * M * pre.length).bits.length ≤ 2 * L + 5 := by
    have h8 : (8 : ℕ).bits.length = 4 := rfl
    have hm1 := NatBinary.mul_length 8 M
    have hm2 := NatBinary.mul_length (8 * M) pre.length
    omega
  have hmax_bits : ∀ w, w < acc.2.2.1 + 8 * M * pre.length → w.bits.length ≤ 2 * L + 6 := fun w hw =>
    (NatBinary.length_mono hw.le).trans ((NatBinary.add_length acc.2.2.1 (8 * M * pre.length)).trans (by omega))
  have hr21_enc : (encodeList Nat.bits res.2.1).length ≤ (2 * L + 1) * (2 * (2 * L + 6) + 1) := by
    refine (enc_list_nat_le res.2.1 (2 * L + 6) (fun w hw => ?_)).trans
      (Nat.mul_le_mul_right _ (by omega))
    rcases r4 w hw with hw1 | ⟨_, hw2⟩
    · exact (ha1_bits w hw1).trans (by omega)
    · exact hmax_bits w hw2
  have hrg_len : ∀ g ∈ res.2.2.2, (enc g).length ≤ 5 * (2 * L + 6) + 10 := fun g hg => by
    rcases r5 g hg with hg1 | ⟨g1, g2, g3, g4⟩
    · exact (enc_list_rgate_member hg1).trans (by omega)
    · have ga : g.2.1.bits.length ≤ 2 * L + 6 := by rcases g2 with h | h <;> [exact hmax_bits _ h; omega]
      have gb : g.2.2.1.bits.length ≤ 2 * L + 6 := by rcases g3 with h | h <;> [exact hmax_bits _ h; omega]
      have gc : g.2.2.2.bits.length ≤ 2 * L + 6 := by rcases g4 with h | h <;> [exact hmax_bits _ h; omega]
      exact enc_rgate_le g (2 * L + 6) g1 ga gb gc
  have hr222_enc : (encodeList (enc (α := RGate)) res.2.2.2).length ≤
      (L + 13 * (L + 1) * L) * (2 * (5 * (2 * L + 6) + 10) + 1) := by
    refine (EncodedList.length_bound (enc (α := RGate)) res.2.2.2 (5 * (2 * L + 6) + 10) hrg_len).trans
      (Nat.mul_le_mul_right _ ?_)
    exact r3.trans (Nat.add_le_add ha2_len (Nat.mul_le_mul (Nat.mul_le_mul_left 13 hM_le) hpre_le))
  have hr221_bits : res.2.2.1.bits.length ≤ 2 * L + 6 :=
    (NatBinary.length_mono r1).trans ((NatBinary.add_length acc.2.2.1 (8 * M * pre.length)).trans (by omega))
  have hr1_enc : (encodePair Nat.bits (encodeList Nat.bits) res.1).length ≤ L := by
    rw [r0]; simp only [encodePair_length] at hacc_len ⊢; omega
  have hr1_len' := hr1_enc
  simp only [encodePair_length] at hr1_len'
  change (encodePair (encodePair Nat.bits (encodeList Nat.bits))
      (encodePair (encodeList Nat.bits) (encodePair Nat.bits (encodeList (enc (α := RGate))))) res).length ≤
      (1000 * X ^ 3 + 4000 * X ^ 2 + 2000 * X + 500).eval L
  simp only [encodePair_length, eval_add, eval_mul, eval_pow, eval_ofNat, eval_X]
  nlinarith

@[fun_prop] theorem mulBitsFold_poly :
    Poly (fun x : List ℕ × ((ℕ × List ℕ) × (List ℕ × BState)) =>
      x.1.foldl (fun p b => (p.1, mulBitsStep p.1.1 p.1.2 p.2 b)) x.2) :=
  ⟨mulBitsFoldProg⟩

@[fun_prop] theorem mulBitsFold_poly_comp {α : Type} [Coding α]
    {xs : α → List ℕ} {init : α → (ℕ × List ℕ) × (List ℕ × BState)}
    (hxs : Poly xs) (hinit : Poly init) :
    Poly (fun x => (xs x).foldl (fun p b => (p.1, mulBitsStep p.1.1 p.1.2 p.2 b)) (init x)) :=
  Poly.comp (f := fun p : List ℕ × ((ℕ × List ℕ) × (List ℕ × BState)) =>
      p.1.foldl (fun p b => (p.1, mulBitsStep p.1.1 p.1.2 p.2 b)) p.2)
    mulBitsFold_poly (Poly.pair hxs hinit)

@[fun_prop] theorem mulBits_poly :
    Poly (fun x : List ℕ × (List ℕ × BState) => mulBits x.1 x.2.1 x.2.2) := by
  have h : (fun x : List ℕ × (List ℕ × BState) => mulBits x.1 x.2.1 x.2.2) =
      fun x =>
        if x.1.isEmpty then
          let cz := constBit false x.2.2
          (x.2.1.map (fun _ => cz.1), cz.2)
        else
          let cz := constBit false x.2.2
          let z0 := cz.1
          let ysPad := x.2.1 ++ x.1.map (fun _ => z0)
          let acc0 := ysPad.map (fun _ => z0)
          (x.1.reverse.foldl (fun p b => (p.1, mulBitsStep p.1.1 p.1.2 p.2 b)) ((z0, ysPad), (acc0, cz.2))).2 := by
    funext x
    unfold mulBits
    cases hx : x.1 with
    | nil => simp
    | cons a as =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        simp_rw [map_const_eq_replicate]
        exact foldl_with_ctx2 mulBitsStep _ _ _ _
  rw [h]; fun_prop
attribute [local irreducible] mulBits
@[fun_prop] theorem mulBits_poly_comp {α : Type} [Coding α] {xs ys : α → List ℕ} {st : α → BState}
    (hxs : Poly xs) (hys : Poly ys) (hst : Poly st) :
    Poly (fun x => mulBits (xs x) (ys x) (st x)) :=
  Poly.comp (f := fun p : List ℕ × (List ℕ × BState) => mulBits p.1 p.2.1 p.2.2)
    mulBits_poly (Poly.pair hxs (Poly.pair hys hst))

def swapPairsRawP (xs ys : List ℕ) : List RGate :=
  (xs.zip ys).flatMap (fun p => swapPairGates p.1 p.2)

lemma swapPairsRawP_eq (xs ys : List ℕ) : swapPairsRawP xs ys = swapPairsRaw xs ys := by
  unfold swapPairsRawP swapPairsRaw
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
      cases ys with
      | nil => simp
      | cons y ys => simp [List.zip_cons_cons, List.flatMap_cons, ih ys]

@[fun_prop] theorem swapPairsRawP_poly :
    Poly (fun x : List ℕ × List ℕ => swapPairsRawP x.1 x.2) := by
  unfold swapPairsRawP swapPairGates; fun_prop
attribute [irreducible] swapPairsRawP
@[fun_prop] theorem swapPairsRawP_poly_comp {α : Type} [Coding α] {xs ys : α → List ℕ}
    (hxs : Poly xs) (hys : Poly ys) : Poly (fun x => swapPairsRawP (xs x) (ys x)) :=
  Poly.comp (f := fun p : List ℕ × List ℕ => swapPairsRawP p.1 p.2) swapPairsRawP_poly (Poly.pair hxs hys)

def bennettTmpP (inWires : List ℕ) (m : ℕ) : List ℕ :=
  (List.range inWires.length).map (· + m)

@[fun_prop] theorem bennettTmpP_poly :
    Poly (fun x : List ℕ × ℕ => bennettTmpP x.1 x.2) := by
  have hr : Poly (fun x : List ℕ × ℕ => List.range x.1.length) :=
    Poly.comp (f := fun xs : List ℕ => List.range xs.length) Poly.list_indices Poly.fst
  unfold bennettTmpP
  exact Poly.list_map (f := fun (x : List ℕ × ℕ) (w : ℕ) => w + x.2) (by fun_prop) hr
attribute [irreducible] bennettTmpP
@[fun_prop] theorem bennettTmpP_poly_comp {α : Type} [Coding α]
    {inWires : α → List ℕ} {m : α → ℕ} (hi : Poly inWires) (hm : Poly m) :
    Poly (fun x => bennettTmpP (inWires x) (m x)) :=
  Poly.comp (f := fun p : List ℕ × ℕ => bennettTmpP p.1 p.2) bennettTmpP_poly (Poly.pair hi hm)

def bennettCircuitP (inWires gsF_out : List ℕ) (gsF : List RGate)
    (gsFinv_out : List ℕ) (gsFinv : List RGate) (m : ℕ) : List RGate :=
  let tmp := bennettTmpP inWires m
  (gsF ++ (gsF_out.zip tmp).map (fun p => rgCnot p.1 p.2) ++ gsF.reverse) ++
  swapPairsRawP inWires tmp ++
  (gsFinv ++ (gsFinv_out.zip tmp).map (fun p => rgCnot p.1 p.2) ++ gsFinv.reverse)

lemma bennettCircuitP_eq (inWires gsF_out : List ℕ) (gsF : List RGate)
    (gsFinv_out : List ℕ) (gsFinv : List RGate) (m : ℕ) :
    bennettCircuitP inWires gsF_out gsF gsFinv_out gsFinv m =
      bennettCircuit inWires gsF_out gsF gsFinv_out gsFinv m := by
  unfold bennettCircuitP bennettCircuit bennettTmpP
  dsimp only
  rw [swapPairsRawP_eq]
  have hz : ∀ (a b : List ℕ), (a.zip b).map (fun p => rgCnot p.1 p.2) = List.zipWith rgCnot a b := by
    intro a; induction a with
    | nil => intro b; simp
    | cons x xs ih => intro b; cases b <;> simp [List.zip_cons_cons, ih]
  rw [hz, hz]

@[fun_prop] theorem bennettCircuitP_poly :
    Poly (fun x : List ℕ × (List ℕ × (List RGate × (List ℕ × (List RGate × ℕ)))) =>
      bennettCircuitP x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) := by
  unfold bennettCircuitP; fun_prop
attribute [irreducible] bennettCircuitP
@[fun_prop] theorem bennettCircuitP_poly_comp {α : Type} [Coding α]
    {inWires gsF_out : α → List ℕ} {gsF : α → List RGate}
    {gsFinv_out : α → List ℕ} {gsFinv : α → List RGate} {m : α → ℕ}
    (hi : Poly inWires) (ho1 : Poly gsF_out) (hg1 : Poly gsF)
    (ho2 : Poly gsFinv_out) (hg2 : Poly gsFinv) (hm : Poly m) :
    Poly (fun x => bennettCircuitP (inWires x) (gsF_out x) (gsF x) (gsFinv_out x) (gsFinv x) (m x)) :=
  Poly.comp (f := fun p : List ℕ × (List ℕ × (List RGate × (List ℕ × (List RGate × ℕ)))) =>
      bennettCircuitP p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
    bennettCircuitP_poly (Poly.pair hi (Poly.pair ho1 (Poly.pair hg1 (Poly.pair ho2 (Poly.pair hg2 hm)))))

end Part5_CircPoly
section Part5b
open Engine
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open Polynomial

abbrev RawInstr := ℕ × ℕ × ℕ

def rawOfInstr {m : ℕ} : Instr m → RawInstr
  | .h i => (0, i.val, 0)
  | .s i => (1, i.val, 0)
  | .t i => (2, i.val, 0)
  | .x i => (3, i.val, 0)
  | .cnot i j _ => (4, i.val, j.val)

def encNatCap (cap : List Bool) (k : ℕ) : List Bool :=
  (cap.take k).map (fun _ => true) ++ [false]

@[fun_prop] theorem encNatCap_poly :
    Poly (fun x : List Bool × ℕ => encNatCap x.1 x.2) := by
  unfold encNatCap; fun_prop
attribute [irreducible] encNatCap
@[fun_prop] theorem encNatCap_poly_comp {α : Type} [Coding α]
    {cap : α → List Bool} {k : α → ℕ} (hc : Poly cap) (hk : Poly k) :
    Poly (fun x => encNatCap (cap x) (k x)) :=
  Poly.comp (f := fun p : List Bool × ℕ => encNatCap p.1 p.2) encNatCap_poly (Poly.pair hc hk)

lemma encNatCap_eq (cap : List Bool) (k : ℕ) (hk : k ≤ cap.length) :
    encNatCap cap k = encNat k := by
  unfold encNatCap encNat
  rw [List.map_const', List.length_take_of_le hk]

def encRawInstrP (cap : List Bool) (g : RawInstr) : List Bool :=
  if g.1 = 0 then encNatCap cap 0 ++ encNatCap cap g.2.1
  else if g.1 = 1 then encNatCap cap 1 ++ encNatCap cap g.2.1
  else if g.1 = 2 then encNatCap cap 2 ++ encNatCap cap g.2.1
  else if g.1 = 3 then encNatCap cap 3 ++ encNatCap cap g.2.1
  else encNatCap cap 4 ++ encNatCap cap g.2.1 ++ encNatCap cap g.2.2

@[fun_prop] theorem encRawInstrP_poly :
    Poly (fun x : List Bool × RawInstr => encRawInstrP x.1 x.2) := by
  unfold encRawInstrP; fun_prop
attribute [irreducible] encRawInstrP
@[fun_prop] theorem encRawInstrP_poly_comp {α : Type} [Coding α]
    {cap : α → List Bool} {g : α → RawInstr} (hc : Poly cap) (hg : Poly g) :
    Poly (fun x => encRawInstrP (cap x) (g x)) :=
  Poly.comp (f := fun p : List Bool × RawInstr => encRawInstrP p.1 p.2) encRawInstrP_poly (Poly.pair hc hg)

lemma encRawInstrP_eq {m : ℕ} (cap : List Bool) (hm : m + 4 ≤ cap.length) (ι : Instr m) :
    encRawInstrP cap (rawOfInstr ι) = encInstr ι := by
  cases ι with
  | h i => simp [encRawInstrP, rawOfInstr, encInstr, encNatCap_eq,
      show (0 : ℕ) ≤ cap.length by omega, show i.val ≤ cap.length by omega]
  | s i => simp [encRawInstrP, rawOfInstr, encInstr, encNatCap_eq,
      show (1 : ℕ) ≤ cap.length by omega, show i.val ≤ cap.length by omega]
  | t i => simp [encRawInstrP, rawOfInstr, encInstr, encNatCap_eq,
      show (2 : ℕ) ≤ cap.length by omega, show i.val ≤ cap.length by omega]
  | x i => simp [encRawInstrP, rawOfInstr, encInstr, encNatCap_eq,
      show (3 : ℕ) ≤ cap.length by omega, show i.val ≤ cap.length by omega]
  | cnot i j _ => simp [encRawInstrP, rawOfInstr, encInstr, encNatCap_eq,
      show (4 : ℕ) ≤ cap.length by omega, show i.val ≤ cap.length by omega, show j.val ≤ cap.length by omega]

def encRawLayerP (cap : List Bool) (gs : List RawInstr) : List Bool :=
  encNatCap cap gs.length ++ gs.flatMap (encRawInstrP cap)

@[fun_prop] theorem encRawLayerP_poly :
    Poly (fun x : List Bool × List RawInstr => encRawLayerP x.1 x.2) := by
  unfold encRawLayerP
  have hf : Poly (fun x : List Bool × List RawInstr => x.2.flatMap (encRawInstrP x.1)) :=
    Poly.list_flatMap (f := fun (x : List Bool × List RawInstr) (g : RawInstr) => encRawInstrP x.1 g)
      (by fun_prop) Poly.snd
  fun_prop
attribute [irreducible] encRawLayerP
@[fun_prop] theorem encRawLayerP_poly_comp {α : Type} [Coding α]
    {cap : α → List Bool} {gs : α → List RawInstr} (hc : Poly cap) (hgs : Poly gs) :
    Poly (fun x => encRawLayerP (cap x) (gs x)) :=
  Poly.comp (f := fun p : List Bool × List RawInstr => encRawLayerP p.1 p.2) encRawLayerP_poly (Poly.pair hc hgs)

lemma encRawLayerP_eq {m : ℕ} (cap : List Bool) (hm : m + 4 ≤ cap.length) (c : List (Instr m))
    (hc : c.length ≤ cap.length) :
    encRawLayerP cap (c.map rawOfInstr) = encLayer c := by
  have hflat : ((c.map rawOfInstr).flatMap (encRawInstrP cap)) = (c.map encInstr).flatten := by
    induction c with
    | nil => simp
    | cons ι c ih =>
        simp [List.map_cons, List.flatMap_cons, List.flatten_cons, encRawInstrP_eq cap hm ι,
          ih (by simp at hc; omega)]
  unfold encRawLayerP encLayer encStr
  rw [List.length_map, List.length_map, encNatCap_eq cap c.length hc, hflat]

def rangeCap (cap : List Bool) (m : ℕ) : List ℕ :=
  List.range (cap.take m).length

@[fun_prop] theorem rangeCap_poly : Poly (fun x : List Bool × ℕ => rangeCap x.1 x.2) := by
  unfold rangeCap
  exact Poly.comp (f := fun xs : List Bool => List.range xs.length) Poly.list_indices (by fun_prop)
attribute [irreducible] rangeCap
@[fun_prop] theorem rangeCap_poly_comp {α : Type} [Coding α]
    {cap : α → List Bool} {m : α → ℕ} (hc : Poly cap) (hm : Poly m) :
    Poly (fun x => rangeCap (cap x) (m x)) :=
  Poly.comp (f := fun p : List Bool × ℕ => rangeCap p.1 p.2) rangeCap_poly (Poly.pair hc hm)

lemma rangeCap_eq (cap : List Bool) (m : ℕ) (hm : m ≤ cap.length) :
    rangeCap cap m = List.range m := by
  unfold rangeCap; rw [List.length_take_of_le hm]

def wire3Idx (a b c w : ℕ) : ℕ :=
  if w = 0 then a else if w = 1 then b else c

@[fun_prop] theorem wire3Idx_poly :
    Poly (fun x : ℕ × (ℕ × (ℕ × ℕ)) => wire3Idx x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold wire3Idx; fun_prop
attribute [irreducible] wire3Idx
@[fun_prop] theorem wire3Idx_poly_comp {α : Type} [Coding α]
    {a b c w : α → ℕ} (ha : Poly a) (hb : Poly b) (hc : Poly c) (hw : Poly w) :
    Poly (fun x => wire3Idx (a x) (b x) (c x) (w x)) :=
  Poly.comp (f := fun p : ℕ × (ℕ × (ℕ × ℕ)) => wire3Idx p.1 p.2.1 p.2.2.1 p.2.2.2)
    wire3Idx_poly (Poly.pair ha (Poly.pair hb (Poly.pair hc hw)))

def ccx3Template : List RawInstr := ccx3.map rawOfInstr

def ccx3RawP (a b c : ℕ) : List RawInstr :=
  ccx3Template.map (fun g =>
    if g.1 ≤ 3 then (g.1, wire3Idx a b c g.2.1, 0)
    else (g.1, wire3Idx a b c g.2.1, wire3Idx a b c g.2.2))

@[fun_prop] theorem ccx3RawP_poly :
    Poly (fun x : ℕ × (ℕ × ℕ) => ccx3RawP x.1 x.2.1 x.2.2) := by
  unfold ccx3RawP
  exact Poly.list_map
    (f := fun (x : ℕ × (ℕ × ℕ)) (g : RawInstr) =>
      if g.1 ≤ 3 then (g.1, wire3Idx x.1 x.2.1 x.2.2 g.2.1, 0)
      else (g.1, wire3Idx x.1 x.2.1 x.2.2 g.2.1, wire3Idx x.1 x.2.1 x.2.2 g.2.2))
    (by fun_prop) (by fun_prop : Poly (fun _ : ℕ × (ℕ × ℕ) => ccx3Template))

lemma ccx3RawP_eq {n : ℕ} (c1 c2 t : Fin n) (h12 : c1 ≠ c2) (h1t : c1 ≠ t) (h2t : c2 ≠ t) :
    (mapCirc (wire3 c1 c2 t h12 h1t h2t) ccx3).map rawOfInstr = ccx3RawP c1.val c2.val t.val := by
  have hw3 : ∀ i : Fin 3, (wire3 c1 c2 t h12 h1t h2t i).val = wire3Idx c1.val c2.val t.val i.val := by
    intro i
    fin_cases i
    · simp only [wire3Idx]; exact rfl
    · simp only [wire3Idx]; exact rfl
    · simp only [wire3Idx]; exact rfl
  have hgen : ∀ (cs : List (Instr 3)),
      (mapCirc (wire3 c1 c2 t h12 h1t h2t) cs).map rawOfInstr =
      (cs.map rawOfInstr).map (fun g =>
        if g.1 ≤ 3 then (g.1, wire3Idx c1.val c2.val t.val g.2.1, 0)
        else (g.1, wire3Idx c1.val c2.val t.val g.2.1, wire3Idx c1.val c2.val t.val g.2.2)) := by
    intro cs
    induction cs with
    | nil => rfl
    | cons ι cs ih =>
        simp only [mapCirc, List.map_cons, ih]
        congr 1
        cases ι with
        | h i => simp [rawOfInstr, mapInstr, hw3]
        | s i => simp [rawOfInstr, mapInstr, hw3]
        | t i => simp [rawOfInstr, mapInstr, hw3]
        | x i => simp [rawOfInstr, mapInstr, hw3]
        | cnot i j _ => simp [rawOfInstr, mapInstr, hw3]
  exact hgen ccx3

attribute [irreducible] ccx3RawP
@[fun_prop] theorem ccx3RawP_poly_comp {α : Type} [Coding α]
    {a b c : α → ℕ} (ha : Poly a) (hb : Poly b) (hc : Poly c) :
    Poly (fun x => ccx3RawP (a x) (b x) (c x)) :=
  Poly.comp (f := fun p : ℕ × (ℕ × ℕ) => ccx3RawP p.1 p.2.1 p.2.2) ccx3RawP_poly (Poly.pair ha (Poly.pair hb hc))

def rgToRawP (n : ℕ) (g : RGate) : List RawInstr :=
  if g.1 = 0 then
    if decide (g.2.1 < n) then [(3, g.2.1, 0)] else []
  else if g.1 = 1 then
    if decide (g.2.1 < n) && decide (g.2.2.1 < n) && !(decide (g.2.1 = g.2.2.1)) then
      [(4, g.2.1, g.2.2.1)]
    else []
  else if g.1 = 2 then
    if decide (g.2.1 < n) && decide (g.2.2.1 < n) && decide (g.2.2.2 < n) &&
        !(decide (g.2.1 = g.2.2.1)) && !(decide (g.2.1 = g.2.2.2)) && !(decide (g.2.2.1 = g.2.2.2)) then
      ccx3RawP g.2.1 g.2.2.1 g.2.2.2
    else []
  else []

@[fun_prop] theorem rgToRawP_poly :
    Poly (fun x : ℕ × RGate => rgToRawP x.1 x.2) := by
  unfold rgToRawP; fun_prop

lemma rgToRawP_eq (n : ℕ) (g : RGate) :
    (RGate.toInstr n g).map rawOfInstr = rgToRawP n g := by
  unfold RGate.toInstr rgToRawP
  by_cases h0 : g.1 = 0
  · simp only [h0, ↓reduceDIte, ↓reduceIte]
    by_cases hi : g.2.1 < n
    · simp [hi, rawOfInstr]
    · simp [hi]
  · by_cases h1 : g.1 = 1
    · simp only [h0, h1, ↓reduceDIte, ↓reduceIte, Nat.one_ne_zero]
      by_cases hij : g.2.1 < n ∧ g.2.2.1 < n ∧ g.2.1 ≠ g.2.2.1
      · simp [hij, rawOfInstr]
      · simp only [dif_neg hij, List.map_nil]
        rw [if_neg]; simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          decide_eq_false_iff_not]; exact fun ⟨⟨a, b⟩, c⟩ => hij ⟨a, b, c⟩
    · by_cases h2 : g.1 = 2
      · simp only [h0, h1, h2, ↓reduceDIte, ↓reduceIte, Nat.reduceEqDiff]
        by_cases hijk : g.2.1 < n ∧ g.2.2.1 < n ∧ g.2.2.2 < n ∧
            g.2.1 ≠ g.2.2.1 ∧ g.2.1 ≠ g.2.2.2 ∧ g.2.2.1 ≠ g.2.2.2
        · simp only [dif_pos hijk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
            decide_eq_false_iff_not]
          rw [if_pos ⟨⟨⟨⟨⟨hijk.1, hijk.2.1⟩, hijk.2.2.1⟩, hijk.2.2.2.1⟩, hijk.2.2.2.2.1⟩, hijk.2.2.2.2.2⟩]
          exact ccx3RawP_eq ⟨g.2.1, hijk.1⟩ ⟨g.2.2.1, hijk.2.1⟩ ⟨g.2.2.2, hijk.2.2.1⟩
            (fun h => hijk.2.2.2.1 (congrArg Fin.val h))
            (fun h => hijk.2.2.2.2.1 (congrArg Fin.val h))
            (fun h => hijk.2.2.2.2.2 (congrArg Fin.val h))
        · simp only [dif_neg hijk, List.map_nil]
          rw [if_neg]; simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
            decide_eq_false_iff_not]
          exact fun ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩ => hijk ⟨a, b, c, d, e, f⟩
      · simp [h0, h1, h2]

attribute [irreducible] rgToRawP
@[fun_prop] theorem rgToRawP_poly_comp {α : Type} [Coding α]
    {n : α → ℕ} {g : α → RGate} (hn : Poly n) (hg : Poly g) :
    Poly (fun x => rgToRawP (n x) (g x)) :=
  Poly.comp (f := fun p : ℕ × RGate => rgToRawP p.1 p.2) rgToRawP_poly (Poly.pair hn hg)

def compileRawP (n : ℕ) (gs : List RGate) : List RawInstr :=
  gs.flatMap (rgToRawP n)

@[fun_prop] theorem compileRawP_poly :
    Poly (fun x : ℕ × List RGate => compileRawP x.1 x.2) := by
  unfold compileRawP
  exact Poly.list_flatMap (f := fun (x : ℕ × List RGate) (g : RGate) => rgToRawP x.1 g) (by fun_prop) Poly.snd

lemma compileRawP_eq (n : ℕ) (gs : List RGate) :
    (compileRaw n gs).map rawOfInstr = compileRawP n gs := by
  unfold compileRaw compileRawP
  rw [List.map_flatMap, List.flatMap_congr]
  intro g _
  exact rgToRawP_eq n g

attribute [irreducible] compileRawP
@[fun_prop] theorem compileRawP_poly_comp {α : Type} [Coding α]
    {n : α → ℕ} {gs : α → List RGate} (hn : Poly n) (hgs : Poly gs) :
    Poly (fun x => compileRawP (n x) (gs x)) :=
  Poly.comp (f := fun p : ℕ × List RGate => compileRawP p.1 p.2) compileRawP_poly (Poly.pair hn hgs)

end Part5b

end SortToolbox
end

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open QAlgorithms.LocalHamiltonian OAI.MetricKMedian.Binary Automatic
namespace SortToolbox.Fields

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

def decodeBits : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * decodeBits bs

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

lemma poly_list_indices_comp {α β : Type} [Automatic.Coding α] [Automatic.Coding β]
    [Inhabited β] {l : α → List β} (hl : Automatic.Poly l) :
    Automatic.Poly (fun x => List.range (l x).length) := by
  rcases hl with ⟨Pl⟩
  rcases (Automatic.Poly.list_indices : Automatic.Poly fun xs : List β => List.range xs.length) with ⟨Pi⟩
  exact ⟨(Pl.comp Pi).congr _ (fun _ => rfl)⟩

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

def pRaw (xs : List Bool) : ℕ := parseBinFrom xs 0

def pEndRaw (xs : List Bool) : ℕ := binEndAfter xs 0

def rRaw (xs : List Bool) : ℕ := parseBinFrom xs (pEndRaw xs + 2)

def qRaw (xs : List Bool) : ℕ :=
  prodList (((List.range xs.length).filter (fun i => decide (i < rRaw xs))).map (fun _ => pRaw xs))

def labWRaw (xs : List Bool) : ℕ := (qRaw xs * qRaw xs - 1).bits.length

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

lemma flatMap_encBin_length_ge (l : List ℕ) (f : ℕ → ℕ) :
    2 * l.length ≤ (l.flatMap (fun j => encBin (f j))).length := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, encBin_length]; omega

lemma encData_eq_encBin_p_r (D : FieldData) :
    ∃ suf : List Bool, D.encData = encBin D.p ++ encBin D.r ++ suf := by
  unfold FieldData.encData; simp only [List.append_assoc]; exact ⟨_, rfl⟩

lemma encData_length_ge_r (D : FieldData) : D.r ≤ D.encData.length := by
  unfold FieldData.encData
  have h2 := flatMap_encBin_length_ge (List.range (D.r + 1)) (fun j => (D.f.coeff j).val)
  simp only [List.length_append, List.length_range] at *; omega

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
def tape (xs : Str) := (qRaw xs*qRaw xs-1).bits

lemma tape_width (D : FieldData) (k : ℕ) : (tape (D.encData ++ encNat k)).length = D.labW :=
  labWRaw_encData D k

lemma tape_pt : Automatic.Poly tape := by
  apply poly_natBits_comp
  exact poly_natSub_comp (poly_natMul_comp poly_qRaw poly_qRaw) (Automatic.Poly.const 1)

end SortToolbox.Fields
end

noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms QAlgorithms.Complexity
open GL2QFT.Circuits.Exceptional.Offers SortToolbox SortToolbox.Engine
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open scoped Matrix

namespace SortToolbox
lemma labW_le_two_log2_q_add_two (D : FieldData) : D.labW ≤ 2 * Nat.log 2 D.q + 2 := by
  unfold FieldData.labW; rw [Nat.clog_le_iff_le_pow (by decide)]
  have hq : D.q < 2 ^ (Nat.log 2 D.q + 1) := Nat.lt_pow_succ_log_self (by decide) D.q
  exact le_of_lt (by
    calc D.q ^ 2 = D.q * D.q := sq D.q
      _ < 2 ^ (Nat.log 2 D.q + 1) * 2 ^ (Nat.log 2 D.q + 1) := Nat.mul_lt_mul_of_lt_of_lt hq hq
      _ = 2 ^ (2 * Nat.log 2 D.q + 2) := by rw [← Nat.pow_add]; ring_nf)

def toInf {W : ℕ} (q : Qubits W) : ℕ → Bool := fun k => if hk : k < W then q ⟨k,hk⟩ else false

lemma inf_pad {m n : ℕ} (h : m ≤ n) (s : Qubits m) (j : ℕ) :
    toInf (padTo n s) j = toInf s j := by
  by_cases hj : j < m
  · simp [padTo, toInf, hj, lt_of_lt_of_le hj h]
  · by_cases hn : j < n <;> simp [padTo, toInf, hj, hn]
@[fun_prop] lemma indices_pt {α β : Type} [Coding α] [Coding β] [Inhabited β] {l : α → List β}
    (h : Poly l) : Poly (fun a => List.range (l a).length) := Poly.comp (f := fun xs : List β => List.range xs.length) Poly.list_indices h

lemma flat_const {α β : Type} (a : List α) (b : List β) : (a.flatMap (fun _ => b)).length = a.length*b.length := by
  induction a with | nil => simp | cons x xs ih => simp [ih,Nat.succ_mul,Nat.add_comm]
end SortToolbox

namespace ZeroWordCircuit
def unaryPow (l : List Bool) : ℕ → List Bool
  | 0 => [false]
  | e+1 => l.flatMap fun _ => unaryPow l e

lemma unaryPow_len (l : List Bool) (e : ℕ) : (unaryPow l e).length=l.length^e := by
  induction e with
  | zero => simp [unaryPow]
  | succ e ih => rw [unaryPow,flat_const,ih,pow_succ']

lemma unaryPow_pt {α : Type} [Coding α] {l : α → List Bool} (hl : Poly l) (e : ℕ) :
    Poly (fun a => unaryPow (l a) e) := by
  induction e with
  | zero => exact Automatic.Poly.const [false]
  | succ e ih =>
    exact Poly.list_flatMap (f := fun x (_ : Bool) => unaryPow (l x) e) (Poly.comp ih Poly.fst) hl

def wordTape (c : ℕ) (xs : Str) := unaryPow (false :: false :: Fields.tape xs) (c+2)

lemma wordTape_len (D : FieldData) (c k : ℕ) :
    (wordTape c (D.encData++encNat k)).length = suffixWidth D c := by
  simp [wordTape,unaryPow_len,Fields.tape_width,suffixWidth]

lemma wordTape_pt (c : ℕ) : Poly (wordTape c) :=
  unaryPow_pt (list_cons_comp (Automatic.Poly.const false) (list_cons_comp (Automatic.Poly.const false) Fields.tape_pt)) _
end ZeroWordCircuit

namespace ParityCircuit
lemma four_le_labW (D : FieldData) (hq : 2 < D.q) : 4 ≤ D.labW := by
  by_contra h
  have hle : D.labW ≤ 3 := by omega
  have hpow : D.q ^ 2 ≤ 2 ^ 3 := (Nat.clog_le_iff_le_pow (by decide)).mp hle
  nlinarith

lemma q_sq_le_two_pow_labW (D : FieldData) : D.q ^ 2 ≤ 2 ^ D.labW :=
  (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl
end ParityCircuit

namespace OfferBounds
lemma count_bounds (D : FieldData) (hd : 2<D.q) :
    0<rankCount D ∧ rankCount D≤D.q-2 ∧ D.q/2≤rankCount D := by
  have h0 : D.q-2≠0 := by omega
  have h1 := Nat.pow_log_le_self 2 h0
  have h2 := Nat.lt_pow_succ_log_self (by decide : 1<2) (D.q-2)
  rw [pow_succ] at h2
  simp only [rankCount,rankBits,Nat.log2_eq_log_two]
  exact ⟨by positivity,h1,by omega⟩
end OfferBounds

namespace OfferInjective
lemma rank_lt_word (D : FieldData) (hd : 2<D.q) (j : Rank D) : j.val<2^D.labW := by
  have hr := (OfferBounds.count_bounds D hd).2.1
  have hq := (Nat.clog_le_iff_le_pow (by decide : 1<2)).mp (le_refl D.labW)
  change D.q^2≤2^D.labW at hq
  have hc := j.isLt; have hh : D.q≤D.q^2 := Nat.le_self_pow (by decide) D.q
  omega

lemma idx_lt_word (D : FieldData) (hd : 2<D.q) (j : Channel D) : idx D j<2^D.labW := by
  rcases j with u|b|r|r <;> simp only [idx] <;> first | positivity | exact rank_lt_word D hd _
end OfferInjective

namespace ExceptionalAmplification
open ParityCircuit
lemma norm_mulVec_le_of_iso {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    (Φ : Matrix Y X ℂ) (hiso : Φ.conjTranspose * Φ = 1) (ψ : EuclideanSpace ℂ X) :
    ‖WithLp.toLp 2 (Φ.mulVec (WithLp.ofLp ψ))‖ ≤ ‖ψ‖ := by
  have hsq : ‖WithLp.toLp 2 (Φ.mulVec (WithLp.ofLp ψ))‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = (star z * z).re := by
      intro z
      rw [RCLike.star_def, mul_comm, Complex.mul_conj]
      norm_cast
      exact (Complex.normSq_eq_norm_sq z).symm
    have h_lhs : (∑ i : Y, ‖(WithLp.toLp 2 (Φ.mulVec (WithLp.ofLp ψ))) i‖ ^ 2) =
        ∑ i : Y, (star ((Φ.mulVec (WithLp.ofLp ψ)) i) * (Φ.mulVec (WithLp.ofLp ψ)) i).re :=
      Finset.sum_congr rfl fun i _ => hnorm _
    have h_rhs : (∑ j : X, ‖ψ j‖ ^ 2) = ∑ j : X, (star (ψ j) * ψ j).re :=
      Finset.sum_congr rfl fun j _ => hnorm _
    rw [h_lhs, h_rhs]
    have hsum : (∑ i : Y, star ((Φ.mulVec (WithLp.ofLp ψ)) i) * (Φ.mulVec (WithLp.ofLp ψ)) i) =
        ∑ j : X, star (ψ j) * ψ j := by
      simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc ∑ x : X, ∑ y : Y, ∑ z : X, star (ψ z) * star (Φ y z) * (Φ y x * ψ x)
          = ∑ x : X, ∑ z : X, (∑ y : Y, star (Φ y z) * Φ y x) * (star (ψ z) * ψ x) := by
            apply Finset.sum_congr rfl; intro x _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro z _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro y _
            ring
        _ = ∑ x : X, ∑ z : X, (if z = x then (1 : ℂ) else 0) * (star (ψ z) * ψ x) := by
            apply Finset.sum_congr rfl; intro x _
            apply Finset.sum_congr rfl; intro z _
            have hm : (∑ y : Y, star (Φ y z) * Φ y x) = if z = x then 1 else 0 := by
              have h := congrFun (congrFun hiso z) x
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
            rw [hm]
        _ = ∑ x : X, star (ψ x) * ψ x := by
            apply Finset.sum_congr rfl; intro x _
            simp
    have hre := congrArg Complex.re hsum
    simpa [Complex.re_sum] using hre
  exact le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) hsq.le

lemma block_mul {A X : Type} [Fintype A] [Fintype X] [DecidableEq A]
    (F G : A → Matrix X X ℂ) :
    subMat F * subMat G = subMat (fun a => F a * G a) := by
  classical
  ext ⟨a,i⟩ ⟨b,j⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single b]
  · by_cases h : a=b
    · subst b; simp [subMat,Matrix.mul_apply]
    · simp [subMat,h]
  · intro c _ hc; simp [subMat,hc]
  · simp

lemma block_star {A X : Type} [DecidableEq A] (F : A → Matrix X X ℂ) :
    (subMat F)ᴴ = subMat (fun a => (F a)ᴴ) := by
  ext ⟨a,i⟩ ⟨b,j⟩; by_cases h : a=b
  · subst b; simp [subMat,Matrix.conjTranspose_apply]
  · simp [subMat,Matrix.conjTranspose_apply,h,Ne.symm h]

lemma block_one {A X : Type} [DecidableEq A] [DecidableEq X] :
    subMat (fun _ : A => (1 : Matrix X X ℂ)) = 1 := by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases h : a=b
  · subst b; simp [subMat,Matrix.one_apply]
  · simp [subMat,Matrix.one_apply,h]

lemma gamma_inj (D : FieldData) : Function.Injective (gammaWord D) := by
  intro a b h
  apply ZMod.val_injective
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < D.labW
  · exact congrFun h ⟨k,hk⟩
  · have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : D.labW ≤ k)
    have hh := q_sq_le_two_pow_labW D
    have ha := ZMod.val_lt a; have hb := ZMod.val_lt b
    change a.val < D.q-1 at ha; change b.val < D.q-1 at hb
    have hl : D.q-1 ≤ D.q^2 := (Nat.sub_le _ _).trans (Nat.le_self_pow (by decide) _)
    rw [Nat.testBit_lt_two_pow (by omega : a.val < 2^k),
        Nat.testBit_lt_two_pow (by omega : b.val < 2^k)]

abbrev Family (c : ℕ) := ∀ D : FieldData, D.Lab → Matrix (Suffix D c) (Suffix D c) ℂ

abbrev ImplementsBlocks {c : ℕ} (F : Family c) :=
  UniformlyImplementsOn (fun D => 2<D.q) (fun D => ambientCode D c) (fun D => ambientCode D c)
    (fun D => subMat (F D))

abbrev UnitaryBlocks {c : ℕ} (F : Family c) := ∀ (D : FieldData) (_ : 2<D.q) (γ : D.Lab),
    (F D γ)ᴴ * F D γ=1 ∧ F D γ * (F D γ)ᴴ=1

def product {c : ℕ} (B A : Family c) : Family c := fun D γ => B D γ*A D γ

lemma product_unit {c : ℕ} {A B : Family c} (hA : UnitaryBlocks A) (hB : UnitaryBlocks B) :
    UnitaryBlocks (product B A) := by
  intro D hd γ
  unfold product
  obtain ⟨hAl,hAr⟩ := hA D hd γ
  obtain ⟨hBl,hBr⟩ := hB D hd γ
  rw [Matrix.conjTranspose_mul]; constructor
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc (B D γ)ᴴ,hBl,one_mul,hAl]
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc (A D γ),hAr,one_mul,hBr]

lemma full_unit {c : ℕ} {A : Family c} (h : UnitaryBlocks A) (D : FieldData) (hd : 2<D.q) :
    (subMat (A D))ᴴ*subMat (A D)=1 ∧ subMat (A D)*(subMat (A D))ᴴ=1 := by
  rw [block_star,block_mul,block_mul]; constructor
  · simpa only [(h D hd _).1] using (block_one (A := D.Lab) (X := Suffix D c))
  · simpa only [(h D hd _).2] using (block_one (A := D.Lab) (X := Suffix D c))

lemma compose {c : ℕ} {A B : Family c} (hA : ImplementsBlocks A) (hB : ImplementsBlocks B)
    (h : UnitaryBlocks A) : ImplementsBlocks (product B A) := by
  have hseq := uniformlyImplementsOn_seq hA hB (fun D hd => norm_mulVec_le_of_iso _ (full_unit h D hd).1)
  exact uniformlyImplementsOn_eq hseq fun D _ => block_mul _ _

lemma frame_phase (c : ℕ) (T : ∀ D, Matrix (Suffix D c) (Suffix D c) ℂ)
    (h : UniformlyImplementsOn (fun D => 2<D.q) (fun D => (id : Suffix D c → Suffix D c))
      (fun D => (id : Suffix D c → Suffix D c)) T) : ImplementsBlocks (c := c) (fun D _ => T D) := by
  obtain ⟨fw,hp,hw⟩ := fieldWidths_poly.1
  exact uniformlyImplementsOn_frame gammaWord h (fun D _ => gamma_inj D) ⟨fw,hp,fun D _ => hw D⟩
end ExceptionalAmplification
end
set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
namespace SortToolbox.Linear

@[simp]
lemma ket_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    (ket i : EuclideanSpace ℂ ι) j = if i = j then 1 else 0 := by
  simp [ket, eq_comm]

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
end SortToolbox.Linear
end
set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms
open GL2QFT.Circuits.Exceptional.Offers
open scoped Matrix
namespace SeedControl

def coinW (D : FieldData) : Fin (suffixWidth D 0) := ⟨3*D.labW,by unfold suffixWidth;simp;nlinarith⟩
def tagW (D : FieldData) (i : Fin 3) : Fin (suffixWidth D 0) := ⟨i.val,by
  have hi := i.isLt; unfold suffixWidth;simp; have hh := Nat.pow_le_pow_left (by omega : 2≤D.labW+2) 2;omega⟩
abbrev Shell (D : FieldData) := {z : Suffix D 0 // z (coinW D)=false}
abbrev Bit := Qubits 1
abbrev Controls := Bool × Bool × Bool × Bool × Bit
abbrev Side (D : FieldData) := D.Lab × Shell D

def split (D : FieldData) : Suffix D 0 ≃ Shell D × Bit where
  toFun z := (⟨Function.update z (coinW D) false,by simp⟩,fun _ => z (coinW D))
  invFun p := Function.update p.1.val (coinW D) (p.2 0)
  left_inv z := by simp
  right_inv p := by
    rcases p with ⟨s,t⟩
    apply Prod.ext
    · apply Subtype.ext;change Function.update (Function.update s.val _ _) _ false=s.val
      rw [Function.update_idem];funext i; by_cases h : i=coinW D
      · subst i;simpa using s.property.symm
      · simp [h]
    · funext i;change Function.update s.val (coinW D) (t 0) (coinW D)=t i
      rw [Function.update_self]; exact congrArg t (Subsingleton.elim _ _)

def pick (lo mid hi : Bool) : Fin 5 :=
  if hi then 4 else if mid then (if lo then 3 else 2) else (if lo then 1 else 0)
def index (D : FieldData) (s : Shell D) := pick (s.val (tagW D 0)) (s.val (tagW D 1)) (s.val (tagW D 2))
def view (D : FieldData) (b : Bool) (p : Ambient D 0) : Side D × Controls :=
  let a := split D p.2
  ((p.1,a.1),negIndex D (candidate D p.1 b),a.1.val (tagW D 0),a.1.val (tagW D 1),a.1.val (tagW D 2),a.2)

lemma view_inj (D : FieldData) (b : Bool) : Function.Injective (view D b) := by
  rintro ⟨g,z⟩ ⟨g',z'⟩ h
  have hg := congrArg (fun p : Side D × Controls => p.1.1) h
  have hs := congrArg (fun p : Side D × Controls => p.1.2) h
  have ht := congrArg (fun p : Side D × Controls => p.2.2.2.2.2) h
  exact Prod.ext hg ((split D).injective (Prod.ext hs ht))

def layer (U : CoinFamily) (D : FieldData) (γ : D.Lab) (b : Bool) :=
  (subMat (fun s : Shell D => U (index D s) (negIndex D (candidate D γ b)) D)).submatrix (split D) (split D)

lemma layer_unitary (U : CoinFamily) (D : FieldData) (γ : D.Lab) (b : Bool)
    (hU : ∀ k n, U k n D ∈ Matrix.unitaryGroup Bit ℂ) :
    (layer U D γ b)ᴴ * layer U D γ b=1 ∧ layer U D γ b*(layer U D γ b)ᴴ=1 := by
  let A := fun s : Shell D => U (index D s) (negIndex D (candidate D γ b)) D
  have hu (s : Shell D) : (A s)ᴴ*A s=1 ∧ A s*(A s)ᴴ=1 := by
    have h := hU (index D s) (negIndex D (candidate D γ b))
    exact ⟨Unitary.star_mul_self_of_mem h,Unitary.mul_star_self_of_mem h⟩
  have f1 : (fun s => (A s)ᴴ * A s) = fun _ : Shell D => 1 := funext fun s => (hu s).1
  have f2 : (fun s => A s * (A s)ᴴ) = fun _ : Shell D => 1 := funext fun s => (hu s).2
  let V := (subMat A).submatrix (split D) (split D)
  change Vᴴ * V=1 ∧ V*Vᴴ=1
  simp only [V,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,ExceptionalAmplification.block_star,
    ExceptionalAmplification.block_mul,f1,f2,ExceptionalAmplification.block_one,Matrix.submatrix_one_equiv,and_self]

def select (U : CoinFamily) (D : FieldData) : Matrix Controls Controls ℂ :=
  let a := fun n lo mid => ctrlMat (U (pick lo mid false) n D) (U (pick lo mid true) n D)
  let b := fun n lo => ctrlMat (a n lo false) (a n lo true)
  let c := fun n => ctrlMat (b n false) (b n true)
  ctrlMat (c false) (c true)

end SeedControl
end

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms QAlgorithms.Complexity
open GL2QFT.Circuits.Exceptional.Offers SortToolbox SortToolbox.Engine
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
namespace SeedControl

def fiveCode := boolAppCode (boolAppCode (boolAppCode (boolAppCode (id : Bit → Bit))))
def sideCode (D : FieldData) : Side D → Qubits (D.labW+suffixWidth D 0) :=
  appendCode (gammaWord D) (fun s : Shell D => s.val)
def recode (D : FieldData) (b : Bool) (x : Ambient D 0) := appendCode (sideCode D) fiveCode (view D b x)

lemma side_inj (D : FieldData) : Function.Injective (sideCode D) := by
  rintro ⟨g,s⟩ ⟨g',s'⟩ h
  apply Prod.ext
  · apply ExceptionalAmplification.gamma_inj
    funext i;have hh := congrFun h (Fin.castAdd (suffixWidth D 0) i);simpa [sideCode,appendCode] using hh
  · apply Subtype.ext;funext i
    have hh := congrFun h (Fin.natAdd D.labW i);simpa [sideCode,appendCode] using hh

def ambTape (xs : Str) := Fields.tape xs ++ ZeroWordCircuit.wordTape 0 xs
lemma ambTape_pt : Poly ambTape := list_append_comp Fields.tape_pt (ZeroWordCircuit.wordTape_pt 0)
lemma ambTape_len (D : FieldData) (k : ℕ) : (ambTape (D.encData++encNat k)).length=D.labW+suffixWidth D 0 := by
  simp [ambTape,Fields.tape_width,ZeroWordCircuit.wordTape_len]
lemma side_width : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D : FieldData, 2< D.q → f D.encData=encNat (D.labW+suffixWidth D 0) := by
  let v := fun xs : Str => ambTape (xs++encNat 0)
  have hv : Poly v := Poly.comp ambTape_pt (list_append_comp (by fun_prop) (Automatic.Poly.const (encNat 0)))
  refine ⟨fun xs => encNatCap (v xs) (v xs).length, Fields.polyTime_of_automatic_str (encNatCap_poly_comp hv (Poly.comp Poly.list_length hv)),?_⟩
  intro D _;dsimp only;rw [encNatCap_eq _ _ le_rfl];exact congrArg encNat (ambTape_len D 0)

lemma select_uniform (U : CoinFamily)
    (hU : ∀ k n, UniformlyImplementsOn (fun D => 2< D.q) (fun _ => (id : Bit → Bit)) (fun _ => id) (U k n)) :
    UniformlyImplementsOn (fun D => 2< D.q) (fun _ => fiveCode) (fun _ => fiveCode) (select U) := by
  have ha (n lo mid : Bool) := uniformlyImplementsOn_branch (hU (pick lo mid false) n) (hU (pick lo mid true) n)
  have hb (n lo : Bool) := uniformlyImplementsOn_branch (ha n lo false) (ha n lo true)
  have hc (n : Bool) := uniformlyImplementsOn_branch (hb n false) (hb n true)
  exact uniformlyImplementsOn_branch (hc false) (hc true)

lemma select_val (U : CoinFamily) (D : FieldData) (a b : Controls) :
    select U D a b=if (a.1,a.2.1,a.2.2.1,a.2.2.2.1)=(b.1,b.2.1,b.2.2.1,b.2.2.2.1) then
      U (pick b.2.1 b.2.2.1 b.2.2.2.1) b.1 D a.2.2.2.2 b.2.2.2.2 else 0 := by
  rcases a with ⟨n,l,m,h,t⟩;rcases b with ⟨n',l',m',h',t'⟩
  by_cases hn : n=n' <;> by_cases hl : l=l' <;> by_cases hm : m=m' <;> by_cases hh : h=h'
  all_goals simp [select,ctrlMat,hn,hl,hm,hh]
  all_goals subst_vars; cases n' <;> cases l' <;> cases m' <;> cases h' <;> rfl

lemma invariant (U : CoinFamily) (D : FieldData) (b : Bool) (x : Ambient D 0) (y : Side D × Controls)
    (hy : ∀ z,view D b z≠y) : frameMat (select U D) y (view D b x)=0 := by
  rcases x with ⟨g,z⟩;rcases y with ⟨s,n,l,m,h,t⟩
  simp only [frameMat,Matrix.of_apply,select_val]
  split_ifs with hs hv
  · exfalso
    let x' : Ambient D 0 := (g,(split D).symm ((split D z).1,t))
    apply hy x'
    change ((g,((split D) ((split D).symm ((split D z).1,t))).1),_,_,_,_,_)=_
    simp only [Equiv.apply_symm_apply,view] at *
    simp only [Prod.mk.injEq] at hs hv ⊢
    simp only [x',Equiv.apply_symm_apply]
    exact ⟨hs.symm,hv.1.symm,hv.2.1.symm,hv.2.2.1.symm,hv.2.2.2.symm,True.intro⟩
  all_goals rfl

lemma submatrix_eq (U : CoinFamily) (D : FieldData) (b : Bool) :
    (frameMat (select U D)).submatrix (view D b) (view D b)=subMat (fun γ => layer U D γ b) := by
  ext ⟨g,z⟩ ⟨g',z'⟩
  simp only [Matrix.submatrix_apply,frameMat,Matrix.of_apply,view,select_val,subMat,layer,Prod.mk.injEq]
  by_cases hg : g=g' <;> by_cases hs : ((split D) z).1=((split D) z').1
  all_goals simp [hg,hs,index]

lemma on_packed (U : CoinFamily) (b : Bool)
    (hU : ∀ k n, UniformlyImplementsOn (fun D => 2< D.q) (fun _ => (id : Bit → Bit)) (fun _ => id) (U k n)) :
    UniformlyImplementsOn (fun D => 2< D.q) (fun D => recode D b) (fun D => recode D b)
      (fun D => subMat (fun γ => layer U D γ b)) := by
  have h := uniformlyImplementsOn_frame sideCode (select_uniform U hU) (fun D _ => side_inj D) side_width
  have hr := uniformlyImplementsOn_restrict (fun D => view D b) (fun D => view D b) h
    (fun D _ => view_inj D b) (fun D _ => view_inj D b) (fun D _ => invariant U D b)
  exact uniformlyImplementsOn_eq hr (fun D _ => submatrix_eq U D b)

end SeedControl
end

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms
open GL2QFT.Circuits.Exceptional.Offers SortToolbox.Engine
namespace SeedControl

def signBits (q : ℕ) (b g : Bool) := if q%2=1 then g ^^ (b && (q-1).testBit 1) else false
lemma sign_bits (D : FieldData) (γ : D.Lab) (b : Bool) :
    negIndex D (candidate D γ b)=signBits D.q b (γ.val.testBit 1) := by
  have hg : γ.val< D.q-1 := ZMod.val_lt γ
  have hr : (γ.val+(D.q-1)*b.toNat)/2< D.q-1 := by cases b <;> simp <;> omega
  unfold negIndex candidate signBits
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt hr]
  by_cases h : D.q%2=1
  · simp only [h,true_and,if_true,Nat.testBit_eq_decide_div_mod_eq,pow_one]
    cases b <;> simp only [Bool.toNat_false,Bool.toNat_true,Nat.mul_zero,Nat.mul_one,Nat.add_zero,
      Bool.false_and,Bool.true_and,Bool.xor_false]
    by_cases h1 : γ.val/2%2=1 <;> by_cases h2 : (D.q-1)/2%2=1 <;> simp [h1,h2] <;> omega
  · simp [h]

def controlGates (q : ℕ) (b : Bool) (N : ℕ) : List RGate :=
  (if q%2=1 then [rgCnot 1 N] else []) ++ (if q%2=1 ∧ b=true ∧ (q-1).testBit 1=true then [rgX N] else [])
def gather (q : ℕ) (b : Bool) (w N : ℕ) : List RGate :=
  controlGates q b N ++ [rgCnot w (N+1),rgCnot (w+1) (N+2),rgCnot (w+2) (N+3),
    rgCnot (4*w) (N+4),rgCnot (N+4) (4*w)]

lemma control_action (q : ℕ) (b : Bool) (N : ℕ) (s : ℕ → Bool) (hs : s N=false) :
    evalRaw (controlGates q b N) s=Function.update s N (signBits q b (s 1)) := by
  by_cases h : q%2=1 <;> cases b <;> cases ht : (q-1).testBit 1 <;> cases hh : s 1
  all_goals simp [controlGates,signBits,h,ht,hh,evalRaw,RGate.eval,rgCnot,rgX,hs]
  all_goals rw [←hs];simp

def resultState (w N : ℕ) (sg : Bool) (s : ℕ → Bool) :=
  Function.update (Function.update (Function.update (Function.update (Function.update (Function.update s N sg)
    (N+1) (s w)) (N+2) (s (w+1))) (N+3) (s (w+2))) (N+4) (s (4*w))) (4*w) false

lemma gather_action (q : ℕ) (b : Bool) (w N : ℕ) (hw : 4≤ w) (hn : 4*w< N) (s : ℕ → Bool)
    (hs : ∀ j,N≤ j → s j=false) :
    evalRaw (gather q b w N) s=resultState w N (signBits q b (s 1)) s := by
  rw [gather,evalRaw_append,control_action _ _ _ _ (hs N le_rfl)]
  let a0 := Function.update s N (signBits q b (s 1))
  let a1 := Function.update a0 (N+1) (s w)
  have src0 : a0 (w) = s (w) := by
    simp only [a0,Function.update_of_ne (by omega : w≠N),Function.update_self]
  have dst0 : a0 (N+1) = false := by
    simp only [a0,Function.update_of_ne (by omega : N+1≠N),Function.update_self]
    exact hs _ (by omega)
  have e0 : (rgCnot (w) (N+1)).eval a0=a1 := by simp only [rgCnot,RGate.eval,Nat.reduceEqDiff,if_false,if_true,src0,dst0,Bool.false_xor,Bool.xor_self,a1]
  let a2 := Function.update a1 (N+2) (s (w+1))
  have src1 : a1 (w+1) = s (w+1) := by
    simp only [a1,a0,Function.update_of_ne (by omega : w+1≠N+1),Function.update_of_ne (by omega : w+1≠N),Function.update_self]
  have dst1 : a1 (N+2) = false := by
    simp only [a1,a0,Function.update_of_ne (by omega : N+2≠N+1),Function.update_of_ne (by omega : N+2≠N),Function.update_self]
    exact hs _ (by omega)
  have e1 : (rgCnot (w+1) (N+2)).eval a1=a2 := by simp only [rgCnot,RGate.eval,Nat.reduceEqDiff,if_false,if_true,src1,dst1,Bool.false_xor,Bool.xor_self,a2]
  let a3 := Function.update a2 (N+3) (s (w+2))
  have src2 : a2 (w+2) = s (w+2) := by
    simp only [a2,a1,a0,Function.update_of_ne (by omega : w+2≠N+2),Function.update_of_ne (by omega : w+2≠N+1),Function.update_of_ne (by omega : w+2≠N),Function.update_self]
  have dst2 : a2 (N+3) = false := by
    simp only [a2,a1,a0,Function.update_of_ne (by omega : N+3≠N+2),Function.update_of_ne (by omega : N+3≠N+1),Function.update_of_ne (by omega : N+3≠N),Function.update_self]
    exact hs _ (by omega)
  have e2 : (rgCnot (w+2) (N+3)).eval a2=a3 := by simp only [rgCnot,RGate.eval,Nat.reduceEqDiff,if_false,if_true,src2,dst2,Bool.false_xor,Bool.xor_self,a3]
  let a4 := Function.update a3 (N+4) (s (4*w))
  have src3 : a3 (4*w) = s (4*w) := by
    simp only [a3,a2,a1,a0,Function.update_of_ne (by omega : 4*w≠N+3),Function.update_of_ne (by omega : 4*w≠N+2),Function.update_of_ne (by omega : 4*w≠N+1),Function.update_of_ne (by omega : 4*w≠N),Function.update_self]
  have dst3 : a3 (N+4) = false := by
    simp only [a3,a2,a1,a0,Function.update_of_ne (by omega : N+4≠N+3),Function.update_of_ne (by omega : N+4≠N+2),Function.update_of_ne (by omega : N+4≠N+1),Function.update_of_ne (by omega : N+4≠N),Function.update_self]
    exact hs _ (by omega)
  have e3 : (rgCnot (4*w) (N+4)).eval a3=a4 := by simp only [rgCnot,RGate.eval,Nat.reduceEqDiff,if_false,if_true,src3,dst3,Bool.false_xor,Bool.xor_self,a4]
  let a5 := Function.update a4 (4*w) (false)
  have src4 : a4 (N+4) = s (4*w) := by
    simp only [a4,a3,a2,a1,a0,Function.update_of_ne (by omega : N+4≠N+3),Function.update_of_ne (by omega : N+4≠N+2),Function.update_of_ne (by omega : N+4≠N+1),Function.update_of_ne (by omega : N+4≠N),Function.update_self]
  have dst4 : a4 (4*w) = s (4*w) := by
    simp only [a4,a3,a2,a1,a0,Function.update_of_ne (by omega : 4*w≠N+4),Function.update_of_ne (by omega : 4*w≠N+3),Function.update_of_ne (by omega : 4*w≠N+2),Function.update_of_ne (by omega : 4*w≠N+1),Function.update_of_ne (by omega : 4*w≠N),Function.update_self]
  have e4 : (rgCnot (N+4) (4*w)).eval a4=a5 := by simp only [rgCnot,RGate.eval,Nat.reduceEqDiff,if_false,if_true,src4,dst4,Bool.false_xor,Bool.xor_self,a5]
  change (rgCnot (N+4) (4*w)).eval ((rgCnot (4*w) (N+4)).eval ((rgCnot (w+2) (N+3)).eval ((rgCnot (w+1) (N+2)).eval ((rgCnot w (N+1)).eval a0)))) = _
  rw [e0,e1,e2,e3,e4]
  rfl

lemma valid_gather (q : ℕ) (b : Bool) (w N : ℕ) (hw : 4≤ w) (hn : 4*w< N) :
    ∀ g∈gather q b w N, g.Valid (N+5) 0 := by
  intro g hg
  simp only [gather,controlGates,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hg
  split_ifs at hg <;> simp only [List.mem_cons,List.not_mem_nil,or_false,false_or] at hg
  all_goals first | (rcases hg with ((rfl|rfl)|rfl|rfl|rfl|rfl|rfl)) |
    (rcases hg with (rfl|rfl|rfl|rfl|rfl|rfl)) | (rcases hg with (rfl|rfl|rfl|rfl|rfl))
  all_goals simp [RGate.Valid,rgX,rgCnot] <;> omega
lemma gather_count (q : ℕ) (b : Bool) (w N : ℕ) : (gather q b w N).length≤7 := by
  simp only [gather,controlGates,List.length_append];split_ifs <;> simp

end SeedControl
end

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms
open GL2QFT.Circuits.Exceptional.Offers SortToolbox.Engine
namespace SeedControl
abbrev N (D : FieldData) := D.labW+suffixWidth D 0

lemma suffix_room (D : FieldData) : 4*D.labW< N D := by
  change 4*D.labW< D.labW+(D.labW+2)^2;nlinarith
lemma cast_ne_nat {m n : ℕ} (x : Fin m) (y : Fin n) : Fin.castAdd n x≠Fin.natAdd m y := by
  intro h;have e := congrArg Fin.val h;change x.val=m+y.val at e;have := x.isLt;omega

lemma side_update (D : FieldData) (γ : D.Lab) (z : Suffix D 0) :
    sideCode D (γ,((split D) z).1)=Function.update (ambientCode D 0 (γ,z)) (Fin.natAdd D.labW (coinW D)) false := by
  funext i;refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [sideCode,ambientCode,appendCode,Function.update_of_ne (cast_ne_nat j (coinW D))]
  · by_cases h : j=coinW D
    · subst j;simp [sideCode,appendCode,split]
    · have he : Fin.natAdd D.labW j≠Fin.natAdd D.labW (coinW D) := fun e => h (Fin.natAdd_injective _ _ e)
      simp [sideCode,ambientCode,appendCode,split,h,he]

lemma tag_untouched (D : FieldData) (hd : 2< D.q) (z : Suffix D 0) (j : Fin 3) :
    ((split D) z).1.val (tagW D j)=z (tagW D j) := by
  have hw := ParityCircuit.four_le_labW D hd
  have hn : tagW D j≠coinW D := by intro h;have e := congrArg Fin.val h;change j.val=3*D.labW at e;have := j.isLt;omega
  simp [split,hn]

def start (D : FieldData) (γ : D.Lab) (z : Suffix D 0) :=
  extendQ (padTo (N D+5) (ambientCode D 0 (γ,z)))
lemma start_flat (D : FieldData) (γ : D.Lab) (z : Suffix D 0) (i : ℕ) :
    start D γ z i=extendQ (ambientCode D 0 (γ,z)) i := SortToolbox.inf_pad (Nat.le_add_right ..) _ _
lemma start_low (D : FieldData) (γ : D.Lab) (z : Suffix D 0) (i : Fin (N D)) :
    start D γ z i.val=ambientCode D 0 (γ,z) i := by rw [start_flat];simp [extendQ]
lemma start_high (D : FieldData) (γ : D.Lab) (z : Suffix D 0) (i : ℕ) (hi : N D≤ i) :
    start D γ z i=false := by rw [start_flat];simp [extendQ,Nat.not_lt.mpr hi]
lemma start_gamma (D : FieldData) (hd : 2< D.q) (γ : D.Lab) (z : Suffix D 0) :
    start D γ z 1=γ.val.testBit 1 := by
  have hw := ParityCircuit.four_le_labW D hd
  let i : Fin D.labW := ⟨1,by omega⟩
  have he := start_low D γ z (Fin.castAdd (suffixWidth D 0) i)
  simp only [ambientCode,appendCode,Fin.append_left] at he
  exact he
lemma start_suffix (D : FieldData) (γ : D.Lab) (z : Suffix D 0) (j : Fin (suffixWidth D 0)) :
    start D γ z (D.labW+j.val)=z j := by
  simpa [ambientCode,appendCode] using start_low D γ z (Fin.natAdd D.labW j)

lemma result_low (w n : ℕ) (sg : Bool) (s : ℕ → Bool) (i : ℕ) (hi : i< n) :
    resultState w n sg s i=if i=4*w then false else s i := by
  by_cases h : i=4*w
  · simp [resultState,h]
  · simp (disch := omega) [resultState,h,Function.update_of_ne]

def lastFive (s a b c d : Bool) : Qubits 5 := fiveCode (s,a,b,c,fun _ => d)
lemma result_high (w n : ℕ) (hn : 4*w< n) (sg : Bool) (s : ℕ → Bool) (j : Fin 5) :
    resultState w n sg s (n+j.val)=lastFive sg (s w) (s (w+1)) (s (w+2)) (s (4*w)) j := by
  fin_cases j <;> simp (disch := omega) [resultState,lastFive,fiveCode,boolAppCode,Function.update_of_ne,Fin.append] <;> rfl

lemma gather_physical (D : FieldData) (hd : 2< D.q) (γ : D.Lab) (b : Bool) (z : Suffix D 0) :
    restrictQ (N D+5) (evalRaw (gather D.q b D.labW (N D)) (start D γ z))=recode D b (γ,z) := by
  let s := start D γ z
  let n := N D
  let sg := negIndex D (candidate D γ b)
  have hw := ParityCircuit.four_le_labW D hd
  have hn : 4*D.labW< n := suffix_room D
  have hsg : signBits D.q b (s 1)=sg := by rw [show s 1=_ from start_gamma D hd γ z,←sign_bits]
  have hTag (j : Fin 3) : s (D.labW+j.val)=((split D) z).1.val (tagW D j) := by
    rw [tag_untouched D hd];exact start_suffix D γ z (tagW D j)
  have hCoin : s (4*D.labW)=z (coinW D) := by
    convert start_suffix D γ z (coinW D) using 1 <;> congr 1 <;> change 4*D.labW=D.labW+3*D.labW <;> omega
  change restrictQ (n+5) (evalRaw (gather D.q b D.labW n) s)=_
  rw [gather_action _ _ _ _ hw hn _ (start_high D γ z),hsg]
  funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · change resultState D.labW n sg s j.val=Fin.append _ _ (Fin.castAdd 5 j)
    rw [Fin.append_left,result_low _ _ _ _ _ j.isLt]
    change _=sideCode D (γ,((split D) z).1) j
    rw [side_update]
    have he : j=Fin.natAdd D.labW (coinW D) ↔ j.val=4*D.labW := by
      rw [Fin.ext_iff];change (j.val=D.labW+3*D.labW) ↔ _;omega
    by_cases h : j.val=4*D.labW
    · rw [if_pos h,he.mpr h,Function.update_self]
    · simp [h,mt he.mp h,s,start_low]
  · change resultState D.labW n sg s (n+j.val)=Fin.append _ _ (Fin.natAdd n j)
    rw [Fin.append_right,result_high _ _ hn]
    have h0 := hTag 0; have h1 := hTag 1; have h2 := hTag 2
    change s (D.labW+0)=_ at h0;change s (D.labW+1)=_ at h1; change s (D.labW+2)=_ at h2
    rw [Nat.add_zero] at h0;rw [h0,h1,h2,hCoin]
    rfl

end SeedControl
end

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms QAlgorithms.Complexity
open GL2QFT.Circuits.Exceptional.Offers SortToolbox SortToolbox.Engine
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open scoped Matrix
namespace SeedControl

lemma test1 (n : ℕ) : n.testBit 1=decide (n/2%2=1) := by simp [Nat.testBit_eq_decide_div_mod_eq]

lemma ctrlG_pt {α : Type} [Coding α] (b : Bool) {q n : α → ℕ} (hq : Poly q) (hn : Poly n) :
    Poly (fun a => controlGates (q a) b (n a)) := by
  unfold controlGates; simp only [test1,decide_eq_true_eq]
  apply list_append_comp
  · apply Poly.ite_prop <;> fun_prop
  · cases b <;> simp only [Bool.false_eq_true, false_and,and_false,if_false,true_and]
    · exact Automatic.Poly.const []
    · apply Poly.ite_prop
      · simp only [Bool.decide_and];fun_prop
      all_goals fun_prop
lemma gather_pt {α : Type} [Coding α] (b : Bool) {q w n : α → ℕ} (hq : Poly q) (hw : Poly w) (hn : Poly n) :
    Poly (fun a => gather (q a) b (w a) (n a)) := by
  unfold gather;apply list_append_comp (ctrlG_pt b hq hn);fun_prop

def gatherPrinter (b : Bool) (xs : Str) :=
  let w := (Fields.tape xs).length
  let a := ambTape xs
  let gs := compileRawP (a.length+5) (gather (Fields.qRaw xs) b w a.length)
  let cap := a ++ List.replicate 9 false ++ gs.map (fun _ => false)
  encNatCap cap (a.length+5) ++ encRawLayerP cap gs

lemma gatherPrinter_pt (b : Bool) : PolyTimeComputable (gatherPrinter b) := by
  apply Fields.polyTime_of_automatic_str
  have hw := Poly.comp (f := @List.length Bool) Poly.list_length Fields.tape_pt
  have hn := Poly.comp (f := @List.length Bool) Poly.list_length ambTape_pt
  have hn5 : Poly (fun xs => (ambTape xs).length+5) := by fun_prop
  have hg := compileRawP_poly_comp hn5 (gather_pt b Fields.poly_qRaw hw hn)
  have hc := list_append_comp (list_append_comp ambTape_pt (Automatic.Poly.const (List.replicate 9 false)))
    (Poly.list_map (f := fun (_ : Str) (_ : RawInstr) => false) (Automatic.Poly.const false) hg)
  exact list_append_comp (encNatCap_poly_comp hc hn5) (encRawLayerP_poly_comp hc hg)

def gatherCirc (D : FieldData) (b : Bool) := compileRaw (N D+5) (gather D.q b D.labW (N D))
lemma gatherPrinter_correct (D : FieldData) (b : Bool) (k : ℕ) :
    gatherPrinter b (D.encData++encNat k)=encNat (N D+5) ++ encLayer (gatherCirc D b) := by
  let a := ambTape (D.encData++encNat k)
  let gs := (gatherCirc D b).map rawOfInstr
  let cap := a ++ List.replicate 9 false ++ gs.map (fun _ => false)
  have hl : a.length=N D := ambTape_len _ _
  have hc : N D+5+4≤ cap.length := by simp [cap,hl];omega
  have hg : (gatherCirc D b).length≤ cap.length := by simp [cap,gs];omega
  unfold gatherPrinter;dsimp only
  rw [Fields.tape_width,ambTape_len,Fields.qRaw_encData,←compileRawP_eq]
  change encNatCap cap (N D+5) ++ encRawLayerP cap gs=_
  rw [encNatCap_eq _ _ (by omega),encRawLayerP_eq cap hc _ hg]

lemma pad_self {n : ℕ} (x : Qubits n) : padTo n x=x := by funext i;simp [padTo]
lemma gather_U (b : Bool) : UniformlyImplementsOn (fun D => 2< D.q) (fun D => ambientCode D 0)
    (fun D => recode D b) (fun D => (1 : Matrix (Ambient D 0) (Ambient D 0) ℂ)) := by
  refine ⟨fun D _ => N D+5,fun D _ => gatherCirc D b,gatherPrinter b,168,gatherPrinter_pt b,
    fun D _ k => gatherPrinter_correct D b k,?_,?_⟩
  · intro D hd k
    have h := (compileRaw_length_le (N D+5) (gather D.q b D.labW (N D))).trans
      (Nat.mul_le_mul_left 24 (gather_count _ _ _ _))
    exact h.trans ((by decide : 24*7≤168).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  · intro D hd k
    refine ⟨Nat.le_add_right ..,le_rfl,?_⟩
    dsimp only
    have he : (1 : Matrix (Ambient D 0) (Ambient D 0) ℂ)=permMat id := by ext x y;simp [Matrix.one_apply,permMat]
    rw [he]
    apply Linear.implements_of_act_ket_perm _ _ _ _ _ (by positivity)
    rintro ⟨g,z⟩
    rw [gatherCirc,act_compileRaw_ket _ (valid_gather _ _ _ _ (ParityCircuit.four_le_labW D hd) (suffix_room D))]
    congr 1
    change restrictQ _ (evalRaw _ (start D g z))=padTo (N D+5) (recode D b (g,z))
    rw [pad_self,gather_physical D hd]

lemma mux_uniform (U : CoinFamily) (b : Bool)
    (hU : ∀ k n, UniformlyImplementsOn (fun D => 2< D.q) (fun _ => (id : Bit → Bit)) (fun _ => id) (U k n))
    (hu : ∀ (D : FieldData) (_ : 2< D.q) k n, U k n D∈Matrix.unitaryGroup Bit ℂ) :
    Offers.Implements (fun D γ => layer U D γ b) := by
  have h1 := gather_U b
  have h2 := on_packed U b hU
  have h3 := uniformlyImplementsOn_adjoint h1 (fun _ _ => by simp [Matrix.conjTranspose_one];ext x y;simp [Matrix.one_apply])
  have c1 := uniformlyImplementsOn_seq h1 h2 (fun D _ ψ => ExceptionalAmplification.norm_mulVec_le_of_iso _ (by simp) ψ)
  have hc (D : FieldData) (hd : 2< D.q) :
      (subMat (fun γ => layer U D γ b))ᴴ * subMat (fun γ => layer U D γ b)=1 := by
    rw [ExceptionalAmplification.block_star,ExceptionalAmplification.block_mul]
    have h := funext (fun γ => (layer_unitary U D γ b (hu D hd)).1)
    rw [h,ExceptionalAmplification.block_one]
  have c2 := uniformlyImplementsOn_seq c1 h3 (fun D hd ψ => ExceptionalAmplification.norm_mulVec_le_of_iso _ (by simpa using hc D hd) ψ)
  exact uniformlyImplementsOn_eq c2 (fun _ _ => by simp)

end SeedControl
end

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms
open GL2QFT.Circuits.Exceptional.Offers
namespace SeedControl

lemma seed_coin (D : FieldData) (h : Channel D) (t : Bool) : seed D h t (coinW D)=t := by
  have hn : coinW D≠rejectionWire D 0 := by
    intro e;have he := congrArg Fin.val e
    change 3*D.labW=(D.labW+2)^2-1 at he
    have hh : 3*D.labW+1<(D.labW+2)^2 := by nlinarith
    omega
  simp only [seed,if_neg hn];simp [coinW]
lemma set_coin (D : FieldData) (h : Channel D) (t : Bool) :
    Function.update (seed D h false) (coinW D) t=seed D h t := by
  funext i
  by_cases hi : i=coinW D
  · subst i;rw [Function.update_self,seed_coin]
  · have hv : i.val≠3*D.labW := by intro e;exact hi (Fin.ext e)
    simp [Function.update_of_ne hi,seed,hv]
lemma split_seed (D : FieldData) (h : Channel D) (t : Bool) :
    (split D (seed D h t)).1=(split D (seed D h false)).1 ∧ (split D (seed D h t)).2=fun _ => t := by
  refine ⟨Subtype.ext ?_,?_⟩
  · change Function.update (seed D h t) (coinW D) false=_
    rw [←set_coin D h t,Function.update_idem];rfl
  · funext i; exact seed_coin D h t
lemma seed_idx (D : FieldData) (hd : 2< D.q) (h : Channel D) :
    index D ((split D (seed D h false)).1)=kind D h := by
  have hw := ParityCircuit.four_le_labW D hd
  have low (j : Fin 3) : (seed D h false) (tagW D j)=(tag D h).testBit j.val := by
    have hj := j.isLt
    have hen : tagW D j≠rejectionWire D 0 := by
      intro e;have he := congrArg Fin.val e
      change j.val=(D.labW+2)^2-1 at he
      have ht : 3*D.labW< D.labW+(D.labW+2)^2 := by nlinarith
      have hN : 3*D.labW<(D.labW+2)^2 := by nlinarith
      omega
    simp only [seed,if_neg hen];simp [tagW,show j.val≠3*D.labW by omega,show j.val< D.labW by omega]
  simp only [index,tag_untouched D hd,low]
  rcases h with u|b|j|j
  all_goals try cases b
  all_goals apply Fin.ext; norm_num [kind,tag,pick,Nat.testBit_eq_decide_div_mod_eq]

lemma coin_column (U : CoinFamily) (D : FieldData) (hd : 2< D.q) (γ : D.Lab) (b : Bool) (h : Channel D) (z : Suffix D 0) :
    layer U D γ b z (seed D h false)=∑ t : Bool, if seed D h t=z then
      U (kind D h) (negIndex D (candidate D γ b)) D (fun _ => t) (fun _ => false) else 0 := by
  let s := ((split D) (seed D h false)).1
  have er (t : Bool) : (split D) (seed D h t)=(s,fun _ => t) := Prod.ext (split_seed D h t).1 (split_seed D h t).2
  have en (t : Bool) : seed D h t=z ↔ s=((split D) z).1 ∧ (fun _ => t)=((split D) z).2 := by
    rw [←(split D).injective.eq_iff,er]; exact Prod.ext_iff
  have he (r : Bit) : r=(fun _ => r 0) := by funext i;exact congrArg r (Subsingleton.elim i 0)
  simp only [layer,Matrix.submatrix_apply,subMat,Matrix.of_apply,er,en,Fintype.sum_bool]
  change (if ((split D) z).1=s then U (index D s) _ D _ _ else 0)=_
  rw [show index D s=kind D h from seed_idx D hd h,he ((split D z).2)]
  by_cases hs : ((split D z).1)=s
  · cases hv : ((split D z).2) 0 <;> simp [hs] <;> intro hh <;> have he := congrFun hh (0 : Fin 1) <;> contradiction
  · simp [hs,Ne.symm hs]

end SeedControl
end

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open scoped BigOperators
namespace SeedControlledH
lemma embedOp_mul {k n : ℕ} (A B : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp (A * B) w = embedOp A w * embedOp B w := by
  ext y z
  simp only [embedOp, Matrix.of_apply, Matrix.mul_apply]
  by_cases hyz : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos hyz]
    let agree (u : Qubits n) : Prop := ∀ a : Fin n, a ∉ Set.range w → y a = u a
    let mkU (v : Qubits k) : Qubits n := fun a => if h : ∃ i, w i = a then v h.choose else y a
    have hmkU_w : ∀ v i, mkU v (w i) = v i := by
      intro v i
      have hex : ∃ j, w j = w i := ⟨i, rfl⟩
      simp only [mkU, dif_pos hex]
      congr 1
      exact w.injective hex.choose_spec
    have hmkU_off : ∀ v, agree (mkU v) := by
      intro v a ha
      have hneg : ¬ ∃ i, w i = a := by simpa [Set.mem_range] using ha
      simp only [mkU, dif_neg hneg]
    have hmkU_id : ∀ u, agree u → mkU (fun i => u (w i)) = u := by
      intro u hu
      funext a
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
    symm
    refine Finset.sum_nbij' (fun (u : Qubits n) (i : Fin k) => u (w i)) mkU ?_ ?_ ?_ ?_ ?_
    · intro u _; exact Finset.mem_univ _
    · intro v _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmkU_off v⟩
    · intro u hu; exact hmkU_id u (Finset.mem_filter.mp hu).2
    · intro v _; funext i; exact hmkU_w v i
    · intro _ _; rfl
  · rw [if_neg hyz]
    symm
    refine Finset.sum_eq_zero fun u _ => ?_
    split_ifs with h1 h2
    · exfalso; exact hyz fun a ha => (h1 a ha).trans (h2 a ha)
    · simp
    · simp
    · simp

lemma embedOp_conjTranspose {k n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp M.conjTranspose w = (embedOp M w).conjTranspose := by
  ext y z
  simp only [embedOp, Matrix.conjTranspose_apply, Matrix.of_apply]
  split_ifs with h1 h2 h3
  · rfl
  · exfalso; exact h2 fun a ha => (h1 a ha).symm
  · exfalso; exact h1 fun a ha => (h3 a ha).symm
  · simp

lemma embedOp_mem_unitaryGroup {k n : ℕ} {M : Matrix (Qubits k) (Qubits k) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp M w ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hM ⊢
  change embedOp M w * (embedOp M w).conjTranspose = 1
  rw [← embedOp_conjTranspose, ← embedOp_mul]
  change M * M.conjTranspose = 1 at hM
  rw [hM, embedOp_one]

def q1Equiv : Qubits 1 ≃ Bool where
  toFun b := b 0
  invFun b _ := b
  left_inv b := by ext i; fin_cases i; rfl
  right_inv _ := rfl

def q2Equiv : Qubits 2 ≃ Bool × Bool where
  toFun b := (b 0, b 1)
  invFun p := ![p.1, p.2]
  left_inv b := by ext i; fin_cases i <;> rfl
  right_inv p := by cases p; rfl

lemma embedOp1_apply {n : ℕ} (M : Matrix Bool Bool ℂ) (i : Fin n) (z y : Qubits n) :
    embedOp (M.submatrix q1Equiv q1Equiv) (wire1 i) z y =
      if ∀ a : Fin n, a ∉ Set.range (wire1 i) → z a = y a then M (z i) (y i) else 0 := rfl

lemma embedOp2_apply {n : ℕ} (M : Matrix (Bool × Bool) (Bool × Bool) ℂ) (i j : Fin n) (hij : i ≠ j)
    (z y : Qubits n) :
    embedOp (M.submatrix q2Equiv q2Equiv) (wire2 i j hij) z y =
      if ∀ a : Fin n, a ∉ Set.range (wire2 i j hij) → z a = y a then
        M (z i, z j) (y i, y j) else 0 := rfl

lemma submatrix_equiv_mul {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β) (A B : Matrix β β ℂ) :
    A.submatrix e e * B.submatrix e e = (A * B).submatrix e e := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

lemma submatrix_equiv_one {α β : Type} [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    (1 : Matrix β β ℂ).submatrix e e = 1 := by
  ext x y
  simp [Matrix.one_apply, e.apply_eq_iff_eq]

lemma submatrix_equiv_conjTranspose {α β : Type} (e : α ≃ β) (A : Matrix β β ℂ) :
    (A.submatrix e e).conjTranspose = A.conjTranspose.submatrix e e := rfl

lemma hadamard_conjTranspose : hadamard.conjTranspose = hadamard := by
  ext a b; cases a <;> cases b <;> simp [hadamard]

lemma pauliX_conjTranspose : pauliX.conjTranspose = pauliX := by
  ext a b; cases a <;> cases b <;> simp [pauliX]

lemma pauliX_mul_self : pauliX * pauliX = 1 := by
  ext a b; cases a <;> cases b <;> simp [pauliX, Matrix.mul_apply]

lemma phaseS_cube : phaseS * phaseS * phaseS = phaseS.conjTranspose := by
  ext a b; cases a <;> cases b <;> simp [phaseS, Matrix.mul_apply]

lemma phaseS_unitary : phaseS * phaseS.conjTranspose = 1 := by
  ext a b; cases a <;> cases b <;> simp [phaseS, Matrix.mul_apply]

lemma gateT_seven :
    gateT * gateT * gateT * gateT * gateT * gateT * gateT = gateT.conjTranspose := by
  ext a b
  cases a <;> cases b <;> simp [gateT, Matrix.mul_apply]
  rw [← Complex.exp_conj]
  simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat, ← Complex.exp_add]
  have h1 : Complex.I * ↑Real.pi / 4 + Complex.I * ↑Real.pi / 4 + Complex.I * ↑Real.pi / 4 +
      Complex.I * ↑Real.pi / 4 + Complex.I * ↑Real.pi / 4 + Complex.I * ↑Real.pi / 4 +
      Complex.I * ↑Real.pi / 4 =
      -(Complex.I * ↑Real.pi / 4) + (1 : ℤ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast; ring
  rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I]
  simp only [mul_one]
  congr 1; ring

lemma gateT_unitary : gateT * gateT.conjTranspose = 1 := by
  ext a b
  cases a <;> cases b <;> simp [gateT, Matrix.mul_apply]
  rw [← Complex.exp_conj, ← Complex.exp_add]
  convert Complex.exp_zero
  simp [map_div₀, map_mul, map_ofNat]; ring

lemma cnot_conjTranspose : cnot.conjTranspose = cnot := by
  ext p q
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;> simp [cnot]

lemma cnot_mul_self : cnot * cnot = 1 := by
  ext p q
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;>
    simp [cnot, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]

lemma submatrix1_unitary {M : Matrix Bool Bool ℂ} (hM : M * M.conjTranspose = 1) :
    (Gate.ofMatrix1 M).mat * (Gate.ofMatrix1 M).mat.conjTranspose = 1 := by
  change M.submatrix q1Equiv q1Equiv * (M.submatrix q1Equiv q1Equiv).conjTranspose = 1
  rw [submatrix_equiv_conjTranspose, submatrix_equiv_mul, hM, submatrix_equiv_one]

lemma submatrix2_unitary {M : Matrix (Bool × Bool) (Bool × Bool) ℂ} (hM : M * M.conjTranspose = 1) :
    (Gate.ofMatrix2 M).mat * (Gate.ofMatrix2 M).mat.conjTranspose = 1 := by
  change M.submatrix q2Equiv q2Equiv * (M.submatrix q2Equiv q2Equiv).conjTranspose = 1
  rw [submatrix_equiv_conjTranspose, submatrix_equiv_mul, hM, submatrix_equiv_one]

lemma instr_mem_unitaryGroup {n : ℕ} (g : Instr n) :
    embedOp (instrApp g).gate.mat (instrApp g).wires ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  apply embedOp_mem_unitaryGroup
  rw [Matrix.mem_unitaryGroup_iff]
  change (instrApp g).gate.mat * (instrApp g).gate.mat.conjTranspose = 1
  cases g with
  | h i => exact submatrix1_unitary (by rw [hadamard_conjTranspose, hadamard_mul_self])
  | s i => exact submatrix1_unitary phaseS_unitary
  | t i => exact submatrix1_unitary gateT_unitary
  | x i => exact submatrix1_unitary (by rw [pauliX_conjTranspose, pauliX_mul_self])
  | cnot i j hij => exact submatrix2_unitary (by rw [cnot_conjTranspose, cnot_mul_self])

lemma circUnitary_mem_unitaryGroup {n : ℕ} (c : List (Instr n)) :
    circUnitary c ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  induction c with
  | nil =>
    simp only [circUnitary, Circuit.unitary, List.map_nil, List.reverse_nil, List.prod_nil]
    exact one_mem _
  | cons g c ih =>
    simp only [circUnitary, Circuit.unitary, List.map_cons, List.reverse_cons, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one] at ih ⊢
    exact mul_mem ih (instr_mem_unitaryGroup g)

lemma circUnitary_append {n : ℕ} (c₁ c₂ : List (Instr n)) :
    circUnitary (c₁ ++ c₂) = circUnitary c₂ * circUnitary c₁ := by
  simp [circUnitary, Circuit.unitary, List.map_append, List.reverse_append, List.prod_append]

lemma circUnitary_cons {n : ℕ} (g : Instr n) (c : List (Instr n)) :
    circUnitary (g :: c) = circUnitary c * circUnitary [g] := by
  simpa using circUnitary_append [g] c

lemma circUnitary_h {n : ℕ} (i : Fin n) :
    circUnitary [.h i] = embedOp (hadamard.submatrix q1Equiv q1Equiv) (wire1 i) := by
  simp only [circUnitary, Circuit.unitary, instrApp, Gate.ofMatrix1, List.map_cons, List.map_nil,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one]
  rfl

lemma circUnitary_s {n : ℕ} (i : Fin n) :
    circUnitary [.s i] = embedOp (phaseS.submatrix q1Equiv q1Equiv) (wire1 i) := by
  simp only [circUnitary, Circuit.unitary, instrApp, Gate.ofMatrix1, List.map_cons, List.map_nil,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one]
  rfl

lemma circUnitary_t {n : ℕ} (i : Fin n) :
    circUnitary [.t i] = embedOp (gateT.submatrix q1Equiv q1Equiv) (wire1 i) := by
  simp only [circUnitary, Circuit.unitary, instrApp, Gate.ofMatrix1, List.map_cons, List.map_nil,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one]
  rfl

lemma circUnitary_cnot {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    circUnitary [.cnot i j hij] = embedOp (cnot.submatrix q2Equiv q2Equiv) (wire2 i j hij) := by
  simp only [circUnitary, Circuit.unitary, instrApp, Gate.ofMatrix2, List.map_cons, List.map_nil,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one]
  rfl

lemma act_mul {ι : Type} [Fintype ι] (A B : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    act (A * B) v = act A (act B v) := by
  apply WithLp.ofLp_injective
  simp [act, Matrix.mulVec_mulVec]

lemma act_add {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (u v : EuclideanSpace ℂ ι) :
    act A (u + v) = act A u + act A v := by
  apply WithLp.ofLp_injective
  simp [act, Matrix.mulVec_add]

lemma act_smul {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (c : ℂ) (v : EuclideanSpace ℂ ι) :
    act A (c • v) = c • act A v := by
  apply WithLp.ofLp_injective
  simp [act, Matrix.mulVec_smul]

lemma matrix_eq_of_act_ket {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ)
    (h : ∀ y : ι, act A (ket y) = act B (ket y)) : A = B := by
  ext i j
  have h1 := congrFun (congrArg WithLp.ofLp (h j)) i
  simpa [act, ket, Matrix.mulVec, dotProduct, Pi.single_apply] using h1

lemma act_embedOp1_ket {n : ℕ} (M : Matrix Bool Bool ℂ) (i : Fin n) (y : Qubits n) :
    act (embedOp (M.submatrix q1Equiv q1Equiv) (wire1 i)) (ket y) =
      M false (y i) • ket (Function.update y i false) +
      M true (y i) • ket (Function.update y i true) := by
  apply WithLp.ofLp_injective
  funext z
  simp only [act, ket, Matrix.mulVec, dotProduct, WithLp.ofLp_toLp, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  change (∑ x : Qubits n, embedOp (M.submatrix q1Equiv q1Equiv) (wire1 i) z x *
      (if x = y then (1 : ℂ) else 0)) = _
  rw [Finset.sum_eq_single y]
  · simp only [↓reduceIte, mul_one, embedOp1_apply]
    by_cases hzi : ∀ a : Fin n, a ∉ Set.range (wire1 i) → z a = y a
    · rw [if_pos hzi]
      have hz_eq : ∀ b : Bool, z = Function.update y i b ↔ z i = b := by
        intro b
        constructor
        · intro h; rw [h, Function.update_self]
        · intro h
          funext a
          by_cases ha : a = i
          · subst ha; simp [h]
          · rw [Function.update_of_ne ha]
            exact hzi a (fun ⟨_, hk⟩ => ha hk.symm)
      cases hzi0 : z i <;> simp [hz_eq, hzi0]
    · rw [if_neg hzi]
      have hne : ∀ b : Bool, z ≠ Function.update y i b := by
        intro b h
        apply hzi
        intro a ha
        have hai : a ≠ i := fun heq => ha ⟨0, heq.symm⟩
        rw [h, Function.update_of_ne hai]
      simp [hne]
  · intro x _ hx; simp [hx]
  · intro hm; exact absurd (Finset.mem_univ _) hm

lemma act_cnot_ket {n : ℕ} (i j : Fin n) (hij : i ≠ j) (y : Qubits n) :
    act (circUnitary [.cnot i j hij]) (ket y) = ket (Function.update y j (xor (y j) (y i))) := by
  rw [circUnitary_cnot]
  apply WithLp.ofLp_injective
  funext z
  simp only [act, ket, Matrix.mulVec, dotProduct, WithLp.ofLp_toLp, PiLp.single_apply]
  change (∑ x : Qubits n, embedOp (cnot.submatrix q2Equiv q2Equiv) (wire2 i j hij) z x *
      (if x = y then (1 : ℂ) else 0)) =
    if z = Function.update y j (xor (y j) (y i)) then (1 : ℂ) else 0
  rw [Finset.sum_eq_single y]
  · simp only [↓reduceIte, mul_one, embedOp, Matrix.of_apply, Matrix.submatrix_apply,
      q2Equiv, Equiv.coe_fn_mk, Function.comp_apply, cnot]
    have hw0 : (wire2 i j hij) 0 = i := rfl
    have hw1 : (wire2 i j hij) 1 = j := rfl
    rw [hw0, hw1]
    have hiff : ((∀ a : Fin n, a ∉ Set.range (wire2 i j hij) → z a = y a) ∧
        (z i = y i ∧ z j = xor (y j) (y i))) ↔
        z = Function.update y j (xor (y j) (y i)) := by
      constructor
      · rintro ⟨h1, h2, h3⟩
        funext a
        by_cases haj : a = j
        · subst haj; simp [h3]
        · rw [Function.update_of_ne haj]
          by_cases hai : a = i
          · subst hai; exact h2
          · apply h1 a
            rintro ⟨b, hb⟩
            rcases b with ⟨k, hk⟩
            match k with
            | 0 => exact hai hb.symm
            | 1 => exact haj hb.symm
            | n + 2 => omega
      · intro h; subst h
        refine ⟨fun a ha => ?_, ?_, Function.update_self _ _ _⟩
        · have haj : a ≠ j := fun heq => ha ⟨1, heq.symm⟩
          rw [Function.update_of_ne haj]
        · exact Function.update_of_ne hij _ y
    by_cases hz : z = Function.update y j (xor (y j) (y i))
    · obtain ⟨h1, h2, h3⟩ := hiff.mpr hz
      rw [if_pos h1, if_pos ⟨h2, h3⟩, if_pos hz]
    · have hneg : ¬ ((∀ a : Fin n, a ∉ Set.range (wire2 i j hij) → z a = y a) ∧
          (z i = y i ∧ z j = xor (y j) (y i))) := fun h => hz (hiff.mp h)
      rw [if_neg hz]
      split_ifs with h1 h23
      · exact absurd ⟨h1, h23⟩ hneg
      · rfl
      · rfl
  · intro x _ hx; simp [hx]
  · intro hm; exact absurd (Finset.mem_univ _) hm

lemma act_controlled2_ket (M : Matrix Bool Bool ℂ) (y : Qubits 2) :
    act ((controlled M).submatrix q2Equiv q2Equiv) (ket y) =
      if y 0 then M false (y 1) • ket (Function.update y 1 false) +
          M true (y 1) • ket (Function.update y 1 true)
      else ket y := by
  apply WithLp.ofLp_injective; funext z
  simp only [act, ket, Matrix.mulVec, dotProduct, WithLp.ofLp_toLp, Matrix.submatrix_apply,
    controlled, Matrix.of_apply, q2Equiv, Equiv.coe_fn_mk, PiLp.single_apply]
  change (∑ x : Qubits 2, (if z 0 = x 0 then
      (if z 0 then M (z 1) (x 1) else (1 : Matrix Bool Bool ℂ) (z 1) (x 1)) else 0) *
      (if x = y then 1 else 0)) = _
  rw [Finset.sum_eq_single y]
  · simp only [↓reduceIte, mul_one]
    cases hy0 : y 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hz_eq : z = y ↔ z 0 = false ∧ z 1 = y 1 := by
        constructor
        · intro h; subst h; exact ⟨hy0, rfl⟩
        · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> simp [h0, hy0, h1]
      by_cases hz0 : z 0 = false
      · cases hz1 : z 1 <;> cases hy1 : y 1 <;> simp [hz0, hy0, hz1, hy1, hz_eq, Matrix.one_apply]
      · have hne : z ≠ y := fun h => hz0 (by rw [h, hy0])
        simp [hz0, hne]
    · simp only [↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      by_cases hz0 : z 0 = true
      · have hzf : z = Function.update y 1 false ↔ z 1 = false := by
          constructor
          · intro h; rw [h, Function.update_self]
          · intro h; ext i; fin_cases i <;> [simp [hz0, hy0]; simp [h]]
        have hzt : z = Function.update y 1 true ↔ z 1 = true := by
          constructor
          · intro h; rw [h, Function.update_self]
          · intro h; ext i; fin_cases i <;> [simp [hz0, hy0]; simp [h]]
        cases hz1 : z 1 <;> simp [hz0, hz1, hzf, hzt]
      · have hnf : z ≠ Function.update y 1 false := fun h =>
          hz0 (by rw [h, Function.update_of_ne (by decide), hy0])
        have hnt : z ≠ Function.update y 1 true := fun h =>
          hz0 (by rw [h, Function.update_of_ne (by decide), hy0])
        simp [hz0, hnf, hnt]
  · intro x _ hx; simp [hx]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private def sAdjMat : Matrix Bool Bool ℂ := phaseS * phaseS * phaseS

private def chA : Matrix Bool Bool ℂ := phaseS * hadamard * gateT.conjTranspose * hadamard * sAdjMat

lemma chA_conj :
    phaseS * hadamard * gateT * hadamard * sAdjMat = chA.conjTranspose := by
  have hs3 : sAdjMat.conjTranspose = phaseS := by
    unfold sAdjMat
    rw [phaseS_cube, Matrix.conjTranspose_conjTranspose]
  have hss : phaseS.conjTranspose = sAdjMat := phaseS_cube.symm
  unfold chA
  simp only [Matrix.conjTranspose_mul, hs3, hadamard_conjTranspose, Matrix.conjTranspose_conjTranspose,
    hss, Matrix.mul_assoc]

lemma chA_mul_conj : chA * chA.conjTranspose = 1 := by
  have h1 : chA * chA.conjTranspose =
      (phaseS * hadamard * gateT.conjTranspose * hadamard * (phaseS * phaseS * phaseS)) *
      (phaseS * hadamard * gateT * hadamard * (phaseS * phaseS * phaseS)) := by
    rw [← chA_conj]; rfl
  rw [h1]
  have h2 : (phaseS * hadamard * gateT.conjTranspose * hadamard * (phaseS * phaseS * phaseS)) *
      (phaseS * hadamard * gateT * hadamard * (phaseS * phaseS * phaseS)) =
      phaseS * hadamard * gateT.conjTranspose * hadamard *
        ((phaseS * phaseS * phaseS) * phaseS) *
        hadamard * gateT * hadamard * (phaseS * phaseS * phaseS) := by
    simp only [Matrix.mul_assoc]
  rw [h2, phaseS_cube]
  have hs_l : phaseS.conjTranspose * phaseS = 1 := by
    ext a b; cases a <;> cases b <;> simp [phaseS, Matrix.mul_apply]
  have ht_l : gateT.conjTranspose * gateT = 1 := by
    ext a b; cases a <;> cases b <;> simp [gateT, Matrix.mul_apply]
    rw [← Complex.exp_conj, ← Complex.exp_add]
    convert Complex.exp_zero
    simp [map_div₀, map_mul, map_ofNat]; ring
  rw [hs_l, Matrix.mul_one, Matrix.mul_assoc _ hadamard hadamard, hadamard_mul_self, Matrix.mul_one]
  rw [Matrix.mul_assoc _ gateT.conjTranspose gateT, ht_l, Matrix.mul_one]
  rw [Matrix.mul_assoc _ hadamard hadamard, hadamard_mul_self, Matrix.mul_one]
  simpa only [Matrix.mul_assoc] using phaseS_unitary

lemma chA_mul_x_mul_conj : chA * pauliX * chA.conjTranspose = hadamard := by
  have h1 : chA * pauliX * chA.conjTranspose =
      (phaseS * hadamard * gateT.conjTranspose * hadamard * (phaseS * phaseS * phaseS)) *
      pauliX * (phaseS * hadamard * gateT * hadamard * (phaseS * phaseS * phaseS)) := by
    rw [← chA_conj]; rfl
  rw [h1]
  have h2 : (phaseS * hadamard * gateT.conjTranspose * hadamard * (phaseS * phaseS * phaseS)) *
      pauliX * (phaseS * hadamard * gateT * hadamard * (phaseS * phaseS * phaseS)) =
      phaseS * (hadamard * (gateT.conjTranspose * (hadamard * ((phaseS * phaseS * phaseS) * pauliX * phaseS) * hadamard) * gateT) * hadamard) * (phaseS * phaseS * phaseS) := by
    simp only [Matrix.mul_assoc]
  rw [h2]
  have hsxs : (phaseS * phaseS * phaseS) * pauliX * phaseS = -pauliY := by
    ext a b; cases a <;> cases b <;> simp [phaseS, pauliX, pauliY, Matrix.mul_apply]
  have hhyh : hadamard * (-pauliY) * hadamard = pauliY := by
    have h2' : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
    ext a b; cases a <;> cases b <;>
      simp [hadamard, pauliY, Matrix.mul_apply, Fintype.sum_bool] <;>
      field_simp <;> simp [h2'] <;> ring
  have htyt : gateT.conjTranspose * pauliY * gateT =
      Matrix.of fun a b => if a = b then 0 else if a then
        ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + Complex.I) else ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 - Complex.I) := by
    have hexp : Complex.exp (Complex.I * ↑Real.pi / 4) =
        ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
      rw [show Complex.I * ↑Real.pi / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_four, Real.sin_pi_div_four]
    ext a b; cases a <;> cases b <;>
      simp [gateT, pauliY, Matrix.mul_apply, hexp] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  have hh_tyt_h : hadamard * (gateT.conjTranspose * pauliY * gateT) * hadamard =
      Matrix.of fun a b : Bool => match a, b with
        | false, false => ((Real.sqrt 2 : ℂ)⁻¹)
        | false, true => ((Real.sqrt 2 : ℂ)⁻¹) * Complex.I
        | true, false => -((Real.sqrt 2 : ℂ)⁻¹) * Complex.I
        | true, true => -((Real.sqrt 2 : ℂ)⁻¹) := by
    rw [htyt]
    have h2' : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
    ext a b; cases a <;> cases b <;>
      simp [hadamard, Matrix.mul_apply, Fintype.sum_bool] <;>
      field_simp <;> simp [h2'] <;> ring
  rw [hsxs, hhyh, hh_tyt_h]
  ext a b; cases a <;> cases b <;>
    simp [phaseS, hadamard, Matrix.mul_apply, Fintype.sum_bool] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

private lemma circUnitary_cons2 {n : ℕ} (g₁ g₂ : Instr n) (c : List (Instr n)) :
    circUnitary (g₁ :: g₂ :: c) = circUnitary (g₂ :: c) * circUnitary [g₁] :=
  circUnitary_cons _ _

private lemma q1_embed_mul {n : ℕ} (A B : Matrix Bool Bool ℂ) (i : Fin n) :
    embedOp (A.submatrix q1Equiv q1Equiv) (wire1 i) *
      embedOp (B.submatrix q1Equiv q1Equiv) (wire1 i) =
      embedOp ((A * B).submatrix q1Equiv q1Equiv) (wire1 i) := by
  rw [← embedOp_mul, submatrix_equiv_mul]

lemma controlled_h_circ2 :
    circUnitary ([.s 1, .s 1, .s 1, .h 1, .t 1, .h 1, .s 1, .cnot 0 1 (by decide),
        .s 1, .s 1, .s 1, .h 1, .t 1, .t 1, .t 1, .t 1, .t 1, .t 1, .t 1, .h 1, .s 1] : List (Instr 2)) =
      (controlled hadamard).submatrix q2Equiv q2Equiv := by
  have hc1 : circUnitary ([.s 1, .s 1, .s 1, .h 1, .t 1, .h 1, .s 1] : List (Instr 2)) =
      embedOp (chA.conjTranspose.submatrix q1Equiv q1Equiv) (wire1 1) := by
    rw [← chA_conj]
    simp only [circUnitary_cons2, circUnitary_s 1, circUnitary_h 1, circUnitary_t 1,
      q1_embed_mul, Matrix.mul_assoc, sAdjMat]
  have ht7 : circUnitary ([.t 1, .t 1, .t 1, .t 1, .t 1, .t 1, .t 1] : List (Instr 2)) =
      embedOp (gateT.conjTranspose.submatrix q1Equiv q1Equiv) (wire1 1) := by
    simp only [circUnitary_cons2, circUnitary_t 1, q1_embed_mul]
    rw [gateT_seven]
  have hc3 : circUnitary ([.s 1, .s 1, .s 1, .h 1, .t 1, .t 1, .t 1, .t 1, .t 1, .t 1, .t 1, .h 1, .s 1] : List (Instr 2)) =
      embedOp (chA.submatrix q1Equiv q1Equiv) (wire1 1) := by
    have hsp : ([.s 1, .s 1, .s 1, .h 1, .t 1, .t 1, .t 1, .t 1, .t 1, .t 1, .t 1, .h 1, .s 1] : List (Instr 2)) =
        [.s 1, .s 1, .s 1] ++ [.h 1] ++ [.t 1, .t 1, .t 1, .t 1, .t 1, .t 1, .t 1] ++ [.h 1, .s 1] := rfl
    rw [hsp, circUnitary_append, circUnitary_append, circUnitary_append, ht7]
    simp only [circUnitary_cons2, circUnitary_s 1, circUnitary_h 1, q1_embed_mul]
    rw [← sAdjMat]
    simp only [← Matrix.mul_assoc]
    rfl
  have hc2 : circUnitary ([.cnot 0 1 (by decide)] : List (Instr 2)) = cnot.submatrix q2Equiv q2Equiv := by
    rw [circUnitary_cnot]
    ext y z
    rw [embedOp2_apply, if_pos]
    · rfl
    · intro a ha
      rcases a with ⟨k, hk⟩
      match k with
      | 0 => exact absurd ⟨0, rfl⟩ ha
      | 1 => exact absurd ⟨1, Fin.ext rfl⟩ ha
      | n + 2 => omega
  have hfull_sp : ([.s 1, .s 1, .s 1, .h 1, .t 1, .h 1, .s 1, .cnot 0 1 (by decide),
      .s 1, .s 1, .s 1, .h 1, .t 1, .t 1, .t 1, .t 1, .t 1, .t 1, .t 1, .h 1, .s 1] : List (Instr 2)) =
      [.s 1, .s 1, .s 1, .h 1, .t 1, .h 1, .s 1] ++ [.cnot 0 1 (by decide)] ++
      [.s 1, .s 1, .s 1, .h 1, .t 1, .t 1, .t 1, .t 1, .t 1, .t 1, .t 1, .h 1, .s 1] := rfl
  rw [hfull_sp, circUnitary_append, circUnitary_append, hc1, hc2, hc3]
  apply matrix_eq_of_act_ket
  intro y
  rw [act_mul, act_mul, act_controlled2_ket]
  have hlhs_false : y 0 = false →
      act (embedOp (chA.submatrix q1Equiv q1Equiv) (wire1 1))
        (act (cnot.submatrix q2Equiv q2Equiv)
          (act (embedOp (chA.conjTranspose.submatrix q1Equiv q1Equiv) (wire1 1)) (ket y))) =
      ket y := by
    intro hy0
    rw [act_embedOp1_ket, act_add, act_smul, act_smul]
    have hupd0 : ∀ v : Bool, (Function.update y 1 v) 0 = false := fun v => by
      rw [Function.update_of_ne (by decide), hy0]
    have hc_f : act (cnot.submatrix q2Equiv q2Equiv) (ket (Function.update y 1 false)) =
        ket (Function.update y 1 false) := by
      rw [← hc2, act_cnot_ket, hupd0, Bool.xor_false, Function.update_eq_self]
    have hc_t : act (cnot.submatrix q2Equiv q2Equiv) (ket (Function.update y 1 true)) =
        ket (Function.update y 1 true) := by
      rw [← hc2, act_cnot_ket, hupd0, Bool.xor_false, Function.update_eq_self]
    rw [hc_f, hc_t, act_add, act_smul, act_smul, act_embedOp1_ket, act_embedOp1_ket]
    simp only [Function.update_self, Function.update_idem, smul_add, smul_smul]
    have hm := chA_mul_conj
    have hm00 : chA.conjTranspose false (y 1) * chA false false +
        chA.conjTranspose true (y 1) * chA false true = (1 : Matrix Bool Bool ℂ) false (y 1) := by
      simpa [Matrix.mul_apply, Fintype.sum_bool, add_comm, mul_comm] using congrFun (congrFun hm false) (y 1)
    have hm10 : chA.conjTranspose false (y 1) * chA true false +
        chA.conjTranspose true (y 1) * chA true true = (1 : Matrix Bool Bool ℂ) true (y 1) := by
      simpa [Matrix.mul_apply, Fintype.sum_bool, add_comm, mul_comm] using congrFun (congrFun hm true) (y 1)
    have hrearr : ∀ (a1 a2 b1 b2 : ℂ) (v0 v1 : EuclideanSpace ℂ (Qubits 2)),
        (a1 • v0 + b1 • v1) + (a2 • v0 + b2 • v1) = (a1 + a2) • v0 + (b1 + b2) • v1 := by
      intro a1 a2 b1 b2 v0 v1
      rw [add_assoc, add_left_comm (b1 • v1), ← add_assoc, ← add_smul, ← add_smul]
    rw [hrearr, hm00, hm10]
    cases hy1 : y 1
    · simp [Matrix.one_apply, ← hy1, Function.update_eq_self]
    · simp [Matrix.one_apply, ← hy1, Function.update_eq_self]
  have hlhs_true : y 0 = true →
      act (embedOp (chA.submatrix q1Equiv q1Equiv) (wire1 1))
        (act (cnot.submatrix q2Equiv q2Equiv)
          (act (embedOp (chA.conjTranspose.submatrix q1Equiv q1Equiv) (wire1 1)) (ket y))) =
      hadamard false (y 1) • ket (Function.update y 1 false) +
        hadamard true (y 1) • ket (Function.update y 1 true) := by
    intro hy0
    rw [act_embedOp1_ket, act_add, act_smul, act_smul]
    have hupd0 : ∀ v : Bool, (Function.update y 1 v) 0 = true := fun v => by
      rw [Function.update_of_ne (by decide), hy0]
    have hc_f : act (cnot.submatrix q2Equiv q2Equiv) (ket (Function.update y 1 false)) =
        ket (Function.update y 1 true) := by
      rw [← hc2, act_cnot_ket, hupd0]
      simp [Function.update_idem]
    have hc_t : act (cnot.submatrix q2Equiv q2Equiv) (ket (Function.update y 1 true)) =
        ket (Function.update y 1 false) := by
      rw [← hc2, act_cnot_ket, hupd0]
      simp [Function.update_idem]
    rw [hc_f, hc_t, act_add, act_smul, act_smul, act_embedOp1_ket, act_embedOp1_ket]
    simp only [Function.update_self, Function.update_idem, smul_add, smul_smul]
    have hm := chA_mul_x_mul_conj
    have hm0 : (chA * pauliX * chA.conjTranspose) false (y 1) = hadamard false (y 1) :=
      congrFun (congrFun hm false) (y 1)
    have hm1 : (chA * pauliX * chA.conjTranspose) true (y 1) = hadamard true (y 1) :=
      congrFun (congrFun hm true) (y 1)
    simp only [Matrix.mul_apply, Fintype.sum_bool, pauliX, Matrix.of_apply,
      ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] at hm0 hm1
    have hrearr : ∀ (a1 a2 b1 b2 : ℂ) (v0 v1 : EuclideanSpace ℂ (Qubits 2)),
        (a1 • v0 + b1 • v1) + (a2 • v0 + b2 • v1) = (a1 + a2) • v0 + (b1 + b2) • v1 := by
      intro a1 a2 b1 b2 v0 v1
      rw [add_assoc, add_left_comm (b1 • v1), ← add_assoc, ← add_smul, ← add_smul]
    rw [hrearr]
    have hm0' : chA.conjTranspose false (y 1) * chA false true +
        chA.conjTranspose true (y 1) * chA false false = hadamard false (y 1) := by
      rw [mul_comm (chA.conjTranspose false (y 1)), mul_comm (chA.conjTranspose true (y 1)), add_comm]
      exact hm0
    have hm1' : chA.conjTranspose false (y 1) * chA true true +
        chA.conjTranspose true (y 1) * chA true false = hadamard true (y 1) := by
      rw [mul_comm (chA.conjTranspose false (y 1)), mul_comm (chA.conjTranspose true (y 1)), add_comm]
      exact hm1
    rw [hm0', hm1']
  cases hy0 : y 0
  · simp [hy0, hlhs_false hy0]
  · simp [hy0, hlhs_true hy0]
end SeedControlledH
end

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open SortToolbox.Engine
namespace SeedGate

def ch2 : List (Instr 2) :=
  [.s 1,.s 1,.s 1,.h 1,.t 1,.h 1,.s 1,.cnot 0 1 (by decide),
    .s 1,.s 1,.s 1,.h 1,.t 1,.t 1,.t 1,.t 1,.t 1,.t 1,.t 1,.h 1,.s 1]
def ch {n : ℕ} (i j : Fin n) (h : i≠j) := mapCirc (wire2 i j h) ch2
lemma outside1 {n : ℕ} (j k : Fin n) : k∉Set.range (wire1 j) ↔ k≠j := by
  constructor
  · intro h he; apply h;exact ⟨0,he.symm⟩
  · intro h ⟨a,ha⟩;fin_cases a;exact h ha.symm
lemma outside2 {n : ℕ} (i j k : Fin n) (h : i≠j) : k∉Set.range (wire2 i j h) ↔ k≠i ∧ k≠j := by
  constructor
  · intro hn;exact ⟨fun he => hn ⟨0,he.symm⟩,fun he => hn ⟨1,he.symm⟩⟩
  · rintro ⟨hi,hj⟩ ⟨a,ha⟩;fin_cases a;exact hi ha.symm;exact hj ha.symm

lemma col {n : ℕ} (i j : Fin n) (hij : i≠j) (z y : Qubits n) :
    circUnitary (ch i j hij) z y=if y i then circUnitary [.h j] z y else (1 : Matrix (Qubits n) (Qubits n) ℂ) z y := by
  let A := ∀ k : Fin n,k≠i ∧ k≠j → z k=y k
  let B := ∀ k : Fin n,k≠j → z k=y k
  have hb : B ↔ A ∧ z i=y i := by
    constructor
    · intro h;exact ⟨fun k h' => h k h'.2,h i hij⟩
    · rintro ⟨h,e⟩ k hk;by_cases hi : k=i; simpa only [hi] using e;exact h k ⟨hi,hk⟩
  have hy : z=y ↔ A ∧ z i=y i ∧ z j=y j := by
    constructor
    · rintro rfl;exact ⟨fun _ _ => rfl,rfl,rfl⟩
    · rintro ⟨h,hi,hj⟩;funext k;by_cases hk : k=j
      · simpa only [hk] using hj
      · exact (hb.mpr ⟨h,hi⟩) k hk
  rw [ch,circUnitary_mapCirc,show circUnitary ch2=_ from SeedControlledH.controlled_h_circ2,
    SeedControlledH.embedOp2_apply,SeedControlledH.circUnitary_h,SeedControlledH.embedOp1_apply]
  simp only [outside1,outside2,controlled,Matrix.of_apply,Matrix.one_apply]
  change (if A then if z i=y i then if z i then hadamard (z j) (y j) else if z j=y j then 1 else 0 else 0 else 0)=
    if y i then if B then hadamard (z j) (y j) else 0 else if z=y then 1 else 0
  simp only [hb,hy]
  by_cases ha : A <;> cases hx : z i <;> cases hy : y i <;> simp [ha]

lemma act_ch {n : ℕ} (i j : Fin n) (h : i≠j) (y : Qubits n) :
    act (circUnitary (ch i j h)) (ket y)=if y i then act (circUnitary [.h j]) (ket y) else ket y := by
  rw [act_ket];simp_rw [col];cases hy : y i
  · simp [Matrix.one_apply]
  · simp only [if_true];exact (act_ket _ y).symm

end SeedGate
end

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms QAlgorithms.Complexity
open GL2QFT.Circuits.Exceptional.Offers SortToolbox.Engine
namespace SeedPrefix

def vec (D : FieldData) (tag rank : ℕ) : Suffix D 0 := fun i =>
  if i=rejectionWire D 0 then true else if i.val< D.labW then tag.testBit i.val else rank.testBit (i.val-D.labW)
def flag (D : FieldData) := rejectionWire D 0
lemma space (D : FieldData) : 3*D.labW+1 < (flag D).val := by
  change 3*D.labW+1<(D.labW+2)^2-1
  have h : 3*D.labW+2 < (D.labW+2)^2 := by nlinarith
  omega
lemma read_tag (D : FieldData) (t k : ℕ) (i : Fin (suffixWidth D 0)) (hi : i.val< D.labW) :
    vec D t k i=t.testBit i.val := by
  have hf := space D
  have hn : i≠rejectionWire D 0 := by intro h;change i=flag D at h; rw [h] at hi;omega
  simp [vec,hn,hi]
lemma read_rank (D : FieldData) (t k : ℕ) (i : Fin (suffixWidth D 0)) (h1 : D.labW≤ i.val) (h2 : i.val<(flag D).val) :
    vec D t k i=k.testBit (i.val-D.labW) := by
  have hn : i≠rejectionWire D 0 := by intro he;change i=flag D at he;rw [he] at h2;omega
  simp [vec,hn,Nat.not_lt.mpr h1]
lemma set_flag (D : FieldData) :
    Function.update (fun _ : Fin (suffixWidth D 0) => false) (flag D) true=vec D 0 0 := by
  funext i;by_cases he : i=flag D
  · subst i;simp [vec,flag]
  · change i≠rejectionWire D 0 at he;simp [vec,flag,he]

lemma change_tag (D : FieldData) (t k : ℕ) (i : Fin (suffixWidth D 0)) (hi : i.val< D.labW) (b : Bool) :
    Function.update (vec D t k) i (vec D t k i ^^ b)=vec D (if b then t ^^^ 2^i.val else t) k := by
  cases b
  · simp
  · simp only [Bool.xor_true,if_true]
    funext j
    by_cases e : j=i
    · subst j;rw [Function.update_self,read_tag D _ _ _ hi,read_tag D _ _ _ hi]
      simp
    · have hn := (Fin.val_ne_of_ne e).symm
      rw [Function.update_of_ne e]
      unfold vec;simp [Nat.testBit_two_pow,hn]
lemma change_rank (D : FieldData) (t k : ℕ) (i : Fin (suffixWidth D 0)) (j : ℕ)
    (h1 : i.val=D.labW+j) (h2 : i.val<(flag D).val) (b : Bool) :
    Function.update (vec D t k) i (vec D t k i ^^ b)=vec D t (if b then k ^^^ 2^j else k) := by
  cases b
  · simp
  · simp only [Bool.xor_true,if_true]
    funext x
    by_cases e : x=i
    · subst x;rw [Function.update_self,read_rank D _ _ _ (by omega) h2,read_rank D _ _ _ (by omega) h2]
      simp [h1]
    · have hv := Fin.val_ne_of_ne e
      rw [Function.update_of_ne e];unfold vec
      by_cases h : x.val< D.labW
      · simp [h]
      · have hh : j≠x.val-D.labW := by omega
        simp [h,Nat.testBit_two_pow,hh]
def scale : ℂ := ((Real.sqrt 2:ℝ):ℂ)⁻¹
lemma Hfresh {n : ℕ} (i : Fin n) (z : Qubits n) (hz : z i=false) :
    act (circUnitary [.h i]) (ket z)=scale • (ket z+ket (Function.update z i (z i ^^ true))) := by
  rw [act_h_ket];simp only [hz,Bool.false_eq_true,if_false,one_smul,Bool.false_xor]
  rw [show Function.update z i false=z from (congrArg (Function.update z i) hz.symm).trans (Function.update_eq_self ..)]
  rfl
lemma tagX (D : FieldData) (t k : ℕ) (i : Fin (suffixWidth D 0)) (hi : i.val< D.labW) :
    act (circUnitary [.x i]) (ket (vec D t k))=ket (vec D (t ^^^ 2^i.val) k) := by
  simpa using (act_x_ket i (vec D t k)).trans (congrArg ket (by simpa using change_tag D t k i hi true))
lemma tagC (D : FieldData) (t k : ℕ) (i j : Fin (suffixWidth D 0)) (hij : i≠j) (hi : i.val< D.labW) (hj : j.val< D.labW) :
    act (circUnitary [.cnot i j hij]) (ket (vec D t k))=ket (vec D (if t.testBit i.val then t ^^^ 2^j.val else t) k) := by
  rw [act_cnot_ket,read_tag D t k i hi,change_tag D t k j hj]
lemma tagCC (D : FieldData) (t k : ℕ) (i j r : Fin (suffixWidth D 0)) (hij : i≠j) (hir : i≠r) (hjr : j≠r)
    (hi : i.val< D.labW) (hj : j.val< D.labW) (hr : r.val< D.labW) :
    act (circUnitary (mapCirc (wire3 i j r hij hir hjr) ccx3)) (ket (vec D t k))=
      ket (vec D (if t.testBit i.val && t.testBit j.val then t ^^^ 2^r.val else t) k) := by
  rw [act_ccx_wire3_ket,read_tag D t k i hi,read_tag D t k j hj,change_tag D t k r hr]
lemma tagH (D : FieldData) (t k : ℕ) (i : Fin (suffixWidth D 0)) (hi : i.val< D.labW) (hz : t.testBit i.val=false) :
    act (circUnitary [.h i]) (ket (vec D t k))=scale • (ket (vec D t k)+ket (vec D (t ^^^ 2^i.val) k)) := by
  rw [Hfresh _ _ ((read_tag D t k i hi).trans hz),change_tag D t k i hi];rfl

end SeedPrefix
end

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 750000
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms QAlgorithms.Complexity
open GL2QFT.Circuits.Exceptional.Offers SortToolbox.Engine
namespace SeedPrefix

def basePins (D : FieldData) : Fin 4 ↪ Fin (suffixWidth D 0) where
  toFun j := ⟨j.val,by
    have hj := j.isLt
    change j.val<(D.labW+2)^2
    exact hj.trans_le (by nlinarith [Nat.pow_le_pow_left (by omega : 2≤D.labW+2) 2])⟩
  inj' _ _ h := Fin.ext (congrArg (fun i : Fin (suffixWidth D 0) => i.val) h)

def mark {n : ℕ} (p : Fin 4 ↪ Fin n) : List (Instr n) :=
  [.x (p 1)] ++ mapCirc (wire3 (p 0) (p 1) (p 3) (p.injective.ne (by decide)) (p.injective.ne (by decide))
    (p.injective.ne (by decide))) ccx3 ++ [.x (p 1)]

def finishTag {n : ℕ} (p : Fin 4 ↪ Fin n) :=
  mark p ++ SeedGate.ch (p 3) (p 2) (p.injective.ne (by decide)) ++ mark p ++
    [.cnot (p 2) (p 0) (p.injective.ne (by decide))]
def tagBlock {n : ℕ} (p : Fin 4 ↪ Fin n) : List (Instr n) := [.h (p 0)] ++ [.h (p 1)] ++ finishTag p

lemma pin_lt (D : FieldData) (hd : 2< D.q) (j : Fin 4) : (basePins D j).val< D.labW :=
  j.isLt.trans_le (ParityCircuit.four_le_labW D hd)
@[simp] lemma pin_val (D : FieldData) (j : Fin 4) : (basePins D j).val=j.val := rfl

def markT (t : ℕ) :=
  let v := t ^^^ 2
  (if v.testBit 0 && v.testBit 1 then v ^^^ 8 else v) ^^^ 2
lemma doMark (D : FieldData) (hd : 2< D.q) (t k : ℕ) :
    act (circUnitary (mark (basePins D))) (ket (vec D t k))=ket (vec D (markT t) k) := by
  simp only [mark,circUnitary_append,act_mul,tagX D _ _ _ (pin_lt D hd _),
    tagCC D _ _ _ _ _ _ _ _ (pin_lt D hd _) (pin_lt D hd _) (pin_lt D hd _),pin_val]
  rfl

def K (D : FieldData) (t : ℕ) := ket (vec D t 0)
def flipLow (t : ℕ) := if t.testBit 2 then t ^^^ 1 else t
lemma doC (D : FieldData) (hd : 2<D.q) (t : ℕ) : act (circUnitary
    [.cnot (basePins D 2) (basePins D 0) ((basePins D).injective.ne (by decide))]) (K D t)=K D (flipLow t) := by
  exact tagC D _ _ _ _ _ (pin_lt D hd _) (pin_lt D hd _)
lemma doCH (D : FieldData) (hd : 2<D.q) (t : ℕ) (hz : t.testBit 2=false) :
    act (circUnitary (SeedGate.ch (basePins D 3) (basePins D 2) ((basePins D).injective.ne (by decide)))) (K D t)=
      if t.testBit 3 then scale • (K D t+K D (t ^^^ 4)) else K D t := by
  unfold K
  rw [SeedGate.act_ch,read_tag D _ _ _ (pin_lt D hd _),pin_val]
  change (if t.testBit 3 then _ else _)=_
  split_ifs
  · exact tagH D _ _ _ (pin_lt D hd _) hz
  · rfl

lemma markK (D : FieldData) (hd : 2<D.q) (t : ℕ) : act (circUnitary (mark (basePins D))) (K D t)=K D (markT t) :=
  doMark D hd t 0
lemma finish_single (D : FieldData) (hd : 2<D.q) (t : ℕ) (ht : t=0 ∨ t=2 ∨ t=3) :
    act (circUnitary (finishTag (basePins D))) (K D t)=K D t := by
  have hm : markT t=t := by rcases ht with rfl|rfl|rfl <;> decide
  have hz : t.testBit 2=false := by rcases ht with rfl|rfl|rfl <;> decide
  have hz' : t.testBit 3=false := by rcases ht with rfl|rfl|rfl <;> decide
  have hc : flipLow t=t := by rcases ht with rfl|rfl|rfl <;> decide
  simp only [finishTag,circUnitary_append,act_mul,markK D hd,hm,doCH D hd t hz,hz',Bool.false_eq_true,if_false,doC D hd,hc]

lemma finish_split (D : FieldData) (hd : 2<D.q) :
    act (circUnitary (finishTag (basePins D))) (K D 1)=scale • (K D 1+K D 4) := by
  simp only [finishTag,circUnitary_append,act_mul,markK D hd,show markT 1=9 by decide,
    doCH D hd 9 (by decide),show (9:ℕ).testBit 3=true by decide,if_true,show (9:ℕ) ^^^ 4=13 by decide,
    act_smul,act_add,show markT 9=1 by decide,show markT 13=5 by decide,doC D hd,
    show flipLow 1=1 by decide,show flipLow 5=4 by decide]

lemma tag_column (D : FieldData) (hd : 2< D.q) :
    act (circUnitary (tagBlock (basePins D))) (K D 0)=
      scale • (scale • (K D 0+K D 2) + scale • (scale • (K D 1+K D 4)+K D 3)) := by
  simp only [tagBlock,circUnitary_append,act_mul]
  unfold K
  rw [tagH D _ _ _ (pin_lt D hd _) (by simp only [pin_val];decide)]
  simp only [act_smul,act_add,pin_val]
  rw [tagH D _ _ _ (pin_lt D hd _) (by simp only [pin_val];decide),tagH D _ _ _ (pin_lt D hd _) (by simp only [pin_val];decide)]
  simp only [act_smul,act_add,pin_val]
  change scale • (scale • (act _ (K D 0)+act _ (K D 2)) + scale • (act _ (K D 1)+act _ (K D 3)))=_
  rw [finish_single D hd 0 (by decide),finish_single D hd 2 (by decide),finish_split D hd,finish_single D hd 3 (by decide)]
  rfl

end SeedPrefix
end

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms QAlgorithms.Complexity
open GL2QFT.Circuits.Exceptional.Offers SortToolbox.Engine
namespace SeedPrefix

def rankCH (D : FieldData) (j : ℕ) : List (Instr (suffixWidth D 0)) :=
  if h : D.labW+j< suffixWidth D 0 ∧ 1≠D.labW+j then
    SeedGate.ch (basePins D 1) ⟨D.labW+j,h.1⟩ (fun e => h.2 (congrArg Fin.val e))
  else []
def rankWalk (D : FieldData) (r : ℕ) := (List.range r).flatMap (rankCH D)
lemma room (D : FieldData) (hd : 2< D.q) (j : ℕ) (hj : j< D.labW) :
    D.labW+j< suffixWidth D 0 ∧ 1≠D.labW+j ∧ D.labW+j<(flag D).val := by
  have h0 := space D;have h1 := (flag D).isLt;have hw := ParityCircuit.four_le_labW D hd;omega
lemma count_le_w (D : FieldData) (hd : 2< D.q) : rankBits D≤ D.labW := by
  have h := (OfferBounds.count_bounds D hd).2.1
  have hq := ParityCircuit.q_sq_le_two_pow_labW D
  have hsmall : D.q≤ D.q^2 := Nat.le_self_pow (by decide) _
  apply Nat.le_of_not_gt
  intro hb
  have he := Nat.pow_lt_pow_right (by decide : 1<2) hb
  change 2^(rankBits D)≤ D.q-2 at h;omega

lemma xor_high (j k : ℕ) (hk : k<2^j) : k ^^^ 2^j=2^j+k := by
  have e := Nat.mod_add_div (k ^^^ 2^j) (2^j)
  have hp : 0<2^j := by positivity
  rw [Nat.xor_div_two_pow,Nat.xor_mod_two_pow,Nat.div_eq_of_lt hk,Nat.mod_eq_of_lt hk,Nat.div_self hp,
    Nat.mod_self,Nat.xor_zero,Nat.zero_xor,Nat.mul_one] at e
  omega

lemma rank_one (D : FieldData) (hd : 2< D.q) (j : ℕ) (hj : j< D.labW) (t k : ℕ) (hk : k<2^j) :
    act (circUnitary (rankCH D j)) (ket (vec D t k))=
      if t.testBit 1 then scale • (ket (vec D t k)+ket (vec D t (2^j+k))) else ket (vec D t k) := by
  have hr := room D hd j hj
  let p : Fin (suffixWidth D 0) := ⟨D.labW+j,hr.1⟩
  unfold rankCH;rw [dif_pos ⟨hr.1,hr.2.1⟩,SeedGate.act_ch,read_tag D _ _ _ (pin_lt D hd _),pin_val]
  change (if t.testBit 1 then act (circUnitary [.h p]) _ else _)=_
  by_cases h : t.testBit 1
  · rw [if_pos h,if_pos h]
    have hz : vec D t k p=false := by
      rw [read_rank D _ _ _ (by change D.labW≤ D.labW+j;omega) hr.2.2];simp [p,Nat.testBit_lt_two_pow hk]
    rw [Hfresh p _ hz,change_rank D t k p j rfl hr.2.2,if_pos rfl,xor_high j k hk]
  · simp [h]

def rankSum (D : FieldData) (t r : ℕ) := ∑ k : Fin (2^r), ket (vec D t k.val)
lemma sum_succ (D : FieldData) (t r : ℕ) :
    (∑ k : Fin (2^r), (ket (vec D t k.val)+ket (vec D t (2^r+k.val))))=rankSum D t (r+1) := by
  rw [Finset.sum_add_distrib]
  unfold rankSum
  have he : 2^(r+1)=2^r+2^r := by rw [pow_succ];omega
  rw [he,Fin.sum_univ_add]
  rfl

lemma rank_silent (D : FieldData) (hd : 2< D.q) (t r : ℕ) (ht : t.testBit 1=false) (hr : r≤ D.labW) :
    act (circUnitary (rankWalk D r)) (K D t)=K D t := by
  induction r with
  | zero => simp [rankWalk,circUnitary_nil,act]
  | succ r ih =>
    have he : rankWalk D (r+1)=rankWalk D r ++ rankCH D r := by simp [rankWalk,List.range_succ]
    rw [he,circUnitary_append,act_mul,ih (by omega)]
    simpa only [K,ht,Bool.false_eq_true,if_false] using rank_one D hd r (by omega) t 0 (by positivity)

lemma rank_active (D : FieldData) (hd : 2< D.q) (t r : ℕ) (ht : t.testBit 1=true) (hr : r≤ D.labW) :
    act (circUnitary (rankWalk D r)) (K D t)=scale^r • rankSum D t r := by
  induction r with
  | zero =>
    simp [rankWalk,circUnitary_nil,act,rankSum,K,Fin.sum_univ_one]
  | succ r ih =>
    have he : rankWalk D (r+1)=rankWalk D r ++ rankCH D r := by simp [rankWalk,List.range_succ]
    rw [he,circUnitary_append,act_mul,ih (by omega),act_smul]
    change scale^r • act _ (∑ k : Fin (2^r), ket (vec D t k.val))=_
    rw [act_sum]
    simp only [rank_one D hd r (by omega) t _ (Fin.isLt _),ht,if_true,←Finset.smul_sum,sum_succ,
      smul_smul,pow_succ]

end SeedPrefix
end

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms QAlgorithms.Complexity
open GL2QFT.Circuits.Exceptional.Offers SortToolbox.Engine
namespace SeedPrefix

def circuit (D : FieldData) : List (Instr (suffixWidth D 0)) :=
  [.x (flag D)] ++ tagBlock (basePins D) ++ rankWalk D (rankBits D)

lemma seed_vec (D : FieldData) (hd : 2< D.q) (j : Channel D) :
    seed D j false=vec D (tag D j) (idx D j) := by
  have h := OfferInjective.idx_lt_word D hd j
  have hw := ParityCircuit.four_le_labW D hd
  have high (p : ℕ) (hp : D.labW≤ p) : (idx D j).testBit p=false :=
    Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by decide) hp))
  funext i
  by_cases he : i=rejectionWire D 0
  · simp [seed,vec,he]
  by_cases ht : i.val< D.labW
  · simp [seed,vec,he,ht,show i.val≠3*D.labW by omega]
  by_cases hr : i.val<2*D.labW
  · simp [seed,vec,he,ht,hr,show i.val≠3*D.labW by omega]
  · simp [seed,vec,he,ht,hr,high (i.val-D.labW) (by omega)]

lemma square_scale : scale * scale = (1/2 : ℂ) := by
  have hs : ((Real.sqrt 2:ℝ):ℂ)^2=2 := by
    rw [←Complex.ofReal_pow,Real.sq_sqrt (by norm_num)];rfl
  unfold scale;rw [←mul_inv,←pow_two,hs];ring

lemma count_scale (D : FieldData) :
    scale^(rankBits D)=((Real.sqrt (rankCount D:ℝ):ℝ):ℂ)⁻¹ := by
  have hp (r : ℕ) : (Real.sqrt 2)^r=Real.sqrt ((2:ℝ)^r) := by
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ,pow_succ,Real.sqrt_mul (by positivity),ih]
  unfold scale rankCount
  rw [inv_pow,←Complex.ofReal_pow,hp];norm_cast

lemma vector_column (D : FieldData) (hd : 2< D.q) :
    act (circUnitary (circuit D)) (ket (fun _ => false))=
      ∑ j : Channel D, ((prefixWeight D j:ℝ):ℂ) • ket (seed D j false) := by
  let r := rankBits D
  have hr : r≤ D.labW := count_le_w D hd
  simp only [circuit,circUnitary_append,act_mul,act_x_ket,Bool.not_false,set_flag]
  change act (circUnitary (rankWalk D r)) (act (circUnitary (tagBlock (basePins D))) (K D 0))=_
  rw [tag_column D hd]
  simp only [act_smul,act_add,rank_silent D hd 0 r (by decide) hr,rank_silent D hd 1 r (by decide) hr,
    rank_silent D hd 4 r (by decide) hr,rank_active D hd 2 r (by decide) hr,rank_active D hd 3 r (by decide) hr]
  simp only [Fintype.sum_sum_type,Fintype.sum_unique,Fintype.sum_bool,seed_vec D hd,prefixWeight,tag,idx,
    if_true,Bool.false_eq_true,if_false,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,←Finset.smul_sum]
  change scale • (scale • (K D 0+scale^r • rankSum D 2 r)+scale • (scale • (K D 1+K D 4)+scale^r • rankSum D 3 r)) =
    (1/2:ℂ) • K D 0+(((1/2:ℂ)/((Real.sqrt 2:ℝ):ℂ)) • (K D 4+K D 1)+
    ((1/2:ℂ)/((Real.sqrt (rankCount D:ℝ):ℝ):ℂ)) • (rankSum D 2 r+rankSum D 3 r))
  have hc : scale^r=((Real.sqrt (rankCount D:ℝ):ℝ):ℂ)⁻¹ := count_scale D
  simp only [smul_add,smul_smul,←mul_assoc,square_scale,hc,div_eq_mul_inv]
  unfold scale
  module

lemma column (D : FieldData) (hd : 2< D.q) (z : Suffix D 0) :
    circUnitary (circuit D) z (fun _ => false)=∑ h : Channel D, if seed D h false=z then (prefixWeight D h:ℂ) else 0 := by
  have he := congrArg (fun v : EuclideanSpace ℂ (Suffix D 0) => v.ofLp z) (vector_column D hd)
  simp only [act,WithLp.ofLp_toLp,Matrix.mulVec,dotProduct,ket_apply,SortToolbox.Linear.ofLp_sum,Finset.sum_apply] at he
  simpa [ket_apply,PiLp.smul_apply,eq_comm] using he

end SeedPrefix
end

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms QAlgorithms.Complexity
open GL2QFT.Circuits.Exceptional.Offers SortToolbox SortToolbox.Engine
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
namespace SeedPrefix

def chRaw (i j : ℕ) : List RawInstr :=
  [(1,j,0),(1,j,0),(1,j,0),(0,j,0),(2,j,0),(0,j,0),(1,j,0),(4,i,j),
    (1,j,0),(1,j,0),(1,j,0),(0,j,0),(2,j,0),(2,j,0),(2,j,0),(2,j,0),(2,j,0),(2,j,0),(2,j,0),(0,j,0),(1,j,0)]
lemma chRaw_eq {n : ℕ} (i j : Fin n) (h : i≠j) : (SeedGate.ch i j h).map rawOfInstr=chRaw i.val j.val := by rfl
def tagsRaw := (tagBlock (Function.Embedding.refl (Fin 4))).map rawOfInstr
lemma tags_raw (D : FieldData) : (tagBlock (basePins D)).map rawOfInstr=tagsRaw := by rfl

def rankTape (q : ℕ) := (q-2).bits.tail
lemma rankTape_length (D : FieldData) (hd : 2< D.q) : (rankTape D.q).length=rankBits D := by
  let m := D.q-2
  have hm : m≠0 := by dsimp [m];omega
  have h0 := Nat.pow_log_le_self 2 hm
  have h1 := Nat.lt_pow_succ_log_self (by decide : 1<2) m
  have hle := Fields.natBits_length_le_iff.mpr h1
  have hge : Nat.log 2 m< m.bits.length := by
    by_contra h;have h2 := Fields.natBits_length_le_iff.mp (show m.bits.length≤ Nat.log 2 m by omega);omega
  simp only [rankTape,List.length_tail,rankBits,Nat.log2_eq_log_two];change m.bits.length-1=Nat.log 2 m;omega

def raw (w n : ℕ) (l : List Bool) : List RawInstr :=
  [(3,n-1,0)] ++ tagsRaw ++ (List.range l.length).flatMap (fun j => chRaw 1 (w+j))
lemma raw_eq (D : FieldData) (hd : 2< D.q) :
    raw D.labW (suffixWidth D 0) (rankTape D.q)=(circuit D).map rawOfInstr := by
  simp only [raw,rankTape_length D hd,circuit,List.map_append,tags_raw,rankWalk,List.map_flatMap]
  congr 1
  apply List.flatMap_congr;intro i hi
  have he : i< D.labW := (List.mem_range.mp hi).trans_le (count_le_w D hd)
  have hh := room D hd i he
  have ok : D.labW+i<suffixWidth D 0 ∧ 1≠D.labW+i := ⟨hh.1,hh.2.1⟩
  simp only [Function.comp_apply,rankCH,dif_pos ok,chRaw_eq,pin_val];rfl

lemma raw_len (w n : ℕ) (l : List Bool) : (raw w n l).length≤200+21*l.length := by
  have hc : tagsRaw.length≤199 := by decide
  have he : ((List.range l.length).flatMap (fun j => chRaw 1 (w+j))).length=21*l.length := by
    generalize l.length=k
    induction k with
    | zero => simp
    | succ k ih => rw [List.range_succ,List.flatMap_append,List.length_append,ih];simp [chRaw];omega
  simp only [raw,List.length_append,List.length_cons,List.length_nil,he];omega

lemma rankTape_pt {α : Type} [Coding α] {q : α → ℕ} (hq : Poly q) : Poly (fun x => rankTape (q x)) := by
  have h : Poly Nat.bits := ⟨PolyProgram.natAsList⟩
  unfold rankTape
  exact list_tail_comp (Poly.comp h (by fun_prop))
lemma raw_pt {α : Type} [Coding α] {w n : α → ℕ} {l : α → List Bool} (hw : Poly w) (hn : Poly n) (hl : Poly l) :
    Poly (fun a => raw (w a) (n a) (l a)) := by
  have hc : Poly (fun x : α × ℕ => chRaw 1 (w x.1+x.2)) := by unfold chRaw;fun_prop
  unfold raw
  exact list_append_comp (list_append_comp (by fun_prop) (Automatic.Poly.const tagsRaw))
    (Poly.list_flatMap hc (indices_pt hl))

def printer (xs : Str) : Str :=
  let u := ZeroWordCircuit.wordTape 0 xs
  let gs := raw (Fields.tape xs).length u.length (rankTape (Fields.qRaw xs))
  let cap := u ++ [false,false,false,false] ++ gs.map (fun _ => false)
  encNatCap cap u.length ++ encRawLayerP cap gs
lemma printer_pt : PolyTimeComputable printer := by
  apply Fields.polyTime_of_automatic_str
  have hu := ZeroWordCircuit.wordTape_pt 0
  have hw := Poly.comp (f := @List.length Bool) Poly.list_length Fields.tape_pt
  have hn := Poly.comp (f := @List.length Bool) Poly.list_length hu
  have hg := raw_pt hw hn (rankTape_pt Fields.poly_qRaw)
  have hc := list_append_comp (list_append_comp hu (Automatic.Poly.const [false,false,false,false]))
    (Poly.list_map (f := fun (_ : Str) (_ : RawInstr) => false) (Automatic.Poly.const false) hg)
  exact list_append_comp (encNatCap_poly_comp hc hn) (encRawLayerP_poly_comp hc hg)

lemma printer_correct (D : FieldData) (hd : 2< D.q) (k : ℕ) :
    printer (D.encData++encNat k)=encNat (suffixWidth D 0) ++ encLayer (circuit D) := by
  let u := ZeroWordCircuit.wordTape 0 (D.encData++encNat k)
  let gs := (circuit D).map rawOfInstr
  let cap := u ++ [false,false,false,false] ++ gs.map (fun _ => false)
  have hu : u.length=suffixWidth D 0 := ZeroWordCircuit.wordTape_len D 0 k
  have hc : suffixWidth D 0+4≤ cap.length := by simp [cap,hu] <;> omega
  have hg : (circuit D).length≤ cap.length := by simp [cap,gs] <;> omega
  unfold printer;dsimp only
  rw [Fields.tape_width,ZeroWordCircuit.wordTape_len,Fields.qRaw_encData,raw_eq D hd]
  change encNatCap cap (suffixWidth D 0) ++ encRawLayerP cap gs=_
  rw [encNatCap_eq _ _ (by omega),encRawLayerP_eq cap hc _ hg]

lemma uniform : Offers.Implements (fun D _ => circUnitary (circuit D)) := by
  apply ExceptionalAmplification.frame_phase
  refine ⟨fun D _ => suffixWidth D 0,fun D _ => circuit D,printer,500,printer_pt,printer_correct,?_,?_⟩
  · intro D hd k
    have hh := raw_len D.labW (suffixWidth D 0) (rankTape D.q)
    rw [raw_eq D hd,List.length_map,rankTape_length D hd] at hh
    have hw := count_le_w D hd
    have hb := labW_le_two_log2_q_add_two D
    let B := Nat.log 2 D.q+k+2
    have hp : 2≤ B := by dsimp [B];omega
    have hsl : (circuit D).length≤500*B := by dsimp [B];omega
    exact hsl.trans (Nat.mul_le_mul_left 500 (Nat.le_self_pow (by decide : 500≠0) B))
  · intro D hd k
    refine ⟨le_rfl,le_rfl,?_⟩
    intro ψ
    have em (v : EuclideanSpace ℂ (Suffix D 0)) : embedVec (fun x : Suffix D 0 => padTo (suffixWidth D 0) (id x)) v=v := by
      apply WithLp.ofLp_injective;funext y;simp [SeedControl.pad_self,embedVec]
    dsimp only;rw [em,em];simp [act] <;> positivity

end SeedPrefix
end

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms
open GL2QFT.Circuits.Exceptional.Offers
open scoped Matrix
namespace SeedAssembly

lemma compose_col (U : CoinFamily) (D : FieldData) (hd : 2< D.q) (γ : D.Lab) (b : Bool) (z : Suffix D 0) :
    (SeedControl.layer U D γ b * circUnitary (SeedPrefix.circuit D)) z (fun _ => false)=
      ∑ h : Channel D, ∑ t : Bool, if seed D h t=z then (prefixWeight D h:ℂ) *
      U (kind D h) (negIndex D (candidate D γ b)) D (fun _ => t) (fun _ => false) else 0 := by
  rw [Matrix.mul_apply]
  simp_rw [SeedPrefix.column D hd,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_eq_single (seed D h false)]
  · simp only [if_pos rfl,SeedControl.coin_column U D hd γ b h,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro t _
    split_ifs <;> simp [mul_comm]
  · intro y _ hy;simp [Ne.symm hy]
  · simp

attribute [local irreducible] SeedPrefix.circuit SeedControl.layer
set_option maxHeartbeats 800000 in
theorem main (U : CoinFamily)
    (hU : ∀ k neg, UniformlyImplementsOn (fun D => 2< D.q) (fun _ => (id : Qubits 1 → Qubits 1))
      (fun _ => (id : Qubits 1 → Qubits 1)) (U k neg))
    (uU : ∀ (D : FieldData) (_ : 2< D.q) k neg, U k neg D ∈ Matrix.unitaryGroup (Qubits 1) ℂ)
    (b : Bool) :
    ∃ F : Offers.Family, Offers.Implements F ∧ Offers.Unitary F ∧ Offers.RotatedSeeds U b F := by
  let A : Offers.Family := fun D _ => circUnitary (SeedPrefix.circuit D)
  let B : Offers.Family := fun D γ => SeedControl.layer U D γ b
  have hA : Offers.Implements A := SeedPrefix.uniform
  have hB : Offers.Implements B := SeedControl.mux_uniform U b hU uU
  have uA : Offers.Unitary A := by
    intro D _ _
    have hu := SeedControlledH.circUnitary_mem_unitaryGroup (SeedPrefix.circuit D)
    exact ⟨Unitary.star_mul_self_of_mem hu,Unitary.mul_star_self_of_mem hu⟩
  have uB : Offers.Unitary B := fun D hd γ => SeedControl.layer_unitary U D γ b (uU D hd)
  refine ⟨ExceptionalAmplification.product B A,ExceptionalAmplification.compose hA hB uA,
    ExceptionalAmplification.product_unit uA uB,?_⟩
  intro D hd γ z;exact compose_col U D hd γ b z

end SeedAssembly
end

open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms in
theorem solution (U : Offers.CoinFamily)
    (hU : ∀ k neg, UniformlyImplementsOn (fun D => 2<D.q) (fun _ => (id : Qubits 1 → Qubits 1))
      (fun _ => (id : Qubits 1 → Qubits 1)) (U k neg))
    (uU : ∀ (D : FieldData) (_ : 2<D.q) k neg, U k neg D ∈ Matrix.unitaryGroup (Qubits 1) ℂ)
    (b : Bool) :
    ∃ F : Offers.Family, Offers.Implements F ∧ Offers.Unitary F ∧ Offers.RotatedSeeds U b F := SeedAssembly.main U hU uU b
