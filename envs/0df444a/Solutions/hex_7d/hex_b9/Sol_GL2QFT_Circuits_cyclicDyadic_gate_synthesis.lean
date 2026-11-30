-- Prove2me | solution 1 for GL2QFT.Circuits.cyclicDyadic_gate_synthesis
-- status  : ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-11-30T07:09:51.572975+00:00
-- url     : https://prove2.me/submissions/bbff565c-d041-47a0-8ddc-813f96a0cddf

import Definitions.hex_db.hex_d5.Def_GL2QFT_Circuits_CyclicDyadic
import Definitions.hex_37.hex_1b.Def_GL2QFT_Circuits_Combinators
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Theorems.hex_84.hex_43.Thm_GL2QFT_Circuits_qftModN_sk_rot_zrot_poly
import Theorems.hex_5b.hex_3f.Thm_Turing_TM2ComputableInPolyTime_comp_of_polytime
import Theorems.hex_11.hex_97.Thm_QAlgorithms_DeWolf_clocked_tm2_polytime
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
/-! Reversible Clifford+T gate implementations and their printers are adapted from
dmitry's published arithmetic and framing proofs on Prove2Me (Apache-2.0). -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open scoped BigOperators Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace SortToolbox.Engine

lemma ket_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (x y : ι) :
    (ket x).ofLp y = if y = x then 1 else 0 := by
  simp [ket, PiLp.single_apply]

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

lemma act_ket {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (x : ι) :
    act A (ket x) = ∑ y : ι, A y x • ket y := by
  apply WithLp.ofLp_injective
  funext z
  simp [act, Matrix.mulVec, dotProduct, ket_apply]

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

/-! ### Part 3a: `bitsVal`, `BInv`, and Reversible Logic/Arithmetic Primitives -/

def bitsVal (σ : ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | w :: ws => (if σ w then 1 else 0) + 2 * bitsVal σ ws

/-! ### Part 3b: Multi-bit Combinators (`constBits`, `notBits`, `addBitsAux`, `subLtBits`, `muxBits`) -/

/-! ### Part 3c: Arithmetic Circuits (`mulBits`, `divModConstBits`, `roundDivConstBits`, `phaseDivBits`, `shiftModConstBits`) & Reversible Combinators -/

/-! `mulBits` -/

/-! `divModConstBits` (returns `(qBits, rBits)` with `q = A / N`, `r = A % N`) -/

/-! `roundDivConstBits`: computes `((a * N + 2^(t-1)) / 2^t) % 2^W` in `W` bits -/

/-! `shiftModConstBits`: computes `if y < N then (y ± (j % N)) % N else y` in `W` bits -/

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
@[fun_prop] theorem list_reverse {α : Type} [Coding α] [Inhabited α] :
    Poly (List.reverse : List α → List α) := ⟨PolyProgram.listReverse enc default⟩
@[fun_prop] theorem list_drop {α : Type} [Coding α] [Inhabited α] :
    Poly (fun x : List α × ℕ => x.1.drop x.2) := ⟨PolyProgram.listDrop enc default⟩
@[fun_prop] theorem list_take {α : Type} [Coding α] [Inhabited α] :
    Poly (fun x : List α × ℕ => x.1.take x.2) := ⟨PolyProgram.listTake enc default⟩
@[fun_prop] theorem nat_eq : Poly (fun x : ℕ × ℕ => decide (x.1 = x.2)) := ⟨PolyProgram.natEQ⟩

@[fun_prop] theorem nat_eq_comp {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide (f x = g x)) := Poly.comp nat_eq (Poly.pair hf hg)

@[fun_prop] theorem list_cons {α : Type} [Coding α] :
    Poly (fun x : α × List α => x.1 :: x.2) := ⟨PolyProgram.listCons enc⟩

@[fun_prop] theorem bool_and : Poly (fun x : Bool × Bool => x.1 && x.2) := ⟨PolyProgram.boolAnd⟩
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

@[fun_prop] theorem bool_and_comp {α : Type} [Coding α] {f g : α → Bool} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x && g x) := Poly.comp bool_and (Poly.pair hf hg)
@[fun_prop] theorem bool_not_comp {α : Type} [Coding α] {f : α → Bool} (hf : Poly f) :
    Poly (fun x => !(f x)) := Poly.comp Poly.bool_not hf
@[fun_prop] theorem list_length_comp {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {xs : α → List β} (hxs : Poly xs) : Poly (fun x => (xs x).length) :=
  Poly.comp (Poly.list_length (α := β)) hxs
@[fun_prop] theorem list_append_comp {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {xs ys : α → List β} (hxs : Poly xs) (hys : Poly ys) : Poly (fun x => xs x ++ ys x) :=
  Poly.comp (Poly.list_append (α := β)) (Poly.pair hxs hys)
end Part5_PolyHelpers
section Part5_CircPoly
open Engine
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open Polynomial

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
open Classical
namespace SortToolbox
open Engine

end SortToolbox
end

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical
namespace SortToolbox
open Engine

inductive Parameter
  | num (n : ℕ) | order | split | norm | squareMinusOne
deriving Inhabited

def Parameter.val (q : ℕ) : Parameter → ℕ
  | .num n => n | .order => q | .split => q-1 | .norm => q+1 | .squareMinusOne => q*q-1

end SortToolbox
end

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 600000
noncomputable section
open Classical OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
namespace SortToolbox
open Engine

end SortToolbox
end

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open QAlgorithms.LocalHamiltonian OAI.MetricKMedian.Binary Automatic
namespace SortToolbox.Fields

lemma polyTime_of_automatic_str {f : Str → Str} (hf : Automatic.Poly f) :
    PolyTimeComputable f := by
  rcases hf with ⟨P⟩
  exact ⟨((BooleanLists.packProgram.comp P).comp BooleanLists.unpackProgram).stock⟩

end SortToolbox.Fields
end

noncomputable section
open Classical GL2QFT GL2QFT.FieldData GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open SortToolbox SortToolbox.Engine OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace SortToolbox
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
end ZeroWordCircuit
end
set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
namespace SortToolbox.Linear

lemma act_smul {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (c : ℂ) (ψ : EuclideanSpace ℂ ι) :
    act A (c • ψ) = c • act A ψ := by
  apply WithLp.ofLp_injective; simp [act, Matrix.mulVec_smul]

end SortToolbox.Linear
end
set_option autoImplicit false

noncomputable section

open Classical
open scoped BigOperators

namespace IntervalPTGlue

open GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open OAI.MetricKMedian.Binary

/-! ### Part 1: PolyTimeComputable combinators (`thread`, `fanout`) -/

private def tStore {K : Type} {Γ : K → Type} (s : ∀ k, List (Γ k)) (xs ys : List Bool) :
    ∀ k : K ⊕ Bool, List (Sum.elim Γ (fun _ => Bool) k)
  | .inl k => s k
  | .inr false => xs
  | .inr true => ys

private lemma tStore_update_inl {K : Type} [DecidableEq K] {Γ : K → Type}
    (s : ∀ k, List (Γ k)) (xs ys : List Bool) (k : K) (w : List (Γ k)) :
    Function.update (tStore s xs ys) (.inl k) w = tStore (Function.update s k w) xs ys := by
  funext j
  rcases j with j | b
  · by_cases h : j = k
    · subst h; simp [Function.update, tStore]
    · simp [Function.update, tStore, h]
  · cases b <;> simp [Function.update, tStore]

private lemma tStore_update_source {K : Type} [DecidableEq K] {Γ : K → Type}
    (s : ∀ k, List (Γ k)) (xs ys w : List Bool) :
    Function.update (tStore s xs ys) (.inr false) w = tStore s w ys := by
  funext j
  rcases j with j | (_ | _) <;> simp [Function.update, tStore]

private lemma tStore_update_buffer {K : Type} [DecidableEq K] {Γ : K → Type}
    (s : ∀ k, List (Γ k)) (xs ys w : List Bool) :
    Function.update (tStore s xs ys) (.inr true) w = tStore s xs w := by
  funext j
  rcases j with j | (_ | _) <;> simp [Function.update, tStore]

private def tEmbedStmt (tm : Turing.FinTM2) :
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

private def tEmbedCfg (tm : Turing.FinTM2) (tail : List Bool) (a : tm.Cfg) :
    Turing.TM2.Cfg (@Sum.elim tm.K Bool Type tm.Γ (fun _ => Bool)) (tm.Λ ⊕ Fin 4)
      (tm.σ × Option Bool) :=
  ⟨a.l.elim (some (.inr 2)) (fun l => some (.inl l)), (a.var, none), tStore a.stk tail []⟩

private lemma tStepAux_embed (tm : Turing.FinTM2) (tail : List Bool)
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

private def tCode {g : Str → Str}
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

private lemma tRead_run {g : Str → Str}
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

private lemma tLoad_run {g : Str → Str}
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

private lemma tBody_trace {g : Str → Str}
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

private lemma tEmit_run {g : Str → Str}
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

private lemma tDrain_run {g : Str → Str}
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

private def pushes1 {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (k₁ : K) :
    Turing.TM2.Stmt Γ Λ σ → ℕ
  | .push k _ q => (if k = k₁ then 1 else 0) + pushes1 k₁ q
  | .peek _ _ q => pushes1 k₁ q
  | .pop _ _ q => pushes1 k₁ q
  | .load _ q => pushes1 k₁ q
  | .branch _ q r => max (pushes1 k₁ q) (pushes1 k₁ r)
  | .goto _ => 0
  | .halt => 0

private lemma stepAux_stk_length {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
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

private lemma trace_stk_length (tm : Turing.FinTM2) :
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

private lemma poly_le_pow (P : Polynomial ℕ) :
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

private lemma initList_stk_length (tm : Turing.FinTM2) (s : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((Turing.initList tm s).stk k).length ≤ s.length := by
  simp only [Turing.initList]
  split_ifs with hk
  · subst hk; simp
  · simp

private lemma thread_polytime {g : Str → Str} (hg : PolyTimeComputable g) :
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

private lemma tm2_thread {g : Str → Str}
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

private lemma polyTimeComputable_fanout {g₁ g₂ : Str → Str}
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

open OAI.MetricKMedian.Binary.Automatic
lemma pairPost {f g : Str → Str} (hf : PolyTimeComputable f) (hg : PolyTimeComputable g)
    {t : Str × Str → Str} (ht : Poly t) : PolyTimeComputable (fun x => t (f x,g x)) := by
  obtain ⟨m⟩ := polyTimeComputable_fanout hf hg
  let px := (PolyProgram.fst (id : Str → Str) (id : Str → Str)).comp BooleanLists.packProgram
  let py := (PolyProgram.snd (id : Str → Str) (id : Str → Str)).comp BooleanLists.packProgram
  let both := px.fanout py
  let p := (both.comp ht.program).comp BooleanLists.unpackProgram
  exact Turing.TM2ComputableInPolyTime.comp_of_polytime m p.stock
/- Feed arbitrary supplied modulus/width printers into a checked binary postprocessor. -/
end IntervalPTGlue
end

set_option autoImplicit false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
namespace FixingGateSynthesis
namespace Width
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open Polynomial

end Width
namespace Num
open scoped BigOperators
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic OAI.MetricKMedian.Binary.Automatic.Poly
open Polynomial

@[fun_prop] theorem nat_div : Poly (fun x : ℕ × ℕ => x.1 / x.2) := ⟨PolyProgram.natDiv⟩
@[fun_prop] theorem list_reverse {α : Type} [Coding α] [Inhabited α] :
    Poly (List.reverse : List α → List α) := ⟨PolyProgram.listReverse enc default⟩
/-! ### splitFun -/

/-! ### sqrtNat -/

end Num

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

end FixingGateSynthesis
end

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicPhase QAlgorithms QAlgorithms.Complexity
open SortToolbox SortToolbox.Engine OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
namespace ModPhasePT
private def takeWhileTrueT : Transducer where
  Q := Bool
  initial := true
  next q b := (q && b, if q && b then [true] else [])
  finish _ := []

private lemma takeWhileTrueT_false (xs : List Bool) : takeWhileTrueT.run false xs = [] := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
      change [] ++ takeWhileTrueT.run false xs = []
      rw [ih]; rfl

private lemma takeWhileTrueT_run (xs : List Bool) :
    takeWhileTrueT.run true xs = xs.takeWhile id := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
      cases b
      · change [] ++ takeWhileTrueT.run false xs = (false :: xs).takeWhile id
        rw [takeWhileTrueT_false]
        simp
      · change [true] ++ takeWhileTrueT.run true xs = (true :: xs).takeWhile id
        rw [ih]
        simp
@[fun_prop] lemma ones_pt : Poly (List.takeWhile (id : Bool → Bool)) := by
  let p := takeWhileTrueT.program.of_word (eb := id) (f := List.takeWhile id) takeWhileTrueT_run
  exact ⟨((BooleanLists.unpackProgram.comp p).comp BooleanLists.packProgram).congr _ (fun _ => rfl)⟩
@[fun_prop] lemma ones_comp {α : Type} [Coding α] {x : α → Str} (h : Poly x) :
    Poly (fun a => (x a).takeWhile id) := Poly.comp ones_pt h
lemma ones_eq (n : ℕ) (s : Str) : (encNat n++s).takeWhile id=List.replicate n true := by
  induction n with
  | zero => simp [encNat]
  | succ n ih => simpa [encNat,List.replicate_succ,List.cons_append] using congrArg (List.cons true) ih

def leftOnes (s : Str) := s.takeWhile id
def rest (s : Str) := s.drop ((leftOnes s).length+1)
@[fun_prop] lemma left_pt {α : Type} [Coding α] {x : α → Str} (h : Poly x) : Poly (fun a => leftOnes (x a)) := ones_comp h
@[fun_prop] lemma rest_pt {α : Type} [Coding α] {x : α → Str} (h : Poly x) : Poly (fun a => rest (x a)) := by unfold rest;fun_prop
lemma rest_eq (n : ℕ) (s : Str) : rest (encNat n++s)=s := by
  simp only [rest,leftOnes,ones_eq,List.length_replicate];rw [show n+1=(encNat n).length by simp [encNat],List.drop_left]
def wTape (s : Str) := leftOnes s
def bTape (s : Str) := leftOnes (rest s)
def modStr (s : Str) := rest (rest s)
lemma tapes (w b N : ℕ) :
    wTape (input w b N)=List.replicate w true ∧ bTape (input w b N)=List.replicate b true ∧
    modStr (input w b N)=LocalHamiltonian.encBin N := by
  simp [wTape,bTape,modStr,input,leftOnes,List.append_assoc,ones_eq,rest_eq]
@[fun_prop] lemma w_pt {α : Type} [Coding α] {s : α → Str} (h : Poly s) : Poly (fun a => wTape (s a)) := by unfold wTape;fun_prop
@[fun_prop] lemma b_pt {α : Type} [Coding α] {s : α → Str} (h : Poly s) : Poly (fun a => bTape (s a)) := by unfold bTape;fun_prop
lemma pt_comp {g f : Str → Str} (hg : PolyTimeComputable g) (hf : PolyTimeComputable f) :
    PolyTimeComputable (g ∘ f) := by
  obtain ⟨G⟩ := hg;obtain ⟨F⟩ := hf;exact Turing.TM2ComputableInPolyTime.comp_of_polytime F G

end ModPhasePT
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
end SeedControlledH
end
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicFrequency GL2QFT.Circuits.CyclicClock QAlgorithms QAlgorithms.Complexity
open SortToolbox.Linear
open scoped Matrix
namespace ClockGeometry

lemma norm_act {m : ℕ} (c : List (Instr m)) (v : EuclideanSpace ℂ (Qubits m)) : ‖act (circUnitary c) v‖=‖v‖ :=
  act_norm_of_mem_unitaryGroup (SeedControlledH.circUnitary_mem_unitaryGroup c) _

lemma act_diff {m : ℕ} (c : List (Instr m)) (v u : EuclideanSpace ℂ (Qubits m)) :
    ‖act (circUnitary c) v-act (circUnitary c) u‖=‖v-u‖ := by
  have hh : act (circUnitary c) (v-u)=act (circUnitary c) v-act (circUnitary c) u := by
    apply WithLp.ofLp_injective;simp [act,Matrix.mulVec_sub]
  rw [←hh,norm_act]
end ClockGeometry
end
set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicClock GL2QFT.Circuits.CyclicFrequency QAlgorithms QAlgorithms.Complexity
open SortToolbox SortToolbox.Engine OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic ModPhasePT
open GL2QFT.Circuits.CyclicPhase (input)
namespace ClockPrinting
def qTape (s : Str) := wTape s++wTape s++bTape s++List.replicate 16 true
def hTape (s : Str) := qTape s++(List.range 4096).flatMap (fun _ => ZeroWordCircuit.unaryPow (qTape s) 2)
lemma q_len (w t N : ℕ) : (qTape (input w t N)).length=2*w+t+16 := by
  have h := tapes w t N;simp [qTape,h.1,h.2.1];omega
lemma h_len (w t N : ℕ) : (hTape (input w t N)).length=host w t := by
  simp only [hTape,List.length_append,flat_const,List.length_range,ZeroWordCircuit.unaryPow_len,q_len,host]
@[fun_prop] lemma q_pt {α : Type} [Coding α] {s : α → Str} (hh : Poly s) : Poly (fun a => qTape (s a)) := by unfold qTape;fun_prop
@[fun_prop] lemma h_pt {α : Type} [Coding α] {s : α → Str} (hh : Poly s) : Poly (fun a => hTape (s a)) := by
  have hsq := ZeroWordCircuit.unaryPow_pt (q_pt hh) 2
  have hF := Poly.list_flatMap (f := fun (a : α) (_ : ℕ) => ZeroWordCircuit.unaryPow (qTape (s a)) 2)
    (Poly.comp (f:=fun a => ZeroWordCircuit.unaryPow (qTape (s a)) 2) hsq Poly.fst) (Automatic.Poly.const (List.range 4096))
  unfold hTape;fun_prop
end ClockPrinting
end

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicClock GL2QFT.Circuits.CyclicFrequency QAlgorithms QAlgorithms.Complexity
open SortToolbox SortToolbox.Engine
namespace ClockArith
def low (w t : ℕ) := 2*w+t
def plain (hi : Bool) (w t a b j i : ℕ) : Bool :=
  if i< w then (if hi then b else a).testBit i else
  if i<2*w then (if hi then a else b).testBit (i-w) else
  if i< low w t then j.testBit (i-2*w) else false
lemma high_zero (hi : Bool) (w t a b j i : ℕ) (h : low w t≤ i) : plain hi w t a b j i=false := by
  have := h;unfold low at this;simp [plain,show ¬i< w by omega,show ¬i<2*w by omega,show ¬i< low w t by omega]
lemma timer (hi : Bool) (w t a b j i : ℕ) (h : i< t) :
    plain hi w t a b j (2*w+i)=j.testBit i := by
  simp [plain,low,show ¬2*w+i< w by omega,show ¬2*w+i<2*w by omega,h]
lemma word_plain (hi : Bool) (w t N : ℕ) (a b : ZMod N) (j : ZMod (order t)) (i : Fin (host w t)) :
    word w t N (if hi then b else a) (if hi then a else b) j i=plain hi w t a.val b.val j.val i.val := by
  let u := if hi then b else a;let v := if hi then a else b
  have hu : u.val=(if hi then b.val else a.val) := by cases hi <;> rfl
  have hv : v.val=(if hi then a.val else b.val) := by cases hi <;> rfl
  by_cases H : i.val< w+w+t
  · simp only [word,padTo,dif_pos H,appendCode]
    by_cases h : i.val< w+w
    · rw [show (⟨i.val,H⟩:Fin (w+w+t))=Fin.castAdd t ⟨i.val,h⟩ from Fin.ext rfl,Fin.append_left]
      by_cases ha : i.val< w
      · rw [show (⟨i.val,h⟩:Fin (w+w))=Fin.castAdd w ⟨i.val,ha⟩ from Fin.ext rfl,Fin.append_left]
        change u.val.testBit i.val=_;simp [plain,ha,hu]
      · rw [show (⟨i.val,h⟩:Fin (w+w))=Fin.natAdd w ⟨i.val-w,by omega⟩ from Fin.ext (by simp;omega),Fin.append_right]
        change v.val.testBit (i.val-w)=_;simp [plain,ha,show i.val<2*w by omega,hv]
    · rw [show (⟨i.val,H⟩:Fin (w+w+t))=Fin.natAdd (w+w) ⟨i.val-(w+w),by omega⟩ from Fin.ext (by simp;omega),Fin.append_right]
      simp [zmodCode,plain,low,show ¬i.val< w by omega,show ¬i.val<2*w by omega,show i.val<2*w+t by omega,two_mul,H,h]
  · simp only [word,padTo,dif_neg H]
    exact (high_zero _ _ _ _ _ _ _ (by dsimp [low];omega)).symm
end ClockArith
end

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2700000
set_option maxRecDepth 4096
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicClock QAlgorithms QAlgorithms.Complexity
open GL2QFT.Circuits.CyclicPhase (input)
open SortToolbox SortToolbox.Engine OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic ModPhasePT ClockPrinting
namespace ClockArith
def limitTape (s : Str) := hTape s++[false,false,false,false]
end ClockArith
end
set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicClock QAlgorithms QAlgorithms.Complexity
open GL2QFT.Circuits.CyclicPhase (input)
open SortToolbox OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic ClockArith SeedControlledH
open scoped Matrix
namespace ClockAdjoint
lemma circUnitary_x {n : ℕ} (i : Fin n) :
    circUnitary [.x i] = embedOp (pauliX.submatrix q1Equiv q1Equiv) (wire1 i) := by
  simp only [circUnitary, Circuit.unitary, instrApp, Gate.ofMatrix1, List.map_cons, List.map_nil,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one]
  rfl
lemma circUnitary_instrInv {n : ℕ} (g : Instr n) :
    circUnitary (instrInv g) = (circUnitary [g]).conjTranspose := by
  cases g with
  | h i =>
    change circUnitary [.h i] = _
    rw [circUnitary_h, ← embedOp_conjTranspose, submatrix_equiv_conjTranspose, hadamard_conjTranspose]
  | s i =>
    change circUnitary [.s i, .s i, .s i] = _
    rw [circUnitary_cons, circUnitary_cons, show circUnitary ([.s i] : List (Instr n)) = _ from circUnitary_s i]
    rw [← embedOp_mul, ← embedOp_mul, ← embedOp_conjTranspose, submatrix_equiv_mul,
      submatrix_equiv_mul, submatrix_equiv_conjTranspose, phaseS_cube]
  | t i =>
    change circUnitary [.t i, .t i, .t i, .t i, .t i, .t i, .t i] = _
    rw [circUnitary_cons, circUnitary_cons, circUnitary_cons, circUnitary_cons, circUnitary_cons,
      circUnitary_cons, show circUnitary ([.t i] : List (Instr n)) = _ from circUnitary_t i]
    rw [← embedOp_mul, ← embedOp_mul, ← embedOp_mul, ← embedOp_mul, ← embedOp_mul, ← embedOp_mul,
      ← embedOp_conjTranspose, submatrix_equiv_mul, submatrix_equiv_mul, submatrix_equiv_mul,
      submatrix_equiv_mul, submatrix_equiv_mul, submatrix_equiv_mul, submatrix_equiv_conjTranspose,
      gateT_seven]
  | x i =>
    change circUnitary [.x i] = _
    rw [circUnitary_x, ← embedOp_conjTranspose, submatrix_equiv_conjTranspose, pauliX_conjTranspose]
  | cnot i j hij =>
    change circUnitary [.cnot i j hij] = _
    rw [circUnitary_cnot, ← embedOp_conjTranspose, submatrix_equiv_conjTranspose, cnot_conjTranspose]
lemma circUnitary_circInv {n : ℕ} (c : List (Instr n)) :
    circUnitary (circInv c) = (circUnitary c).conjTranspose := by
  induction c with
  | nil => simp [circInv, circUnitary, Circuit.unitary]
  | cons g c ih =>
    have hinv : circInv (g :: c) = circInv c ++ instrInv g := by
      simp only [circInv, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [hinv, circUnitary_append, ih, circUnitary_instrInv, circUnitary_cons g c, Matrix.conjTranspose_mul]
def expand (g : RawInstr) : List RawInstr := if g.1=1 then [g,g,g] else if g.1=2 then [g,g,g,g,g,g,g] else [g]
def inverse (xs : List RawInstr) := xs.reverse.flatMap expand
lemma inverse_eq {m : ℕ} (c : List (Instr m)) : inverse (c.map rawOfInstr)=(circInv c).map rawOfInstr := by
  have h : ∀ g : Instr m,expand (rawOfInstr g)=(instrInv g).map rawOfInstr := by intro g;cases g <;> rfl
  simp only [inverse,circInv,←List.map_reverse,List.flatMap_map,List.map_flatten,List.map_map]
  change (c.reverse.flatMap (expand ∘ rawOfInstr))=_
  rw [show expand ∘ (@rawOfInstr m)=(fun g => (instrInv g).map rawOfInstr) from funext h]
  rfl
lemma inverse_pt {α : Type} [Coding α] {g : α → List RawInstr} (hg : Poly g) : Poly (fun s => inverse (g s)) := by
  unfold inverse;apply Poly.list_flatMap _ (by fun_prop)
  unfold expand;apply Poly.ite_prop (by fun_prop) (by fun_prop);apply Poly.ite_prop <;> fun_prop
lemma inv_size {m : ℕ} (c : List (Instr m)) : (circInv c).length≤7*c.length := by
  induction c with
  | nil => simp [circInv]
  | cons h c ih =>
    have eqn : circInv (h::c)=circInv c++instrInv h := by simp [circInv]
    have H : (instrInv h).length≤7 := by cases h <;> simp [instrInv]
    rw [eqn,List.length_append,List.length_cons];omega

end ClockAdjoint
end
set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicPhase QAlgorithms QAlgorithms.Complexity
open SortToolbox.Linear
namespace ModPhase
lemma ket_norm {n : ℕ} (x : Qubits n) : ‖ket x‖=1 := by simp [ket]

lemma act_sub {n : ℕ} (U : Matrix (Qubits n) (Qubits n) ℂ) (u v : EuclideanSpace ℂ (Qubits n)) :
    act U (u-v)=act U u-act U v := by
  apply WithLp.ofLp_injective; simp [act,Matrix.mulVec_sub]
end ModPhase
end
set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicPhase QAlgorithms QAlgorithms.Complexity
open SortToolbox SortToolbox.Engine OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic ModPhasePT
namespace ModPhaseParse

def iterateWord (step : Str → Str) (fuel s : Str) := fuel.foldl (fun v _ => step v) s
lemma enc_len (s : Str) : (enc s).length=3*s.length := by
  induction s with
  | nil => rfl
  | cons a l ih =>
    change (encodeList encodeBool (a::l)).length=3*(l.length+1)
    rw [EncodedList.cons_length];change 2*1+1+(enc l).length=_;omega
lemma iterate_pt (step : Str → Str) (hp : Poly step) (hs : ∀ s,(step s).length≤ s.length)
    {α : Type} [Coding α] {fuel s : α → Str} (hf : Poly fuel) (hstr : Poly s) :
    Poly (fun x => iterateWord step (fuel x) (s x)) := by
  have hstep : Poly (fun x : Str × Bool => step x.1) := Poly.comp hp Poly.fst
  have hloop : Poly (fun x : Str × Str => iterateWord step x.1 x.2) := by
    refine ⟨PolyProgram.listFoldLinear (op:=fun p : Str × Bool => step p.1) hstep.program false 0 ?_⟩
    intro st a;change (enc (step st)).length≤(enc st).length+0*_;rw [enc_len,enc_len,zero_mul,Nat.add_zero]
    exact Nat.mul_le_mul_left _ (hs _)
  exact Poly.comp (f:=fun x : Str × Str => iterateWord step x.1 x.2) hloop (Poly.pair hf hstr)
lemma iterate_short (step : Str → Str) (hs : ∀ s,(step s).length≤ s.length) (fuel s : Str) :
    (iterateWord step fuel s).length≤ s.length := by
  induction fuel generalizing s with
  | nil => rfl
  | cons a l ih => exact (ih (step s)).trans (hs s)
lemma skip_blocks {α : Type} (step : Str → Str) (block : α → Str)
    (hs : ∀ x tail,step (block x++tail)=tail) (xs : List α) (n : ℕ) (hh : n≤ xs.length) (tail : Str) :
    iterateWord step (List.replicate n true) (xs.flatMap block++tail)=(xs.drop n).flatMap block++tail := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil => simp at hh
    | cons a xs =>
      simp only [List.replicate_succ,iterateWord,List.foldl_cons,List.flatMap_cons,List.append_assoc,hs,List.drop_succ_cons]
      exact ih xs (by simpa using hh)
lemma left_enc (n : ℕ) (s : Str) : leftOnes (encNat n++s)=List.replicate n true := ones_eq n s
lemma rest_len (s : Str) : (rest s).length≤ s.length := by simp [rest]

def skipGate (s : Str) := rest (rest s)
lemma skipGate_len (s : Str) : (skipGate s).length≤ s.length := (rest_len _).trans (rest_len _)
lemma skipGate_pt : Poly skipGate := by unfold skipGate;fun_prop
def tag : Instr 1 → ℕ
  | .h _ => 0 | .s _ => 1 | .t _ => 2 | .x _ => 3 | .cnot _ _ _ => 4
lemma enc_gate (g : Instr 1) : encInstr g=encNat (tag g)++encNat 0 := by
  cases g with
  | cnot i j h => exact False.elim (h (Subsingleton.elim _ _))
  | _ i => have hi : i=0 := Subsingleton.elim _ _;subst i;rfl
lemma skipGate_ok (g : Instr 1) (s : Str) : skipGate (encInstr g++s)=s := by simp only [skipGate,enc_gate,List.append_assoc,rest_eq]
def skipLayer (s : Str) := iterateWord skipGate (leftOnes s) (rest s)
lemma skipLayer_len (s : Str) : (skipLayer s).length≤ s.length := (iterate_short _ skipGate_len _ _).trans (rest_len _)
lemma skipLayer_pt : Poly skipLayer := iterate_pt _ skipGate_pt skipGate_len (by fun_prop) (by fun_prop)
lemma layer_enc (c : List (Instr 1)) : encLayer c=encNat c.length++c.flatMap encInstr := by simp [encLayer,encStr,List.flatMap_def]
lemma skipLayer_ok (c : List (Instr 1)) (s : Str) : skipLayer (encLayer c++s)=s := by
  simp only [skipLayer,layer_enc,List.append_assoc,left_enc,rest_eq]
  rw [skip_blocks _ _ skipGate_ok _ _ le_rfl,List.drop_length,List.flatMap_nil,List.nil_append]
def tags (s : Str) : List ℕ := (List.range (leftOnes s).length).map fun i =>
  (leftOnes (iterateWord skipGate ((leftOnes s).take i) (rest s))).length
lemma tags_pt : Poly tags := by
  unfold tags
  apply Poly.list_map _ (indices_pt (by fun_prop))
  have h := iterate_pt _ skipGate_pt skipGate_len (fuel:=fun p : Str × ℕ => (leftOnes p.1).take p.2) (s:=fun p => rest p.1) (by fun_prop) (by fun_prop)
  fun_prop
lemma tags_ok (c : List (Instr 1)) (tail : Str) : tags (encLayer c++tail)=c.map tag := by
  simp only [tags,layer_enc,List.append_assoc,left_enc,rest_eq,List.length_replicate]
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    have hjc : j< c.length := by simpa using hj'
    simp only [List.getElem_map,List.getElem_range,List.take_replicate,Nat.min_eq_left hjc.le]
    rw [skip_blocks _ _ skipGate_ok _ j hjc.le,List.drop_eq_getElem_cons hjc]
    simp only [List.flatMap_cons,enc_gate,List.append_assoc,left_enc,List.length_replicate]
def bank (s : Str) (j : ℕ) := tags (iterateWord skipLayer ((leftOnes s).take j) (rest s))
lemma bank_pt {α : Type} [Coding α] {s : α → Str} {j : α → ℕ} (hs : Poly s) (hj : Poly j) :
    Poly (fun x => bank (s x) (j x)) := Poly.comp tags_pt (iterate_pt _ skipLayer_pt skipLayer_len (by fun_prop) (by fun_prop))
lemma bank_ok (cs : List (List (Instr 1))) (j : ℕ) (hj : j< cs.length) : bank (encCirc cs) j=cs[j].map tag := by
  have he : encCirc cs=encNat cs.length++cs.flatMap encLayer := by simp [encCirc,encStr,List.flatMap_def]
  simp only [bank,he,left_enc,rest_eq,List.take_replicate,Nat.min_eq_left hj.le]
  rw [←List.append_nil (cs.flatMap encLayer),skip_blocks _ _ skipLayer_ok _ j hj.le,List.drop_eq_getElem_cons hj]
  simp only [List.flatMap_cons,List.append_nil,tags_ok]
end ModPhaseParse
end

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicPhase QAlgorithms QAlgorithms.Complexity
open SortToolbox.Engine
namespace ModPhaseGradient

def angle (j : ℕ) : ℝ := Real.pi/2^j
def root (j : ℕ) (v : Bool) : ℂ := Complex.exp (Complex.I*((if v then angle j else -(angle j)):ℝ))
lemma root_norm (j : ℕ) (v : Bool) : ‖root j v‖=1 := by simp [root,Complex.norm_exp]
lemma root_trig (j : ℕ) (v : Bool) :
    (if v then (Real.cos (angle j):ℂ)+(Real.sin (angle j):ℂ)*Complex.I else
      (Real.cos (angle j):ℂ)-(Real.sin (angle j):ℂ)*Complex.I)=root j v := by
  cases v <;> simp only [root,Bool.false_eq_true,if_false,if_true] <;>
    rw [mul_comm Complex.I,Complex.exp_mul_I] <;> simp [Complex.cos_ofReal_re,←Complex.ofReal_cos,←Complex.ofReal_sin] <;> ring

def target (j : ℕ) : Matrix (Qubits 1) (Qubits 1) ℂ := Matrix.of fun x y =>
  if x=y then (if x 0 then (Real.cos (angle j):ℂ)+(Real.sin (angle j):ℂ)*Complex.I else
    (Real.cos (angle j):ℂ)-(Real.sin (angle j):ℂ)*Complex.I) else 0
lemma target_eq (j : ℕ) (x y : Qubits 1) : target j x y=if x=y then root j (y 0) else 0 := by
  by_cases h : x=y
  · subst x;simp only [target,Matrix.of_apply,if_true];exact root_trig j _
  · simp [target,h]

lemma entry_error (c : List (Instr 1)) (j : ℕ) (ε : ℝ) (hc : Implements (circUnitary c) id id (target j) ε)
    (x y : Qubits 1) : ‖circUnitary c x y-(if x=y then root j (y 0) else 0)‖≤ε := by
  have E (u : EuclideanSpace ℂ (Qubits 1)) : embedVec id u=u := by
    apply WithLp.ofLp_injective;funext z;simp [embedVec]
  have h := hc (ket y);simp only [E,ModPhase.ket_norm,mul_one] at h
  have hh := (PiLp.norm_apply_le (act (circUnitary c) (ket y) - WithLp.toLp 2 ((target j).mulVec (WithLp.ofLp (ket y)))) x).trans h
  simpa [act,ket,Matrix.mulVec,dotProduct,Pi.single_apply,target_eq] using hh

structure Bank where
  printer : Str → Str
  pt : PolyTimeComputable printer
  C : ℕ
  rots : ℕ → ℕ → List (Instr 1)
  eps : ℕ → ℝ
  pos : ∀ b,0≤ eps b
  spec : ∀ b j,j≤ b → ∀ x y : Qubits 1, ‖circUnitary (rots b j) x y -
    (if x=y then root j (y 0) else 0)‖≤ eps b
  budget : ∀ b : ℕ,4*(b:ℝ)*eps b≤(1/2:ℝ)^b
  size : ∀ b j,j≤ b → (rots b j).length≤ C*(b+b+C)^4
  raw : ∀ b j,j≤ b → ModPhaseParse.bank (printer (input b b 1)) (j+2)=(rots b j).map ModPhaseParse.tag

lemma exists_bank : Nonempty Bank := by
  obtain ⟨f,C,hf,hh⟩ := qftModN_sk_rot_zrot_poly
  choose p q r hr using fun b : ℕ => hh b b 1 le_rfl (Nat.two_pow_pos b)
  let E := fun b : ℕ => (28:ℝ)/2^(2*b+3*b+30)+(1/2:ℝ)^(2*b+3*b+20+8)
  refine ⟨⟨f,hf,C,r,E,fun b => by dsimp [E];positivity,?_,?_,?_,?_⟩⟩
  · intro b j hj
    have H := (hr b).2.2.2.2.2.1 j (by omega)
    exact entry_error _ _ _ H
  · intro b
    have h := (hr b).2.2.2.2.1
    have hE : 0≤ E b := by dsimp [E];positivity
    have ht : (0:ℝ)≤(2*b+2*b+12:ℕ) := by positivity
    have hfac : 4*(b:ℝ)≤2*((2*b+2*b+12:ℕ):ℝ)^2+2*((b+b+10:ℕ):ℝ)+5 := by push_cast;nlinarith [sq_nonneg ((2*b+2*b+12:ℕ):ℝ)]
    apply (mul_le_mul_of_nonneg_right hfac hE).trans
    apply h.trans
    have hpos : (0:ℝ)≤(1/2:ℝ)^b := by positivity
    linarith
  · intro b j hj;exact (hr b).2.2.2.1 j (by omega)
  · intro b j hj
    rw [show input b b 1=encNat b++encNat b++LocalHamiltonian.encBin 1 from rfl,(hr b).1]
    let cs := [p b,q b]++(List.range (2*b+2*b+12+2)).map (r b)
    have hlen : j+2< cs.length := by simp [cs];omega
    change ModPhaseParse.bank (encCirc cs) (j+2)=_
    rw [ModPhaseParse.bank_ok _ _ hlen];congr 1
    simp [cs,List.getElem_cons_succ]

lemma lift_error (T : Bank) (b j : ℕ) (hj : j≤ b) {n : ℕ} (i : Fin n) (y : Qubits n) :
    ‖act (circUnitary (mapCirc (wire1 i) (T.rots b j))) (ket y)-root j (y i) • ket y‖≤2*T.eps b := by
  let U := circUnitary (T.rots b j)
  let z := fun v : Bool => (fun _ : Fin 1 => v)
  let M := fun a d : Bool => U (z a) (z d)
  have hU : U=Matrix.submatrix M SeedControlledH.q1Equiv SeedControlledH.q1Equiv := by
    ext x y;change U x y=U (fun _ => x 0) (fun _ => y 0)
    congr 1 <;> funext i <;> rw [Subsingleton.elim i 0]
  rw [circUnitary_mapCirc,show circUnitary (T.rots b j)=_ from hU,SeedControlledH.act_embedOp1_ket M i y]
  have e (v : Bool) : ‖M v (y i)-(if v=y i then root j (y i) else 0)‖≤ T.eps b := by
    have h := T.spec b j hj (z v) (z (y i))
    have he : z v=z (y i) ↔ v=y i := ⟨fun hh => congrFun hh 0,fun hh => congrArg z hh⟩
    simpa only [M,z,he] using h
  have zz (v : Bool) : ‖(M v (y i)-(if v=y i then root j (y i) else 0)) • ket (Function.update y i v)‖≤ T.eps b := by
    rw [norm_smul,ModPhase.ket_norm,mul_one];exact e v
  have hsum := (norm_add_le _ _).trans (add_le_add (zz false) (zz true))
  have H (v : Bool) : Function.update y i (y i)=y := Function.update_eq_self ..
  cases hy : y i <;> simp only [hy,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false,sub_zero] at hsum ⊢
  · have hh : Function.update y i false=y := hy ▸ Function.update_eq_self ..
    rw [hh,sub_smul] at hsum;rw [hh,two_mul];apply le_trans (le_of_eq ?_) hsum;congr 1;abel
  · have hh : Function.update y i true=y := hy ▸ Function.update_eq_self ..
    rw [hh,sub_smul] at hsum;rw [hh,two_mul];apply le_trans (le_of_eq ?_) hsum;congr 1;abel
end ModPhaseGradient
end

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicPhase QAlgorithms QAlgorithms.Complexity
open SortToolbox.Engine

namespace ModPhaseGradient
lemma chain {n : ℕ} (c d : List (Instr n)) (p q r : Qubits n) (z v : ℂ) (e f : ℝ)
    (hz : ‖z‖=1) (hc : ‖act (circUnitary c) (ket p)-z • ket q‖≤ e)
    (hd : ‖act (circUnitary d) (ket q)-v • ket r‖≤ f) :
    ‖act (circUnitary (c++d)) (ket p)-(z*v) • ket r‖≤ e+f := by
  rw [circUnitary_append,act_mul]
  let U := circUnitary d
  have h1 : ‖act U (act (circUnitary c) (ket p))-z • act U (ket q)‖≤ e := by
    rw [←SortToolbox.Linear.act_smul,←ModPhase.act_sub,act_norm_of_mem_unitaryGroup (SeedControlledH.circUnitary_mem_unitaryGroup d)];exact hc
  have h2 : ‖z • act U (ket q)-(z*v) • ket r‖≤ f := by rw [←smul_smul,←smul_sub,norm_smul,hz,one_mul];exact hd
  exact (norm_sub_le_norm_sub_add_norm_sub _ (z • act U (ket q)) _).trans (add_le_add h1 h2)
end ModPhaseGradient
end
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 700000
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicPhase QAlgorithms QAlgorithms.Complexity
open SortToolbox SortToolbox.Engine OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic ModPhasePT

namespace ModPhaseGradient
def rawOn (t : List ℕ) (wire : ℕ) : List RawInstr := t.map (fun g => (g,wire,0))

lemma raw_map {n : ℕ} (i : Fin n) (c : List (Instr 1)) :
    rawOn (c.map ModPhaseParse.tag) i.val=(mapCirc (wire1 i) c).map rawOfInstr := by
  simp only [rawOn,mapCirc,List.map_map];apply List.map_congr_left
  intro g _;cases g with
  | cnot u v h => exact False.elim (h (Subsingleton.elim _ _))
  | _ u => rfl

@[fun_prop] lemma rawOn_pt {α : Type} [Coding α] {g : α → List ℕ} {w : α → ℕ} (hg : Poly g) (hw : Poly w) :
    Poly (fun s => rawOn (g s) (w s)) := by
  unfold rawOn;apply Poly.list_map _ hg;fun_prop
end ModPhaseGradient
end
set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicClock GL2QFT.Circuits.CyclicDyadic
open ShorAlgorithms.QFT QAlgorithms QAlgorithms.Complexity
namespace DyadicClock
def bit (n k : ℕ) : Fin 2 := if n.testBit k then 1 else 0
def digits {t : ℕ} (x : ZMod (order t)) : CyclicDyadic.Bits t := fun i => bit x.val i.val
lemma bit_val (n i : ℕ) : (bit n i).val=(if n.testBit i then 1 else 0) := by cases h : n.testBit i <;> simp [bit,h]
lemma sum_bits (n t : ℕ) : ∑ i∈Finset.range t,2^i*(bit n i).val=n%2^t := by
  induction t with
  | zero => simp [Nat.mod_one]
  | succ t ih =>
    rw [Finset.sum_range_succ,ih,pow_succ,Nat.mod_mul,bit_val,Nat.testBit_eq_decide_div_mod_eq]
    simp only [decide_eq_true_eq];split <;> rename_i h
    · rw [h]
    · rw [show n/2^t%2=0 by omega]
lemma bits_digits {t : ℕ} (j : ZMod (order t)) : bitsVal (digits j)=j.val := by
  change (∑ i : Fin t,2^i.val*(bit j.val i.val).val)=_
  rw [Fin.sum_univ_eq_sum_range (fun i => 2^i*(bit j.val i).val) t, sum_bits,Nat.mod_eq_of_lt (show j.val<2^t from ZMod.val_lt j)]
lemma label_digits {t : ℕ} (j : ZMod (order t)) : label (digits j)=j := by simp [label,bits_digits]
lemma bij (t : ℕ) : Function.Bijective (@label t) := by
  apply (Fintype.bijective_iff_surjective_and_card _).2
  refine ⟨fun j => ⟨digits j,label_digits j⟩,?_⟩
  rw [ZMod.card];simp [CyclicDyadic.Bits,order]
lemma digits_label {t : ℕ} (b : CyclicDyadic.Bits t) : digits (label b)=b := (bij t).1 (label_digits _)
def rev (t : ℕ) : CyclicDyadic.Bits t ≃ CyclicDyadic.Bits t := ⟨bitRev,bitRev,fun b => by funext i;simp [bitRev],fun b => by funext i;simp [bitRev]⟩
lemma loc (w t : ℕ) (i : Fin t) : 2*w+i.val< host w t := by unfold host;omega
def wire (w t : ℕ) (i : Fin t) : Fin (host w t) := ⟨2*w+i.val,loc w t i⟩
lemma frame_bit (w t N : ℕ) (a z : ZMod N) (b : CyclicDyadic.Bits t) (i : Fin t) :
    frame w t N a z b (wire w t i)=decide (b i=1) := by
  have H := ClockArith.word_plain false w t N a z (label b) (wire w t i)
  change frame w t N a z b (wire w t i)=ClockArith.plain false w t a.val z.val (label b).val (2*w+i.val) at H
  rw [H,ClockArith.timer _ _ _ _ _ _ _ i.isLt]
  have he := congrFun (digits_label b) i
  change bit (label b).val i.val=b i at he
  rw [←he];cases h : (label b).val.testBit i.val <;> simp [bit,h]
end DyadicClock
end

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicClock GL2QFT.Circuits.CyclicDyadic QAlgorithms ShorAlgorithms.QFT
open DyadicClock SortToolbox.Linear
namespace DyadicCells
lemma frame_off (w t N : ℕ) (a z : ZMod N) (b b' : Bits t) (p : Fin (host w t))
    (h : ¬(2*w≤ p.val ∧ p.val<2*w+t)) :
    frame w t N a z b p=frame w t N a z b' p := by
  have he (s : Bits t) := ClockArith.word_plain false w t N a z (label s) p
  change word w t N a z (label b) p=word w t N a z (label b') p
  have heB : word w t N a z (label b) p=ClockArith.plain false w t a.val z.val (label b).val p.val := he b
  have heB' : word w t N a z (label b') p=ClockArith.plain false w t a.val z.val (label b').val p.val := he b'
  rw [heB,heB'];by_cases h1 : p.val<w
  · simp [ClockArith.plain,h1]
  · by_cases h2 : p.val<2*w
    · simp [ClockArith.plain,h1,h2]
    · simp [ClockArith.plain,ClockArith.low,h1,h2,show ¬p.val<2*w+t by omega]
lemma frame_update (w t N : ℕ) (a z : ZMod N) (b : Bits t) (i : Fin t) (v : Fin 2) :
    frame w t N a z (Function.update b i v)=Function.update (frame w t N a z b) (wire w t i) (decide (v=1)) := by
  funext p;by_cases h : 2*w≤ p.val ∧ p.val<2*w+t
  · let k : Fin t := ⟨p.val-2*w,by omega⟩
    have he : p=wire w t k := Fin.ext (by dsimp [wire,k];omega)
    rw [he,frame_bit];by_cases hk : k=i
    · subst i;simp
    · have hwi : wire w t k≠wire w t i := fun e => hk (Fin.ext (Nat.add_left_cancel (congrArg Fin.val e)))
      simp [Function.update_of_ne,hk,hwi,frame_bit]
  · have hne : p≠wire w t i := by intro he;apply h;rw [he];dsimp [wire];have := i.isLt;omega
    rw [Function.update_of_ne hne];exact frame_off _ _ _ _ _ _ _ _ h
lemma basis_update {t : ℕ} (b y : Bits t) (i : Fin t) (u : Fin 2) :
    Function.update y i u=b ↔ y=Function.update b i (y i) ∧ u=b i := by
  constructor
  · intro H
    refine ⟨?_,by simpa using congrFun H i⟩
    funext k;by_cases h : k=i
    · subst k;simp
    · simpa [Function.update_of_ne h] using congrFun H k
  · rintro ⟨hy,hu⟩;funext k;by_cases h : k=i
    · subst k;simpa
    · simpa [Function.update_of_ne h] using congrFun hy k
lemma Hcolumn (w t N : ℕ) (a z : ZMod N) (b : Bits t) (i : Fin t) :
    plane w t N a z (applyGate (.R i) (basisState b))=
      ∑ v : Fin 2,star (Rmat (b i) v) • ket (frame w t N a z (Function.update b i v)) := by
  have coord (y : Bits t) : applyGate (.R i) (basisState b) y=
      (if y=Function.update b i (y i) then Rmat (b i) (y i) else 0) := by
    simp only [applyGate,applyOneBit,basisState,basis_update]
    by_cases h : y=Function.update b i (y i)
    case pos => replace h := propext (iff_true_intro h);simp only [h,true_and,if_true,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ]
    case neg => replace h := propext (iff_false_intro h);simp only [h,false_and,if_false,zero_mul,Finset.sum_const_zero]
  have hx (v : Fin 2) (y : Bits t) :
      (if y=Function.update b i v then star (Rmat (b i) v) • ket (frame w t N a z y) else 0)=
      if y i=v ∧ y=Function.update b i (y i) then star (Rmat (b i) (y i)) • ket (frame w t N a z y) else 0 := by
    by_cases h : y=Function.update b i v
    · have h' : y i=v := by simpa using congrFun h i
      simp [h',h]
    · by_cases h' : y i=v <;> simp [h',h]
  unfold plane;simp only [coord,apply_ite,star_zero,ite_smul,zero_smul]
  have single (v : Fin 2) : star (Rmat (b i) v) • ket (frame w t N a z (Function.update b i v))=∑ y : Bits t, if y=Function.update b i v then star (Rmat (b i) v) • ket (frame w t N a z y) else 0 := by simp
  conv_rhs => enter [2,v];rw [single v]
  rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro y _
  simp_rw [hx];by_cases h : y=Function.update b i (y i)
  · simp only [propext (iff_true_intro h),and_true,if_true,Finset.sum_ite_eq,Finset.mem_univ]
  · simp only [propext (iff_false_intro h),and_false,if_false,Finset.sum_const_zero]
lemma Hactual (w t N : ℕ) (a z : ZMod N) (b : Bits t) (i : Fin t) :
    act (circUnitary [.h (wire w t i)]) (ket (frame w t N a z b))=plane w t N a z (applyGate (.R i) (basisState b)) := by
  rw [Hcolumn,SeedControlledH.circUnitary_h,SeedControlledH.act_embedOp1_ket,Fin.sum_univ_two,frame_update,frame_update,frame_bit]
  cases h : b i using Fin.cases with
  | zero => simp [hadamard,Rmat,RCLike.star_def]
  | succ j => fin_cases j;simp [hadamard,Rmat,RCLike.star_def]
def ph (d : ℕ) (u v : Fin 2) : ℂ := if u=1 ∧ v=1 then Complex.exp (((Real.pi/2^d:ℝ):ℂ)*Complex.I) else 1
lemma diagonal {t : ℕ} (i k : Fin t) (ψ : Bits t → ℂ) (y : Bits t) :
    applyGate (.S i k) ψ y=ψ y*ph (k.val-i.val) (y i) (y k) := by
  simp only [applyGate,applyTwoBit,Smat,Matrix.diagonal_apply,Prod.mk.injEq,mul_ite,mul_zero,ite_and]
  simp [ph];split_ifs <;> first | rfl | tauto
lemma Scolumn (w t N : ℕ) (a z : ZMod N) (b : Bits t) (i k : Fin t) :
    plane w t N a z (applyGate (.S i k) (basisState b))=
      star (ph (k.val-i.val) (b i) (b k)) • ket (frame w t N a z b) := by
  simp [plane,diagonal,basisState,ite_mul,apply_ite,ite_smul]
end DyadicCells
end

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicClock GL2QFT.Circuits.CyclicDyadic QAlgorithms ShorAlgorithms.QFT
open QAlgorithms.Complexity (Instr)
open SortToolbox SortToolbox.Engine DyadicClock ModPhaseGradient
open scoped Matrix
namespace DyadicCells
def precision (w t : ℕ) := accuracy w t+2
def flag (w t : ℕ) : Fin (host w t) := ⟨2*w+t,by dsimp [host];omega⟩
def aux (w t : ℕ) : Fin (host w t) := ⟨2*w+t+1,by dsimp [host];omega⟩
def prepRaw (w t j k : ℕ) := [rgCcx (2*w+j) (2*w+k) (2*w+t),rgX (2*w+t)]
def prep (w t j k : ℕ) := compileRaw (host w t) (prepRaw w t j k)
def gateS (T : Bank) (w t j k : ℕ) : List (Instr (host w t)) :=
  let c := prep w t j k
  let u := T.rots (precision w t) (k-j+1)
  c++(mapCirc (wire1 (flag w t)) u++mapCirc (wire1 (aux w t)) u)++circInv c
def cells (T : Bank) : Cells := fun w t _ g => match g with
  | .R j => [.h (wire w t j)]
  | .S j k => gateS T w t j.val k.val
lemma pvalid (w t : ℕ) (j k : Fin t) (h : j< k) : ∀ g∈prepRaw w t j.val k.val,g.Valid (host w t) 0 := by
  have hj := j.isLt;have hk := k.isLt
  have he : j.val< k.val := h
  have hhost : 2*w+t< host w t := (flag w t).isLt
  intro g hg;simp only [prepRaw,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl <;> simp [RGate.Valid,rgCcx,rgX] <;> omega
lemma frame_zero (w t N : ℕ) (a z : ZMod N) (b : Bits t) (p : Fin (host w t)) (hp : 2*w+t≤ p.val) :
    frame w t N a z b p=false := (ClockArith.word_plain false w t N a z (label b) p).trans (ClockArith.high_zero _ _ _ _ _ _ _ hp)
lemma inv_apply {n : ℕ} (c : List (Instr n)) (y : EuclideanSpace ℂ (Qubits n)) :
    act (circUnitary (circInv c)) (act (circUnitary c) y)=y := by
  rw [ClockAdjoint.circUnitary_circInv,←act_mul]
  have h := Matrix.mem_unitaryGroup_iff'.mp (SeedControlledH.circUnitary_mem_unitaryGroup c)
  change (circUnitary c)ᴴ*circUnitary c=1 at h;rw [h];simp [act]
lemma expand_phase (d : ℕ) (u v : Fin 2) : root (d+1) (!(decide (u=1) && decide (v=1)))*root (d+1) false=star (ph d u v) := by
  unfold root angle ph
  by_cases h : u=1 ∧ v=1
  · obtain ⟨rfl,rfl⟩ := h
    simp only [decide_true,Bool.true_and,Bool.not_true,Bool.false_eq_true,if_false,and_self,if_true,RCLike.star_def,←Complex.exp_conj,←Complex.exp_add]
    congr 1;push_cast;simp [pow_succ,←Complex.ofReal_pow,←Complex.ofReal_div];push_cast;simp only [map_ofNat];ring
  · by_cases hu : u=1 <;> by_cases hv : v=1 <;> simp [hu,hv,←Complex.exp_add] at *
lemma cell_bound (T : Bank) (w t N : ℕ) (a z : ZMod N) (b : Bits t) (j k : Fin t) (hjk : j< k) :
    ‖act (circUnitary (gateS T w t j.val k.val)) (ket (frame w t N a z b))-
      star (ph (k.val-j.val) (b j) (b k)) • ket (frame w t N a z b)‖≤(1/2:ℝ)^(accuracy w t) := by
  let Y := frame w t N a z b
  let q := restrictQ (host w t) (evalRaw (prepRaw w t j.val k.val) (extendQ Y))
  let P := prep w t j.val k.val
  have hp : act (circUnitary P) (ket Y)=ket q := act_compileRaw_ket _ (pvalid _ _ _ _ hjk) Y
  have back : act (circUnitary (circInv P)) (ket q)=ket Y := by rw [←hp];exact inv_apply _ _
  have fj := frame_bit w t N a z b j;have fk := frame_bit w t N a z b k
  have ff := frame_zero w t N a z b (flag w t) le_rfl
  have fa := frame_zero w t N a z b (aux w t) (by dsimp [aux];omega)
  have wirebit (i : Fin t) : extendQ Y (2*w+i.val)=decide (b i=1) := by
    simp only [extendQ,dif_pos (loc w t i)];exact frame_bit w t N a z b i
  have flagbit : extendQ Y (2*w+t)=false := by simp only [extendQ,dif_pos (show 2*w+t<host w t from (flag w t).isLt)];exact ff
  have auxbit : extendQ Y (2*w+t+1)=false := by simp only [extendQ,dif_pos (show 2*w+t+1<host w t from (aux w t).isLt)];exact fa
  have flag_new : q (flag w t)=!(decide (b j=1) && decide (b k=1)) := by
    simp [q,restrictQ,flag,prepRaw,evalRaw,rgCcx,rgX,RGate.eval,wirebit,flagbit]
  have aux_new : q (aux w t)=false := by
    simp [q,restrictQ,aux,prepRaw,evalRaw,rgCcx,rgX,RGate.eval,auxbit]
  let p := precision w t;let r := k.val-j.val+1
  have cover : r≤ p := by
    have hr : r≤t := by dsimp [r];have := k.isLt;omega
    exact hr.trans (by dsimp [p,precision,accuracy];nlinarith [Nat.zero_le (t*t),Nat.zero_le (w*t),Nat.zero_le (w*w)])
  let C := T.rots p r
  let U := mapCirc (wire1 (flag w t)) C
  let V := mapCirc (wire1 (aux w t)) C
  have h₁ := lift_error T p r cover (flag w t) q
  have h₂ := lift_error T p r cover (aux w t) q
  have h := ModPhaseGradient.chain U V q q q _ _ _ _ (root_norm _ _) h₁ h₂
  rw [flag_new,aux_new,expand_phase] at h
  change ‖act (circUnitary (P++(U++V)++circInv P)) (ket Y)-_‖≤_
  rw [circUnitary_append,act_mul,circUnitary_append,act_mul,hp,←back,←SortToolbox.Linear.act_smul,ClockGeometry.act_diff]
  apply h.trans
  have hb := T.budget p;have hε := T.pos p
  have h1 : 1≤ p := by dsimp [p,precision];omega
  have h1' : (1:ℝ)≤ p := by exact_mod_cast h1
  apply le_trans (by nlinarith [mul_le_mul_of_nonneg_right h1' hε] : 2*T.eps p+2*T.eps p≤4*(p:ℝ)*T.eps p)
  apply hb.trans
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp [p,precision];omega)
lemma cells_spec (T : Bank) (w t N : ℕ) (g : Gate t) (hg : valid g) (a z : ZMod N) (b : Bits t) :
    ‖act (circUnitary (cells T w t N g)) (ket (frame w t N a z b))-plane w t N a z (applyGate g (basisState b))‖≤(1/2:ℝ)^(accuracy w t) := by
  cases g with
  | R j => simp only [cells,Hactual,sub_self,norm_zero];positivity
  | S j k => rw [Scolumn];exact cell_bound T w t N a z b j k hg
end DyadicCells
end

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicClock GL2QFT.Circuits.CyclicDyadic QAlgorithms ShorAlgorithms.QFT
open SortToolbox SortToolbox.Engine DyadicClock DyadicCells
namespace DyadicReverse
def lefts (w t : ℕ) := (List.range (t/2)).map (2*w+·)
def rights (w t : ℕ) := (List.range (t/2)).map (fun i => 2*w+(t-1-i))
def raw (w t : ℕ) := swapPairsRaw (lefts w t) (rights w t)
def circuit : Layers := fun w t _ => compileRaw (host w t) (raw w t)
lemma left_mem (w t i : ℕ) : i∈lefts w t ↔ 2*w≤ i ∧ i<2*w+t/2 := by
  constructor
  · intro h;obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h;have := List.mem_range.mp hj;omega
  · rintro ⟨h1,h2⟩;exact List.mem_map.mpr ⟨i-2*w,List.mem_range.mpr (by omega),by omega⟩
lemma right_mem (w t i : ℕ) : i∈rights w t ↔ 2*w+(t-t/2)≤ i ∧ i<2*w+t := by
  constructor
  · intro h;obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h;have := List.mem_range.mp hj;omega
  · rintro ⟨h1,h2⟩;exact List.mem_map.mpr ⟨2*w+t-1-i,List.mem_range.mpr (by omega),by omega⟩
lemma getl (w t i : ℕ) (h : i<(lefts w t).length) : (lefts w t)[i]=2*w+i := by simp [lefts]
lemma getr (w t i : ℕ) (h : i<(rights w t).length) : (rights w t)[i]=2*w+(t-1-i) := by simp [rights]
lemma reverse_spec (w t N : ℕ) (a z : ZMod N) (b : Bits t) :
    act (circUnitary (circuit w t N)) (ket (frame w t N a z b))=ket (frame w t N a z (bitRev b)) := by
  have dis : ∀ x∈lefts w t,∀ y∈rights w t,x≠y := by intro x hx y hy;have := (left_mem _ _ _).mp hx;have := (right_mem _ _ _).mp hy;omega
  have hb : 2*w+t< host w t := by unfold host;omega
  have hvalid := valid_swapPairsRaw (n:=host w t) (xs:=lefts w t) (ys:=rights w t)
    (fun i hi => by have := (left_mem _ _ _).mp hi;omega) (fun i hi => by have := (right_mem _ _ _).mp hi;omega) dis
  have hn : (lefts w t).length=(rights w t).length := by simp [lefts,rights]
  have nr : (rights w t).Nodup := by
    apply List.Nodup.map_on _ List.nodup_range
    intro i hi j hj he;have := List.mem_range.mp hi;have := List.mem_range.mp hj;omega
  let Y := frame w t N a z b;let σ := extendQ Y
  have hold (p : Fin (host w t)) : σ p.val=Y p := by simp [σ,extendQ,p.isLt]
  have H := evalRaw_swapPairsRaw hn (List.Nodup.map (fun _ _ h => Nat.add_left_cancel h) List.nodup_range) nr dis σ
  unfold circuit raw;rw [act_compileRaw_ket _ hvalid]
  apply congrArg ket;funext p
  change evalRaw (swapPairsRaw (lefts w t) (rights w t)) σ p.val=_
  by_cases h : 2*w≤ p.val ∧ p.val<2*w+t
  · let j : Fin t := ⟨p.val-2*w,by omega⟩
    have hp : p=wire w t j := Fin.ext (by dsimp [wire,j];omega)
    have hgoal : frame w t N a z (bitRev b) p=σ (2*w+(t-1-j.val)) := by
      rw [hp,frame_bit];rw [show 2*w+(t-1-j.val)=(wire w t (Fin.rev j)).val by simp [wire,Fin.rev];omega]
      change decide (b (Fin.rev j)=1)=σ (wire w t (Fin.rev j)).val
      rw [hold];exact (frame_bit _ _ _ _ _ _ _).symm
    rw [hgoal]
    by_cases hL : j.val< t/2
    · have E := (H.1 j.val (by simpa [lefts] using hL)).1
      simpa only [getl,getr,show 2*w+j.val=p.val by dsimp [j];omega] using E
    · by_cases hR : t-1-j.val< t/2
      · have E := (H.1 (t-1-j.val) (by simpa [lefts] using hR)).2
        simpa only [getl,getr,show 2*w+(t-1-(t-1-j.val))=p.val by dsimp [j];omega] using E
      · have hl : p.val∉lefts w t := by rw [left_mem];dsimp [j] at *;omega
        have hr : p.val∉rights w t := by rw [right_mem];dsimp [j] at *;omega
        rw [H.2 _ hl hr];congr 1;change p.val=2*w+(t-1-(p.val-2*w));dsimp only [j,Fin.val_mk] at hL hR;omega
  · rw [H.2 _ (by rw [left_mem];omega) (by rw [right_mem];omega),hold]
    exact frame_off _ _ _ _ _ _ _ _ h
end DyadicReverse
end

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicClock GL2QFT.Circuits.CyclicDyadic QAlgorithms ShorAlgorithms.QFT
open QAlgorithms.Complexity (Instr Str encNat)
open GL2QFT.Circuits.CyclicPhase (input)
open SortToolbox SortToolbox.Engine OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic ModPhasePT ClockPrinting
open DyadicClock DyadicCells
namespace DyadicPrinter
def side (s : Str) := wTape s++bTape s++[true,true]
def pTape (s : Str) := (List.range 16).flatMap (fun _ => ZeroWordCircuit.unaryPow (side s) 2)++[true,true]
def sk (s : Str) := let p := (pTape s).map (fun _ => true)++[false];p++p++LocalHamiltonian.encBin 1
@[fun_prop] lemma side_pt {α : Type} [Coding α] {s : α → Str} (h : Poly s) : Poly (fun x => side (s x)) := by unfold side;fun_prop
lemma pTape_pt {α : Type} [Coding α] {s : α → Str} (h : Poly s) : Poly (fun x => pTape (s x)) := by
  have H := ZeroWordCircuit.unaryPow_pt (side_pt h) 2
  unfold pTape;apply list_append_comp _ (Automatic.Poly.const _)
  exact Poly.list_flatMap (f:=fun a (_ : ℕ) => ZeroWordCircuit.unaryPow (side (s a)) 2)
    (Poly.comp (f:=fun a => ZeroWordCircuit.unaryPow (side (s a)) 2) H Poly.fst) (Automatic.Poly.const _)
lemma sk_pt : QAlgorithms.Complexity.PolyTimeComputable sk := by
  apply Fields.polyTime_of_automatic_str;have hp := pTape_pt (s:=id) Poly.identity;unfold sk;fun_prop
lemma sk_eq (w t N : ℕ) : sk (input w t N)=input (precision w t) (precision w t) 1 := by
  have H := tapes w t N
  have h : (pTape (input w t N)).length=precision w t := by
    simp [pTape,flat_const,ZeroWordCircuit.unaryPow_len,side,H.1,H.2.1,precision,accuracy];omega
  unfold sk;simp only [List.map_const',h];rfl
def row (B : Str) (w t n j k : ℕ) : List RawInstr :=
  let p := compileRawP n (prepRaw w t j k)
  let u := ModPhaseParse.bank B (k-j+1+2)
  p++(ModPhaseGradient.rawOn u (2*w+t)++ModPhaseGradient.rawOn u (2*w+t+1))++ClockAdjoint.inverse p
lemma row_pt {α : Type} [Coding α] {B : α → Str} {w t n j k : α → ℕ}
    (hB : Poly B) (hw : Poly w) (ht : Poly t) (hn : Poly n) (hj : Poly j) (hk : Poly k) :
    Poly (fun x => row (B x) (w x) (t x) (n x) (j x) (k x)) := by
  let P := fun x => compileRawP (n x) (prepRaw (w x) (t x) (j x) (k x))
  have hP : Poly P := by unfold P prepRaw;fun_prop
  have hU := ModPhaseParse.bank_pt hB (j:=fun x => k x-j x+1+2) (by fun_prop)
  exact list_append_comp (list_append_comp hP (list_append_comp (ModPhaseGradient.rawOn_pt hU (by fun_prop))
    (ModPhaseGradient.rawOn_pt hU (by fun_prop)))) (ClockAdjoint.inverse_pt hP)
lemma row_eq (T : ModPhaseGradient.Bank) (w t : ℕ) (j k : Fin t) :
    row (T.printer (input (precision w t) (precision w t) 1)) w t (host w t) j.val k.val=(gateS T w t j.val k.val).map rawOfInstr := by
  have h : k.val-j.val+1≤ precision w t := by
    have hr : k.val-j.val+1≤ t := by have := k.isLt;omega
    exact hr.trans (by dsimp [precision,accuracy];nlinarith [Nat.zero_le (t*t),Nat.zero_le (w*t),Nat.zero_le (w*w)])
  simp only [row,gateS,prep,compileRawP_eq,T.raw _ _ h,ClockAdjoint.inverse_eq,List.map_append]
  rw [←ModPhaseGradient.raw_map,←ModPhaseGradient.raw_map,←compileRawP_eq,ClockAdjoint.inverse_eq];rfl
def downto (s : Str) := (List.range (bTape s).length).reverse
def rawGates (B s : Str) :=
  let w := (wTape s).length
  let t := (bTape s).length
  let n := (hTape s).length
  (downto s).flatMap (fun j => ((downto s).filter fun k => decide (j< k)).flatMap (row B w t n j)++[((0,2*w+j,0):RawInstr)])
def rawRev (s : Str) := let w := (wTape s).length;let t := (bTape s).length
  compileRawP (hTape s).length (swapPairsRawP (DyadicReverse.lefts w t) (DyadicReverse.rights w t))
lemma rawRev_pt {α : Type} [Coding α] {s : α → Str} (hs : Poly s) : Poly (fun x => rawRev (s x)) := by
  let t := fun x => (bTape (s x)).length
  have H : Poly (fun x => List.range (t x/2)) := by
    have sl : Poly (fun x => (bTape (s x)).take (t x/2)) := by dsimp [t];fun_prop
    have h := indices_pt sl
    simpa only [t,List.length_take,Nat.min_eq_left (Nat.div_le_self _ _)] using h
  unfold rawRev DyadicReverse.lefts DyadicReverse.rights;apply compileRawP_poly_comp (by fun_prop);apply swapPairsRawP_poly_comp <;> apply Poly.list_map _ H <;> fun_prop
@[fun_prop] lemma down_pt {α : Type} [Coding α] {s : α → Str} (hs : Poly s) : Poly (fun x => downto (s x)) := by
  have h := indices_pt (b_pt hs);unfold downto;fun_prop
lemma rawGates_pt : Poly (fun p : Str × Str => rawGates p.2 p.1) := by
  unfold rawGates
  apply Poly.list_flatMap _ (down_pt Poly.fst)
  apply list_append_comp _ (by fun_prop)
  apply Poly.list_flatMap (by apply row_pt <;> fun_prop) _
  apply Poly.list_filter (by fun_prop) (down_pt (Poly.comp Poly.fst Poly.fst))
def raw (p : Str×Str) := rawGates p.2 p.1++rawRev p.1
lemma raw_pt : Poly raw := list_append_comp rawGates_pt (rawRev_pt Poly.fst)
lemma indices (t : ℕ) : (List.finRange t).map Fin.val=List.range t := by apply List.ext_getElem <;> simp
lemma raw_eq (T : ModPhaseGradient.Bank) (w t N : ℕ) :
    raw (input w t N,T.printer (input (precision w t) (precision w t) 1))=(layout (cells T) DyadicReverse.circuit w t N).map rawOfInstr := by
  let B := T.printer (input (precision w t) (precision w t) 1)
  have H := tapes w t N
  simp only [raw,rawGates,downto,rawRev,H.1,H.2.1,List.length_replicate,h_len,layout,DyadicReverse.circuit,
    swapPairsRawP_eq,compileRawP_eq,DyadicReverse.raw,List.map_append]
  congr 1
  rw [←indices t,←List.map_reverse,List.flatMap_map,qftGates,List.flatMap_assoc,List.map_flatMap]
  apply List.flatMap_congr;intro j hj
  simp only [Function.comp_apply,List.flatMap_append,List.flatMap_singleton,List.flatMap_map,List.map_append,List.map_flatMap,cells]
  have filt (xs : List (Fin t)) : (xs.map Fin.val).filter (fun k => decide (j.val< k))=(xs.filter fun k => decide (j< k)).map Fin.val := by
    induction xs with
    | nil => rfl
    | cons x xs ih => by_cases h : j< x <;> simp [List.filter_cons,h,show (j.val< x.val) ↔ j< x from Iff.rfl,ih]
  rw [filt,List.flatMap_map]
  congr 1;apply List.flatMap_congr;intro k hk;exact row_eq T w t j k
end DyadicPrinter
end

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 950000
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicClock GL2QFT.Circuits.CyclicDyadic QAlgorithms ShorAlgorithms.QFT
open QAlgorithms.Complexity (Instr Str PolyTimeComputable encInstr)
open GL2QFT.Circuits.CyclicPhase (input)
open SortToolbox SortToolbox.Engine OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic ModPhasePT ClockPrinting
open DyadicClock DyadicCells DyadicPrinter
open scoped Matrix
namespace DyadicGateResult
lemma flat_bound {α β : Type} (l : List α) (f : α → List β) (K : ℕ) (h : ∀ x,(f x).length≤ K) :
    (l.flatMap f).length≤ l.length*K := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,one_mul];have := h x;omega
lemma q_length (t : ℕ) : (qftGates t).length≤(t+1)^2 := by
  apply (flat_bound _ _ (t+1) (fun j => by
    have H := List.length_filter_le (p:=fun k : Fin t => decide (j< k)) (l:=(List.finRange t).reverse)
    simpa using Nat.add_le_add_right H 1)).trans
  simp;nlinarith
lemma count (T : ModPhaseGradient.Bank) :
    ∃ K : ℕ,∀ w t N,(layout (cells T) DyadicReverse.circuit w t N).length≤ K*(w+t+K+1)^K := by
  let V := 400+2*T.C*40^4
  let K := V+100
  refine ⟨K,?_⟩;intro w t N
  let B := w+t+K+1
  have hK : 10≤ K := by dsimp [K,V];omega
  have hB : 1≤ B := by dsimp [B];omega
  have hc : T.C≤ B := by dsimp [B,K,V];omega
  have hwt : w+t+2≤ B := by dsimp [B];omega
  have ht : t+1≤ B := by dsimp [B];omega
  have hs := Nat.pow_le_pow_left hwt 2
  have hB2 : B≤ B^2 := by simpa using Nat.pow_le_pow_right (n:=B) hB (show 1≤2 by decide)
  have hP : precision w t+precision w t+T.C≤40*B^2 := by dsimp [precision,accuracy];omega
  have hP4 := Nat.pow_le_pow_left hP 4
  rw [mul_pow,←pow_mul] at hP4
  have hB8 : 1≤ B^8 := Nat.one_le_pow _ _ hB
  have hcb (g : Gate t) : (cells T w t N g).length≤ V*B^8 := by
    cases g with
    | R i => change 1≤ V*B^8;exact (Nat.mul_le_mul (show 1≤V by dsimp [V];omega) hB8)
    | S i j =>
      have hr : j.val-i.val+1≤ precision w t := by
        have hh : j.val-i.val+1≤ t := by have := j.isLt;omega
        exact hh.trans (by dsimp [precision,accuracy];nlinarith [Nat.zero_le (t*t),Nat.zero_le (w*t),Nat.zero_le (w*w)])
      have rot := (T.size (precision w t) _ hr).trans (Nat.mul_le_mul_left _ hP4)
      have prep_bound := compileRaw_length_le (host w t) (prepRaw w t i.val j.val)
      have hccx : ccx3.length=24 := by decide
      change (prep w t i.val j.val).length≤_ at prep_bound
      simp only [prepRaw,List.length_cons,List.length_nil,hccx] at prep_bound
      have hi := ClockAdjoint.inv_size (prep w t i.val j.val)
      change (gateS T w t i.val j.val).length≤_
      simp only [gateS,List.length_append,mapCirc,List.length_map]
      norm_num only [Nat.reduceMul,Nat.reducePow,Nat.reduceAdd] at rot prep_bound
      dsimp [V];nlinarith only [rot,hi,prep_bound,hB8]
  have hh := flat_bound (qftGates t) (cells T w t N) (V*B^8) hcb
  have hL : (qftGates t).length≤ B^2 := (q_length t).trans (Nat.pow_le_pow_left ht _)
  have hR := compileRaw_length_le (host w t) (DyadicReverse.raw w t)
  change (DyadicReverse.circuit w t N).length≤_ at hR
  rw [DyadicReverse.raw,swapPairGates_length _ _ (by simp [DyadicReverse.lefts,DyadicReverse.rights]),show ccx3.length=24 by decide] at hR
  simp only [DyadicReverse.lefts,List.length_map,List.length_range] at hR
  have hB10 : B≤ B^10 := by simpa using Nat.pow_le_pow_right (n:=B) hB (show 1≤10 by decide)
  have htf : t/2≤ B^10 := (Nat.div_le_self _ _).trans ((by omega : t≤ B).trans hB10)
  have hall := hh.trans (Nat.mul_le_mul_right (V*B^8) hL)
  have he : B^2*(V*B^8)=V*B^10 := by ring
  rw [he] at hall
  unfold layout;rw [List.length_append]
  apply (show _≤ K*B^10 from ?_).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB hK))
  dsimp [K];nlinarith only [hall,htf,hR]
def rendered (g : Str×Str → List RawInstr) (p : Str×Str) := (g p).flatMap (encRawInstrP (ClockArith.limitTape p.1))
lemma print_pair (T : ModPhaseGradient.Bank) (g : Str×Str → List RawInstr) (hg : Poly g) (C : Layers)
    (ge : ∀ w t N,g (input w t N,T.printer (input (precision w t) (precision w t) 1))=(C w t N).map rawOfInstr)
    (K : ℕ) (hb : ∀ w t N,(C w t N).length≤ K*(w+t+K+1)^K) : printed C := by
  let cnt := fun s => (g s).map (fun _ => true)
  have hcnt : Poly cnt := Poly.list_map (f:=fun (_ : Str×Str) (_ : RawInstr) => true) (Automatic.Poly.const true) hg
  have hcap : Poly (fun p : Str×Str => ClockArith.limitTape p.1) := by unfold ClockArith.limitTape;fun_prop
  have hbody : Poly (rendered g) := Poly.list_flatMap (encRawInstrP_poly_comp (Poly.comp (f:=fun p : Str×Str => ClockArith.limitTape p.1) hcap Poly.fst) Poly.snd) hg
  have hf := pt_comp T.pt DyadicPrinter.sk_pt
  have hid := Fields.polyTime_of_automatic_str (Poly.identity : Poly (id : Str → Str))
  refine ⟨_,_,K,IntervalPTGlue.pairPost hid hf hcnt,IntervalPTGlue.pairPost hid hf hbody,?_⟩
  intro w t N _ _;simp only [id_eq,Function.comp_apply,sk_eq]
  refine ⟨by simp [cnt,ge,List.map_const'],?_,hb w t N⟩
  unfold rendered;rw [ge,List.flatMap_map]
  have hl : host w t+4≤(ClockArith.limitTape (input w t N)).length := by simp [ClockArith.limitTape,h_len]
  have he : encRawInstrP (ClockArith.limitTape (input w t N)) ∘ (@rawOfInstr (host w t))=encInstr := funext (encRawInstrP_eq _ hl)
  change List.flatMap (encRawInstrP (ClockArith.limitTape (input w t N)) ∘ rawOfInstr) (C w t N)=_
  rw [he];rfl
theorem result : ∃ (c : Cells) (r d' : Layers),printed (layout c r) ∧ printed d' ∧ ∀ w t N [NeZero N],N≤2^w →
      circUnitary (d' w t N)=(circUnitary (layout c r w t N))ᴴ ∧
      (∀ a z : ZMod N,∀ b : Bits t,act (circUnitary (r w t N)) (ket (frame w t N a z b))=ket (frame w t N a z (bitRev b))) ∧
      ∀ g : Gate t,valid g → ∀ a z : ZMod N,∀ b : Bits t,
        ‖act (circUnitary (c w t N g)) (ket (frame w t N a z b))-plane w t N a z (applyGate g (basisState b))‖≤(1/2:ℝ)^(accuracy w t) := by
  obtain ⟨T⟩ := ModPhaseGradient.exists_bank
  let c := cells T;let r := DyadicReverse.circuit;let C := layout c r
  let inv : Layers := fun w t N => circInv (C w t N)
  obtain ⟨K,hK⟩ := count T
  have pc : printed C := print_pair T _ raw_pt _ (raw_eq T) K hK
  have pi : printed inv := by
    refine print_pair T (fun x => ClockAdjoint.inverse (raw x)) (ClockAdjoint.inverse_pt raw_pt) inv (fun w t N => by rw [raw_eq,ClockAdjoint.inverse_eq]) (7*K+1) ?_
    intro w t N
    have hh := (ClockAdjoint.inv_size (C w t N)).trans (Nat.mul_le_mul_left 7 (hK w t N))
    rw [←Nat.mul_assoc] at hh
    exact hh.trans (Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))))
  exact ⟨c,r,inv,pc,pi,fun w t N _ hn => ⟨ClockAdjoint.circUnitary_circInv _,DyadicReverse.reverse_spec w t N,cells_spec T w t N⟩⟩
end DyadicGateResult
end


open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicClock GL2QFT.Circuits.CyclicDyadic QAlgorithms QAlgorithms.Complexity ShorAlgorithms.QFT
open scoped Matrix

theorem solution : ∃ (c : Cells) (r d' : Layers),
    printed (layout c r) ∧ printed d' ∧ ∀ w t N [NeZero N],N≤2^w →
      circUnitary (d' w t N)=(circUnitary (layout c r w t N))ᴴ ∧
      (∀ a z : ZMod N,∀ b : CyclicDyadic.Bits t,act (circUnitary (r w t N)) (ket (frame w t N a z b))=ket (frame w t N a z (bitRev b))) ∧
      ∀ g : Gate t,valid g → ∀ a z : ZMod N,∀ b : CyclicDyadic.Bits t,
        ‖act (circUnitary (c w t N g)) (ket (frame w t N a z b))-
          plane w t N a z (applyGate g (basisState b))‖≤(1/2:ℝ)^(accuracy w t) := DyadicGateResult.result
