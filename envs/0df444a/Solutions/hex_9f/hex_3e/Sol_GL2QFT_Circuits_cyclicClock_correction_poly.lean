-- Prove2me | solution 1 for GL2QFT.Circuits.cyclicClock_correction_poly
-- status  : ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-11-30T07:13:58.269859+00:00
-- url     : https://prove2.me/submissions/2cd11855-2853-476e-82cd-5d2044a331eb

import Theorems.hex_2a.hex_09.Thm_GL2QFT_Circuits_cyclicProcessor_action_size
import Theorems.hex_35.hex_60.Thm_GL2QFT_Circuits_cyclicProcessor_printed
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Theorems.hex_5b.hex_3f.Thm_Turing_TM2ComputableInPolyTime_comp_of_polytime
import Theorems.hex_11.hex_97.Thm_QAlgorithms_DeWolf_clocked_tm2_polytime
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

/-! ### Part 3b: Multi-bit Combinators (`constBits`, `notBits`, `addBitsAux`, `subLtBits`, `muxBits`) -/

/-! ### Part 3c: Arithmetic Circuits (`mulBits`, `divModConstBits`, `roundDivConstBits`, `phaseDivBits`, `shiftModConstBits`) & Reversible Combinators -/

/-! `mulBits` -/

/-! `divModConstBits` (returns `(qBits, rBits)` with `q = A / N`, `r = A % N`) -/

/-! `roundDivConstBits`: computes `((a * N + 2^(t-1)) / 2^t) % 2^W` in `W` bits -/

/-! `shiftModConstBits`: computes `if y < N then (y ± (j % N)) % N else y` in `W` bits -/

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

@[fun_prop] theorem rgCnot_poly : Poly (fun x : ℕ × ℕ => rgCnot x.1 x.2) := by unfold rgCnot; fun_prop
@[fun_prop] theorem rgCnot_poly_comp {α : Type} [Coding α] {i j : α → ℕ} (hi : Poly i) (hj : Poly j) :
    Poly (fun x => rgCnot (i x) (j x)) :=
  Poly.comp (f := fun x : ℕ × ℕ => rgCnot x.1 x.2) rgCnot_poly (Poly.pair hi hj)

attribute [local irreducible] divModStep

attribute [local irreducible] divModConstBits
attribute [local irreducible] mulBitsStep

attribute [local irreducible] mulBits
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

/-! ### Part 2: Pure PolyPrograms for extracting `D.encData`, extracting `ones`, and right-shifting `encLayer` -/

open OAI.MetricKMedian.Binary.Automatic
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
end ModPhasePT
end

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open scoped BigOperators
namespace SeedControlledH
end SeedControlledH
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
end
set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicClock GL2QFT.Circuits.CyclicFrequency QAlgorithms QAlgorithms.Complexity
open SortToolbox SortToolbox.Engine
namespace ClockArith
def plain (hi : Bool) (w t a b j i : ℕ) : Bool :=
  if i< w then (if hi then b else a).testBit i else
  if i<2*w then (if hi then a else b).testBit (i-w) else
  if i< low w t then j.testBit (i-2*w) else false

lemma high_zero (hi : Bool) (w t a b j i : ℕ) (h : low w t≤ i) : plain hi w t a b j i=false := by
  have := h;unfold low at this;simp [plain,show ¬i< w by omega,show ¬i<2*w by omega,show ¬i< low w t by omega]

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

lemma printed_raw {C : Layers} (g : Str → List RawInstr) (hg : Poly g)
    (ge : ∀ w t N,g (input w t N)=(C w t N).map rawOfInstr)
    (K : ℕ) (hK : ∀ w t N,1≤ N → N≤2^w → (C w t N).length≤ K*(w+t+K+1)^K) : printed C := by
  let count := fun s => (g s).map (fun _ => true)
  let body := fun s => (g s).flatMap (encRawInstrP (limitTape s))
  have hc : Poly count := Poly.list_map (f:=fun (_ : Str) (_ : RawInstr) => true) (Automatic.Poly.const true) hg
  have hb : Poly body := by
    have hcap : Poly limitTape := by unfold limitTape;fun_prop
    exact Poly.list_flatMap (encRawInstrP_poly_comp (Poly.comp (f:=limitTape) hcap Poly.fst) Poly.snd) hg
  refine ⟨count,body,K,Fields.polyTime_of_automatic_str hc,Fields.polyTime_of_automatic_str hb,?_⟩
  intro w t N hn hf
  refine ⟨by simp [count,ge,List.map_const'],?_,hK w t N hn hf⟩
  have hl : host w t+4≤(limitTape (input w t N)).length := by simp [limitTape,h_len]
  unfold body;rw [ge,List.flatMap_map]
  have he : (encRawInstrP (limitTape (input w t N))) ∘ (@rawOfInstr (host w t))=encInstr := funext (encRawInstrP_eq _ hl)
  change List.flatMap ((encRawInstrP (limitTape (input w t N))) ∘ rawOfInstr) (C w t N)=_
  rw [he];rfl
end ClockArith
end
set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicClock QAlgorithms QAlgorithms.Complexity
open SortToolbox SortToolbox.Engine OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic ModPhasePT ClockPrinting ClockArith
open GL2QFT.Circuits.CyclicPhase (input)
namespace ClockCorrection
def left (w : ℕ) := List.range w
def right (w : ℕ) := (left w).map (w+·)
def exchange : Layers := fun w t _ => compileRaw (host w t) (swapPairsRaw (left w) (right w))
lemma right_mem (w i : ℕ) : i∈right w ↔ w≤ i ∧ i<2*w := by
  constructor
  · intro h;obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h;have := List.mem_range.mp hk;omega
  · rintro ⟨h1,h2⟩;exact List.mem_map.mpr ⟨i-w,List.mem_range.mpr (by omega),by omega⟩
lemma ex_action (w t N : ℕ) (a b : ZMod N) (j : ZMod (order t)) :
    act (circUnitary (exchange w t N)) (ket (word w t N a b j))=ket (word w t N b a j) := by
  have dis : ∀ x∈left w,∀ y∈right w,x≠y := fun x hx y hy => ne_of_lt ((List.mem_range.mp hx).trans_le ((right_mem w y).mp hy).1)
  have hh : 2*w≤ host w t := by unfold host;omega
  have hvalid := valid_swapPairsRaw (n:=host w t) (xs:=left w) (ys:=right w)
    (fun i hi => (List.mem_range.mp hi).trans_le (by omega)) (fun i hi => ((right_mem _ _).mp hi).2.trans_le hh) dis
  unfold exchange;rw [act_compileRaw_ket _ hvalid]
  apply congrArg ket;funext i
  let old := extendQ (word w t N a b j)
  have oldeq (k : ℕ) (hk : k< host w t) : old k=plain false w t a.val b.val j.val k := by
    simp only [old,extendQ,dif_pos hk];exact word_plain false w t N a b j ⟨k,hk⟩
  have hn : (left w).length=(right w).length := by simp [left,right]
  have H := evalRaw_swapPairsRaw hn List.nodup_range (List.Nodup.map (fun _ _ h => Nat.add_left_cancel h) List.nodup_range) dis old
  change evalRaw (swapPairsRaw (left w) (right w)) old i.val=_
  rw [show word w t N b a j i=plain false w t b.val a.val j.val i.val from word_plain false w t N b a j i]
  by_cases h : i.val< w
  · have E := (H.1 i.val (by simpa [left] using h)).1
    simp only [left,right,List.getElem_map,List.getElem_range] at E ⊢
    rw [E,oldeq (w+i.val) (by omega)];simp [plain,h,show ¬w+i.val< w by omega,show w+i.val<2*w by omega]
  · by_cases H' : i.val<2*w
    · have hk : i.val-w< w := by omega
      have E := (H.1 (i.val-w) (by simpa [left] using hk)).2
      simp only [left,right,List.getElem_map,List.getElem_range,show w+(i.val-w)=i.val by omega] at E ⊢
      rw [E,oldeq _ (by omega)];simp [plain,hk,h,H']
    · rw [H.2 _ (by simpa [left] using h) (by rw [right_mem];omega),oldeq _ i.isLt]
      simp [plain,h,H']
def rawEx (s : Str) :=
  let w := (wTape s).length
  compileRawP (hTape s).length (swapPairsRawP (left w) (right w))
lemma ex_print : printed exchange := by
  have hleft := indices_pt (w_pt (s:=id) Poly.identity)
  have hraw : Poly rawEx := by
    unfold rawEx left right;apply compileRawP_poly_comp (by fun_prop);apply swapPairsRawP_poly_comp hleft
    apply Poly.list_map _ hleft;fun_prop
  refine printed_raw rawEx hraw ?_ 100 ?_
  · intro w t N;have H := tapes w t N;simp only [rawEx,H.1,List.length_replicate,h_len,exchange,swapPairsRawP_eq,compileRawP_eq]
  · intro w t N _ _
    have E := compileRaw_length_le (host w t) (swapPairsRaw (left w) (right w))
    have hlen : (left w).length=(right w).length := by simp [left,right]
    rw [swapPairGates_length _ _ hlen,show ccx3.length=24 from by decide] at E
    change (exchange w t N).length≤_ at E
    simp only [left,List.length_range] at E
    let B := w+t+100+1
    have hB : B≤ B^100 := by simpa using Nat.pow_le_pow_right (n:=B) (by dsimp [B];omega) (show 1≤100 by decide)
    apply (show (exchange w t N).length≤100*B by dsimp [B];omega).trans (Nat.mul_le_mul_left _ hB)
theorem result : ∃ s t' : Layers, printed s ∧ printed t' ∧ ∀ w t N [NeZero N],N≤2^w →
    ∀ a z : ZMod N,∀ j : ZMod (order t),act (circUnitary (s w t N)) (ket (word w t N a z j))=
      ket (word w t N (a-CyclicFrequency.readout N (order t) j) z j) ∧
      act (circUnitary (t' w t N)) (ket (word w t N a z j))=ket (word w t N z a j) := by
  refine ⟨circuit false,exchange,(cyclicProcessor_printed false).1,ex_print,?_⟩
  intro w t N _ hn a z j;exact ⟨(cyclicProcessor_action_size false w t N hn).2 a z j,ex_action w t N a z j⟩
end ClockCorrection
end

open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicClock QAlgorithms QAlgorithms.Complexity

theorem solution : ∃ s t' : Layers, printed s ∧ printed t' ∧
    ∀ w t N [NeZero N],N≤2^w → ∀ a z : ZMod N, ∀ j : ZMod (order t),
      act (circUnitary (s w t N)) (ket (word w t N a z j))=
        ket (word w t N (a-CyclicFrequency.readout N (order t) j) z j) ∧
      act (circUnitary (t' w t N)) (ket (word w t N a z j))=ket (word w t N z a j) := ClockCorrection.result
