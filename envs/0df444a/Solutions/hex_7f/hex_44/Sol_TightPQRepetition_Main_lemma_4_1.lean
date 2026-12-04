-- Prove2me | solution 1 for TightPQRepetition.Main.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T13:36:47.031156+00:00
-- url     : https://prove2.me/submissions/dbece7a0-df66-437e-971e-7de8e4935a17

import Mathlib
import Definitions.hex_98.hex_5e.Def_TightPQRepetition_Main_Complexity
import Definitions.hex_60.hex_a1.Def_TightPQRepetition_Main_Quantum
import Definitions.hex_dd.hex_87.Def_TightPQRepetition_Main_Preprocess
import Definitions.hex_68.hex_26.Def_TightPQRepetition_Main_Oracle

section
set_option autoImplicit false

/-! A small circuit-building library for `ComputedBySize`: netlists (`Net`), finite-state
transducers (`transducer_computedBySize`) and composition (`computedBySize_comp`). -/

namespace TightPQRepetition.Main.Dev.Circ

open TightPQRepetition.Main MIPRE.SAT

/-! ## Semantics of gate lists -/

/-! ## Netlists -/

/-! ## `Net` and `ComputedBySize` -/

/-! ## The `packOne` encoding -/

/-! ## Composition -/

/-! ## Finite-state transducers -/

section Machine

variable {N M : ℕ} (δ : Fin N → Bool → Fin N) (E : Fin N → Bool → Fin M → Bool) (q0 : Fin N)

end Machine

section Transducer

variable {σ : Type} (δ : σ → Bool → σ) (out : σ → Bool → Bits)

end Transducer

/-! ## Polynomial bounds -/

theorem polyBound_const (c : ℕ) : PolyBound (fun _ => c) := ⟨Polynomial.C c, fun _ => by simp⟩

theorem polyBound_add {f g : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => f n + g n) := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P + Q, fun n => by simpa using add_le_add (hP n) (hQ n)⟩

theorem polyBound_mul {f g : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => f n * g n) := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P * Q, fun n => by simpa using Nat.mul_le_mul (hP n) (hQ n)⟩

theorem polyBound_pow {f : ℕ → ℕ} (hf : PolyBound f) (k : ℕ) : PolyBound (fun n => f n ^ k) := by
  obtain ⟨P, hP⟩ := hf
  exact ⟨P ^ k, fun n => by simpa using Nat.pow_le_pow_left (hP n) k⟩

end TightPQRepetition.Main.Dev.Circ
end

section
set_option autoImplicit false

/-! Reversible simulation of netlists by circuits over `smallGates`, and precomposition of a
quantum distinguisher with a polynomial-size classical map (`exists_precompose`). -/

namespace TightPQRepetition.Main.Dev.Rev

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ

/-! ## The action of embedded operators on vectors -/

lemma embedOp_mulVec {k n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n)
    (v : Qubits n → ℂ) (y : Qubits n) :
    (embedOp M w *ᵥ v) y = ∑ u : Qubits k, M (y ∘ w) u * v (Function.extend w u y) := by
  classical
  have hfw : ∀ u : Qubits k, Function.extend w u y ∘ w = u := fun u =>
    funext fun b => w.injective.extend_apply u y b
  have hfo : ∀ (u : Qubits k) a, a ∉ Set.range w → Function.extend w u y a = y a :=
    fun u a ha => Function.extend_apply' u y a ha
  have hinj : Function.Injective (fun u : Qubits k => Function.extend w u y) := fun u u' h => by
    rw [← hfw u, ← hfw u']; exact congrArg (fun f => f ∘ w) h
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ
    (Finset.univ.image fun u : Qubits k => Function.extend w u y))]
  · rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    refine Finset.sum_congr rfl fun u _ => ?_
    have h1 : ∀ a : Fin n, a ∉ Set.range w → y a = Function.extend w u y a :=
      fun a ha => (hfo u a ha).symm
    simp only [embedOp, Matrix.of_apply]
    rw [if_pos h1, hfw]
  · intro z _ hz
    simp only [embedOp, Matrix.of_apply]
    rw [if_neg, zero_mul]
    intro h1
    apply hz
    refine Finset.mem_image.2 ⟨z ∘ w, Finset.mem_univ _, ?_⟩
    funext a
    by_cases ha : a ∈ Set.range w
    · obtain ⟨b, rfl⟩ := ha
      exact w.injective.extend_apply _ _ _
    · rw [hfo _ a ha]; exact h1 a ha

/-- The permutation matrix of a map. -/
def permMat {ι : Type*} [DecidableEq ι] (f : ι → ι) : Matrix ι ι ℂ :=
  Matrix.of fun y z => if y = f z then 1 else 0

lemma permMat_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ι)
    (hf : Function.Involutive f) : permMat f ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext y z
  simp only [Matrix.mul_apply, Matrix.star_apply, permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (f y)]
  · by_cases h : y = z
    · subst h; simp
    · rw [if_pos rfl, if_neg (fun e => h (hf.injective e)), Matrix.one_apply_ne h]
      simp
  · intro b _ hb
    rw [if_neg hb]; simp
  · simp

lemma permMat_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ι)
    (hf : Function.Involutive f) (v : ι → ℂ) (y : ι) : (permMat f *ᵥ v) y = v (f y) := by
  simp only [Matrix.mulVec, dotProduct, permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (f y)]
  · rw [if_pos (hf y).symm, one_mul]
  · intro b _ hb
    rw [if_neg, zero_mul]
    intro h
    exact hb (by rw [h, hf])
  · simp

lemma embed_perm {k n : ℕ} (f : Qubits k → Qubits k) (hf : Function.Involutive f)
    (w : Fin k ↪ Fin n) (v : Qubits n → ℂ) (y : Qubits n) :
    (embedOp (permMat f) w *ᵥ v) y = v (Function.extend w (f (y ∘ w)) y) := by
  rw [embedOp_mulVec, Finset.sum_eq_single (f (y ∘ w))]
  · simp only [permMat, Matrix.of_apply]
    rw [if_pos (hf (y ∘ w)).symm, one_mul]
  · intro b _ hb
    simp only [permMat, Matrix.of_apply]
    rw [if_neg, zero_mul]
    intro h
    exact hb (by rw [h, hf])
  · simp

lemma embed_diag {k n : ℕ} (d : Qubits k → ℂ) (w : Fin k ↪ Fin n) (v : Qubits n → ℂ)
    (y : Qubits n) : (embedOp (Matrix.diagonal d) w *ᵥ v) y = d (y ∘ w) * v y := by
  rw [embedOp_mulVec, Finset.sum_eq_single (y ∘ w)]
  · rw [Matrix.diagonal_apply_eq]
    congr 2
    funext a
    by_cases ha : a ∈ Set.range w
    · obtain ⟨b, rfl⟩ := ha
      exact w.injective.extend_apply _ _ _
    · exact Function.extend_apply' _ _ _ ha
  · intro b _ hb
    rw [Matrix.diagonal_apply_ne _ (Ne.symm hb), zero_mul]
  · simp

/-! ## Wires -/

def wire1 {n : ℕ} (t : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => t, fun a b _ => Subsingleton.elim a b⟩

def wire2 {n : ℕ} (c t : Fin n) (h : c ≠ t) : Fin 2 ↪ Fin n :=
  ⟨![c, t], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩

lemma extend_wire1 {n : ℕ} (t : Fin n) (u : Qubits 1) (y : Qubits n) :
    Function.extend (wire1 t) u y = Function.update y t (u 0) := by
  funext a
  by_cases ha : a = t
  · subst ha
    rw [Function.update_self]
    exact (wire1 a).injective.extend_apply u y 0
  · rw [Function.update_of_ne ha]
    exact Function.extend_apply' _ _ _ (fun ⟨_, h⟩ => ha h.symm)

lemma extend_wire2 {n : ℕ} (c t : Fin n) (h : c ≠ t) (u : Qubits 2) (y : Qubits n) :
    Function.extend (wire2 c t h) u y = Function.update (Function.update y c (u 0)) t (u 1) := by
  funext a
  by_cases ht : a = t
  · subst ht
    rw [Function.update_self]
    exact (wire2 c a h).injective.extend_apply u y 1
  · rw [Function.update_of_ne ht]
    by_cases hc : a = c
    · subst hc
      rw [Function.update_self]
      exact (wire2 a t h).injective.extend_apply u y 0
    · rw [Function.update_of_ne hc]
      refine Function.extend_apply' _ _ _ (fun ⟨i, hi⟩ => ?_)
      fin_cases i
      · exact hc hi.symm
      · exact ht hi.symm

/-! ## Gates -/

@[simp] lemma wire1_apply {n : ℕ} (t : Fin n) (i : Fin 1) : wire1 t i = t := rfl

@[simp] lemma wire2_zero {n : ℕ} (c t : Fin n) (h : c ≠ t) : wire2 c t h 0 = c := rfl

@[simp] lemma wire2_one {n : ℕ} (c t : Fin n) (h : c ≠ t) : wire2 c t h 1 = t := rfl

def notBits (y : Qubits 1) : Qubits 1 := fun i => !y i

def cxBits (y : Qubits 2) : Qubits 2 := ![y 0, xor (y 1) (y 0)]

lemma notBits_inv : Function.Involutive notBits := fun y => by
  funext i; simp [notBits]

lemma cxBits_inv : Function.Involutive cxBits := fun y => by
  funext i
  fin_cases i <;> simp [cxBits]

def xG : Gate := ⟨1, permMat notBits⟩

def cxG : Gate := ⟨2, permMat cxBits⟩

noncomputable def hG : Gate := Gate.ofMatrix1 QAlgorithms.hadamard

def csDiag (s : ℂ) (y : Qubits 2) : ℂ := if y 0 && y 1 then s else 1

def csG (s : ℂ) : Gate := ⟨2, Matrix.diagonal (csDiag s)⟩

lemma xG_mem : xG ∈ smallGates := ⟨by show 1 ≤ 2; omega, permMat_unitary _ notBits_inv⟩

lemma cxG_mem : cxG ∈ smallGates := ⟨le_rfl, permMat_unitary _ cxBits_inv⟩

lemma csG_mem (s : ℂ) (hs : star s * s = 1) : csG s ∈ smallGates := by
  refine ⟨le_rfl, ?_⟩
  show Matrix.diagonal (csDiag s) ∈ Matrix.unitaryGroup (Qubits 2) ℂ
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext y
  simp only [Pi.star_apply, csDiag]
  split_ifs
  · exact hs
  · simp

lemma hG_mem : hG ∈ smallGates := by
  refine ⟨by show 1 ≤ 2; omega, ?_⟩
  show QAlgorithms.hadamard.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0) ∈
    Matrix.unitaryGroup (Qubits 1) ℂ
  have hh : star QAlgorithms.hadamard = QAlgorithms.hadamard := by
    ext a b
    cases a <;> cases b <;> simp [QAlgorithms.hadamard, Complex.conj_ofReal]
  have e : (fun b : Qubits 1 => b 0) = (Equiv.funUnique (Fin 1) Bool) := rfl
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, e,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, ← Matrix.star_eq_conjTranspose, hh,
    hadamard_mul_self, Matrix.submatrix_one_equiv]

def xApp {n : ℕ} (t : Fin n) : GateApp smallGates n := ⟨xG, xG_mem, wire1 t⟩

def cxApp {n : ℕ} (c t : Fin n) (h : c ≠ t) : GateApp smallGates n := ⟨cxG, cxG_mem, wire2 c t h⟩

noncomputable def hApp {n : ℕ} (t : Fin n) : GateApp smallGates n := ⟨hG, hG_mem, wire1 t⟩

def csApp {n : ℕ} (s : ℂ) (hs : star s * s = 1) (c t : Fin n) (h : c ≠ t) :
    GateApp smallGates n := ⟨csG s, csG_mem s hs, wire2 c t h⟩

/-! ## Circuit actions -/

/-- The circuit `c` acts on state vectors by `v ↦ v ∘ f`. -/
def Acts {n : ℕ} (c : QCircuit n) (f : Qubits n → Qubits n) : Prop :=
  ∀ v : Qubits n → ℂ, c.unitary *ᵥ v = fun y => v (f y)

/-- The circuit `c` maps the basis state `y` to the basis state `y'`. -/
def Maps {n : ℕ} (c : QCircuit n) (y y' : Qubits n) : Prop :=
  c.unitary *ᵥ Pi.single y 1 = Pi.single y' 1

lemma unitary_append {n : ℕ} (c d : QCircuit n) :
    Circuit.unitary (c ++ d) = Circuit.unitary d * Circuit.unitary c := by
  simp [Circuit.unitary]

lemma unitary_cons {n : ℕ} (g : GateApp smallGates n) (c : QCircuit n) :
    Circuit.unitary (g :: c) = Circuit.unitary c * embedOp g.gate.mat g.wires := by
  simp [Circuit.unitary]

lemma unitary_nil {n : ℕ} : Circuit.unitary ([] : QCircuit n) = 1 := rfl

lemma Maps.nil {n : ℕ} (y : Qubits n) : Maps ([] : QCircuit n) y y := by
  unfold Maps
  rw [unitary_nil, Matrix.one_mulVec]

lemma Maps.append {n : ℕ} {c d : QCircuit n} {y y' y'' : Qubits n} (h : Maps c y y')
    (k : Maps d y' y'') : Maps (c ++ d) y y'' := by
  unfold Maps at *
  rw [unitary_append, ← Matrix.mulVec_mulVec, h, k]

lemma Acts.maps {n : ℕ} {c : QCircuit n} {f : Qubits n → Qubits n} (h : Acts c f)
    (hf : Function.Involutive f) (y : Qubits n) : Maps c y (f y) := by
  unfold Maps
  rw [h]
  funext z
  simp only [Pi.single_apply]
  by_cases e : f z = y
  · rw [if_pos e, if_pos (by rw [← e, hf])]
  · rw [if_neg e, if_neg]
    rintro rfl
    exact e (hf y)

/-- `c` xors the value `h y` into the wire `t`. -/
def XorsInto {n : ℕ} (c : QCircuit n) (t : Fin n) (h : Qubits n → Bool) : Prop :=
  Acts c (fun y => Function.update y t (xor (y t) (h y)))

/-- `h` does not read the wire `t`. -/
def Ignores {n : ℕ} (h : Qubits n → Bool) (t : Fin n) : Prop :=
  ∀ y b, h (Function.update y t b) = h y

lemma XorsInto.maps {n : ℕ} {c : QCircuit n} {t : Fin n} {h : Qubits n → Bool}
    (hc : XorsInto c t h) (hi : Ignores h t) (y : Qubits n) :
    Maps c y (Function.update y t (xor (y t) (h y))) := by
  refine Acts.maps hc (fun z => ?_) y
  simp [hi z]

lemma xApp_xors {n : ℕ} (t : Fin n) : XorsInto [xApp t] t (fun _ => true) := by
  intro v
  funext y
  rw [unitary_cons, unitary_nil, one_mul]
  show (embedOp (permMat notBits) (wire1 t) *ᵥ v) y = _
  rw [embed_perm _ notBits_inv, extend_wire1]
  simp [notBits]

lemma cxApp_xors {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    XorsInto [cxApp c t h] t (fun y => y c) := by
  intro v
  funext y
  rw [unitary_cons, unitary_nil, one_mul]
  show (embedOp (permMat cxBits) (wire2 c t h) *ᵥ v) y = _
  rw [embed_perm _ cxBits_inv, extend_wire2]
  have e0 : cxBits (y ∘ wire2 c t h) 0 = y c := by simp [cxBits]
  have e1 : cxBits (y ∘ wire2 c t h) 1 = xor (y t) (y c) := by simp [cxBits]
  rw [e0, e1, Function.update_eq_self]

lemma csApp_mulVec {n : ℕ} (s : ℂ) (hs : star s * s = 1) (c t : Fin n) (h : c ≠ t)
    (v : Qubits n → ℂ) (y : Qubits n) :
    (embedOp (csApp s hs c t h).gate.mat (csApp s hs c t h).wires *ᵥ v) y =
      (if y c && y t then s else 1) * v y := by
  show (embedOp (Matrix.diagonal (csDiag s)) (wire2 c t h) *ᵥ v) y = _
  rw [embed_diag]
  simp [csDiag]

lemma hApp_mulVec {n : ℕ} (t : Fin n) (v : Qubits n → ℂ) (y : Qubits n) :
    (embedOp (hApp t).gate.mat (hApp t).wires *ᵥ v) y =
      ∑ b : Bool, QAlgorithms.hadamard (y t) b * v (Function.update y t b) := by
  show (embedOp hG.mat (wire1 t) *ᵥ v) y = _
  refine (embedOp_mulVec (k := 1) _ _ _ _).trans ?_
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ (fun u => ?_)
  rw [extend_wire1]
  rfl

lemma cx_mulVec {n : ℕ} (c t : Fin n) (h : c ≠ t) (v : Qubits n → ℂ) (y : Qubits n) :
    (embedOp (cxApp c t h).gate.mat (cxApp c t h).wires *ᵥ v) y =
      v (Function.update y t (xor (y t) (y c))) := by
  have := congrFun (cxApp_xors c t h v) y
  rwa [unitary_cons, unitary_nil, one_mul] at this

lemma I_unit : star Complex.I * Complex.I = 1 := by simp

lemma negI_unit : star (-Complex.I) * (-Complex.I) = 1 := by simp

/-- Toffoli from Hadamards, controlled phases and CNOTs. -/
noncomputable def toffoli {n : ℕ} (a b t : Fin n) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    QCircuit n :=
  [hApp t, csApp Complex.I I_unit b t hbt, cxApp a b hab,
    csApp (-Complex.I) negI_unit b t hbt, cxApp a b hab, csApp Complex.I I_unit a t hat, hApp t]

lemma toffoli_xors {n : ℕ} (a b t : Fin n) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    XorsInto (toffoli a b t hab hat hbt) t (fun y => y a && y b) := by
  intro v
  simp only [toffoli, unitary_cons, unitary_nil, one_mul, ← Matrix.mulVec_mulVec]
  generalize hw : embedOp (hApp t).gate.mat (hApp t).wires *ᵥ v = w
  -- the middle part is the diagonal CCZ
  have mid : ∀ w : Qubits n → ℂ,
      embedOp (csApp Complex.I I_unit a t hat).gate.mat (csApp Complex.I I_unit a t hat).wires *ᵥ
        (embedOp (cxApp a b hab).gate.mat (cxApp a b hab).wires *ᵥ
          (embedOp (csApp (-Complex.I) negI_unit b t hbt).gate.mat
              (csApp (-Complex.I) negI_unit b t hbt).wires *ᵥ
            (embedOp (cxApp a b hab).gate.mat (cxApp a b hab).wires *ᵥ
              (embedOp (csApp Complex.I I_unit b t hbt).gate.mat
                (csApp Complex.I I_unit b t hbt).wires *ᵥ w)))) =
      fun y => (if y a && y b && y t then -1 else 1) * w y := by
    intro w
    funext y
    rw [csApp_mulVec, cx_mulVec, csApp_mulVec, cx_mulVec, csApp_mulVec]
    have hba : b ≠ a := hab.symm
    have htb : t ≠ b := hbt.symm
    have e : Function.update (Function.update y b (xor (y b) (y a))) b
        (xor ((Function.update y b (xor (y b) (y a))) b)
          ((Function.update y b (xor (y b) (y a))) a)) = y := by
      rw [Function.update_self, Function.update_of_ne hab, Function.update_idem]
      have : xor (xor (y b) (y a)) (y a) = y b := by cases y a <;> cases y b <;> rfl
      rw [this, Function.update_eq_self]
    rw [e, Function.update_self, Function.update_of_ne htb, ← mul_assoc, ← mul_assoc]
    congr 1
    cases y a <;> cases y b <;> cases y t <;> simp
  rw [mid w]
  funext y
  rw [hApp_mulVec]
  subst hw
  simp only [hApp_mulVec, Function.update_self, Function.update_idem,
    Function.update_of_ne hat, Function.update_of_ne hbt]
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have key : ∀ (p q r : Bool) (f : Bool → ℂ),
      ∑ c : Bool, QAlgorithms.hadamard r c * ((if p && q && c then (-1 : ℂ) else 1) *
        ∑ d : Bool, QAlgorithms.hadamard c d * f d) = f (xor r (p && q)) := by
    intro p q r f
    have h3 : ∀ z : ℂ, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * z) = 2⁻¹ * z :=
      fun z => by rw [← mul_assoc, h2]
    cases p <;> cases q <;> cases r <;>
      simp [Fintype.sum_bool, QAlgorithms.hadamard, mul_add, mul_left_comm, h3, h2] <;> ring
  exact key (y a) (y b) (y t) (fun d => v (Function.update y t d))

/-! ## Netlist simulation -/

/-! ## Copying classical values into wires -/

lemma flipMask_iff {n : ℕ} (w : List (Fin n)) (x : Bits) (a : Fin n) :
    flipMask w x a = true ↔ ∃ i : ℕ, w[i]? = some a ∧ x[i]? = some true := by
  unfold flipMask
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨p, b⟩, hp, h⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hp
    exact ⟨i, (List.getElem?_zip_eq_some.1 hi)⟩
  · rintro ⟨i, h1, h2⟩
    refine ⟨(a, true), List.mem_iff_getElem?.2 ⟨i, ?_⟩, by simp⟩
    exact List.getElem?_zip_eq_some.2 ⟨h1, h2⟩

lemma flipMask_notMem {n : ℕ} (w : List (Fin n)) (x : Bits) (a : Fin n) (h : a ∉ w) :
    flipMask w x a = false := by
  rw [Bool.eq_false_iff, Ne, flipMask_iff]
  rintro ⟨i, h1, _⟩
  exact h (List.mem_of_getElem? h1)

/-! ## Running a circuit on a sub-register -/

/-- The vector on the big register that is `φ` on the wires `e` and the basis state `base`
elsewhere. -/
def lift {k n : ℕ} (e : Fin k ↪ Fin n) (base : Qubits n) (φ : Qubits k → ℂ) : Qubits n → ℂ :=
  fun y => if ∀ a, a ∉ Set.range e → y a = base a then φ (y ∘ e) else 0

lemma lift_extend {k n : ℕ} (e : Fin k ↪ Fin n) (base : Qubits n) (φ : Qubits k → ℂ)
    (z : Qubits k) : lift e base φ (Function.extend e z base) = φ z := by
  unfold lift
  have h : ∀ a, a ∉ Set.range e → Function.extend e z base a = base a :=
    fun a ha => Function.extend_apply' _ _ _ ha
  rw [if_pos h]
  congr 1
  funext b
  exact e.injective.extend_apply _ _ _

lemma eq_extend {k n : ℕ} (e : Fin k ↪ Fin n) (base y : Qubits n)
    (h : ∀ a, a ∉ Set.range e → y a = base a) : Function.extend e (y ∘ e) base = y := by
  funext a
  by_cases ha : a ∈ Set.range e
  · obtain ⟨b, rfl⟩ := ha
    exact e.injective.extend_apply _ _ _
  · rw [Function.extend_apply' _ _ _ ha, h a ha]

lemma lift_eq_sum {k n : ℕ} (e : Fin k ↪ Fin n) (base : Qubits n) (φ : Qubits k → ℂ) :
    lift e base φ = ∑ z : Qubits k, φ z • Pi.single (Function.extend e z base) (1 : ℂ) := by
  funext y
  rw [Finset.sum_apply]
  by_cases h : ∀ a, a ∉ Set.range e → y a = base a
  · rw [Finset.sum_eq_single (y ∘ e)]
    · rw [Pi.smul_apply, eq_extend e base y h, Pi.single_eq_same, smul_eq_mul, mul_one]
      exact if_pos h
    · intro z _ hz
      rw [Pi.smul_apply, Pi.single_eq_of_ne, smul_zero]
      intro e'
      apply hz
      funext b
      rw [e']
      exact (e.injective.extend_apply _ _ _).symm
    · simp
  · rw [lift, if_neg h, Finset.sum_eq_zero]
    intro z _
    rw [Pi.smul_apply, Pi.single_eq_of_ne, smul_zero]
    intro e'
    apply h
    intro a ha
    rw [e', Function.extend_apply' _ _ _ ha]

lemma embed_lift {k m n : ℕ} (M : Matrix (Qubits m) (Qubits m) ℂ) (w : Fin m ↪ Fin k)
    (e : Fin k ↪ Fin n) (base : Qubits n) (φ : Qubits k → ℂ) :
    embedOp M (w.trans e) *ᵥ lift e base φ = lift e base (embedOp M w *ᵥ φ) := by
  funext y
  rw [embedOp_mulVec]
  have key : ∀ u : Qubits m,
      lift e base φ (Function.extend (w.trans e) u y) =
        if ∀ a, a ∉ Set.range e → y a = base a then φ (Function.extend w u (y ∘ e)) else 0 := by
    intro u
    have off : ∀ a, a ∉ Set.range e → Function.extend (w.trans e) u y a = y a := by
      intro a ha
      refine Function.extend_apply' _ _ _ (fun ⟨i, hi⟩ => ha ⟨w i, hi⟩)
    have on : Function.extend (w.trans e) u y ∘ e = Function.extend w u (y ∘ e) := by
      funext b
      by_cases hb : b ∈ Set.range w
      · obtain ⟨i, rfl⟩ := hb
        rw [w.injective.extend_apply]
        exact (w.trans e).injective.extend_apply u y i
      · rw [Function.extend_apply' _ _ _ hb]
        exact Function.extend_apply' _ _ _ (fun ⟨i, hi⟩ => hb ⟨i, e.injective hi⟩)
    unfold lift
    rw [on]
    refine if_congr ?_ rfl rfl
    constructor
    · intro h a ha; rw [← off a ha]; exact h a ha
    · intro h a ha; rw [off a ha]; exact h a ha
  simp only [key]
  unfold lift
  split_ifs
  · rw [embedOp_mulVec]; rfl
  · simp

/-- A gate placed on the wires `e` of a bigger register. -/
def shiftGate {k n : ℕ} (e : Fin k ↪ Fin n) (g : GateApp smallGates k) : GateApp smallGates n :=
  ⟨g.gate, g.mem, g.wires.trans e⟩

lemma shift_lift {k n : ℕ} (c : QCircuit k) (e : Fin k ↪ Fin n) (base : Qubits n)
    (φ : Qubits k → ℂ) :
    Circuit.unitary (c.map (shiftGate e)) *ᵥ lift e base φ = lift e base (c.unitary *ᵥ φ) := by
  induction c generalizing φ with
  | nil => simp [unitary_nil]
  | cons g c ih =>
    rw [List.map_cons, unitary_cons, unitary_cons, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have : embedOp (shiftGate e g).gate.mat (shiftGate e g).wires *ᵥ lift e base φ =
        lift e base (embedOp g.gate.mat g.wires *ᵥ φ) := embed_lift _ _ _ _ _
    rw [this, ih]

lemma outcome_lift {k n : ℕ} (out : List (Fin k)) (r : Bits) (e : Fin k ↪ Fin n)
    (base : Qubits n) (φ : Qubits k → ℂ) :
    outcomeProj (out.map e) r *ᵥ lift e base φ = lift e base (outcomeProj out r *ᵥ φ) := by
  funext y
  unfold outcomeProj lift
  rw [Matrix.mulVec_diagonal, Matrix.mulVec_diagonal, List.map_map]
  split_ifs <;> simp

lemma norm_lift {k n : ℕ} (e : Fin k ↪ Fin n) (base : Qubits n) (φ : Qubits k → ℂ) :
    ‖(WithLp.toLp 2 (lift e base φ) : EuclideanSpace ℂ (Qubits n))‖ =
      ‖(WithLp.toLp 2 φ : EuclideanSpace ℂ (Qubits k))‖ := by
  classical
  have key : ∑ y, ‖lift e base φ y‖ ^ 2 = ∑ z, ‖φ z‖ ^ 2 := by
    have hinj : Function.Injective (fun z : Qubits k => Function.extend e z base) := by
      intro a b h
      funext i
      have := congrFun h (e i)
      simpa [e.injective.extend_apply] using this
    rw [← Finset.sum_subset (Finset.subset_univ
      (Finset.univ.image fun z : Qubits k => Function.extend e z base)),
      Finset.sum_image (fun a _ b _ h => hinj h)]
    · simp only [lift_extend]
    · intro y _ hy
      have : ¬ ∀ a, a ∉ Set.range e → y a = base a := fun h =>
        hy (Finset.mem_image.2 ⟨y ∘ e, Finset.mem_univ _, eq_extend e base y h⟩)
      have h0 : lift e base φ y = 0 := if_neg this
      rw [h0]; simp
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  exact congrArg Real.sqrt key

/-! ## Precomposition of a distinguisher -/

lemma loadX_mulVec {n : ℕ} (w : List (Fin n)) (x : Bits) (v : Qubits n → ℂ) (y : Qubits n) :
    (loadX w x *ᵥ v) y = v (fun a => xor (y a) (flipMask w x a)) := by
  have hf : Function.Involutive (fun z : Qubits n => fun a => xor (z a) (flipMask w x a)) := by
    intro z; funext a; simp
  exact permMat_mulVec _ hf v y

/-! ## Wirings: strings whose bits are constants or bits of a netlist output -/

end TightPQRepetition.Main.Dev.Rev
end

section
set_option autoImplicit false

namespace TightPQRepetition.Main.Dev.Prob

open QAlgorithms Matrix TightPQRepetition.Main

lemma embedOp_mul_eq {k n : ℕ} (A B : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp (A * B) w = embedOp A w * embedOp B w := by
  classical
  ext y z
  simp only [embedOp, Matrix.mul_apply, Matrix.of_apply]
  by_cases hyz : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos hyz]
    let f : Qubits k → Qubits n := fun u a =>
      if h : ∃ b, w b = a then u h.choose else y a
    have hfw : ∀ u, f u ∘ w = u := by
      intro u; funext b
      have h : ∃ b', w b' = w b := ⟨b, rfl⟩
      have : h.choose = b := w.injective h.choose_spec
      simp [f, h, this]
    have hfo : ∀ u a, a ∉ Set.range w → f u a = y a := by
      intro u a ha
      have : ¬ ∃ b, w b = a := fun h => ha h
      simp [f, this]
    have hinj : Function.Injective f := fun u v h => by
      rw [← hfw u, ← hfw v, h]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
    · rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      have h1 : ∀ a : Fin n, a ∉ Set.range w → y a = f u a := fun a ha => (hfo u a ha).symm
      have h2 : ∀ a : Fin n, a ∉ Set.range w → f u a = z a := fun a ha => by
        rw [hfo u a ha]; exact hyz a ha
      rw [if_pos h1, if_pos h2, hfw]
    · intro x _ hx
      by_cases h1 : ∀ a : Fin n, a ∉ Set.range w → y a = x a
      · exfalso; apply hx
        refine Finset.mem_image.2 ⟨x ∘ w, Finset.mem_univ _, ?_⟩
        funext a
        by_cases ha : ∃ b, w b = a
        · simp only [f, dif_pos ha, Function.comp_apply, ha.choose_spec]
        · rw [hfo _ a ha]; exact h1 a ha
      · rw [if_neg h1, zero_mul]
  · rw [if_neg hyz]
    symm
    refine Finset.sum_eq_zero (fun x _ => ?_)
    split_ifs with h1 h2
    · exact absurd (fun a ha => (h1 a ha).trans (h2 a ha)) hyz
    all_goals simp

lemma embedOp_star {k n : ℕ} (A : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    star (embedOp A w) = embedOp (star A) w := by
  classical
  ext y z
  simp only [embedOp, Matrix.star_apply, Matrix.of_apply]
  have : (∀ a : Fin n, a ∉ Set.range w → z a = y a) ↔ (∀ a : Fin n, a ∉ Set.range w → y a = z a) :=
    ⟨fun h a ha => (h a ha).symm, fun h a ha => (h a ha).symm⟩
  by_cases h : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos h, if_pos (this.2 h)]
  · rw [if_neg h, if_neg (mt this.1 h), star_zero]

lemma embedOp_unitary {k n : ℕ} {A : Matrix (Qubits k) (Qubits k) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp A w ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hA ⊢
  rw [embedOp_star, ← embedOp_mul_eq, hA, embedOp_one]

lemma norm_act_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (v : EuclideanSpace ℂ ι) :
    ‖act U v‖ = ‖v‖ := by
  have h : act U v = Matrix.toEuclideanLin U v := rfl
  have hU' : Uᴴ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.1 hU
    simpa [Matrix.star_eq_conjTranspose] using this
  have key : ‖act U v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [h, ← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      ← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    have : Matrix.toEuclideanLin Uᴴ (Matrix.toEuclideanLin U v) = v := by
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hU']
    rw [this]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 key

end TightPQRepetition.Main.Dev.Prob
end

section
set_option autoImplicit false

namespace TightPQRepetition.Main.Dev.L41

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Rev
open scoped ComplexConjugate

/-! ## Coordinates on `O R E I` -/

/-- The coordinates of the register `O R E I`. -/
def asm (c L i : ℕ) :
    Qubits 1 × Qubits c × Qubits L × Qubits i ≃ Qubits (OREIWires c L i) :=
  (Equiv.prodAssoc _ _ _).symm.trans <| (Equiv.prodAssoc _ _ _).symm.trans <|
    ((Equiv.prodCongr (Fin.appendEquiv 1 c) (Equiv.refl _)).prodCongr (Equiv.refl _)).trans <|
      ((Fin.appendEquiv (1 + c) L).prodCongr (Equiv.refl _)).trans (Fin.appendEquiv (1 + c + L) i)

lemma asm_apply (c L i : ℕ) (o : Qubits 1) (r : Qubits c) (e : Qubits L) (w : Qubits i) :
    asm c L i (o, r, e, w) = assemble o r e w := rfl

lemma slice_surj {c L i : ℕ} (z : Qubits (OREIWires c L i)) :
    ∃ o r e w, z = assemble o r e w := by
  obtain ⟨⟨o, r, e, w⟩, h⟩ := (asm c L i).surjective z
  exact ⟨o, r, e, w, h.symm⟩

@[simp] lemma sliceO_assemble {c L i : ℕ} (o : Qubits 1) (r : Qubits c) (e : Qubits L)
    (w : Qubits i) : sliceO (assemble o r e w) = o := by
  funext a; simp [sliceO, assemble, Fin.append_left]

@[simp] lemma sliceR_assemble {c L i : ℕ} (o : Qubits 1) (r : Qubits c) (e : Qubits L)
    (w : Qubits i) : sliceR (assemble o r e w) = r := by
  funext a; simp [sliceR, assemble, Fin.append_left, Fin.append_right]

@[simp] lemma sliceE_assemble {c L i : ℕ} (o : Qubits 1) (r : Qubits c) (e : Qubits L)
    (w : Qubits i) : sliceE (assemble o r e w) = e := by
  funext a; simp [sliceE, assemble, Fin.append_left, Fin.append_right]

@[simp] lemma sliceI_assemble {c L i : ℕ} (o : Qubits 1) (r : Qubits c) (e : Qubits L)
    (w : Qubits i) : sliceI (assemble o r e w) = w := by
  funext a; simp [sliceI, assemble, Fin.append_right]

/-- The register `O E I` (no coins). -/
abbrev K (L i : ℕ) := Qubits (OREIWires 0 L i)

def mk0 {L i : ℕ} (o : Qubits 1) (e : Qubits L) (w : Qubits i) : K L i :=
  assemble o (fun a => a.elim0) e w

lemma mk0_eta {L i : ℕ} (z : K L i) : mk0 (sliceO z) (sliceE z) (sliceI z) = z := by
  obtain ⟨o, r, e, w, rfl⟩ := slice_surj z
  have : r = fun a => a.elim0 := funext fun a => a.elim0
  subst this
  simp [mk0]

def asm0 (L i : ℕ) : Qubits 1 × Qubits L × Qubits i ≃ K L i where
  toFun p := mk0 p.1 p.2.1 p.2.2
  invFun z := (sliceO z, sliceE z, sliceI z)
  left_inv p := by simp [mk0]
  right_inv z := mk0_eta z

/-- The wires of `O E I` inside `O R E I`. -/
def ιfun (c L i : ℕ) : Fin (OREIWires 0 L i) → Fin (OREIWires c L i) :=
  Fin.addCases
    (Fin.addCases
      (Fin.addCases (fun o => Fin.castAdd i (Fin.castAdd L (Fin.castAdd c o)))
        (fun z => z.elim0))
      (fun e => Fin.castAdd i (Fin.natAdd (1 + c) e)))
    (fun w => Fin.natAdd (1 + c + L) w)

lemma assemble_ι {c L i : ℕ} (o : Qubits 1) (r : Qubits c) (e : Qubits L) (w : Qubits i)
    (a : Fin (OREIWires 0 L i)) : assemble o r e w (ιfun c L i a) = mk0 o e w a := by
  induction a using Fin.addCases with
  | left a =>
    induction a using Fin.addCases with
    | left a =>
      induction a using Fin.addCases with
      | left a =>
        unfold ιfun mk0 assemble
        rw [Fin.addCases_left, Fin.addCases_left, Fin.addCases_left]
        simp only [Fin.append_left]
      | right a => exact a.elim0
    | right a => simp [ιfun, mk0, assemble, Fin.append_left, Fin.append_right]
  | right a => simp [ιfun, mk0, assemble, Fin.append_right]

lemma ιfun_inj (c L i : ℕ) : Function.Injective (ιfun c L i) := by
  intro a b h
  let z0 : K L i := fun x => decide (x = a)
  have hz := mk0_eta z0
  have h1 := assemble_ι (c := c) (sliceO z0) (fun _ => false) (sliceE z0) (sliceI z0) a
  have h2 := assemble_ι (c := c) (sliceO z0) (fun _ => false) (sliceE z0) (sliceI z0) b
  rw [h, h2, hz] at h1
  simpa [z0, eq_comm] using h1

def ι (c L i : ℕ) : Fin (OREIWires 0 L i) ↪ Fin (OREIWires c L i) :=
  ⟨ιfun c L i, ιfun_inj c L i⟩

lemma assemble_comp_ι {c L i : ℕ} (o : Qubits 1) (r : Qubits c) (e : Qubits L) (w : Qubits i) :
    assemble o r e w ∘ ι c L i = mk0 o e w :=
  funext fun a => assemble_ι o r e w a

/-- The wire `b` of `R`. -/
def rWire (c L i : ℕ) (b : Fin c) : Fin (OREIWires c L i) :=
  Fin.castAdd i (Fin.castAdd L (Fin.natAdd 1 b))

lemma ι_ne_rWire {c L i : ℕ} (a : Fin (OREIWires 0 L i)) (b : Fin c) :
    ι c L i a ≠ rWire c L i b := by
  intro h
  have h1 := assemble_ι (c := c) (L := L) (i := i) (fun _ => false) (fun _ => false)
    (fun _ => false) (fun _ => false) a
  have h2 := assemble_ι (c := c) (L := L) (i := i) (fun _ => false) (fun _ => true)
    (fun _ => false) (fun _ => false) a
  change ιfun c L i a = rWire c L i b at h
  rw [h] at h1 h2
  have e : ∀ r : Qubits c, assemble (L := L) (i := i) (fun _ => false) r (fun _ => false)
      (fun _ => false) (rWire c L i b) = r b := by
    intro r; simp [assemble, rWire, Fin.append_left, Fin.append_right]
  rw [e] at h1 h2
  rw [← h2] at h1
  exact Bool.noConfusion h1

lemma exists_ι {c L i : ℕ} (x : Fin (OREIWires c L i)) (hx : ∀ b, x ≠ rWire c L i b) :
    ∃ x0, ι c L i x0 = x := by
  induction x using Fin.addCases with
  | left x =>
    induction x using Fin.addCases with
    | left x =>
      induction x using Fin.addCases with
      | left o =>
        refine ⟨Fin.castAdd i (Fin.castAdd L (Fin.castAdd 0 o)), ?_⟩
        show ιfun c L i _ = _
        simp only [ιfun, Fin.addCases_left]
      | right r => exact absurd rfl (hx r)
    | right e =>
      refine ⟨Fin.castAdd i (Fin.natAdd (1 + 0) e), ?_⟩
      show ιfun c L i _ = _
      simp only [ιfun, Fin.addCases_left, Fin.addCases_right]
  | right w =>
    refine ⟨Fin.natAdd (1 + 0 + L) w, ?_⟩
    show ιfun c L i _ = _
    simp only [ιfun, Fin.addCases_right]

lemma exists_wires {c L i k : ℕ} (w : Fin k ↪ Fin (OREIWires c L i))
    (hw : ∀ a, ∀ b : Fin c, w a ≠ rWire c L i b) :
    ∃ w0 : Fin k ↪ Fin (OREIWires 0 L i), w0.trans (ι c L i) = w := by
  choose f hf using fun a => exists_ι (w a) (hw a)
  refine ⟨⟨f, fun a b h => w.injective ?_⟩, ?_⟩
  · rw [← hf a, ← hf b, h]
  · ext a : 1; exact hf a

/-! ## Families indexed by the coins -/

/-- A family of vectors on `O E I`, one per coin string. -/
abbrev Fam (c L i : ℕ) := Qubits c → K L i → ℂ

noncomputable def sc (c : ℕ) : ℂ := ((((Real.sqrt 2) ^ c)⁻¹ : ℝ) : ℂ)

lemma sc_normSq (c : ℕ) : Complex.normSq (sc c) = ((2 : ℝ) ^ c)⁻¹ := by
  rw [sc, Complex.normSq_ofReal, ← mul_inv, ← mul_pow, Real.mul_self_sqrt (by norm_num)]

lemma sc_mul_self (c : ℕ) : sc c * sc c = ((2 : ℂ) ^ c)⁻¹ := by
  rw [sc, ← Complex.ofReal_mul, ← mul_inv, ← mul_pow, Real.mul_self_sqrt (by norm_num)]
  push_cast; rfl

lemma sc_conj (c : ℕ) : conj (sc c) = sc c := by simp only [sc, Complex.conj_ofReal]

/-- The state on `O R E I` of a family. -/
noncomputable def Φ {c L i : ℕ} (χ : Fam c L i) : Qubits (OREIWires c L i) → ℂ :=
  fun z => sc c * χ (sliceR z) (z ∘ ι c L i)

lemma Φ_assemble {c L i : ℕ} (χ : Fam c L i) (o : Qubits 1) (r : Qubits c) (e : Qubits L)
    (w : Qubits i) : Φ χ (assemble o r e w) = sc c * χ r (mk0 o e w) := by
  rw [Φ, sliceR_assemble, assemble_comp_ι]

def sq {α : Type*} [Fintype α] (v : α → ℂ) : ℝ := ∑ a, Complex.normSq (v a)

lemma sq_nonneg' {α : Type*} [Fintype α] (v : α → ℂ) : 0 ≤ sq v :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma sq_eq_norm {α : Type*} [Fintype α] (v : α → ℂ) :
    sq v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ α)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun a _ => Complex.normSq_eq_norm_sq _

noncomputable def fn2 {c L i : ℕ} (χ : Fam c L i) : ℝ := ((2 : ℝ) ^ c)⁻¹ * ∑ r, sq (χ r)

lemma sum_K {L i : ℕ} {M : Type*} [AddCommMonoid M] (f : K L i → M) :
    ∑ z, f z = ∑ o : Qubits 1, ∑ e : Qubits L, ∑ w : Qubits i, f (mk0 o e w) := by
  rw [← Equiv.sum_comp (asm0 L i), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

lemma sq_Φ {c L i : ℕ} (χ : Fam c L i) : sq (Φ χ) = fn2 χ := by
  unfold sq fn2 sq
  rw [← Equiv.sum_comp (asm c L i), Fintype.sum_prod_type, Finset.mul_sum]
  simp only [Fintype.sum_prod_type, asm_apply, Φ_assemble, map_mul, sc_normSq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [sum_K, Finset.mul_sum]
  simp only [Finset.mul_sum]

lemma embed_Φ {c L i k : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ)
    (w0 : Fin k ↪ Fin (OREIWires 0 L i)) (χ : Fam c L i) :
    embedOp M (w0.trans (ι c L i)) *ᵥ Φ χ = Φ (fun r => embedOp M w0 *ᵥ χ r) := by
  funext z
  rw [embedOp_mulVec]
  show _ = sc c * (embedOp M w0 *ᵥ χ (sliceR z)) (z ∘ ι c L i)
  unfold Φ
  rw [embedOp_mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hR : sliceR (Function.extend (w0.trans (ι c L i)) u z) = sliceR z := by
    funext b
    refine Function.extend_apply' _ _ _ (fun ⟨a, ha⟩ => ?_)
    exact ι_ne_rWire (w0 a) b ha
  have on : Function.extend (w0.trans (ι c L i)) u z ∘ ι c L i =
      Function.extend w0 u (z ∘ ι c L i) := by
    funext x
    by_cases hx : x ∈ Set.range w0
    · obtain ⟨a, rfl⟩ := hx
      rw [w0.injective.extend_apply]
      exact (w0.trans (ι c L i)).injective.extend_apply u z a
    · rw [Function.extend_apply' _ _ _ hx]
      exact Function.extend_apply' _ _ _
        (fun ⟨a, ha⟩ => hx ⟨a, (ι c L i).injective ha⟩)
  have he : z ∘ (w0.trans (ι c L i)) = (z ∘ ι c L i) ∘ w0 := rfl
  rw [hR, on, he]
  ring

lemma outcome_Φ {c L i : ℕ} (out0 : Fin (OREIWires 0 L i)) (χ : Fam c L i) :
    outcomeProj [ι c L i out0] [true] *ᵥ Φ χ =
      Φ (fun r => outcomeProj [out0] [true] *ᵥ χ r) := by
  funext z
  simp only [Φ, outcomeProj, Matrix.mulVec_diagonal, List.map_cons, List.map_nil,
    Function.comp]
  split_ifs <;> simp

/-! ## The reflection oracle -/

def flipO (o : Qubits 1) : Qubits 1 := fun a => !o a

lemma flipO_flipO (o : Qubits 1) : flipO (flipO o) = o := by
  funext a; simp [flipO]

/-- The reflection oracle on an arbitrary vector, in coordinates. -/
lemma refl_mulVec (c L i : ℕ) (f : Bits → Bits) (g : Qubits c → Qubits L)
    (hg : ∀ r, f (toBits r) = toBits (g r)) (ψ : Qubits (OREIWires c L i) → ℂ)
    (o : Qubits 1) (r : Qubits c) (e : Qubits L) (w : Qubits i) :
    (embedOp (reflectionOracle c L f) (oreWires c L i) *ᵥ ψ) (assemble o r e w) =
      ψ (assemble o r e w) + if e = g r then ((2 : ℂ) ^ c)⁻¹ *
        ∑ r' : Qubits c, (ψ (assemble (flipO o) r' (g r') w) - ψ (assemble o r' (g r') w))
        else 0 := by
  classical
  have amp : ∀ (r : Qubits c) (e : Qubits L),
      sampleAmp c L f r e = if e = g r then sc c else 0 := by
    intro r e
    unfold sampleAmp sc
    refine if_congr ?_ rfl rfl
    rw [hg]
    exact ⟨fun h => List.ofFn_injective h, fun h => by rw [h]⟩
  set y : Qubits (1 + c + L) := Fin.append (Fin.append o r) e with hy
  have hz : (assemble o r e w) ∘ oreWires c L i = y := by
    funext a
    show Fin.append y w (Fin.castAdd i a) = y a
    rw [Fin.append_left]
  have hext : ∀ u : Qubits (1 + c + L),
      Function.extend (oreWires c L i) u (assemble o r e w) = Fin.append u w := by
    intro u
    funext a
    induction a using Fin.addCases with
    | left a =>
      rw [Fin.append_left]
      exact (oreWires c L i).injective.extend_apply _ _ a
    | right a =>
      rw [Fin.append_right, Function.extend_apply']
      · show Fin.append y w (Fin.natAdd (1 + c + L) a) = w a
        rw [Fin.append_right]
      · rintro ⟨b, hb⟩
        have := congrArg Fin.val hb
        change b.val = 1 + c + L + a.val at this
        have := b.2
        omega
  have flag : ∀ (o : Qubits 1) (r : Qubits c) (e : Qubits L),
      oreFlag (Fin.append (Fin.append o r) e) = o 0 := by
    intro o r e
    unfold oreFlag
    rw [Fin.append_left, Fin.append_left]
  have coins : ∀ (o : Qubits 1) (r : Qubits c) (e : Qubits L),
      oreCoins (Fin.append (Fin.append o r) e) = r := by
    intro o r e; funext a
    unfold oreCoins
    rw [Fin.append_left, Fin.append_right]
  have samp : ∀ (o : Qubits 1) (r : Qubits c) (e : Qubits L),
      oreSample (Fin.append (Fin.append o r) e) = e := by
    intro o r e; funext a
    unfold oreSample
    rw [Fin.append_right]
  let E : Qubits 1 × Qubits c × Qubits L ≃ Qubits (1 + c + L) :=
    (Equiv.prodAssoc _ _ _).symm.trans <|
      ((Fin.appendEquiv 1 c).prodCongr (Equiv.refl _)).trans (Fin.appendEquiv (1 + c) L)
  have hE : ∀ p, E p = Fin.append (Fin.append p.1 p.2.1) p.2.2 := fun _ => rfl
  rw [embedOp_mulVec, hz]
  simp only [hext]
  have split : ∀ u : Qubits (1 + c + L),
      reflectionOracle c L f y u * ψ (Fin.append u w) =
        (1 : Matrix (Qubits (1 + c + L)) (Qubits (1 + c + L)) ℂ) y u * ψ (Fin.append u w) *
            (if oreFlag y = oreFlag u then 1 else 0) +
          (sampleAmp c L f (oreCoins y) (oreSample y) *
            conj (sampleAmp c L f (oreCoins u) (oreSample u))) *
            (if oreFlag y = oreFlag u then -ψ (Fin.append u w) else ψ (Fin.append u w)) := by
    intro u
    unfold reflectionOracle
    simp only [Matrix.of_apply]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun u _ => split u), Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single y]
    · simp [assemble, hy]
    · intro u _ hu
      rw [Matrix.one_apply_ne (Ne.symm hu)]; ring
    · simp
  · rw [← Equiv.sum_comp E, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, hE]
    have hyo : oreFlag y = o 0 := flag o r e
    have hyr : oreCoins y = r := coins o r e
    have hye : oreSample y = e := samp o r e
    simp only [hyo, hyr, hye, flag, coins, samp, amp]
    have inner : ∀ (o' : Qubits 1) (r' : Qubits c),
        (∑ e' : Qubits L, (if e = g r then sc c else 0) *
            conj (if e' = g r' then sc c else 0) *
            (if o 0 = o' 0 then -ψ (Fin.append (Fin.append (Fin.append o' r') e') w)
              else ψ (Fin.append (Fin.append (Fin.append o' r') e') w))) =
          (if e = g r then ((2 : ℂ) ^ c)⁻¹ else 0) *
            (if o 0 = o' 0 then -ψ (assemble o' r' (g r') w)
              else ψ (assemble o' r' (g r') w)) := by
      intro o' r'
      rw [Finset.sum_eq_single (g r')]
      · rw [if_pos rfl, sc_conj]
        split_ifs <;> simp [← sc_mul_self, assemble]
      · intro e' _ he'
        rw [if_neg he']; simp
      · simp
    simp only [inner]
    have two : ∀ T : Qubits 1 → ℂ, ∑ o', T o' = T o + T (flipO o) := by
      intro T
      have ne : o ≠ flipO o := fun h => by
        have := congrFun h 0
        simp [flipO] at this
      have : (Finset.univ : Finset (Qubits 1)) = {o, flipO o} := by
        symm
        apply Finset.eq_univ_of_card
        rw [Finset.card_pair ne]
        simp [Qubits]
      rw [this, Finset.sum_pair ne]
    rw [two]
    have f1 : (o 0 = flipO o 0) = False := by simp [flipO]
    simp only [f1, if_true, if_false]
    split_ifs
    · rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun r' _ => by ring
    · simp

/-- The average of the sample branches. -/
noncomputable def avg {c L i : ℕ} (g : Qubits c → Qubits L) (χ : Fam c L i) (o : Qubits 1)
    (w : Qubits i) : ℂ :=
  ((2 : ℂ) ^ c)⁻¹ * ∑ r, χ r (mk0 o (g r) w)

/-- The oracle call on families. -/
noncomputable def Q {c L i : ℕ} (g : Qubits c → Qubits L) (χ : Fam c L i) : Fam c L i :=
  fun r z => χ r z + if sliceE z = g r then
    avg g χ (flipO (sliceO z)) (sliceI z) - avg g χ (sliceO z) (sliceI z) else 0

lemma Q_mk0 {c L i : ℕ} (g : Qubits c → Qubits L) (χ : Fam c L i) (r : Qubits c) (o : Qubits 1)
    (e : Qubits L) (w : Qubits i) :
    Q g χ r (mk0 o e w) = χ r (mk0 o e w) +
      if e = g r then avg g χ (flipO o) w - avg g χ o w else 0 := by
  simp [Q, mk0]

lemma refl_Φ {c L i : ℕ} (f : Bits → Bits) (g : Qubits c → Qubits L)
    (hg : ∀ r, f (toBits r) = toBits (g r)) (χ : Fam c L i) :
    embedOp (reflectionOracle c L f) (oreWires c L i) *ᵥ Φ χ = Φ (Q g χ) := by
  funext z
  obtain ⟨o, r, e, w, rfl⟩ := slice_surj z
  rw [refl_mulVec c L i f g hg]
  simp only [Φ_assemble, Q_mk0, mul_add]
  congr 1
  split_ifs with h
  · unfold avg
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  · simp

/-! ## Abstract circuits on families -/

inductive Step (L i : ℕ) where
  | gate (a : GateApp smallGates (OREIWires 0 L i))
  | query

noncomputable def step {c L i : ℕ} (g : Qubits c → Qubits L) (s : Step L i) (χ : Fam c L i) :
    Fam c L i :=
  match s with
  | .gate a => fun r => embedOp a.gate.mat a.wires *ᵥ χ r
  | .query => Q g χ

noncomputable def run {c L i : ℕ} (g : Qubits c → Qubits L) :
    List (Step L i) → Fam c L i → Fam c L i
  | [], χ => χ
  | s :: l, χ => run g l (step g s χ)

lemma step_sub {c L i : ℕ} (g : Qubits c → Qubits L) (s : Step L i) (χ χ' : Fam c L i) :
    step g s (χ - χ') = step g s χ - step g s χ' := by
  cases s with
  | gate a =>
    funext r
    exact Matrix.mulVec_sub _ _ _
  | query =>
    funext r z
    have e : ∀ o w, avg g (χ - χ') o w = avg g χ o w - avg g χ' o w := by
      intro o w
      simp only [avg, Pi.sub_apply, Finset.sum_sub_distrib, mul_sub]
    simp only [step, Q, e, Pi.sub_apply]
    split_ifs <;> ring

lemma run_sub {c L i : ℕ} (g : Qubits c → Qubits L) (l : List (Step L i)) (χ χ' : Fam c L i) :
    run g l (χ - χ') = run g l χ - run g l χ' := by
  induction l generalizing χ χ' with
  | nil => rfl
  | cons s l ih => simp only [run, step_sub, ih]

lemma sum_flip (T : Qubits 1 → ℝ) (h : ∀ o, T o + T (flipO o) = 0) : ∑ o, T o = 0 := by
  have e : ∑ o, T (flipO o) = ∑ o, T o :=
    Equiv.sum_comp (Function.Involutive.toPerm flipO flipO_flipO) T
  have : ∑ o, (T o + T (flipO o)) = 0 := Finset.sum_eq_zero fun o _ => h o
  rw [Finset.sum_add_distrib, e] at this
  linarith

lemma normSq_reflect (a b d : ℂ) :
    (2 * (d * conj a).re + Complex.normSq d) +
      (2 * ((-d) * conj b).re + Complex.normSq (-d)) =
    2 * (d * conj (a - b)).re + 2 * Complex.normSq d := by
  rw [Complex.normSq_neg, map_sub]
  simp only [mul_sub, neg_mul, Complex.sub_re, Complex.neg_re]
  ring

lemma fn2_Q {c L i : ℕ} (g : Qubits c → Qubits L) (χ : Fam c L i) : fn2 (Q g χ) = fn2 χ := by
  unfold fn2
  congr 1
  set d : Qubits 1 → Qubits i → ℂ := fun o w => avg g χ (flipO o) w - avg g χ o w with hd
  have hsq : ∀ r, sq (Q g χ r) = sq (χ r) +
      ∑ o : Qubits 1, ∑ w : Qubits i,
        (2 * (d o w * conj (χ r (mk0 o (g r) w))).re + Complex.normSq (d o w)) := by
    intro r
    unfold sq
    rw [sum_K, sum_K, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun o _ => ?_
    have : ∀ e : Qubits L, ∑ w : Qubits i, Complex.normSq (Q g χ r (mk0 o e w)) =
        (∑ w : Qubits i, Complex.normSq (χ r (mk0 o e w))) +
          if e = g r then ∑ w : Qubits i,
            (2 * (d o w * conj (χ r (mk0 o (g r) w))).re + Complex.normSq (d o w)) else 0 := by
      intro e
      split_ifs with h
      · rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Q_mk0, if_pos h, h, Complex.normSq_add]
        have : (χ r (mk0 o (g r) w) * conj (d o w)).re =
            (d o w * conj (χ r (mk0 o (g r) w))).re := by
          rw [← Complex.conj_re]; simp [mul_comm]
        rw [hd] at this ⊢
        rw [this]; ring
      · rw [add_zero]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Q_mk0, if_neg h, add_zero]
    simp only [this]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (g r), if_pos (Finset.mem_univ _)]
  simp only [hsq, Finset.sum_add_distrib]
  rw [add_eq_left]
  simp only [← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine sum_flip _ fun o => ?_
  have sw : ∀ o : Qubits 1,
      ∑ r : Qubits c, ∑ w : Qubits i,
          (2 * (d o w * conj (χ r (mk0 o (g r) w))).re + Complex.normSq (d o w)) =
        ∑ w : Qubits i, ∑ r : Qubits c,
          (2 * (d o w * conj (χ r (mk0 o (g r) w))).re + Complex.normSq (d o w)) :=
    fun o => Finset.sum_comm
  rw [sw o, sw (flipO o), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun w _ => ?_
  have hflip : d (flipO o) w = -d o w := by
    simp only [hd, flipO_flipO, neg_sub]
  have havg : ∀ o : Qubits 1, ∑ r, χ r (mk0 o (g r) w) = (2 : ℂ) ^ c * avg g χ o w := by
    intro o
    unfold avg
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]
  have tot : ∀ (o : Qubits 1) (x : ℂ),
      ∑ r, (2 * (x * conj (χ r (mk0 o (g r) w))).re + Complex.normSq x) =
        (2 : ℝ) ^ c * (2 * (x * conj (avg g χ o w)).re + Complex.normSq x) := by
    intro o x
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum, ← Finset.mul_sum,
      ← map_sum, havg, map_mul, map_pow, Complex.conj_ofNat]
    have : x * ((2 : ℂ) ^ c * conj (avg g χ o w)) =
        (((2 : ℝ) ^ c : ℝ) : ℂ) * (x * conj (avg g χ o w)) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul, Finset.sum_const, Finset.card_univ]
    simp [Qubits]
    ring
  rw [tot, tot, hflip, ← mul_add, normSq_reflect]
  have : avg g χ o w - avg g χ (flipO o) w = -d o w := by simp [hd]
  rw [this, map_neg, mul_neg, Complex.neg_re, Complex.mul_conj, Complex.ofReal_re]
  ring

lemma sq_unitary {n : ℕ} {U : Matrix (Qubits n) (Qubits n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Qubits n) ℂ) (v : Qubits n → ℂ) : sq (U *ᵥ v) = sq v := by
  rw [sq_eq_norm, sq_eq_norm]
  have := TightPQRepetition.Main.Dev.Prob.norm_act_unitary hU (WithLp.toLp 2 v)
  rw [show act U (WithLp.toLp 2 v) = WithLp.toLp 2 (U *ᵥ v) from rfl] at this
  rw [this]

lemma fn2_step {c L i : ℕ} (g : Qubits c → Qubits L) (s : Step L i) (χ : Fam c L i) :
    fn2 (step g s χ) = fn2 χ := by
  cases s with
  | gate a =>
    unfold fn2
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    exact sq_unitary (TightPQRepetition.Main.Dev.Prob.embedOp_unitary a.mem.2 _) _
  | query => exact fn2_Q g χ

lemma fn2_run {c L i : ℕ} (g : Qubits c → Qubits L) (l : List (Step L i)) (χ : Fam c L i) :
    fn2 (run g l χ) = fn2 χ := by
  induction l generalizing χ with
  | nil => rfl
  | cons s l ih => rw [run, ih, fn2_step]

/-! ## Sampling -/

/-- The variance of the mean of `2^ℓ` independent uniform samples. -/
lemma variance {R Ω : Type} [Fintype R] [Fintype Ω] [DecidableEq Ω] [DecidableEq R]
    [Nonempty R] [Nonempty Ω] (h : R → ℂ) :
    (Fintype.card (Ω → R) : ℝ)⁻¹ * ∑ y : Ω → R,
        Complex.normSq ((Fintype.card Ω : ℂ)⁻¹ * ∑ ω, h (y ω) -
          (Fintype.card R : ℂ)⁻¹ * ∑ r, h r) ≤
      (Fintype.card Ω : ℝ)⁻¹ * ((Fintype.card R : ℝ)⁻¹ * ∑ r, Complex.normSq (h r)) := by
  set n := Fintype.card Ω with hn
  set m := Fintype.card R with hm
  have n0 : (n : ℝ) ≠ 0 := by
    have : 0 < n := Fintype.card_pos
    positivity
  have m0 : (m : ℝ) ≠ 0 := by
    have : 0 < m := Fintype.card_pos
    positivity
  have n0' : (n : ℂ) ≠ 0 := by exact_mod_cast n0
  have m0' : (m : ℂ) ≠ 0 := by exact_mod_cast m0
  set μ : ℂ := (m : ℂ)⁻¹ * ∑ r, h r with hμ
  set k : R → ℂ := fun r => h r - μ with hk
  have ksum : ∑ r, k r = 0 := by
    simp only [hk, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← hm]
    rw [hμ, ← mul_assoc, mul_inv_cancel₀ m0', one_mul, sub_self]
  have hmean : ∀ y : Ω → R, (n : ℂ)⁻¹ * ∑ ω, h (y ω) - μ = (n : ℂ)⁻¹ * ∑ ω, k (y ω) := by
    intro y
    simp only [hk, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← hn]
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ n0', one_mul]
  have cross : ∀ a b : Ω, ∑ y : Ω → R, k (y a) * conj (k (y b)) =
      if a = b then ((m ^ (n - 1) : ℕ) : ℂ) * ∑ r, (Complex.normSq (k r) : ℂ) else 0 := by
    intro a b
    let F : Ω → R → ℂ := fun ω r =>
      (if ω = a then k r else 1) * (if ω = b then conj (k r) else 1)
    have e1 : ∀ y : Ω → R, k (y a) * conj (k (y b)) = ∏ ω, F ω (y ω) := by
      intro y
      simp only [F, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
    simp only [e1]
    rw [← Fintype.prod_sum]
    split_ifs with hab
    · subst hab
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
      have h1 : ∑ r, F a r = ∑ r, (Complex.normSq (k r) : ℂ) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [F, if_true, Complex.mul_conj]
      have h2 : ∀ ω ∈ Finset.univ.erase a, ∑ r, F ω r = (m : ℂ) := by
        intro ω hω
        have : ω ≠ a := (Finset.mem_erase.1 hω).1
        simp [F, this, hm]
      rw [h1, Finset.prod_congr rfl h2, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, ← hn]
      push_cast; ring
    · refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
      simp only [F, if_true, if_neg hab, mul_one]
      exact ksum
  have total : ∑ y : Ω → R, Complex.normSq (∑ ω, k (y ω)) =
      (n : ℝ) * ((m ^ (n - 1) : ℕ) : ℝ) * ∑ r, Complex.normSq (k r) := by
    have : ∑ y : Ω → R, (Complex.normSq (∑ ω, k (y ω)) : ℂ) =
        (n : ℂ) * ((m ^ (n - 1) : ℕ) : ℂ) * ∑ r, (Complex.normSq (k r) : ℂ) := by
      have e : ∀ y : Ω → R, (Complex.normSq (∑ ω, k (y ω)) : ℂ) =
          ∑ a, ∑ b, k (y a) * conj (k (y b)) := by
        intro y
        rw [← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
      simp only [e]
      rw [Finset.sum_comm]
      have : ∀ a : Ω, ∑ y : Ω → R, ∑ b, k (y a) * conj (k (y b)) =
          ((m ^ (n - 1) : ℕ) : ℂ) * ∑ r, (Complex.normSq (k r) : ℂ) := by
        intro a
        rw [Finset.sum_comm]
        simp only [cross, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn]
      ring
    exact_mod_cast this
  have le : ∑ r, Complex.normSq (k r) ≤ ∑ r, Complex.normSq (h r) := by
    have e : ∑ r, Complex.normSq (h r) =
        ∑ r, Complex.normSq (k r) + (m : ℝ) * Complex.normSq μ := by
      have : ∀ r, Complex.normSq (h r) =
          Complex.normSq (k r) + Complex.normSq μ + 2 * (k r * conj μ).re := by
        intro r
        rw [← Complex.normSq_add]
        simp [hk]
      simp only [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← hm, ← Finset.mul_sum, ← Complex.re_sum, ← Finset.sum_mul, ksum,
        zero_mul, Complex.zero_re, mul_zero, add_zero]
    rw [e]
    have := Complex.normSq_nonneg μ
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have lhs : ∑ y : Ω → R, Complex.normSq ((n : ℂ)⁻¹ * ∑ ω, h (y ω) - μ) =
      ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) * ∑ y : Ω → R, Complex.normSq (∑ ω, k (y ω)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hmean, map_mul, map_inv₀, Complex.normSq_natCast, mul_inv]
  rw [lhs, total, Fintype.card_fun, ← hm, ← hn]
  have hpow : ((m ^ n : ℕ) : ℝ) = (m : ℝ) * ((m ^ (n - 1) : ℕ) : ℝ) := by
    have : n = (n - 1) + 1 := by
      have : 0 < n := Fintype.card_pos
      omega
    conv_lhs => rw [this]
    push_cast; rw [pow_succ]; ring
  have p0 : ((m ^ (n - 1) : ℕ) : ℝ) ≠ 0 := by
    have : 0 < m := Fintype.card_pos
    positivity
  rw [hpow]
  have : ((m : ℝ) * ((m ^ (n - 1) : ℕ) : ℝ))⁻¹ *
      (((n : ℝ)⁻¹ * (n : ℝ)⁻¹) *
        ((n : ℝ) * ((m ^ (n - 1) : ℕ) : ℝ) * ∑ r, Complex.normSq (k r))) =
      (n : ℝ)⁻¹ * ((m : ℝ)⁻¹ * ∑ r, Complex.normSq (k r)) := by
    field_simp
  rw [this]
  gcongr

/-! ## Comparing the true dynamics with the sampled one -/

section Compare
variable {c ℓ L i : ℕ}

abbrev Y (c ℓ : ℕ) := Qubits ℓ → Qubits c

/-- Average over the sample tuples. -/
noncomputable def Ey (h : Y c ℓ → ℝ) : ℝ := (Fintype.card (Y c ℓ) : ℝ)⁻¹ * ∑ y, h y

lemma Ey_mono {h h' : Y c ℓ → ℝ} (H : ∀ y, h y ≤ h' y) : Ey h ≤ Ey h' :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => H y) (by positivity)

lemma Ey_const (a : ℝ) : Ey (fun _ : Y c ℓ => a) = a := by
  unfold Ey
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀, one_mul]
  exact_mod_cast Fintype.card_ne_zero

lemma Ey_add (h h' : Y c ℓ → ℝ) : Ey (fun y => h y + h' y) = Ey h + Ey h' := by
  unfold Ey; rw [Finset.sum_add_distrib, mul_add]

lemma Ey_mul_left (a : ℝ) (h : Y c ℓ → ℝ) : Ey (fun y => a * h y) = a * Ey h := by
  unfold Ey; rw [← Finset.mul_sum]; ring

lemma Ey_sub (h h' : Y c ℓ → ℝ) : Ey (fun y => h y - h' y) = Ey h - Ey h' := by
  unfold Ey; rw [Finset.sum_sub_distrib, mul_sub]

lemma Ey_nonneg {h : Y c ℓ → ℝ} (H : ∀ y, 0 ≤ h y) : 0 ≤ Ey h :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => H y)

/-- The norm of a random family. -/
noncomputable def N (d : Y c ℓ → Fam ℓ L i) : ℝ := Real.sqrt (Ey fun y => fn2 (d y))

lemma fn2_nonneg (χ : Fam c L i) : 0 ≤ fn2 χ :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ => sq_nonneg' _)

lemma N_add (a b : Y c ℓ → Fam ℓ L i) : N (a + b) ≤ N a + N b := by
  let v : (Y c ℓ → Fam ℓ L i) → EuclideanSpace ℂ (Y c ℓ × Qubits ℓ × K L i) :=
    fun d => WithLp.toLp 2 fun p => d p.1 p.2.1 p.2.2
  set C : ℝ := (Fintype.card (Y c ℓ) : ℝ)⁻¹ * ((2 : ℝ) ^ ℓ)⁻¹ with hC
  have C0 : 0 ≤ C := by positivity
  have key : ∀ d, N d = Real.sqrt C * ‖v d‖ := by
    intro d
    have e : (Ey fun y => fn2 (d y)) = C * ‖v d‖ ^ 2 := by
      rw [show ‖v d‖ ^ 2 = sq (fun p : Y c ℓ × Qubits ℓ × K L i => d p.1 p.2.1 p.2.2) from
        (sq_eq_norm _).symm]
      unfold Ey fn2 sq
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type]
      rw [← Finset.mul_sum, hC]
      ring
    rw [N, e, Real.sqrt_mul C0, Real.sqrt_sq (norm_nonneg _)]
  have : v (a + b) = v a + v b := by
    ext p; rfl
  rw [key, key, key, this, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.sqrt_nonneg _)

variable (g : Qubits c → Qubits L)

lemma step_error (χ : Fam c L i) (s : Step L i) :
    N (fun y : Y c ℓ => step (g ∘ y) s (χ ∘ y) - (step g s χ) ∘ y) ≤
      2 / Real.sqrt ((2 : ℝ) ^ ℓ) * Real.sqrt (fn2 χ) := by
  cases s with
  | gate a =>
    have : (fun y : Y c ℓ => step (g ∘ y) (.gate a) (χ ∘ y) - (step g (.gate a) χ) ∘ y) =
        fun _ => 0 := by
      funext y r z
      exact sub_self _
    rw [this]
    have : N (c := c) (fun _ : Y c ℓ => (0 : Fam ℓ L i)) = 0 := by
      simp [N, Ey, fn2, sq]
    rw [this]
    positivity
  | query =>
    set Δ : Y c ℓ → Qubits 1 → Qubits i → ℂ :=
      fun y o w => avg (g ∘ y) (χ ∘ y) o w - avg g χ o w with hΔ
    have pt : ∀ y : Y c ℓ, fn2 (step (g ∘ y) .query (χ ∘ y) - (step g .query χ) ∘ y) ≤
        4 * ∑ o : Qubits 1, ∑ w : Qubits i, Complex.normSq (Δ y o w) := by
      intro y
      have each : ∀ ω : Qubits ℓ,
          sq ((step (g ∘ y) .query (χ ∘ y) - (step g .query χ) ∘ y) ω) ≤
            4 * ∑ o : Qubits 1, ∑ w : Qubits i, Complex.normSq (Δ y o w) := by
        intro ω
        have val : ∀ (o : Qubits 1) (e : Qubits L) (w : Qubits i),
            (step (g ∘ y) .query (χ ∘ y) - (step g .query χ) ∘ y) ω (mk0 o e w) =
              if e = g (y ω) then Δ y (flipO o) w - Δ y o w else 0 := by
          intro o e w
          show Q (g ∘ y) (χ ∘ y) ω (mk0 o e w) - Q g χ (y ω) (mk0 o e w) = _
          rw [Q_mk0, Q_mk0]
          simp only [Function.comp_apply, hΔ]
          split_ifs <;> ring
        unfold sq
        rw [sum_K]
        have : ∀ o : Qubits 1, ∑ e : Qubits L, ∑ w : Qubits i, Complex.normSq
            ((step (g ∘ y) .query (χ ∘ y) - (step g .query χ) ∘ y) ω (mk0 o e w)) =
            ∑ w : Qubits i, Complex.normSq (Δ y (flipO o) w - Δ y o w) := by
          intro o
          rw [Finset.sum_eq_single (g (y ω))]
          · simp only [val, if_true]
          · intro e _ he
            refine Finset.sum_eq_zero fun w _ => ?_
            rw [val, if_neg he, map_zero]
          · simp
        simp only [this]
        have bound : ∀ o : Qubits 1, ∑ w : Qubits i, Complex.normSq (Δ y (flipO o) w - Δ y o w) ≤
            2 * (∑ w : Qubits i, Complex.normSq (Δ y (flipO o) w)) +
              2 * ∑ w : Qubits i, Complex.normSq (Δ y o w) := by
          intro o
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun w _ => ?_
          rw [Complex.normSq_sub]
          have := Complex.normSq_nonneg (Δ y (flipO o) w + Δ y o w)
          rw [Complex.normSq_add] at this
          linarith
        refine (Finset.sum_le_sum fun o _ => bound o).trans (le_of_eq ?_)
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have : ∑ o : Qubits 1, ∑ w : Qubits i, Complex.normSq (Δ y (flipO o) w) =
            ∑ o : Qubits 1, ∑ w : Qubits i, Complex.normSq (Δ y o w) :=
          Equiv.sum_comp (Function.Involutive.toPerm flipO flipO_flipO)
            (fun o => ∑ w : Qubits i, Complex.normSq (Δ y o w))
        rw [this]; ring
      unfold fn2
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => each ω)
        (by positivity)).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have : (Fintype.card (Qubits ℓ) : ℝ) = (2 : ℝ) ^ ℓ := by simp [Qubits]
      rw [this, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    have var : ∀ (o : Qubits 1) (w : Qubits i),
        Ey (fun y : Y c ℓ => Complex.normSq (Δ y o w)) ≤
          ((2 : ℝ) ^ ℓ)⁻¹ * (((2 : ℝ) ^ c)⁻¹ *
            ∑ r, Complex.normSq (χ r (mk0 o (g r) w))) := by
      intro o w
      have := variance (R := Qubits c) (Ω := Qubits ℓ) (fun r => χ r (mk0 o (g r) w))
      have cl : Fintype.card (Qubits ℓ) = 2 ^ ℓ := by simp [Qubits]
      have cc : Fintype.card (Qubits c) = 2 ^ c := by simp [Qubits]
      simp only [cl, cc, Nat.cast_pow, Nat.cast_ofNat] at this
      exact this
    have mass : ∑ o : Qubits 1, ∑ w : Qubits i, ((2 : ℝ) ^ c)⁻¹ *
        ∑ r, Complex.normSq (χ r (mk0 o (g r) w)) ≤ fn2 χ := by
      unfold fn2
      simp only [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have : ∑ o : Qubits 1, ∑ w : Qubits i, ∑ r, Complex.normSq (χ r (mk0 o (g r) w)) =
          ∑ r, ∑ o : Qubits 1, ∑ w : Qubits i, Complex.normSq (χ r (mk0 o (g r) w)) := by
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun o _ => ?_
        exact Finset.sum_comm
      rw [this]
      refine Finset.sum_le_sum fun r _ => ?_
      unfold sq
      rw [sum_K]
      refine Finset.sum_le_sum fun o _ => ?_
      exact Finset.single_le_sum (f := fun e => ∑ w : Qubits i, Complex.normSq (χ r (mk0 o e w)))
        (fun e _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ (g r))
    have tot : (Ey fun y : Y c ℓ =>
        fn2 (step (g ∘ y) .query (χ ∘ y) - (step g .query χ) ∘ y)) ≤
        4 * ((2 : ℝ) ^ ℓ)⁻¹ * fn2 χ := by
      refine (Ey_mono pt).trans ?_
      rw [Ey_mul_left]
      have swap : (Ey fun y : Y c ℓ => ∑ o : Qubits 1, ∑ w : Qubits i, Complex.normSq (Δ y o w)) =
          ∑ o : Qubits 1, ∑ w : Qubits i, Ey (fun y : Y c ℓ => Complex.normSq (Δ y o w)) := by
        unfold Ey
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
      rw [swap, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine (Finset.sum_le_sum fun o _ => Finset.sum_le_sum fun w _ => var o w).trans ?_
      simp only [← Finset.mul_sum (a := ((2 : ℝ) ^ ℓ)⁻¹)]
      exact mul_le_mul_of_nonneg_left mass (by positivity)
    unfold N
    refine (Real.sqrt_le_sqrt tot).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_inv,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    ring

lemma run_error (l : List (Step L i)) (χ : Fam c L i) :
    N (fun y : Y c ℓ => run (g ∘ y) l (χ ∘ y) - (run g l χ) ∘ y) ≤
      l.length * (2 / Real.sqrt ((2 : ℝ) ^ ℓ) * Real.sqrt (fn2 χ)) := by
  induction l generalizing χ with
  | nil =>
    have : (fun y : Y c ℓ => run (g ∘ y) [] (χ ∘ y) - (run g [] χ) ∘ y) =
        fun _ => 0 := by
      funext y
      exact sub_self _
    rw [this]
    simp [N, Ey, fn2, sq]
  | cons s l ih =>
    set χ' := step g s χ with hχ'
    have split : (fun y : Y c ℓ => run (g ∘ y) (s :: l) (χ ∘ y) - (run g (s :: l) χ) ∘ y) =
        (fun y => run (g ∘ y) l (step (g ∘ y) s (χ ∘ y) - χ' ∘ y)) +
          (fun y => run (g ∘ y) l (χ' ∘ y) - (run g l χ') ∘ y) := by
      funext y
      simp only [Pi.add_apply, run_sub, run, ← hχ']
      abel
    have iso : N (fun y : Y c ℓ => run (g ∘ y) l (step (g ∘ y) s (χ ∘ y) - χ' ∘ y)) =
        N (fun y : Y c ℓ => step (g ∘ y) s (χ ∘ y) - χ' ∘ y) := by
      unfold N
      simp only [fn2_run]
    have h1 := step_error (ℓ := ℓ) g χ s
    have h2 := ih χ'
    rw [← hχ', ] at h1
    rw [hχ', fn2_step, ← hχ'] at h2
    rw [split]
    refine (N_add _ _).trans ?_
    rw [iso]
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    rw [List.length_cons]
    push_cast; ring

/-- The projection on output `1`. -/
noncomputable def proj {k : ℕ} (out0 : Fin (OREIWires 0 L i)) (χ : Fam k L i) : Fam k L i :=
  fun r => outcomeProj [out0] [true] *ᵥ χ r

/-- The initial family. -/
def init {k : ℕ} (h : Qubits k → Qubits L) (φ : Qubits i → ℂ) : Fam k L i :=
  fun r z => if sliceO z = (fun _ => false) ∧ sliceE z = h r then φ (sliceI z) else 0

/-- The acceptance probability. -/
noncomputable def acc {k : ℕ} (h : Qubits k → Qubits L) (l : List (Step L i))
    (φ : Qubits i → ℂ) (out0 : Fin (OREIWires 0 L i)) : ℝ :=
  fn2 (proj out0 (run h l (init h φ)))

lemma sq_init {k : ℕ} (h : Qubits k → Qubits L) (φ : Qubits i → ℂ) (r : Qubits k) :
    sq (init h φ r) = sq φ := by
  unfold sq init
  rw [sum_K]
  rw [Finset.sum_eq_single (fun _ => false : Qubits 1)]
  · rw [Finset.sum_eq_single (h r)]
    · refine Finset.sum_congr rfl fun w _ => ?_
      simp [mk0]
    · intro e _ he
      refine Finset.sum_eq_zero fun w _ => ?_
      simp [mk0, he]
    · simp
  · intro o _ ho
    refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun w _ => ?_
    simp [mk0, ho]
  · simp

lemma fn2_init {k : ℕ} (h : Qubits k → Qubits L) (φ : Qubits i → ℂ) (hφ : sq φ = 1) :
    fn2 (init h φ) = 1 := by
  unfold fn2
  simp only [sq_init, hφ, Finset.sum_const, Finset.card_univ]
  simp [Qubits]

/-- Marginals: the average over a sample tuple of an average over its entries. -/
lemma Ey_marginal (h : Qubits c → ℝ) :
    Ey (fun y : Y c ℓ => ((2 : ℝ) ^ ℓ)⁻¹ * ∑ ω, h (y ω)) = ((2 : ℝ) ^ c)⁻¹ * ∑ r, h r := by
  have one : ∀ ω : Qubits ℓ, Ey (fun y : Y c ℓ => h (y ω)) = ((2 : ℝ) ^ c)⁻¹ * ∑ r, h r := by
    intro ω
    unfold Ey
    let F : Qubits ℓ → Qubits c → ℝ := fun ω' r => if ω' = ω then h r else 1
    have e1 : ∀ y : Y c ℓ, h (y ω) = ∏ ω', F ω' (y ω') := by
      intro y
      simp only [F, Finset.prod_ite_eq', Finset.mem_univ, if_true]
    simp only [e1]
    rw [← Fintype.prod_sum, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ω)]
    have h1 : ∑ r, F ω r = ∑ r, h r := by simp [F]
    have h2 : ∀ ω' ∈ Finset.univ.erase ω, ∑ r, F ω' r = (2 : ℝ) ^ c := by
      intro ω' hω'
      have : ω' ≠ ω := (Finset.mem_erase.1 hω').1
      simp [F, this, Qubits]
    rw [h1, Finset.prod_congr rfl h2, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ ω), Finset.card_univ, Fintype.card_fun]
    have cc : Fintype.card (Qubits c) = 2 ^ c := by simp [Qubits]
    have cl : Fintype.card (Qubits ℓ) = 2 ^ ℓ := by simp [Qubits]
    rw [cc, cl]
    push_cast
    have : 2 ^ ℓ = (2 ^ ℓ - 1) + 1 := by
      have := Nat.two_pow_pos ℓ
      omega
    conv_lhs => rw [this]
    rw [Nat.add_sub_cancel, pow_succ]
    field_simp
  rw [Ey_mul_left]
  have : (Ey fun y : Y c ℓ => ∑ ω, h (y ω)) = ∑ ω : Qubits ℓ, Ey (fun y : Y c ℓ => h (y ω)) := by
    unfold Ey
    rw [Finset.sum_comm, Finset.mul_sum]
  rw [this]
  simp only [one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have cl : (Fintype.card (Qubits ℓ) : ℝ) = (2 : ℝ) ^ ℓ := by simp [Qubits]
  rw [cl, ← mul_assoc (((2 : ℝ) ^ ℓ)⁻¹), inv_mul_cancel₀ (by positivity), one_mul]

/-- **The sampled oracle.** The sampled experiment has on average almost the same acceptance
probability as the true one. -/
theorem approx (l : List (Step L i)) (φ : Qubits i → ℂ) (hφ : sq φ = 1)
    (out0 : Fin (OREIWires 0 L i)) :
    |Ey (fun y : Y c ℓ => acc (g ∘ y) l φ out0) - acc g l φ out0| ≤
      4 * l.length / Real.sqrt ((2 : ℝ) ^ ℓ) := by
  set χ0 := init g φ with hχ0
  set χT := run g l χ0 with hχT
  set a : Y c ℓ → Fam ℓ L i := fun y => run (g ∘ y) l (χ0 ∘ y) with ha
  set b : Y c ℓ → Fam ℓ L i := fun y => χT ∘ y with hb
  have hinit : ∀ y : Y c ℓ, init (g ∘ y) φ = χ0 ∘ y := fun _ => rfl
  have e1 : (Ey fun y : Y c ℓ => acc (g ∘ y) l φ out0) = Ey (fun y => fn2 (proj out0 (a y))) := by
    simp only [acc, ha, hinit]
  have e2 : acc g l φ out0 = Ey (fun y : Y c ℓ => fn2 (proj out0 (b y))) := by
    have := Ey_marginal (ℓ := ℓ) (fun r => sq (outcomeProj [out0] [true] *ᵥ χT r))
    exact this.symm
  have a1 : ∀ y, fn2 (a y) = 1 := by
    intro y
    rw [ha]
    simp only
    rw [fn2_run, ← hinit, fn2_init _ _ hφ]
  have b1 : Ey (fun y : Y c ℓ => fn2 (b y)) = 1 := by
    have := Ey_marginal (ℓ := ℓ) (fun r => sq (χT r))
    refine this.trans ?_
    change fn2 χT = 1
    rw [hχT, fn2_run, hχ0, fn2_init _ _ hφ]
  have err : N (fun y => a y - b y) ≤ l.length * (2 / Real.sqrt ((2 : ℝ) ^ ℓ)) := by
    have := run_error (ℓ := ℓ) g l χ0
    rw [hχ0, fn2_init _ _ hφ, Real.sqrt_one, mul_one, ← hχ0] at this
    exact this
  set δ : Y c ℓ → ℝ := fun y => Real.sqrt (fn2 (a y - b y)) with hδ
  set β : Y c ℓ → ℝ := fun y => Real.sqrt (fn2 (b y)) with hβ
  have norm_of : ∀ χ : Fam ℓ L i, Real.sqrt (fn2 χ) =
      ‖(WithLp.toLp 2 (Φ χ) : EuclideanSpace ℂ (Qubits (OREIWires ℓ L i)))‖ := by
    intro χ
    rw [← sq_Φ, sq_eq_norm, Real.sqrt_sq (norm_nonneg _)]
  have pt : ∀ y, |fn2 (proj out0 (a y)) - fn2 (proj out0 (b y))| ≤ δ y * (1 + β y) := by
    intro y
    set P : Matrix (Qubits (OREIWires ℓ L i)) (Qubits (OREIWires ℓ L i)) ℂ :=
      outcomeProj [ι ℓ L i out0] [true] with hP
    have contr : ∀ v : Qubits (OREIWires ℓ L i) → ℂ,
        ‖(WithLp.toLp 2 (P *ᵥ v) : EuclideanSpace ℂ (Qubits (OREIWires ℓ L i)))‖ ≤
          ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Qubits (OREIWires ℓ L i)))‖ := by
      intro v
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [← sq_eq_norm, ← sq_eq_norm]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [hP, outcomeProj, Matrix.mulVec_diagonal]
      split_ifs
      · rw [one_mul]
      · rw [zero_mul, map_zero]; exact Complex.normSq_nonneg _
    have hproj : ∀ χ : Fam ℓ L i, Real.sqrt (fn2 (proj out0 χ)) =
        ‖(WithLp.toLp 2 (P *ᵥ Φ χ) : EuclideanSpace ℂ (Qubits (OREIWires ℓ L i)))‖ := by
      intro χ
      rw [norm_of, hP, outcome_Φ]
      rfl
    set u := (WithLp.toLp 2 (P *ᵥ Φ (a y)) : EuclideanSpace ℂ (Qubits (OREIWires ℓ L i))) with hu
    set v := (WithLp.toLp 2 (P *ᵥ Φ (b y)) : EuclideanSpace ℂ (Qubits (OREIWires ℓ L i))) with hv
    have fu : fn2 (proj out0 (a y)) = ‖u‖ ^ 2 := by
      rw [← hproj, Real.sq_sqrt (fn2_nonneg _)]
    have fv : fn2 (proj out0 (b y)) = ‖v‖ ^ 2 := by
      rw [← hproj, Real.sq_sqrt (fn2_nonneg _)]
    have u1 : ‖u‖ ≤ 1 := by
      refine (contr _).trans ?_
      rw [← norm_of, a1, Real.sqrt_one]
    have vb : ‖v‖ ≤ β y := by
      refine (contr _).trans ?_
      rw [← norm_of]
    have uv : ‖u - v‖ ≤ δ y := by
      have : u - v = WithLp.toLp 2 (P *ᵥ Φ (a y - b y)) := by
        have : Φ (a y - b y) = Φ (a y) - Φ (b y) := by
          funext z; simp [Φ, mul_sub]
        rw [this, Matrix.mulVec_sub]
        rfl
      rw [this]
      refine (contr _).trans ?_
      rw [← norm_of]
    rw [fu, fv, sq_sub_sq, abs_mul, mul_comm]
    refine mul_le_mul ((abs_norm_sub_norm_le u v).trans uv) ?_ (abs_nonneg _) (Real.sqrt_nonneg _)
    rw [abs_of_nonneg (by positivity)]
    exact add_le_add u1 vb
  have cs : Ey (fun y => δ y * (1 + β y)) ≤
      Real.sqrt (Ey fun y => δ y ^ 2) * 2 := by
    have h1 : (Ey fun y => (1 + β y) ^ 2) ≤ 4 := by
      refine (Ey_mono (h' := fun y => 2 + 2 * fn2 (b y)) fun y => ?_).trans ?_
      · have h : β y ^ 2 = fn2 (b y) := Real.sq_sqrt (fn2_nonneg _)
        nlinarith [_root_.sq_nonneg (β y - 1)]
      · rw [Ey_add, Ey_const, Ey_mul_left, b1]; norm_num
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ δ (fun y => 1 + β y)
    have h3 : (Ey fun y => δ y * (1 + β y)) ^ 2 ≤
        (Ey fun y => δ y ^ 2) * (Ey fun y => (1 + β y) ^ 2) := by
      unfold Ey
      set C : ℝ := (Fintype.card (Y c ℓ) : ℝ)⁻¹
      have := mul_le_mul_of_nonneg_left h2 (_root_.sq_nonneg C)
      nlinarith [this]
    have h4 : 0 ≤ Ey fun y => δ y ^ 2 := Ey_nonneg fun y => _root_.sq_nonneg _
    have h5 : 0 ≤ Ey fun y => δ y * (1 + β y) :=
      Ey_nonneg fun y => mul_nonneg (Real.sqrt_nonneg _)
        (add_nonneg zero_le_one (Real.sqrt_nonneg _))
    refine (sq_le_sq₀ h5 (by positivity)).1 ?_
    rw [mul_pow, Real.sq_sqrt h4]
    refine h3.trans ?_
    exact mul_le_mul_of_nonneg_left (h1.trans (by norm_num)) h4
  have dN : Real.sqrt (Ey fun y => δ y ^ 2) = N (fun y => a y - b y) := by
    unfold N
    congr 2
    funext y
    exact Real.sq_sqrt (fn2_nonneg _)
  rw [e1, e2, ← Ey_sub]
  have absE : |Ey fun y => fn2 (proj out0 (a y)) - fn2 (proj out0 (b y))| ≤
      Ey fun y => δ y * (1 + β y) := by
    rw [abs_le]
    constructor
    · have : -(Ey fun y => δ y * (1 + β y)) = Ey (fun y => -(δ y * (1 + β y))) := by
        unfold Ey; rw [Finset.sum_neg_distrib, mul_neg]
      rw [this]
      exact Ey_mono fun y => (abs_le.1 (pt y)).1
    · exact Ey_mono fun y => (abs_le.1 (pt y)).2
  refine (absE.trans cs).trans ?_
  rw [dN]
  refine (mul_le_mul_of_nonneg_right err (by norm_num)).trans (le_of_eq ?_)
  ring

end Compare

end TightPQRepetition.Main.Dev.L41
end

section
set_option autoImplicit false

namespace TightPQRepetition.Main.Dev.L41

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Rev
  TightPQRepetition.Main.Dev.Circ

/-! ## Multiply controlled NOT -/

lemma exists_andInto {n : ℕ} (t : Fin n) (m : ℕ) : ∀ (cs anc : List (Fin n)), cs.length = m →
    (t :: (cs ++ anc)).Nodup → cs.length ≤ anc.length + 1 →
    ∃ c : QCircuit n, c.length ≤ 14 * cs.length + 1 ∧
      ∀ y : Qubits n, (∀ a ∈ anc, y a = false) →
        Maps c y (Function.update y t (xor (y t) (cs.all y))) := by
  induction m with
  | zero =>
    intro cs anc h _ _
    have : cs = [] := List.eq_nil_of_length_eq_zero h
    subst this
    refine ⟨[xApp t], by simp, fun y _ => ?_⟩
    exact (xApp_xors t).maps (fun _ _ => rfl) y
  | succ m ih =>
    intro cs anc h hnd hlen
    match cs, h with
    | [a], _ =>
      have hat : a ≠ t := by
        intro e
        exact (List.nodup_cons.1 hnd).1 (by simp [e])
      refine ⟨[cxApp a t hat], by simp, fun y _ => ?_⟩
      have := (cxApp_xors a t hat).maps
        (fun z b => by simp [Function.update_of_ne hat]) y
      simpa using this
    | a :: b :: rest, h =>
      match anc, hlen with
      | [], hlen => simp at hlen
      | d :: anc', hlen =>
        have h1 := (List.nodup_cons.1 hnd).1
        have h2 := (List.nodup_cons.1 hnd).2
        simp only [List.cons_append, List.mem_cons, List.mem_append, not_or] at h1
        simp only [List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append, not_or,
          List.nodup_append] at h2
        obtain ⟨⟨hab, har, had, haa⟩, ⟨hbr, hbd, hba⟩, hrnd, ⟨hdanc, hancnd⟩, hdis⟩ := h2
        obtain ⟨hta, htb, htr, htd, htanc⟩ := h1
        have hrd : d ∉ rest := fun hm => hdis d hm d (by simp) rfl
        have nd' : (t :: ((d :: rest) ++ anc')).Nodup := by
          rw [List.nodup_cons]
          refine ⟨by simp [htd, htr, htanc], ?_⟩
          rw [List.cons_append, List.nodup_cons, List.mem_append, not_or, List.nodup_append]
          exact ⟨⟨hrd, hdanc⟩, hrnd, hancnd,
            fun x hx z hz => hdis x hx z (Or.inr hz)⟩
        obtain ⟨c, hc, hcm⟩ := ih (d :: rest) anc' (by simpa using h) nd'
          (by simp only [List.length_cons] at hlen ⊢; omega)
        have tof := toffoli_xors a b d hab had hbd
        have ig : Ignores (fun y : Qubits n => y a && y b) d := fun y v => by
          simp [Function.update_of_ne had, Function.update_of_ne hbd]
        refine ⟨toffoli a b d hab had hbd ++ c ++ toffoli a b d hab had hbd, ?_, fun y hy => ?_⟩
        · simp only [List.length_append, toffoli, List.length_cons, List.length_nil] at hc ⊢
          omega
        have yd : y d = false := hy d (by simp)
        have s1 := tof.maps ig y
        rw [yd, Bool.false_xor] at s1
        set y1 := Function.update y d (y a && y b) with hy1
        have c1 : ∀ x ∈ anc', y1 x = false := by
          intro x hx
          have : x ≠ d := fun e => hdanc (e ▸ hx)
          rw [hy1, Function.update_of_ne this]
          exact hy x (List.mem_cons_of_mem _ hx)
        have s2 := hcm y1 c1
        have hrest : rest.all y1 = rest.all y := by
          rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
          refine forall₂_congr fun x hx => ?_
          have : x ≠ d := fun e => hrd (e ▸ hx)
          rw [hy1, Function.update_of_ne this]
        have hall : (d :: rest).all y1 = (a :: b :: rest).all y := by
          rw [List.all_cons, hrest, hy1, Function.update_self]
          simp only [List.all_cons, Bool.and_assoc]
        have y1t : y1 t = y t := by rw [hy1, Function.update_of_ne htd]
        rw [hall, y1t] at s2
        set v := xor (y t) ((a :: b :: rest).all y) with hv
        have s3 := tof.maps ig (Function.update y1 t v)
        have e : Function.update (Function.update y1 t v) d
            (xor (Function.update y1 t v d)
              (Function.update y1 t v a && Function.update y1 t v b)) =
            Function.update y t v := by
          have ea : Function.update y1 t v a = y a := by
            rw [Function.update_of_ne (Ne.symm hta), hy1, Function.update_of_ne had]
          have eb : Function.update y1 t v b = y b := by
            rw [Function.update_of_ne (Ne.symm htb), hy1, Function.update_of_ne hbd]
          have ed : Function.update y1 t v d = (y a && y b) := by
            rw [Function.update_of_ne (Ne.symm htd), hy1, Function.update_self]
          rw [ea, eb, ed, Bool.xor_self]
          funext x
          by_cases hxd : x = d
          · subst hxd
            rw [Function.update_self, Function.update_of_ne (Ne.symm htd), yd]
          · rw [Function.update_of_ne hxd]
            by_cases hxt : x = t
            · subst hxt; simp
            · rw [Function.update_of_ne hxt, Function.update_of_ne hxt, hy1,
                Function.update_of_ne hxd]
        rw [e] at s3
        exact (s1.append s2).append s3

lemma exists_negs {n : ℕ} (w : List (Fin n)) (hw : w.Nodup) :
    ∃ c : QCircuit n, c.length = w.length ∧
      ∀ y : Qubits n, Maps c y (fun a => xor (y a) (decide (a ∈ w))) := by
  induction w with
  | nil =>
    refine ⟨[], rfl, fun y => ?_⟩
    simpa using Maps.nil y
  | cons t w ih =>
    obtain ⟨htw, hw'⟩ := List.nodup_cons.1 hw
    obtain ⟨c, hc, hcm⟩ := ih hw'
    refine ⟨[xApp t] ++ c, by simp [hc, add_comm], fun y => ?_⟩
    have s1 := (xApp_xors t).maps (fun _ _ => rfl) y
    have s2 := hcm (Function.update y t (xor (y t) true))
    have e : (fun a => xor (Function.update y t (xor (y t) true) a) (decide (a ∈ w))) =
        fun a => xor (y a) (decide (a ∈ t :: w)) := by
      funext a
      by_cases h : a = t
      · subst h; simp [htw]
      · simp [h]
    rw [e] at s2
    exact s1.append s2

/-- NOT on `t` controlled on the pattern `ps`. -/
lemma exists_mcx {n : ℕ} (t : Fin n) (ps : List (Fin n × Bool)) (anc : List (Fin n))
    (hnd : (t :: (ps.map Prod.fst ++ anc)).Nodup) (hlen : ps.length ≤ anc.length + 1) :
    ∃ c : QCircuit n, c.length ≤ 16 * ps.length + 1 ∧
      ∀ y : Qubits n, (∀ a ∈ anc, y a = false) →
        Maps c y (Function.update y t (xor (y t) (ps.all fun p => y p.1 == p.2))) := by
  set ng := (ps.filter fun p => !p.2).map Prod.fst with hng
  have sub : List.Sublist ng (ps.map Prod.fst) := List.Sublist.map _ List.filter_sublist
  have h2 := (List.nodup_cons.1 hnd).2
  have h1 := (List.nodup_cons.1 hnd).1
  have psnd : (ps.map Prod.fst).Nodup := h2.of_append_left
  have ngnd : ng.Nodup := psnd.sublist sub
  obtain ⟨d, hd, hdm⟩ := exists_negs ng ngnd
  obtain ⟨c, hc, hcm⟩ := exists_andInto t _ (ps.map Prod.fst) anc rfl hnd (by simpa using hlen)
  have nglen : ng.length ≤ ps.length := by simpa using sub.length_le
  have htng : t ∉ ng := fun h => h1 (List.mem_append_left _ (sub.subset h))
  have hanc : ∀ a ∈ anc, a ∉ ng := fun a ha h =>
    (List.nodup_append.1 h2).2.2 a (sub.subset h) a ha rfl
  refine ⟨d ++ c ++ d, ?_, fun y hy => ?_⟩
  · simp only [List.length_append, List.length_map] at hc ⊢
    omega
  set y1 : Qubits n := fun a => xor (y a) (decide (a ∈ ng)) with hy1
  have s1 : Maps d y y1 := hdm y
  have clean : ∀ a ∈ anc, y1 a = false := by
    intro a ha
    simp [hy1, hanc a ha, hy a ha]
  have s2 := hcm y1 clean
  have y1t : y1 t = y t := by simp [hy1, htng]
  have mem : ∀ p ∈ ps, y1 p.1 = (y p.1 == p.2) := by
    intro p hp
    have : p.1 ∈ ng ↔ p.2 = false := by
      constructor
      · intro h
        obtain ⟨q, hq, hqp⟩ := List.mem_map.1 h
        obtain ⟨hqm, hq2⟩ := List.mem_filter.1 hq
        have : q = p := List.inj_on_of_nodup_map psnd hqm hp hqp
        subst this
        simpa using hq2
      · intro h
        exact List.mem_map.2 ⟨p, List.mem_filter.2 ⟨hp, by simp [h]⟩, rfl⟩
    simp only [hy1, this]
    cases y p.1 <;> cases p.2 <;> rfl
  have all : (ps.map Prod.fst).all y1 = ps.all fun p => y p.1 == p.2 := by
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true, List.forall_mem_map]
    exact forall₂_congr fun p hp => by rw [mem p hp]
  rw [all, y1t] at s2
  set v := xor (y t) (ps.all fun p => y p.1 == p.2) with hv
  have s3 := hdm (Function.update y1 t v)
  have e : (fun a => xor (Function.update y1 t v a) (decide (a ∈ ng))) =
      Function.update y t v := by
    funext a
    by_cases h : a = t
    · subst h; simp [htng]
    · simp [Function.update_of_ne h, hy1]
  rw [e] at s3
  exact (s1.append s2).append s3

/-- A list of controlled NOTs whose targets are never controls. -/
lemma exists_blocks {n : ℕ} {β : Type} (cond : β → List (Fin n × Bool)) (tgt : β → Fin n)
    (anc : List (Fin n)) (M : ℕ) (bl : List β)
    (h1 : ∀ b ∈ bl, (tgt b :: ((cond b).map Prod.fst ++ anc)).Nodup)
    (h2 : ∀ b ∈ bl, (cond b).length ≤ anc.length + 1 ∧ (cond b).length ≤ M)
    (h3 : ∀ b ∈ bl, ∀ b' ∈ bl, tgt b' ∉ (cond b).map Prod.fst)
    (h4 : ∀ b ∈ bl, tgt b ∉ anc) :
    ∃ c : QCircuit n, c.length ≤ bl.length * (16 * M + 1) ∧
      ∀ y : Qubits n, (∀ a ∈ anc, y a = false) →
        Maps c y (fun w => xor (y w) (bl.foldr (fun b acc =>
          xor (decide (tgt b = w) && (cond b).all fun p => y p.1 == p.2) acc) false)) := by
  induction bl with
  | nil =>
    refine ⟨[], by simp, fun y _ => ?_⟩
    simpa using Maps.nil y
  | cons b bl ih =>
    obtain ⟨c, hc, hcm⟩ := ih (fun b hb => h1 b (List.mem_cons_of_mem _ hb))
      (fun b hb => h2 b (List.mem_cons_of_mem _ hb))
      (fun b hb b' hb' => h3 b (List.mem_cons_of_mem _ hb) b' (List.mem_cons_of_mem _ hb'))
      (fun b hb => h4 b (List.mem_cons_of_mem _ hb))
    obtain ⟨d, hd, hdm⟩ := exists_mcx (tgt b) (cond b) anc (h1 b (by simp)) (h2 b (by simp)).1
    refine ⟨d ++ c, ?_, fun y hy => ?_⟩
    · have := (h2 b (by simp)).2
      rw [List.length_append, List.length_cons, add_mul, one_mul]
      omega
    have s1 := hdm y hy
    set y1 := Function.update y (tgt b) (xor (y (tgt b)) ((cond b).all fun p => y p.1 == p.2))
      with hy1
    have clean : ∀ a ∈ anc, y1 a = false := by
      intro a ha
      have : a ≠ tgt b := fun e => h4 b (by simp) (e ▸ ha)
      rw [hy1, Function.update_of_ne this]
      exact hy a ha
    have s2 := hcm y1 clean
    have same : ∀ b' ∈ bl, ((cond b').all fun p => y1 p.1 == p.2) =
        (cond b').all fun p => y p.1 == p.2 := by
      intro b' hb'
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      refine forall₂_congr fun p hp => ?_
      have : p.1 ≠ tgt b := fun e =>
        h3 b' (List.mem_cons_of_mem _ hb') b (by simp) (List.mem_map.2 ⟨p, hp, e⟩)
      rw [hy1, Function.update_of_ne this]
    have fold : ∀ w, bl.foldr (fun b acc =>
          xor (decide (tgt b = w) && (cond b).all fun p => y1 p.1 == p.2) acc) false =
        bl.foldr (fun b acc =>
          xor (decide (tgt b = w) && (cond b).all fun p => y p.1 == p.2) acc) false := by
      intro w
      refine List.foldr_ext _ _ _ fun b' hb' acc => ?_
      rw [same b' hb']
    have e : (fun w => xor (y1 w) (bl.foldr (fun b acc =>
          xor (decide (tgt b = w) && (cond b).all fun p => y1 p.1 == p.2) acc) false)) =
        fun w => xor (y w) ((b :: bl).foldr (fun b acc =>
          xor (decide (tgt b = w) && (cond b).all fun p => y p.1 == p.2) acc) false) := by
      funext w
      rw [fold, List.foldr_cons]
      by_cases h : w = tgt b
      · subst h
        simp [hy1, Bool.xor_assoc]
      · rw [hy1, Function.update_of_ne h]
        have : decide (tgt b = w) = false := decide_eq_false (Ne.symm h)
        simp [this]
    rw [e] at s2
    exact s1.append s2

lemma foldr_xor_single {β : Type} (f : β → Bool) (b0 : β) (v : Bool) (l : List β)
    (hl : l.Nodup) (h : ∀ b ∈ l, b ≠ b0 → f b = false) (h1 : b0 ∈ l → f b0 = v)
    (h2 : b0 ∉ l → v = false) :
    l.foldr (fun b acc => xor (f b) acc) false = v := by
  have zero : ∀ l : List β, (∀ b ∈ l, f b = false) →
      l.foldr (fun b acc => xor (f b) acc) false = false := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons b l ih =>
      intro h
      rw [List.foldr_cons, h b (by simp), ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
      rfl
  induction l with
  | nil => exact (h2 (by simp)).symm
  | cons b l ih =>
    obtain ⟨hb, hl'⟩ := List.nodup_cons.1 hl
    rw [List.foldr_cons]
    by_cases e : b = b0
    · subst e
      rw [zero l fun x hx => h x (List.mem_cons_of_mem _ hx) (fun e => hb (e ▸ hx)),
        Bool.xor_false]
      exact h1 (by simp)
    · rw [h b (by simp) e, Bool.false_xor]
      exact ih hl' (fun x hx => h x (List.mem_cons_of_mem _ hx))
        (fun hm => h1 (List.mem_cons_of_mem _ hm))
        (fun hm => h2 (fun hm' => (List.mem_cons.1 hm').elim (fun h' => e h'.symm) hm))

/-! ## The Hadamards on `R` -/

def eW (c L i : ℕ) (a : Fin L) : Fin (OREIWires c L i) := Fin.castAdd i (Fin.natAdd (1 + c) a)

def oW (c L i : ℕ) : Fin (OREIWires c L i) := Fin.castAdd i (Fin.castAdd L (Fin.castAdd c 0))

lemma asm_oW {c L i : ℕ} (o : Qubits 1) (r : Qubits c) (e : Qubits L) (w : Qubits i) :
    assemble o r e w (oW c L i) = o 0 := by simp [assemble, oW, Fin.append_left]

lemma asm_rW {c L i : ℕ} (o : Qubits 1) (r : Qubits c) (e : Qubits L) (w : Qubits i)
    (k : Fin c) : assemble o r e w (rWire c L i k) = r k := by
  simp [assemble, rWire, Fin.append_left, Fin.append_right]

lemma asm_eW {c L i : ℕ} (o : Qubits 1) (r : Qubits c) (e : Qubits L) (w : Qubits i)
    (a : Fin L) : assemble o r e w (eW c L i a) = e a := by
  simp [assemble, eW, Fin.append_left, Fin.append_right]

lemma update_rW {c L i : ℕ} (o : Qubits 1) (r : Qubits c) (e : Qubits L) (w : Qubits i)
    (k : Fin c) (b : Bool) :
    Function.update (assemble o r e w) (rWire c L i k) b =
      assemble o (Function.update r k b) e w := by
  funext x
  by_cases h : x = rWire c L i k
  · subst h
    rw [Function.update_self, asm_rW, Function.update_self]
  · rw [Function.update_of_ne h]
    induction x using Fin.addCases with
    | left x =>
      induction x using Fin.addCases with
      | left x =>
        induction x using Fin.addCases with
        | left x => simp [assemble, Fin.append_left]
        | right x =>
          have : x ≠ k := fun e => h (by rw [e]; rfl)
          simp [assemble, Fin.append_left, Fin.append_right, Function.update_of_ne this]
      | right x => simp [assemble, Fin.append_left, Fin.append_right]
    | right x => simp [assemble, Fin.append_right]

noncomputable def HB (c L i : ℕ) (l : List (Fin c)) : QCircuit (OREIWires c L i) :=
  l.map fun k => hApp (rWire c L i k)

noncomputable def had (a b : Bool) : ℂ := QAlgorithms.hadamard a b

lemma HB_apply {c L i : ℕ} (l : List (Fin c)) (hl : l.Nodup)
    (ψ : Qubits (OREIWires c L i) → ℂ) (o : Qubits 1) (r : Qubits c) (e : Qubits L)
    (w : Qubits i) :
    ((HB c L i l).unitary *ᵥ ψ) (assemble o r e w) =
      ∑ r' : Qubits c, (∏ j, if j ∈ l then had (r j) (r' j) else if r j = r' j then 1 else 0) *
        ψ (assemble o r' e w) := by
  induction l using List.reverseRecOn generalizing r with
  | nil =>
    rw [show HB c L i [] = [] from rfl, unitary_nil, Matrix.one_mulVec,
      Finset.sum_eq_single r]
    · simp
    · intro r' _ h
      obtain ⟨j, hj⟩ := Function.ne_iff.1 h
      rw [Finset.prod_eq_zero (Finset.mem_univ j), zero_mul]
      simp [Ne.symm hj]
    · simp
  | append_singleton l k ih =>
    have hk : k ∉ l := fun h => (List.nodup_append.1 hl).2.2 k h k (by simp) rfl
    have hl' : l.Nodup := (List.nodup_append.1 hl).1
    have e1 : HB c L i (l ++ [k]) = HB c L i l ++ [hApp (rWire c L i k)] := by simp [HB]
    rw [e1, unitary_append, ← Matrix.mulVec_mulVec, unitary_cons, unitary_nil, one_mul,
      hApp_mulVec]
    simp only [asm_rW, update_rW, ih hl', Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r' _ => ?_
    set P : ℂ := ∏ j ∈ Finset.univ.erase k,
      (if j ∈ l then had (r j) (r' j) else if r j = r' j then 1 else 0) with hP
    have A : ∀ b : Bool, (∏ j, if j ∈ l then had (Function.update r k b j) (r' j)
        else if Function.update r k b j = r' j then 1 else 0) =
        (if b = r' k then 1 else 0) * P := by
      intro b
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), if_neg hk,
        Function.update_self, hP]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.mem_erase.1 hj).1]
    have B : (∏ j, if j ∈ l ++ [k] then had (r j) (r' j) else if r j = r' j then 1 else 0) =
        had (r k) (r' k) * P := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
        if_pos (by simp), hP]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      have : j ≠ k := (Finset.mem_erase.1 hj).1
      simp [this]
    simp only [A, B]
    rw [Finset.sum_eq_single (r' k)]
    · rw [if_pos rfl]; unfold had; ring
    · intro b _ hb; rw [if_neg hb]; ring
    · simp

noncomputable def HM (c : ℕ) (r r' : Qubits c) : ℂ := ∏ j, had (r j) (r' j)

lemma HB_full {c L i : ℕ} (ψ : Qubits (OREIWires c L i) → ℂ) (o : Qubits 1) (r : Qubits c)
    (e : Qubits L) (w : Qubits i) :
    ((HB c L i (List.finRange c)).unitary *ᵥ ψ) (assemble o r e w) =
      ∑ r' : Qubits c, HM c r r' * ψ (assemble o r' e w) := by
  rw [HB_apply _ (List.nodup_finRange c)]
  simp [HM, List.mem_finRange]

lemma HM_zero_right (c : ℕ) (r : Qubits c) : HM c r (fun _ => false) = sc c := by
  have : ∀ a : Bool, had a false = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    intro a; cases a <;> simp [had, QAlgorithms.hadamard]
  simp [HM, this, sc, inv_pow]

lemma HM_zero_left (c : ℕ) (r : Qubits c) : HM c (fun _ => false) r = sc c := by
  have : ∀ a : Bool, had false a = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    intro a; cases a <;> simp [had, QAlgorithms.hadamard]
  simp [HM, this, sc, inv_pow]

lemma HM_sq (c : ℕ) (r r'' : Qubits c) :
    ∑ r', HM c r r' * HM c r' r'' = if r = r'' then 1 else 0 := by
  have two : ∀ a b : Bool, ∑ x : Bool, had a x * had x b = if a = b then 1 else 0 := by
    intro a b
    have := congrFun (congrFun hadamard_mul_self a) b
    rwa [Matrix.mul_apply, Matrix.one_apply] at this
  simp only [HM, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j x => had (r j) x * had x (r'' j))]
  simp only [two]
  split_ifs with h
  · subst h; simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

lemma HB_HB {c L i : ℕ} (ψ : Qubits (OREIWires c L i) → ℂ) :
    (HB c L i (List.finRange c)).unitary *ᵥ ((HB c L i (List.finRange c)).unitary *ᵥ ψ) = ψ := by
  funext z
  obtain ⟨o, r, e, w, rfl⟩ := slice_surj z
  simp only [HB_full, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, HM_sq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

/-! ## The distinguisher -/

section Test
variable (ℓ L i : ℕ)

abbrev NW := OREIWires ℓ L i + (L + (ℓ + L + 1))

def eB : Fin (OREIWires ℓ L i) ↪ Fin (NW ℓ L i) :=
  ⟨Fin.castAdd _, Fin.castAdd_injective _ _⟩

def xw (a : Fin L) : Fin (NW ℓ L i) := Fin.natAdd _ (Fin.castAdd _ a)

def aw (a : Fin (ℓ + L + 1)) : Fin (NW ℓ L i) := Fin.natAdd _ (Fin.natAdd _ a)

def ancs : List (Fin (NW ℓ L i)) := List.ofFn (aw ℓ L i)

lemma xw_inj : Function.Injective (xw ℓ L i) := fun a b h => by
  simpa [xw, Fin.ext_iff] using h

lemma aw_inj : Function.Injective (aw ℓ L i) := fun a b h => by
  simpa [aw, Fin.ext_iff] using h

lemma xw_not_range (a : Fin L) : xw ℓ L i a ∉ Set.range (eB ℓ L i) := by
  rintro ⟨v, hv⟩
  have := congrArg Fin.val hv
  change v.val = OREIWires ℓ L i + a.val at this
  have := v.2
  omega

lemma aw_not_range (a : Fin (ℓ + L + 1)) : aw ℓ L i a ∉ Set.range (eB ℓ L i) := by
  rintro ⟨v, hv⟩
  have := congrArg Fin.val hv
  change v.val = OREIWires ℓ L i + (L + a.val) at this
  have := v.2
  omega

lemma aw_ne_e (a : Fin (ℓ + L + 1)) (v : Fin (OREIWires ℓ L i)) : eB ℓ L i v ≠ aw ℓ L i a :=
  fun h => aw_not_range ℓ L i a ⟨v, h⟩

lemma xw_ne_e (a : Fin L) (v : Fin (OREIWires ℓ L i)) : eB ℓ L i v ≠ xw ℓ L i a :=
  fun h => xw_not_range ℓ L i a ⟨v, h⟩

lemma xw_ne_aw (a : Fin L) (b : Fin (ℓ + L + 1)) : xw ℓ L i a ≠ aw ℓ L i b := by
  intro h
  have := congrArg Fin.val h
  change OREIWires ℓ L i + a.val = OREIWires ℓ L i + (L + b.val) at this
  have := a.2
  omega

lemma rW_inj : Function.Injective (rWire ℓ L i) := fun a b h => by
  simpa [rWire, Fin.ext_iff] using h

lemma eW_inj : Function.Injective (eW ℓ L i) := fun a b h => by
  simpa [eW, Fin.ext_iff] using h

lemma rW_ne_eW (k : Fin ℓ) (a : Fin L) : rWire ℓ L i k ≠ eW ℓ L i a := by
  intro h
  have := congrArg Fin.val h
  change 1 + k.val = 1 + ℓ + a.val at this
  have := k.2
  omega

lemma oW_ne_rW (k : Fin ℓ) : oW ℓ L i ≠ rWire ℓ L i k := by
  intro h
  have := congrArg Fin.val h
  change 0 = 1 + k.val at this
  omega

lemma oW_ne_eW (a : Fin L) : oW ℓ L i ≠ eW ℓ L i a := by
  intro h
  have := congrArg Fin.val h
  change 0 = 1 + ℓ + a.val at this
  omega

/-- The classical input as read off the loaded register. -/
structure Loaded (m : Qubits (NW ℓ L i)) (x : Qubits L) : Prop where
  input : ∀ a, m (xw ℓ L i a) = x a
  clean : ∀ a, m (aw ℓ L i a) = false

/-- `c` acts on the sub-register as `M`, the other wires staying `m`. -/
def Impl (m : Qubits (NW ℓ L i)) (c : QCircuit (NW ℓ L i))
    (M : (Qubits (OREIWires ℓ L i) → ℂ) → Qubits (OREIWires ℓ L i) → ℂ) : Prop :=
  ∀ ψ, c.unitary *ᵥ lift (eB ℓ L i) m ψ = lift (eB ℓ L i) m (M ψ)

variable {ℓ L i}

lemma Impl.append {m : Qubits (NW ℓ L i)} {c d : QCircuit (NW ℓ L i)}
    {M M' : (Qubits (OREIWires ℓ L i) → ℂ) → Qubits (OREIWires ℓ L i) → ℂ}
    (h : Impl ℓ L i m c M) (h' : Impl ℓ L i m d M') :
    Impl ℓ L i m (c ++ d) (fun ψ => M' (M ψ)) := by
  intro ψ
  rw [unitary_append, ← Matrix.mulVec_mulVec, h, h']

lemma Impl.shift (m : Qubits (NW ℓ L i)) (c : QCircuit (OREIWires ℓ L i)) :
    Impl ℓ L i m (c.map (shiftGate (eB ℓ L i))) (fun ψ => c.unitary *ᵥ ψ) :=
  fun ψ => shift_lift _ _ _ _

lemma Impl.perm {m : Qubits (NW ℓ L i)} {c : QCircuit (NW ℓ L i)}
    (σ : Qubits (OREIWires ℓ L i) → Qubits (OREIWires ℓ L i)) (hσ : Function.Involutive σ)
    (h : ∀ z, Maps c (Function.extend (eB ℓ L i) z m) (Function.extend (eB ℓ L i) (σ z) m)) :
    Impl ℓ L i m c (fun ψ z => ψ (σ z)) := by
  intro ψ
  rw [lift_eq_sum, lift_eq_sum, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul]
  have : ∀ z, c.unitary *ᵥ Pi.single (Function.extend (eB ℓ L i) z m) (1 : ℂ) =
      Pi.single (Function.extend (eB ℓ L i) (σ z) m) 1 := h
  simp only [this]
  refine Fintype.sum_equiv (Function.Involutive.toPerm σ hσ) _ _ (fun z => ?_)
  simp only [Function.Involutive.coe_toPerm, hσ z]

/-- XOR the sample `h r` into `E`. -/
def copyB (h : Qubits ℓ → Qubits L) (z : Qubits (OREIWires ℓ L i)) :
    Qubits (OREIWires ℓ L i) :=
  assemble (sliceO z) (sliceR z) (fun a => xor (sliceE z a) (h (sliceR z) a)) (sliceI z)

lemma copyB_asm (h : Qubits ℓ → Qubits L) (o : Qubits 1) (r : Qubits ℓ) (e : Qubits L)
    (w : Qubits i) :
    copyB h (assemble o r e w) = assemble o r (fun a => xor (e a) (h r a)) w := by
  simp [copyB]

lemma copyB_inv (h : Qubits ℓ → Qubits L) : Function.Involutive (copyB (i := i) h) := by
  intro z
  obtain ⟨o, r, e, w, rfl⟩ := slice_surj z
  rw [copyB_asm, copyB_asm]
  congr 1
  funext a
  simp

/-- Flip `O` when `R` and `E` vanish. -/
def flipB (z : Qubits (OREIWires ℓ L i)) : Qubits (OREIWires ℓ L i) :=
  assemble (if sliceR z = (fun _ => false) ∧ sliceE z = (fun _ => false) then flipO (sliceO z)
    else sliceO z) (sliceR z) (sliceE z) (sliceI z)

lemma flipB_asm (o : Qubits 1) (r : Qubits ℓ) (e : Qubits L) (w : Qubits i) :
    flipB (assemble o r e w) =
      assemble (if r = (fun _ => false) ∧ e = (fun _ => false) then flipO o else o) r e w := by
  simp [flipB]

lemma flipB_inv : Function.Involutive (flipB (ℓ := ℓ) (L := L) (i := i)) := by
  intro z
  obtain ⟨o, r, e, w, rfl⟩ := slice_surj z
  rw [flipB_asm, flipB_asm]
  congr 1
  split_ifs
  · exact flipO_flipO o
  · rfl

lemma extend_off {m : Qubits (NW ℓ L i)} (z : Qubits (OREIWires ℓ L i)) (a : Fin (NW ℓ L i))
    (ha : a ∉ Set.range (eB ℓ L i)) : Function.extend (eB ℓ L i) z m a = m a :=
  Function.extend_apply' _ _ _ ha

lemma extend_on {m : Qubits (NW ℓ L i)} (z : Qubits (OREIWires ℓ L i))
    (v : Fin (OREIWires ℓ L i)) : Function.extend (eB ℓ L i) z m (eB ℓ L i v) = z v :=
  (eB ℓ L i).injective.extend_apply _ _ _

/-- The pattern `R = k`. -/
def jpat (k : Qubits ℓ) : List (Fin (NW ℓ L i) × Bool) :=
  (List.finRange ℓ).map fun j => (eB ℓ L i (rWire ℓ L i j), k j)

lemma jpat_all (y : Qubits (NW ℓ L i)) (k r : Qubits ℓ)
    (h : ∀ j, y (eB ℓ L i (rWire ℓ L i j)) = r j) :
    (jpat (L := L) (i := i) k).all (fun p => y p.1 == p.2) = true ↔ r = k := by
  simp only [jpat, List.all_eq_true, List.forall_mem_map, List.mem_finRange, forall_true_left, h,
    beq_iff_eq]
  exact funext_iff.symm

lemma ancs_nodup : (ancs ℓ L i).Nodup := List.nodup_ofFn.2 (aw_inj ℓ L i)

lemma mem_ancs (x : Fin (NW ℓ L i)) : x ∈ ancs ℓ L i ↔ ∃ a, aw ℓ L i a = x := List.mem_ofFn

lemma exists_copyC (k0 : Qubits ℓ) (h0 : Qubits ℓ → Qubits L) :
    ∃ c : QCircuit (NW ℓ L i), c.length ≤ 2 ^ ℓ * L * (16 * (ℓ + 1) + 1) ∧
      ∀ (m : Qubits (NW ℓ L i)) (x : Qubits L), Loaded ℓ L i m x →
        Impl ℓ L i m c (fun ψ z => ψ (copyB (Function.update h0 k0 x) z)) := by
  classical
  set cond : Qubits ℓ × Fin L → List (Fin (NW ℓ L i) × Bool) := fun b =>
    jpat b.1 ++ if b.1 = k0 then [(xw ℓ L i b.2, true)] else [] with hcond
  set tgt : Qubits ℓ × Fin L → Fin (NW ℓ L i) := fun b => eB ℓ L i (eW ℓ L i b.2) with htgt
  set bl : List (Qubits ℓ × Fin L) :=
    (Finset.univ.filter fun b : Qubits ℓ × Fin L => b.1 = k0 ∨ h0 b.1 b.2 = true).toList
    with hbl
  have blnd : bl.Nodup := Finset.nodup_toList _
  have fst : ∀ b, (cond b).map Prod.fst =
      (List.finRange ℓ).map (fun j => eB ℓ L i (rWire ℓ L i j)) ++
        if b.1 = k0 then [xw ℓ L i b.2] else [] := by
    intro b
    simp only [hcond, jpat, List.map_append, List.map_map]
    congr 1
    split_ifs <;> rfl
  have memfst : ∀ b, ∀ x ∈ (cond b).map Prod.fst,
      (∃ j, eB ℓ L i (rWire ℓ L i j) = x) ∨ x = xw ℓ L i b.2 := by
    intro b x hx
    rw [fst, List.mem_append] at hx
    rcases hx with hx | hx
    · obtain ⟨j, _, hj⟩ := List.mem_map.1 hx
      exact Or.inl ⟨j, hj⟩
    · split_ifs at hx
      · exact Or.inr (List.mem_singleton.1 hx)
      · simp at hx
  have tgt_cond : ∀ b b', tgt b' ∉ (cond b).map Prod.fst := by
    intro b b' h
    rcases memfst b _ h with ⟨j, hj⟩ | h
    · exact rW_ne_eW ℓ L i j b'.2 ((eB ℓ L i).injective hj)
    · exact xw_ne_e ℓ L i _ _ h
  have tgt_anc : ∀ b, tgt b ∉ ancs ℓ L i := by
    intro b h
    obtain ⟨a, ha⟩ := (mem_ancs _).1 h
    exact aw_ne_e ℓ L i a _ ha.symm
  have condnd : ∀ b, ((cond b).map Prod.fst).Nodup := by
    intro b
    rw [fst, List.nodup_append]
    refine ⟨(List.nodup_finRange ℓ).map
      ((eB ℓ L i).injective.comp (rW_inj ℓ L i)), ?_, ?_⟩
    · split_ifs <;> simp
    · intro x hx y hy hxy
      obtain ⟨j, _, hj⟩ := List.mem_map.1 hx
      split_ifs at hy
      · rw [List.mem_singleton] at hy
        exact xw_ne_e ℓ L i _ _ (hj.trans (hxy.trans hy))
      · simp at hy
  have h1 : ∀ b ∈ bl, (tgt b :: ((cond b).map Prod.fst ++ ancs ℓ L i)).Nodup := by
    intro b _
    rw [List.nodup_cons, List.mem_append, not_or, List.nodup_append]
    refine ⟨⟨tgt_cond b b, tgt_anc b⟩, condnd b, ancs_nodup, ?_⟩
    intro x hx y hy hxy
    obtain ⟨a, ha⟩ := (mem_ancs _).1 hy
    rcases memfst b x hx with ⟨j, hj⟩ | h
    · exact aw_ne_e ℓ L i a _ (hj.trans (hxy.trans ha.symm))
    · exact xw_ne_aw ℓ L i b.2 a (h.symm.trans (hxy.trans ha.symm))
  have h2 : ∀ b ∈ bl, (cond b).length ≤ (ancs ℓ L i).length + 1 ∧ (cond b).length ≤ ℓ + 1 := by
    intro b _
    have : (cond b).length ≤ ℓ + 1 := by
      simp only [hcond, jpat, List.length_append, List.length_map, List.length_finRange]
      split_ifs <;> simp
    refine ⟨?_, this⟩
    simp only [ancs, List.length_ofFn]
    omega
  obtain ⟨c, hc, hcm⟩ := exists_blocks cond tgt (ancs ℓ L i) (ℓ + 1) bl h1 h2
    (fun b _ b' _ => tgt_cond b b') (fun b _ => tgt_anc b)
  refine ⟨c, hc.trans ?_, fun m x hm => ?_⟩
  · refine Nat.mul_le_mul_right _ ?_
    rw [hbl, Finset.length_toList]
    refine (Finset.card_filter_le _ _).trans (le_of_eq ?_)
    simp [Qubits]
  refine Impl.perm _ (copyB_inv _) (fun z => ?_)
  set y := Function.extend (eB ℓ L i) z m with hy
  have clean : ∀ a ∈ ancs ℓ L i, y a = false := by
    intro a ha
    obtain ⟨a', rfl⟩ := (mem_ancs _).1 ha
    rw [hy, extend_off _ _ (aw_not_range ℓ L i a'), hm.clean]
  have s := hcm y clean
  suffices e : (fun w => xor (y w) (bl.foldr (fun b acc =>
      xor (decide (tgt b = w) && (cond b).all fun p => y p.1 == p.2) acc) false)) =
      Function.extend (eB ℓ L i) (copyB (Function.update h0 k0 x) z) m by
    rwa [e] at s
  obtain ⟨o, r, ev, wv, rfl⟩ := slice_surj z
  have yR : ∀ j, y (eB ℓ L i (rWire ℓ L i j)) = r j := by
    intro j; rw [hy, extend_on, asm_rW]
  have yX : ∀ a, y (xw ℓ L i a) = x a := by
    intro a; rw [hy, extend_off _ _ (xw_not_range ℓ L i a), hm.input]
  have condv : ∀ b, ((cond b).all fun p => y p.1 == p.2) = true ↔
      r = b.1 ∧ (b.1 = k0 → x b.2 = true) := by
    intro b
    simp only [hcond, List.all_append, Bool.and_eq_true, jpat_all y b.1 r yR]
    refine and_congr_right fun _ => ?_
    split_ifs with h
    · simp [h, yX]
    · simp [h]
  have fold0 : ∀ w, (∀ a, eB ℓ L i (eW ℓ L i a) ≠ w) → bl.foldr (fun b acc =>
      xor (decide (tgt b = w) && (cond b).all fun p => y p.1 == p.2) acc) false = false := by
    intro w hw
    have : ∀ l : List (Qubits ℓ × Fin L), l.foldr (fun b acc =>
        xor (decide (tgt b = w) && (cond b).all fun p => y p.1 == p.2) acc) false = false := by
      intro l
      induction l with
      | nil => rfl
      | cons b l ih =>
        rw [List.foldr_cons, ih, decide_eq_false (hw b.2 : tgt b ≠ w)]
        rfl
    exact this bl
  have fold1 : ∀ a, bl.foldr (fun b acc =>
      xor (decide (tgt b = eB ℓ L i (eW ℓ L i a)) && (cond b).all fun p => y p.1 == p.2)
        acc) false = Function.update h0 k0 x r a := by
    intro a
    have mem : (r, a) ∈ bl ↔ r = k0 ∨ h0 r a = true := by
      rw [hbl, Finset.mem_toList, Finset.mem_filter]
      simp
    refine foldr_xor_single (fun b => decide (tgt b = eB ℓ L i (eW ℓ L i a)) &&
      (cond b).all fun p => y p.1 == p.2) (r, a) _ bl blnd (fun b _ hb => ?_)
      (fun hm => ?_) (fun hm => ?_)
    · rw [Bool.and_eq_false_iff]
      by_cases ht : tgt b = eB ℓ L i (eW ℓ L i a)
      · right
        have ha : b.2 = a := eW_inj ℓ L i ((eB ℓ L i).injective ht)
        rw [Bool.eq_false_iff, Ne, condv]
        rintro ⟨hr, _⟩
        exact hb (Prod.ext hr.symm ha)
      · left; exact decide_eq_false ht
    · have cv := condv (r, a)
      simp only [true_and] at cv
      have d1 : decide (tgt (r, a) = eB ℓ L i (eW ℓ L i a)) = true := decide_eq_true rfl
      rw [d1, Bool.true_and, Bool.eq_iff_iff, cv]
      by_cases h : r = k0
      · subst h; simp
      · rw [Function.update_of_ne h]
        have : h0 r a = true := (mem.1 hm).resolve_left h
        simp [h, this]
    · rw [mem, not_or] at hm
      rw [Function.update_of_ne hm.1]
      exact Bool.eq_false_iff.2 hm.2
  funext w
  by_cases hw : w ∈ Set.range (eB ℓ L i)
  · obtain ⟨v, rfl⟩ := hw
    rw [extend_on, hy, extend_on, ← hy, copyB_asm]
    by_cases hv : ∃ a, eW ℓ L i a = v
    · obtain ⟨a, rfl⟩ := hv
      rw [fold1, asm_eW, asm_eW]
    · rw [fold0 _ (fun a h => hv ⟨a, (eB ℓ L i).injective h⟩), Bool.xor_false]
      induction v using Fin.addCases with
      | left v =>
        induction v using Fin.addCases with
        | left v => simp [assemble, Fin.append_left]
        | right v => exact absurd ⟨v, rfl⟩ hv
      | right v => simp [assemble, Fin.append_right]
  · rw [extend_off _ _ hw, fold0 _ (fun a h => hw ⟨_, h⟩), hy, extend_off _ _ hw,
      Bool.xor_false]

lemma exists_flipC :
    ∃ c : QCircuit (NW ℓ L i), c.length ≤ 16 * (ℓ + L) + 1 ∧
      ∀ (m : Qubits (NW ℓ L i)) (x : Qubits L), Loaded ℓ L i m x →
        Impl ℓ L i m c (fun ψ z => ψ (flipB z)) := by
  set ps : List (Fin (NW ℓ L i) × Bool) := jpat (fun _ => false) ++
    (List.finRange L).map (fun a => (eB ℓ L i (eW ℓ L i a), false)) with hps
  set t := eB ℓ L i (oW ℓ L i) with ht
  have fst : ps.map Prod.fst =
      (List.finRange ℓ).map (fun j => eB ℓ L i (rWire ℓ L i j)) ++
      (List.finRange L).map (fun a => eB ℓ L i (eW ℓ L i a)) := by
    simp [hps, jpat, Function.comp_def]
  have memfst : ∀ x ∈ ps.map Prod.fst,
      ∃ v, eB ℓ L i v = x ∧ ((∃ j, rWire ℓ L i j = v) ∨ ∃ a, eW ℓ L i a = v) := by
    intro x hx
    rw [fst, List.mem_append] at hx
    rcases hx with hx | hx
    · obtain ⟨j, _, hj⟩ := List.mem_map.1 hx
      exact ⟨_, hj, Or.inl ⟨j, rfl⟩⟩
    · obtain ⟨a, _, ha⟩ := List.mem_map.1 hx
      exact ⟨_, ha, Or.inr ⟨a, rfl⟩⟩
  have nd : (t :: (ps.map Prod.fst ++ ancs ℓ L i)).Nodup := by
    rw [List.nodup_cons, List.mem_append, not_or, List.nodup_append]
    refine ⟨⟨?_, ?_⟩, ?_, ancs_nodup, ?_⟩
    · intro h
      obtain ⟨v, hv, h⟩ := memfst _ h
      have := (eB ℓ L i).injective hv
      rcases h with ⟨j, hj⟩ | ⟨a, ha⟩
      · exact oW_ne_rW ℓ L i j (this.symm.trans hj.symm)
      · exact oW_ne_eW ℓ L i a (this.symm.trans ha.symm)
    · intro h
      obtain ⟨a, ha⟩ := (mem_ancs _).1 h
      exact aw_ne_e ℓ L i a _ ha.symm
    · rw [fst, List.nodup_append]
      refine ⟨(List.nodup_finRange ℓ).map ((eB ℓ L i).injective.comp (rW_inj ℓ L i)),
        (List.nodup_finRange L).map ((eB ℓ L i).injective.comp (eW_inj ℓ L i)), ?_⟩
      intro x hx y hy hxy
      obtain ⟨j, _, hj⟩ := List.mem_map.1 hx
      obtain ⟨a, _, ha⟩ := List.mem_map.1 hy
      exact rW_ne_eW ℓ L i j a ((eB ℓ L i).injective (hj.trans (hxy.trans ha.symm)))
    · intro x hx y hy hxy
      obtain ⟨v, hv, _⟩ := memfst x hx
      obtain ⟨a, ha⟩ := (mem_ancs _).1 hy
      exact aw_ne_e ℓ L i a v (hv.trans (hxy.trans ha.symm))
  have len : ps.length = ℓ + L := by simp [hps, jpat]
  obtain ⟨c, hc, hcm⟩ := exists_mcx t ps (ancs ℓ L i) nd
    (by rw [len]; simp only [ancs, List.length_ofFn]; omega)
  refine ⟨c, by rwa [len] at hc, fun m x hm => ?_⟩
  refine Impl.perm _ flipB_inv (fun z => ?_)
  set y := Function.extend (eB ℓ L i) z m with hy
  have clean : ∀ a ∈ ancs ℓ L i, y a = false := by
    intro a ha
    obtain ⟨a', rfl⟩ := (mem_ancs _).1 ha
    rw [hy, extend_off _ _ (aw_not_range ℓ L i a'), hm.clean]
  have s := hcm y clean
  suffices e : Function.update y t (xor (y t) (ps.all fun p => y p.1 == p.2)) =
      Function.extend (eB ℓ L i) (flipB z) m by
    rwa [e] at s
  obtain ⟨o, r, ev, wv, rfl⟩ := slice_surj z
  have yR : ∀ j, y (eB ℓ L i (rWire ℓ L i j)) = r j := by
    intro j; rw [hy, extend_on, asm_rW]
  have yE : ∀ a, y (eB ℓ L i (eW ℓ L i a)) = ev a := by
    intro a; rw [hy, extend_on, asm_eW]
  have yt : y t = o 0 := by rw [ht, hy, extend_on, asm_oW]
  have cv : (ps.all fun p => y p.1 == p.2) = true ↔
      r = (fun _ => false) ∧ ev = (fun _ => false) := by
    simp only [hps, List.all_append, Bool.and_eq_true, jpat_all y _ r yR]
    refine and_congr_right fun _ => ?_
    simp only [List.all_eq_true, List.forall_mem_map, List.mem_finRange, forall_true_left, yE,
      beq_iff_eq]
    exact (funext_iff (f := ev) (g := fun _ => false)).symm
  funext w
  by_cases hwt : w = t
  · subst hwt
    rw [Function.update_self, yt, ht, extend_on, flipB_asm, asm_oW]
    by_cases h : r = (fun _ => false) ∧ ev = (fun _ => false)
    · rw [if_pos h, cv.2 h]; simp [flipO]
    · rw [if_neg h, Bool.eq_false_iff.2 (mt cv.1 h), Bool.xor_false]
  · rw [Function.update_of_ne hwt]
    by_cases hw : w ∈ Set.range (eB ℓ L i)
    · obtain ⟨v, rfl⟩ := hw
      rw [extend_on, hy, extend_on, flipB_asm]
      have hv : v ≠ oW ℓ L i := fun h => hwt (by rw [h])
      induction v using Fin.addCases with
      | left v =>
        induction v using Fin.addCases with
        | left v =>
          induction v using Fin.addCases with
          | left v =>
            exact absurd (by rw [Subsingleton.elim v 0]; rfl) hv
          | right v => simp [assemble, Fin.append_left, Fin.append_right]
        | right v => simp [assemble, Fin.append_left, Fin.append_right]
      | right v => simp [assemble, Fin.append_right]
    · rw [hy, extend_off _ _ hw, extend_off _ _ hw]

/-- The advice before the workspace state is spread out. -/
def ψ0 (φ : Qubits i → ℂ) : Qubits (OREIWires ℓ L i) → ℂ := fun z =>
  if sliceO z = (fun _ => false) ∧ sliceR z = (fun _ => false) ∧ sliceE z = (fun _ => false)
  then φ (sliceI z) else 0

lemma sq_ψ0 (φ : Qubits i → ℂ) : sq (ψ0 (ℓ := ℓ) (L := L) φ) = sq φ := by
  unfold sq
  rw [← Equiv.sum_comp (asm ℓ L i), Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, asm_apply, ψ0, sliceO_assemble, sliceR_assemble,
    sliceE_assemble, sliceI_assemble]
  rw [Finset.sum_eq_single (fun _ => false : Qubits 1)]
  · rw [Finset.sum_eq_single (fun _ => false : Qubits ℓ)]
    · rw [Finset.sum_eq_single (fun _ => false : Qubits L)]
      · simp
      · intro e _ he
        simp [he]
      · simp
    · intro r _ hr
      simp [hr]
    · simp
  · intro o _ ho
    simp [ho]
  · simp

lemma prep_ψ0 (h : Qubits ℓ → Qubits L) (φ : Qubits i → ℂ) :
    (fun z => ((HB ℓ L i (List.finRange ℓ)).unitary *ᵥ ψ0 φ) (copyB h z)) =
      Φ (init h φ) := by
  funext z
  obtain ⟨o, r, e, w, rfl⟩ := slice_surj z
  rw [copyB_asm, HB_full, Φ_assemble, Finset.sum_eq_single (fun _ => false : Qubits ℓ)]
  · rw [HM_zero_right]
    congr 1
    simp only [ψ0, init, mk0, sliceO_assemble, sliceR_assemble, sliceE_assemble,
      sliceI_assemble, true_and]
    refine if_congr (and_congr_right fun _ => ?_) rfl rfl
    simp only [funext_iff]
    refine forall_congr' fun a => ?_
    cases e a <;> cases h r a <;> simp
  · intro r' _ hr
    simp [ψ0, hr]
  · simp

lemma query_eq (h : Qubits ℓ → Qubits L) (ψ : Qubits (OREIWires ℓ L i) → ℂ) :
    (fun z => ((HB ℓ L i (List.finRange ℓ)).unitary *ᵥ
        (fun z => ((HB ℓ L i (List.finRange ℓ)).unitary *ᵥ (fun z => ψ (copyB h z)))
          (flipB z))) (copyB h z)) =
      embedOp (reflectionOracle ℓ L (fun b => toBits (h (ofBits ℓ b)))) (oreWires ℓ L i) *ᵥ ψ := by
  have hg : ∀ r : Qubits ℓ, (fun b => toBits (h (ofBits ℓ b))) (toBits r) = toBits (h r) := by
    intro r
    have : ofBits ℓ (toBits r) = r := by
      funext a; simp [ofBits, toBits]
    simp only [this]
  set H := (HB ℓ L i (List.finRange ℓ)).unitary with hH
  set ψ1 : Qubits (OREIWires ℓ L i) → ℂ := fun z => ψ (copyB h z) with hψ1
  set ψ2 := H *ᵥ ψ1 with hψ2
  set δ : Qubits (OREIWires ℓ L i) → ℂ := fun z => ψ2 (flipB z) - ψ2 z with hδ
  have h3 : (fun z => ψ2 (flipB z)) = ψ2 + δ := by
    funext z; simp [hδ]
  have h4 : H *ᵥ ψ2 = ψ1 := HB_HB ψ1
  funext z
  obtain ⟨o, r, e, w, rfl⟩ := slice_surj z
  rw [refl_mulVec ℓ L i _ h hg, copyB_asm, h3, Matrix.mulVec_add, h4, Pi.add_apply]
  have first : ψ1 (assemble o r (fun a => xor (e a) (h r a)) w) = ψ (assemble o r e w) := by
    simp only [hψ1, copyB_asm]
    congr 2
    funext a; simp
  rw [first]
  congr 1
  rw [HB_full]
  have iff0 : (fun a => xor (e a) (h r a)) = (fun _ => false) ↔ e = h r := by
    simp only [funext_iff]
    refine forall_congr' fun a => ?_
    cases e a <;> cases h r a <;> simp
  have val2 : ∀ o : Qubits 1, ψ2 (assemble o (fun _ => false) (fun _ => false) w) =
      sc ℓ * ∑ r' : Qubits ℓ, ψ (assemble o r' (h r') w) := by
    intro o
    rw [hψ2, hH, HB_full, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [HM_zero_left]
    simp [hψ1, copyB_asm]
  have δv : ∀ r' : Qubits ℓ, δ (assemble o r' (fun a => xor (e a) (h r a)) w) =
      if r' = (fun _ => false) then
        (if e = h r then sc ℓ * ∑ r'' : Qubits ℓ,
          (ψ (assemble (flipO o) r'' (h r'') w) - ψ (assemble o r'' (h r'') w)) else 0)
      else 0 := by
    intro r'
    simp only [hδ, flipB_asm, iff0]
    by_cases h1 : r' = (fun _ => false)
    · rw [if_pos h1]
      by_cases h2 : e = h r
      · have e0 : (fun a => xor (e a) (h r a)) = (fun _ => false) := iff0.2 h2
        rw [if_pos ⟨h1, h2⟩, if_pos h2, h1, e0, val2, val2, ← mul_sub,
          ← Finset.sum_sub_distrib]
      · rw [if_neg (fun h => h2 h.2), if_neg h2, sub_self]
    · rw [if_neg (fun h => h1 h.1), if_neg h1, sub_self]
  simp only [δv, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    HM_zero_right]
  split_ifs
  · rw [← mul_assoc, sc_mul_self]
  · rfl

theorem exists_test (l : List (Step L i)) (φ : Qubits i → ℂ) (hφ : sq φ = 1)
    (out0 : Fin (OREIWires 0 L i)) (k0 : Qubits ℓ) (h0 : Qubits ℓ → Qubits L) :
    ∃ T : QTest, IsState T.advice ∧ T.inW.Nodup ∧ T.out.length = 1 ∧
      T.size ≤ NW ℓ L i + L + (l.length + 1) *
        (2 * (2 ^ ℓ * L * (16 * (ℓ + 1) + 1)) + 2 * ℓ + (16 * (ℓ + L) + 1)) ∧
      ∀ x : Bits, x.length = L →
        T.accept x = acc (Function.update h0 k0 (ofBits L x)) l φ out0 := by
  obtain ⟨cc, hcc, ccm⟩ := exists_copyC (i := i) k0 h0
  obtain ⟨fc, hfc, fcm⟩ := exists_flipC (ℓ := ℓ) (L := L) (i := i)
  set Hc : QCircuit (NW ℓ L i) :=
    (HB ℓ L i (List.finRange ℓ)).map (shiftGate (eB ℓ L i)) with hHc
  have Hlen : Hc.length = ℓ := by simp [hHc, HB]
  set qc : QCircuit (NW ℓ L i) := cc ++ Hc ++ fc ++ Hc ++ cc with hqc
  set tr : Step L i → QCircuit (NW ℓ L i) := fun s => match s with
    | .gate a => ([⟨a.gate, a.mem, a.wires.trans (ι ℓ L i)⟩] :
        QCircuit (OREIWires ℓ L i)).map (shiftGate (eB ℓ L i))
    | .query => qc with htr
  set circ : QCircuit (NW ℓ L i) := (Hc ++ cc) ++ l.flatMap tr with hcirc
  set inW : List (Fin (NW ℓ L i)) := List.ofFn (xw ℓ L i) with hinW
  set adv : Qubits (NW ℓ L i) → ℂ := lift (eB ℓ L i) (fun _ => false) (ψ0 φ) with hadv
  let T : QTest :=
    { n := NW ℓ L i
      advice := WithLp.toLp 2 adv
      inW := inW
      circ := circ
      out := [eB ℓ L i (ι ℓ L i out0)] }
  have innd : inW.Nodup := List.nodup_ofFn.2 (xw_inj ℓ L i)
  refine ⟨T, ?_, innd, rfl, ?_, fun x hx => ?_⟩
  · show ‖(WithLp.toLp 2 adv : EuclideanSpace ℂ (Qubits (NW ℓ L i)))‖ = 1
    rw [hadv, norm_lift]
    have h1 := sq_eq_norm (ψ0 (ℓ := ℓ) (L := L) φ)
    rw [sq_ψ0, hφ] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [← h1, one_pow])
  · set K0 := 2 * (2 ^ ℓ * L * (16 * (ℓ + 1) + 1)) + 2 * ℓ + (16 * (ℓ + L) + 1) with hK
    have qlen : qc.length ≤ K0 := by
      simp only [hqc, List.length_append, Hlen]
      omega
    have trlen : ∀ s ∈ l, (tr s).length ≤ K0 := by
      intro s _
      cases s with
      | gate a =>
        simp only [htr, List.map_cons, List.map_nil, List.length_singleton]
        omega
      | query => exact qlen
    have bodylen : ∀ l' : List (Step L i), (∀ s ∈ l', (tr s).length ≤ K0) →
        (l'.flatMap tr).length ≤ l'.length * K0 := by
      intro l'
      induction l' with
      | nil => simp
      | cons s l' ih =>
        intro h
        rw [List.flatMap_cons, List.length_append, List.length_cons, add_mul, one_mul]
        have := h s (by simp)
        have := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
        omega
    have := bodylen l trlen
    show NW ℓ L i + inW.length + circ.length ≤ _
    rw [hinW, List.length_ofFn, hcirc]
    simp only [List.length_append, Hlen]
    rw [add_mul, one_mul]
    omega
  · set m : Qubits (NW ℓ L i) := flipMask inW x with hm
    set xv : Qubits L := ofBits L x with hxv
    set h := Function.update h0 k0 xv with hh
    have m_off : ∀ a : Fin (NW ℓ L i), (∀ j, xw ℓ L i j ≠ a) → m a = false := by
      intro a ha
      refine flipMask_notMem _ _ _ (fun h => ?_)
      obtain ⟨j, hj⟩ := List.mem_ofFn.1 h
      exact ha j hj
    have loaded : Loaded ℓ L i m xv := by
      refine ⟨fun a => ?_, fun a => m_off _ (fun j => xw_ne_aw ℓ L i j a)⟩
      have ha : a.val < x.length := by have := a.2; omega
      rw [Bool.eq_iff_iff, hm, flipMask_iff, hxv]
      unfold ofBits
      rw [List.getD_eq_getElem _ _ ha]
      constructor
      · rintro ⟨j, h1, h2⟩
        rw [hinW, List.getElem?_ofFn] at h1
        split_ifs at h1 with hj
        have : j = a.val := congrArg Fin.val (xw_inj ℓ L i (Option.some.inj h1))
        subst this
        rw [List.getElem?_eq_getElem ha] at h2
        exact Option.some.inj h2
      · intro h
        refine ⟨a.val, ?_, by rw [List.getElem?_eq_getElem ha, h]⟩
        rw [hinW, List.getElem?_ofFn, dif_pos a.2]
    have step1 : loadX inW x *ᵥ adv = lift (eB ℓ L i) m (ψ0 φ) := by
      funext y
      rw [loadX_mulVec, ← hm, hadv]
      unfold lift
      have me : (fun a => xor (y a) (m a)) ∘ eB ℓ L i = y ∘ eB ℓ L i := by
        funext j
        have : m (eB ℓ L i j) = false :=
          m_off _ (fun k h => xw_ne_e ℓ L i k j h.symm)
        simp [this]
      rw [me]
      refine if_congr ?_ rfl rfl
      refine forall_congr' fun a => imp_congr_right fun _ => ?_
      cases h1 : y a <;> cases h2 : m a <;> simp [h1, h2]
    have icc := ccm m xv loaded
    rw [← hh] at icc
    have ifc := fcm m xv loaded
    have iH : Impl ℓ L i m Hc (fun ψ => (HB ℓ L i (List.finRange ℓ)).unitary *ᵥ ψ) :=
      Impl.shift m _
    have iq : ∀ χ : Fam ℓ L i, qc.unitary *ᵥ lift (eB ℓ L i) m (Φ χ) =
        lift (eB ℓ L i) m (Φ (Q h χ)) := by
      intro χ
      have := (((icc.append iH).append ifc).append iH).append icc
      rw [← hqc] at this
      rw [this (Φ χ)]
      beta_reduce
      congr 1
      rw [query_eq]
      refine refl_Φ _ h (fun r => ?_) χ
      have : ofBits ℓ (toBits r) = r := by
        funext a; simp [ofBits, toBits]
      simp only [this]
    have body : ∀ (l' : List (Step L i)) (χ : Fam ℓ L i),
        Circuit.unitary (l'.flatMap tr) *ᵥ lift (eB ℓ L i) m (Φ χ) =
          lift (eB ℓ L i) m (Φ (run h l' χ)) := by
      intro l'
      induction l' with
      | nil => intro χ; simp [unitary_nil, run]
      | cons s l' ih =>
        intro χ
        have one : Circuit.unitary (tr s) *ᵥ lift (eB ℓ L i) m (Φ χ) =
            lift (eB ℓ L i) m (Φ (step h s χ)) := by
          cases s with
          | gate a =>
            simp only [htr]
            rw [shift_lift, unitary_cons, unitary_nil, one_mul]
            congr 1
            exact embed_Φ _ _ _
          | query => exact iq χ
        rw [List.flatMap_cons, unitary_append, ← Matrix.mulVec_mulVec, one, ih]
        rfl
    have prep : Circuit.unitary (Hc ++ cc) *ᵥ lift (eB ℓ L i) m (ψ0 φ) =
        lift (eB ℓ L i) m (Φ (init h φ)) := by
      rw [(iH.append icc) (ψ0 φ)]
      beta_reduce
      rw [prep_ψ0]
    have total : (outcomeProj T.out [true] * T.circ.unitary * loadX T.inW x) *ᵥ adv =
        lift (eB ℓ L i) m (Φ (proj out0 (run h l (init h φ)))) := by
      show (outcomeProj ([ι ℓ L i out0].map (eB ℓ L i)) [true] *
        Circuit.unitary ((Hc ++ cc) ++ l.flatMap tr) * loadX inW x) *ᵥ adv = _
      rw [unitary_append]
      simp only [← Matrix.mulVec_mulVec]
      rw [step1, prep, body, outcome_lift, outcome_Φ]
      rfl
    show ‖act (outcomeProj T.out [true] * T.circ.unitary * loadX T.inW x) T.advice‖ ^ 2 = _
    unfold act
    show ‖(WithLp.toLp 2 ((outcomeProj T.out [true] * T.circ.unitary * loadX T.inW x) *ᵥ adv) :
      EuclideanSpace ℂ (Qubits (NW ℓ L i)))‖ ^ 2 = _
    rw [total, norm_lift, ← sq_eq_norm, sq_Φ]
    rfl

end Test

/-! ## Translating the oracle circuit -/

lemma translate {c L i : ℕ} (C : OREICircuit c L i) (hC : IsRespectful C) :
    ∃ l : List (Step L i), l.length = C.length ∧
      ∀ (f : Bits → Bits) (g : Qubits c → Qubits L), (∀ r, f (toBits r) = toBits (g r)) →
        ∀ χ : Fam c L i, C.op (reflectionOracle c L f) *ᵥ Φ χ = Φ (run g l χ) := by
  induction C with
  | nil =>
    refine ⟨[], rfl, fun f g _ χ => ?_⟩
    simp [OREICircuit.op, OracleCircuit.unitary, run]
  | cons st C ih =>
    obtain ⟨l, hl, hlm⟩ := ih (fun s hs => hC s (List.mem_cons_of_mem _ hs))
    have one : ∃ s : Step L i, ∀ (f : Bits → Bits) (g : Qubits c → Qubits L),
        (∀ r, f (toBits r) = toBits (g r)) → ∀ χ : Fam c L i,
        OracleStep.mat (fun _ => reflectionOracle c L f) st *ᵥ Φ χ = Φ (step g s χ) := by
      have h := hC st (by simp)
      cases st with
      | gate a =>
        obtain ⟨w0, hw0⟩ := exists_wires a.wires h
        refine ⟨.gate ⟨a.gate, a.mem, w0⟩, fun f g _ χ => ?_⟩
        show embedOp a.gate.mat a.wires *ᵥ Φ χ = _
        rw [← hw0]
        exact embed_Φ _ _ _
      | query k adj ctrl w hc =>
        obtain ⟨h1, h2, h3⟩ := h
        subst h1 h2
        have hw : w = oreWires c L i := eq_of_heq h3
        refine ⟨.query, fun f g hg χ => ?_⟩
        show embedOp (reflectionOracle c L f) w *ᵥ Φ χ = _
        rw [hw]
        exact refl_Φ f g hg χ
    obtain ⟨s, hs⟩ := one
    refine ⟨s :: l, by simp [hl], fun f g hg χ => ?_⟩
    have e : OREICircuit.op (st :: C) (reflectionOracle c L f) =
        OREICircuit.op C (reflectionOracle c L f) *
          OracleStep.mat (fun _ => reflectionOracle c L f) st := by
      simp [OREICircuit.op, OracleCircuit.unitary]
    rw [e, ← Matrix.mulVec_mulVec, hs f g hg, hlm f g hg]
    rfl

lemma oracle_eq {c L i : ℕ} (C : OREICircuit c L i) (l : List (Step L i))
    (f : Bits → Bits) (g : Qubits c → Qubits L) (hg : ∀ r, f (toBits r) = toBits (g r))
    (hl : ∀ χ : Fam c L i, C.op (reflectionOracle c L f) *ᵥ Φ χ = Φ (run g l χ))
    (out0 : Fin (OREIWires 0 L i)) (φ : EuclideanSpace ℂ (Qubits i)) :
    oracleAccept c L i f C (ι c L i out0) φ = acc g l (WithLp.ofLp φ) out0 := by
  have inp : oreiInput c L i f φ = WithLp.toLp 2 (Φ (init g (WithLp.ofLp φ))) := by
    unfold oreiInput
    congr 1
    funext z
    obtain ⟨o, r, e, w, rfl⟩ := slice_surj z
    rw [Φ_assemble]
    simp only [init, mk0, sliceO_assemble, sliceR_assemble, sliceE_assemble, sliceI_assemble,
      sampleAmp, hg]
    have : (toBits e = toBits (g r)) ↔ e = g r :=
      ⟨fun h => List.ofFn_injective h, fun h => by rw [h]⟩
    simp only [this, sc]
    by_cases h1 : o = fun _ => false
    · by_cases h2 : e = g r
      · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩]
      · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2), zero_mul, mul_zero]
    · rw [if_neg h1, if_neg (fun h => h1 h.1), mul_zero]
  unfold oracleAccept oracleOutput acc
  rw [inp, ← sq_Φ, sq_eq_norm]
  unfold act proj
  rw [← outcome_Φ, ← hl]

/-! ## Hybrid -/

lemma resample {c ℓ : ℕ} (k : Qubits ℓ) (F : Y c ℓ → Qubits c → ℝ)
    (hF : ∀ y r' r, F (Function.update y k r') r = F y r) :
    Ey (fun y => F y (y k)) = Ey (fun y => ((2 : ℝ) ^ c)⁻¹ * ∑ r, F y r) := by
  have key : ∑ y : Y c ℓ, ∑ _r : Qubits c, F y (y k) = ∑ y : Y c ℓ, ∑ r : Qubits c, F y r := by
    rw [← Fintype.sum_prod_type' (f := fun (y : Y c ℓ) (_ : Qubits c) => F y (y k)),
      ← Fintype.sum_prod_type' (f := fun (y : Y c ℓ) (r : Qubits c) => F y r)]
    let σ : Y c ℓ × Qubits c → Y c ℓ × Qubits c := fun p => (Function.update p.1 k p.2, p.1 k)
    have σinv : Function.Involutive σ := by
      intro p
      simp [σ]
    refine Fintype.sum_equiv (Function.Involutive.toPerm σ σinv) _ _ (fun p => ?_)
    simp only [Function.Involutive.coe_toPerm, σ, hF]
  have cc : (Fintype.card (Qubits c) : ℝ) = (2 : ℝ) ^ c := by simp [Qubits]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cc] at key
  rw [← Finset.mul_sum] at key
  have h2 : (2 : ℝ) ^ c ≠ 0 := by positivity
  rw [Ey_mul_left]
  unfold Ey
  rw [(eq_inv_mul_iff_mul_eq₀ h2).2 key]
  ring

lemma hybrid {c ℓ L : ℕ} (G : (Qubits ℓ → Qubits L) → ℝ) (g0 g1 : Qubits c → Qubits L) (δ : ℝ)
    (h : δ ≤ |Ey (fun y : Y c ℓ => G (g0 ∘ y)) - Ey (fun y : Y c ℓ => G (g1 ∘ y))|) :
    ∃ (k : Qubits ℓ) (h0 : Qubits ℓ → Qubits L),
      δ / (2 : ℝ) ^ ℓ ≤ |((2 : ℝ) ^ c)⁻¹ * ∑ r, G (Function.update h0 k (g0 r)) -
        ((2 : ℝ) ^ c)⁻¹ * ∑ r, G (Function.update h0 k (g1 r))| := by
  set n := 2 ^ ℓ with hn
  have card : Fintype.card (Qubits ℓ) = n := by simp [Qubits, hn]
  let E : Qubits ℓ ≃ Fin n := Fintype.equivFinOfCardEq card
  let base : ℕ → Y c ℓ → Qubits ℓ → Qubits L := fun j y ω =>
    if (E ω).val < j then g1 (y ω) else g0 (y ω)
  set H : ℕ → ℝ := fun j => Ey (fun y : Y c ℓ => G (base j y)) with hH
  have H0 : H 0 = Ey (fun y : Y c ℓ => G (g0 ∘ y)) := by
    simp only [hH]
    congr 1
  have Hn : H n = Ey (fun y : Y c ℓ => G (g1 ∘ y)) := by
    simp only [hH]
    congr 1
    funext y
    congr 1
    funext ω
    simp [base, (E ω).2]
  have n0 : 0 < n := Nat.two_pow_pos ℓ
  have tel : δ ≤ ∑ j ∈ Finset.range n, |H j - H (j + 1)| := by
    refine h.trans ?_
    rw [← H0, ← Hn, ← Finset.sum_range_sub' H n]
    exact Finset.abs_sum_le_sum_abs _ _
  have pick : ∃ j ∈ Finset.range n, δ / (n : ℝ) ≤ |H j - H (j + 1)| := by
    refine Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.2 (by omega)) ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀]
    · exact tel
    · exact_mod_cast (show n ≠ 0 by omega)
  obtain ⟨j, hj, hjd⟩ := pick
  rw [Finset.mem_range] at hj
  set k := E.symm ⟨j, hj⟩ with hk
  have Ek : (E k).val = j := by rw [hk, E.apply_symm_apply]
  have ne : ∀ ω, ω ≠ k → (E ω).val ≠ j := by
    intro ω hω e
    apply hω
    apply E.injective
    exact Fin.ext (e.trans Ek.symm)
  have e0 : ∀ y, base j y = Function.update (base j y) k (g0 (y k)) := by
    intro y
    symm
    rw [Function.update_eq_self_iff]
    simp [base, Ek]
  have e1 : ∀ y, base (j + 1) y = Function.update (base j y) k (g1 (y k)) := by
    intro y
    funext ω
    by_cases hω : ω = k
    · subst hω
      simp [base, Ek]
    · rw [Function.update_of_ne hω]
      have := ne ω hω
      simp only [base]
      refine if_congr ?_ rfl rfl
      omega
  have indep : ∀ (y : Y c ℓ) (r' : Qubits c) (v : Qubits L),
      Function.update (base j (Function.update y k r')) k v =
        Function.update (base j y) k v := by
    intro y r' v
    funext ω
    by_cases hω : ω = k
    · subst hω; simp
    · simp only [Function.update_of_ne hω, base]
  set X : Y c ℓ → ℝ := fun y => ((2 : ℝ) ^ c)⁻¹ * ∑ r, G (Function.update (base j y) k (g0 r)) -
    ((2 : ℝ) ^ c)⁻¹ * ∑ r, G (Function.update (base j y) k (g1 r)) with hX
  have diff : H j - H (j + 1) = Ey X := by
    have a : H j = Ey (fun y : Y c ℓ => ((2 : ℝ) ^ c)⁻¹ *
        ∑ r, G (Function.update (base j y) k (g0 r))) := by
      rw [← resample k (fun y r => G (Function.update (base j y) k (g0 r)))
        (fun y r' r => by simp only [indep])]
      simp only [hH]
      congr 1
      funext y
      rw [← e0]
    have b : H (j + 1) = Ey (fun y : Y c ℓ => ((2 : ℝ) ^ c)⁻¹ *
        ∑ r, G (Function.update (base j y) k (g1 r))) := by
      rw [← resample k (fun y r => G (Function.update (base j y) k (g1 r)))
        (fun y r' r => by simp only [indep])]
      simp only [hH]
      congr 1
      funext y
      rw [e1]
    rw [a, b, ← Ey_sub]
  have : ∃ y, δ / (n : ℝ) ≤ |X y| := by
    by_contra hc
    push Not at hc
    have lt : Ey (fun y => |X y|) < δ / (n : ℝ) := by
      have hs : ∑ y, |X y| < ∑ _y : Y c ℓ, δ / (n : ℝ) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun y _ => hc y)
      have : Ey (fun y => |X y|) < Ey (fun _ : Y c ℓ => δ / (n : ℝ)) := by
        unfold Ey
        refine mul_lt_mul_of_pos_left hs (inv_pos.2 ?_)
        exact_mod_cast Fintype.card_pos
      rwa [Ey_const] at this
    have le : |Ey X| ≤ Ey (fun y => |X y|) := by
      unfold Ey
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    rw [diff] at hjd
    linarith
  obtain ⟨y, hy⟩ := this
  refine ⟨k, base j y, ?_⟩
  have : ((2 : ℝ) ^ ℓ) = (n : ℝ) := by rw [hn]; push_cast; rfl
  rw [this]
  exact hy

lemma polyBound_mono {f g : ℕ → ℕ} (h : ∀ n, f n ≤ g n) (hg : PolyBound g) : PolyBound f := by
  obtain ⟨P, hP⟩ := hg
  exact ⟨P, fun n => (h n).trans (hP n)⟩

end TightPQRepetition.Main.Dev.L41

namespace TightPQRepetition.Main

open QAlgorithms Matrix TightPQRepetition.Main.Dev.L41 TightPQRepetition.Main.Dev.Circ

/-- Lemma 4.1 with Remark 4.2 (printed pp. 14–15, PDF pp. 16–17). -/
theorem chk_lemma_4_1 (c L i : ℕ → ℕ) (D : Bool → ℕ → Bits → Bits) (hD : IsSamplerPair c L D)
    (S : (lam : ℕ) → OREICircuit (c lam) (L lam) (i lam)) (hS : IsOracleFamily c L i S)
    (out : (lam : ℕ) → Fin (OREIWires (c lam) (L lam) (i lam)))
    (hout : ∀ lam (b : Fin (c lam)), out lam ≠ Fin.castAdd (i lam) (Fin.castAdd (L lam) (Fin.natAdd 1 b)))
    (φ : (lam : ℕ) → EuclideanSpace ℂ (QAlgorithms.Qubits (i lam)))
    (hφ : ∀ lam, QAlgorithms.IsState (φ lam))
    (p : ℕ → ℕ) (hp : PolyBound p) (hp0 : ∀ lam, 0 < p lam) (Λ : Set ℕ)
    (hadv : ∀ lam ∈ Λ, 1 / (p lam : ℝ) ≤
      |oracleAccept (c lam) (L lam) (i lam) (D false lam) (S lam) (out lam) (φ lam) -
        oracleAccept (c lam) (L lam) (i lam) (D true lam) (S lam) (out lam) (φ lam)|) :
    ∃ T : ℕ → QTest, IsQTestFamily T ∧ ∃ p' : ℕ → ℕ, PolyBound p' ∧ (∀ lam, 0 < p' lam) ∧
      ∀ lam ∈ Λ, 1 / (p' lam : ℝ) ≤
        |avgCoins (c lam) (fun r => (T lam).accept (D false lam r)) -
          avgCoins (c lam) (fun r => (T lam).accept (D true lam r))| := by
  classical
  obtain ⟨_, hL, hDe⟩ := hD
  obtain ⟨hi, hSlen, hresp⟩ := hS
  have tr := fun lam => translate (S lam) (hresp lam)
  choose l hl hlm using tr
  have o0 := fun lam => exists_ι (out lam) (hout lam)
  choose out0 hout0 using o0
  set g : Bool → (lam : ℕ) → Qubits (c lam) → Qubits (L lam) :=
    fun b lam r => ofBits (L lam) (D b lam (toBits r)) with hg
  have hDg : ∀ b lam (r : Qubits (c lam)), D b lam (toBits r) = toBits (g b lam r) := by
    intro b lam r
    have len : (D b lam (toBits r)).length = L lam :=
      (hDe b).2 lam _ (by simp [toBits])
    refine List.ext_getElem (by rw [len]; simp [toBits]) (fun n h1 h2 => ?_)
    simp only [toBits, List.getElem_ofFn, hg, ofBits]
    exact (List.getD_eq_getElem _ _ h1).symm
  have sqφ : ∀ lam, Dev.L41.sq (WithLp.ofLp (φ lam)) = 1 := by
    intro lam
    rw [sq_eq_norm]
    have : ‖φ lam‖ = 1 := hφ lam
    rw [show WithLp.toLp 2 (WithLp.ofLp (φ lam)) = φ lam from rfl, this, one_pow]
  have oe : ∀ b lam, oracleAccept (c lam) (L lam) (i lam) (D b lam) (S lam) (out lam) (φ lam) =
      acc (g b lam) (l lam) (WithLp.ofLp (φ lam)) (out0 lam) := by
    intro b lam
    rw [← hout0 lam]
    exact oracle_eq (S lam) (l lam) (D b lam) (g b lam) (hDg b lam)
      (hlm lam (D b lam) (g b lam) (hDg b lam)) (out0 lam) (φ lam)
  set M : ℕ → ℕ := fun lam => (16 * ((S lam).length + 1) * p lam) ^ 2 with hM
  set ℓ : ℕ → ℕ := fun lam => Nat.clog 2 (M lam) with hℓ
  have M1 : ∀ lam, 1 < M lam := by
    intro lam
    have : 16 ≤ 16 * ((S lam).length + 1) * p lam := by
      have := Nat.mul_le_mul (Nat.mul_le_mul_left 16
        (Nat.succ_le_succ (Nat.zero_le (S lam).length))) (hp0 lam)
      simpa using this
    have := Nat.pow_le_pow_left this 2
    simp only [hM]
    omega
  have low : ∀ lam, M lam ≤ 2 ^ ℓ lam := fun lam => Nat.le_pow_clog one_lt_two _
  have high : ∀ lam, 2 ^ ℓ lam ≤ 2 * M lam := by
    intro lam
    have h1 := Nat.pow_pred_clog_lt_self one_lt_two (M1 lam)
    have h2 : 0 < ℓ lam := Nat.clog_pos one_lt_two (M1 lam)
    have h3 : 2 ^ ℓ lam = 2 * 2 ^ (ℓ lam - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have h4 : 2 ^ (ℓ lam - 1) < M lam := h1
    omega
  have ℓle : ∀ lam, ℓ lam ≤ 2 * M lam := fun lam =>
    (Nat.lt_two_pow_self).le.trans (high lam)
  have good : ∀ lam, ∃ kh : Qubits (ℓ lam) × (Qubits (ℓ lam) → Qubits (L lam)), lam ∈ Λ →
      1 / ((2 * p lam * 2 ^ ℓ lam : ℕ) : ℝ) ≤
        |((2 : ℝ) ^ c lam)⁻¹ * ∑ r, acc (Function.update kh.2 kh.1 (g false lam r)) (l lam)
            (WithLp.ofLp (φ lam)) (out0 lam) -
          ((2 : ℝ) ^ c lam)⁻¹ * ∑ r, acc (Function.update kh.2 kh.1 (g true lam r)) (l lam)
            (WithLp.ofLp (φ lam)) (out0 lam)| := by
    intro lam
    by_cases hlam : lam ∈ Λ
    swap
    · exact ⟨(fun _ => false, fun _ _ => false), fun h => absurd h hlam⟩
    set G : (Qubits (ℓ lam) → Qubits (L lam)) → ℝ :=
      fun h => acc h (l lam) (WithLp.ofLp (φ lam)) (out0 lam) with hG
    have p0 : (0 : ℝ) < p lam := by exact_mod_cast hp0 lam
    have err : 4 * ((l lam).length : ℝ) / Real.sqrt ((2 : ℝ) ^ ℓ lam) ≤ 1 / (4 * p lam) := by
      have s : (16 * (((S lam).length : ℝ) + 1) * p lam) ≤ Real.sqrt ((2 : ℝ) ^ ℓ lam) := by
        refine Real.le_sqrt_of_sq_le ?_
        have := low lam
        simp only [hM] at this
        exact_mod_cast this
      have s0 : 0 < Real.sqrt ((2 : ℝ) ^ ℓ lam) := Real.sqrt_pos.2 (by positivity)
      rw [div_le_div_iff₀ s0 (by positivity), hl, one_mul]
      refine le_trans ?_ s
      nlinarith
    have a0 := approx (ℓ := ℓ lam) (g false lam) (l lam) (WithLp.ofLp (φ lam)) (sqφ lam) (out0 lam)
    have a1 := approx (ℓ := ℓ lam) (g true lam) (l lam) (WithLp.ofLp (φ lam)) (sqφ lam) (out0 lam)
    have adv := hadv lam hlam
    rw [oe, oe] at adv
    have far : 1 / (2 * (p lam : ℝ)) ≤
        |Ey (fun y : Y (c lam) (ℓ lam) => G (g false lam ∘ y)) -
          Ey (fun y : Y (c lam) (ℓ lam) => G (g true lam ∘ y))| := by
      have b0 := a0.trans err
      have b1 := a1.trans err
      have e : 1 / (p lam : ℝ) - 1 / (4 * p lam) - 1 / (4 * p lam) = 1 / (2 * p lam) := by
        field_simp
        ring
      rw [← e]
      simp only [hG]
      generalize Ey (fun y : Y (c lam) (ℓ lam) =>
        acc (g false lam ∘ y) (l lam) (WithLp.ofLp (φ lam)) (out0 lam)) = A0 at b0 ⊢
      generalize Ey (fun y : Y (c lam) (ℓ lam) =>
        acc (g true lam ∘ y) (l lam) (WithLp.ofLp (φ lam)) (out0 lam)) = A1 at b1 ⊢
      generalize acc (g false lam) (l lam) (WithLp.ofLp (φ lam)) (out0 lam) = F0 at b0 adv
      generalize acc (g true lam) (l lam) (WithLp.ofLp (φ lam)) (out0 lam) = F1 at b1 adv
      have t1 := abs_sub_le F0 A0 F1
      have t2 := abs_sub_le A0 A1 F1
      rw [abs_sub_comm F0 A0] at t1
      linarith
    obtain ⟨k, h0, h⟩ := hybrid G (g false lam) (g true lam) _ far
    refine ⟨(k, h0), fun _ => le_trans (le_of_eq ?_) h⟩
    push_cast
    rw [div_div]
  choose kh hkh using good
  have test := fun lam => exists_test (l lam) (WithLp.ofLp (φ lam)) (sqφ lam) (out0 lam)
    (kh lam).1 (kh lam).2
  choose T hT1 hT2 hT3 hT4 hT5 using test
  have pM : PolyBound M := by
    simp only [hM]
    exact polyBound_pow (polyBound_mul (polyBound_mul (polyBound_const 16)
      (polyBound_add hSlen (polyBound_const 1))) hp) 2
  refine ⟨T, ⟨fun lam => ⟨hT1 lam, hT2 lam, hT3 lam⟩, ?_⟩,
    fun lam => 2 * p lam * 2 ^ ℓ lam, ?_, fun lam => ?_, fun lam hlam => ?_⟩
  · set P2 : ℕ → ℕ := fun lam => 2 * M lam with hP2
    have pP : PolyBound P2 := polyBound_mul (polyBound_const 2) pM
    refine polyBound_mono (g := fun lam =>
      (1 + P2 lam + L lam + i lam + (L lam + (P2 lam + L lam + 1))) + L lam +
        ((S lam).length + 1) *
          (2 * (P2 lam * L lam * (16 * (P2 lam + 1) + 1)) + 2 * P2 lam +
            (16 * (P2 lam + L lam) + 1))) (fun lam => ?_) ?_
    · refine (hT4 lam).trans ?_
      have h1 : ℓ lam ≤ P2 lam := ℓle lam
      have h2 : 2 ^ ℓ lam ≤ P2 lam := high lam
      have nw : NW (ℓ lam) (L lam) (i lam) =
          1 + ℓ lam + L lam + i lam + (L lam + (ℓ lam + L lam + 1)) := rfl
      rw [nw, hl]
      gcongr
    · repeat' first
        | exact pP
        | exact hL
        | exact hi
        | exact hSlen
        | exact polyBound_const _
        | apply polyBound_add
        | apply polyBound_mul
  · refine polyBound_mono (g := fun lam => 2 * p lam * (2 * M lam)) (fun lam => ?_)
      (polyBound_mul (polyBound_mul (polyBound_const 2) hp)
        (polyBound_mul (polyBound_const 2) pM))
    exact Nat.mul_le_mul_left _ (high lam)
  · have := hp0 lam
    positivity
  · refine (hkh lam hlam).trans (le_of_eq ?_)
    have e : ∀ b, avgCoins (c lam) (fun r => (T lam).accept (D b lam r)) =
        ((2 : ℝ) ^ c lam)⁻¹ * ∑ r, acc (Function.update (kh lam).2 (kh lam).1 (g b lam r))
          (l lam) (WithLp.ofLp (φ lam)) (out0 lam) := by
      intro b
      unfold avgCoins
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      exact hT5 lam _ ((hDe b).2 lam _ (by simp [toBits]))
    rw [e, e]

end TightPQRepetition.Main
end

theorem solution : type_of% @TightPQRepetition.Main.chk_lemma_4_1 := @TightPQRepetition.Main.chk_lemma_4_1
