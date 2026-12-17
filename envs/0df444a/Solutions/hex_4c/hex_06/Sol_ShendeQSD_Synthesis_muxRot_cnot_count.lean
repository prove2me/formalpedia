-- Prove2me | solution 1 for ShendeQSD.Synthesis.muxRot_cnot_count
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-17T17:52:04.003821+00:00
-- url     : https://prove2.me/submissions/b07eec8b-587c-4dea-9057-d7350ebcc313

import Definitions.hex_09.hex_6c.Def_ShendeQSD_Synthesis_cnotCount
import Definitions.hex_a0.hex_3a.Def_ShendeQSD_Synthesis_muxRot
import Definitions.hex_d5.hex_1b.Def_ShendeQSD_Synthesis_rz
import Definitions.hex_cc.hex_c4.Def_ShendeQSD_Synthesis_ry
import Theorems.hex_cd.hex_3c.Thm_ShendeQSD_Synthesis_demux_rot

open scoped Matrix
open QAlgorithms ShendeQSD.Synthesis

namespace SolMuxRotCount

private lemma circuit_unitary_append {S : Set Gate} {n : ℕ} (c₁ c₂ : Circuit S n) :
    (c₁ ++ c₂).unitary = c₂.unitary * c₁.unitary := by
  simp [Circuit.unitary, List.map_append, List.reverse_append, List.prod_append]

private lemma cnotCount_append {n : ℕ} (c₁ c₂ : Circuit gateLib n) :
    cnotCount (c₁ ++ c₂) = cnotCount c₁ + cnotCount c₂ := by
  simp [cnotCount, List.countP_append]

/-- Patch a bitstring `y : Qubits n` on the wires in `w : Fin k ↪ Fin n` with values `u : Qubits k`. -/
private noncomputable def patchBits {k n : ℕ} (w : Fin k ↪ Fin n) (y : Qubits n) (u : Qubits k) :
    Qubits n :=
  fun a =>
    if h : a ∈ Set.range w then u (Classical.choose h) else y a

private lemma patchBits_comp {k n : ℕ} (w : Fin k ↪ Fin n) (y : Qubits n) (u : Qubits k) :
    patchBits w y u ∘ w = u := by
  funext b
  simp only [Function.comp_apply, patchBits]
  have hb : w b ∈ Set.range w := ⟨b, rfl⟩
  rw [dif_pos hb]
  congr 1
  exact w.injective (Classical.choose_spec hb)

private lemma patchBits_off {k n : ℕ} (w : Fin k ↪ Fin n) (y : Qubits n) (u : Qubits k)
    {a : Fin n} (ha : a ∉ Set.range w) :
    patchBits w y u a = y a := by
  simp [patchBits, ha]

private lemma patchBits_eq_self {k n : ℕ} (w : Fin k ↪ Fin n) {y x : Qubits n}
    (h : ∀ a : Fin n, a ∉ Set.range w → y a = x a) :
    patchBits w y (x ∘ w) = x := by
  funext a
  by_cases ha : a ∈ Set.range w
  · simp only [patchBits, dif_pos ha, Function.comp_apply]
    rw [Classical.choose_spec ha]
  · simp only [patchBits, dif_neg ha]
    exact h a ha

private lemma embedOp_mul {k n : ℕ} (A B : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp (A * B) w = embedOp A w * embedOp B w := by
  ext y z
  rw [Matrix.mul_apply]
  by_cases hyz : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · simp only [embedOp, Matrix.of_apply, if_pos hyz, Matrix.mul_apply]
    have hfilter :
        ∑ x : Qubits n,
          (if ∀ a, a ∉ Set.range w → y a = x a then A (y ∘ w) (x ∘ w) else 0) *
          (if ∀ a, a ∉ Set.range w → x a = z a then B (x ∘ w) (z ∘ w) else 0) =
        ∑ x ∈ Finset.univ.filter (fun x : Qubits n => ∀ a, a ∉ Set.range w → y a = x a),
          A (y ∘ w) (x ∘ w) * B (x ∘ w) (z ∘ w) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hxy : ∀ a, a ∉ Set.range w → y a = x a
      · have hxz : ∀ a, a ∉ Set.range w → x a = z a := fun a ha => (hxy a ha).symm.trans (hyz a ha)
        rw [if_pos hxy, if_pos hxz, if_pos hxy]
      · rw [if_neg hxy, zero_mul, if_neg hxy]
    rw [hfilter]
    symm
    refine Finset.sum_nbij' (fun x => x ∘ w) (fun u => patchBits w y u) ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro u _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro a ha; exact (patchBits_off w y u ha).symm
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact patchBits_eq_self w hx
    · intro u _; exact patchBits_comp w y u
    · intro x _; rfl
  · simp only [embedOp, Matrix.of_apply, if_neg hyz]
    symm
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases h1 : ∀ a, a ∉ Set.range w → y a = x a
    · have h2 : ¬ (∀ a, a ∉ Set.range w → x a = z a) :=
        fun h => hyz (fun a ha => (h1 a ha).trans (h a ha))
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

private lemma embedOp_embedOp {m k n : ℕ} (M : Matrix (Qubits m) (Qubits m) ℂ)
    (w : Fin m ↪ Fin k) (e : Fin k ↪ Fin n) :
    embedOp (embedOp M w) e = embedOp M (w.trans e) := by
  ext y z
  simp only [embedOp, Matrix.of_apply]
  have hiff :
      (∀ a : Fin n, a ∉ Set.range (w.trans e) → y a = z a) ↔
      (∀ a : Fin n, a ∉ Set.range e → y a = z a) ∧
      (∀ b : Fin k, b ∉ Set.range w → (y ∘ e) b = (z ∘ e) b) := by
    constructor
    · intro h
      refine ⟨fun a ha => h a ?_, fun b hb => h (e b) ?_⟩
      · rintro ⟨c, rfl⟩; exact ha ⟨w c, rfl⟩
      · rintro ⟨c, hc⟩; exact hb ⟨c, e.injective hc⟩
    · rintro ⟨h1, h2⟩ a ha
      by_cases hae : a ∈ Set.range e
      · obtain ⟨b, rfl⟩ := hae
        have hb : b ∉ Set.range w := fun ⟨c, hc⟩ => ha ⟨c, by simp [hc]⟩
        exact h2 b hb
      · exact h1 a hae
  by_cases h : ∀ a : Fin n, a ∉ Set.range (w.trans e) → y a = z a
  · rcases hiff.mp h with ⟨h1, h2⟩
    rw [if_pos h1, if_pos h2, if_pos h]
    rfl
  · rw [if_neg h]
    by_cases h1 : ∀ a : Fin n, a ∉ Set.range e → y a = z a
    · have h2 : ¬ (∀ b : Fin k, b ∉ Set.range w → (y ∘ e) b = (z ∘ e) b) :=
        fun h2 => h (hiff.mpr ⟨h1, h2⟩)
      rw [if_pos h1, if_neg h2]
    · rw [if_neg h1]

private def mapCircuit {m n : ℕ} (e : Fin m ↪ Fin n) (c : Circuit gateLib m) :
    Circuit gateLib n :=
  c.map fun g => ⟨g.gate, g.mem, g.wires.trans e⟩

private lemma cnotCount_mapCircuit {m n : ℕ} (e : Fin m ↪ Fin n) (c : Circuit gateLib m) :
    cnotCount (mapCircuit e c) = cnotCount c := by
  simp [cnotCount, mapCircuit, List.countP_map, Function.comp_def]

private lemma mapCircuit_unitary {m n : ℕ} (e : Fin m ↪ Fin n) (c : Circuit gateLib m) :
    (mapCircuit e c).unitary = embedOp c.unitary e := by
  induction c with
  | nil => simp [mapCircuit, Circuit.unitary, embedOp_one]
  | cons g gs ih =>
      have h1 : mapCircuit e (g :: gs) =
          [⟨g.gate, g.mem, g.wires.trans e⟩] ++ mapCircuit e gs := rfl
      have h2 : g :: gs = [g] ++ gs := rfl
      rw [h1, circuit_unitary_append, ih]
      conv_rhs => rw [h2, circuit_unitary_append, embedOp_mul]
      simp [Circuit.unitary, embedOp_embedOp]

private lemma rz_mem_unitaryGroup (α : ℝ) : rz α ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext a b
  cases a <;> cases b
  · simp only [rz, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Fintype.sum_bool, Matrix.one_apply, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
      mul_zero, zero_add, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, Complex.conj_I,
      map_neg, map_mul, map_div₀, Complex.conj_ofReal, map_ofNat]
    have h0 : -((α : ℂ) / 2) * -Complex.I + -((α : ℂ) / 2) * Complex.I = 0 := by ring
    rw [h0, Complex.exp_zero]
  · simp [rz, Matrix.mul_apply]
  · simp [rz, Matrix.mul_apply]
  · simp only [rz, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Fintype.sum_bool, Matrix.one_apply, ↓reduceIte, Bool.false_eq_true, mul_zero,
      add_zero, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, Complex.conj_I,
      map_mul, map_div₀, Complex.conj_ofReal, map_ofNat]
    have h0 : (α : ℂ) / 2 * -Complex.I + (α : ℂ) / 2 * Complex.I = 0 := by ring
    rw [h0, Complex.exp_zero]

private lemma ry_mem_unitaryGroup (α : ℝ) : ry α ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have hcs : ((Real.cos (α / 2) : ℝ) : ℂ) * ((Real.cos (α / 2) : ℝ) : ℂ) +
      ((Real.sin (α / 2) : ℝ) : ℂ) * ((Real.sin (α / 2) : ℝ) : ℂ) = 1 := by
    exact_mod_cast (by linarith [Real.cos_sq_add_sin_sq (α / 2)] :
      Real.cos (α / 2) * Real.cos (α / 2) + Real.sin (α / 2) * Real.sin (α / 2) = 1)
  ext a b
  cases a <;> cases b <;>
    simp only [ry, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_bool,
      Matrix.one_apply, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, Complex.star_def,
      Complex.ofReal_neg, map_neg, Complex.conj_ofReal, neg_mul, mul_neg, neg_neg]
  · rw [add_comm]; exact hcs
  · ring
  · ring
  · exact hcs

private lemma ofMatrix1_mem_gateLib {M : Matrix Bool Bool ℂ}
    (hM : M ∈ Matrix.unitaryGroup Bool ℂ) :
    Gate.ofMatrix1 M ∈ gateLib := by
  left
  refine ⟨rfl, ?_⟩
  unfold Gate.IsUnitary Gate.ofMatrix1
  dsimp only
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have hM' : Mᴴ * M = 1 := Matrix.mem_unitaryGroup_iff'.mp hM
  ext y z
  have h0 := congrFun (congrFun hM' (y 0)) (z 0)
  have heq : (y = z) ↔ (y 0 = z 0) := by
    constructor
    · intro h; rw [h]
    · intro h; funext i; rw [Fin.eq_zero i]; exact h
  rw [Matrix.mul_apply] at h0 ⊢
  have hsum :
      ∑ x : Qubits 1,
        (M.submatrix (fun b : Qubits 1 => b 0) (fun b => b 0))ᴴ y x *
        (M.submatrix (fun b : Qubits 1 => b 0) (fun b => b 0)) x z =
      ∑ b : Bool, Mᴴ (y 0) b * M b (z 0) := by
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun x => ?_
    simp [Matrix.conjTranspose_apply]
  rw [hsum, h0]
  simp [Matrix.one_apply, heq]

private def singleWire {n : ℕ} (w : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => w, fun i j _ => Subsingleton.elim i j⟩

private lemma singleWire_apply {n : ℕ} (w : Fin n) (i : Fin 1) : singleWire w i = w := rfl

private noncomputable def rotApp (n : ℕ) (R : ℝ → Matrix Bool Bool ℂ)
    (hR : R = rz ∨ R = ry) (α : ℝ) (w : Fin n) : GateApp gateLib n :=
  { gate := Gate.ofMatrix1 (R α)
    mem := ofMatrix1_mem_gateLib (by rcases hR with rfl | rfl; exact rz_mem_unitaryGroup α; exact ry_mem_unitaryGroup α)
    wires := singleWire w }

private lemma fin1_ne_0 {k : ℕ} : (1 : Fin (k + 2)) ≠ 0 := by
  intro h; have := congrArg Fin.val h; simp at this

private lemma fin2_ne_0 {k : ℕ} : (2 : Fin (k + 3)) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  change 2 % (k + 3) = 0 at hv
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  omega

private def cnotMat : Matrix (Qubits 2) (Qubits 2) ℂ :=
  cnot.submatrix (fun b => (b 0, b 1)) (fun b => (b 0, b 1))

private def cnotWires {n : ℕ} (ctrl targ : Fin n) (hne : ctrl ≠ targ) : Fin 2 ↪ Fin n :=
  ⟨fun i => if i = 0 then ctrl else targ, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

private lemma cnotWires_zero {n : ℕ} (ctrl targ : Fin n) (hne : ctrl ≠ targ) :
    cnotWires ctrl targ hne 0 = ctrl := rfl

private lemma cnotWires_one {n : ℕ} (ctrl targ : Fin n) (hne : ctrl ≠ targ) :
    cnotWires ctrl targ hne 1 = targ := rfl

private def cnotApp {n : ℕ} (ctrl targ : Fin n) (hne : ctrl ≠ targ) : GateApp gateLib n :=
  { gate := cnotGate
    mem := Or.inr rfl
    wires := cnotWires ctrl targ hne }

private lemma cnotApp_unitary {n : ℕ} (ctrl targ : Fin n) (hne : ctrl ≠ targ) (y z : Qubits n) :
    embedOp cnotMat (cnotWires ctrl targ hne) y z =
      if (∀ a : Fin n, a ≠ targ → y a = z a) ∧ y targ = xor (z targ) (z ctrl) then 1 else 0 := by
  simp only [embedOp, cnotMat, cnot, Matrix.submatrix_apply, Matrix.of_apply, Function.comp_apply,
    cnotWires_zero, cnotWires_one]
  have hiff :
      ((∀ a : Fin n, a ∉ Set.range (cnotWires ctrl targ hne) → y a = z a) ∧
        (y ctrl = z ctrl ∧ y targ = xor (z targ) (z ctrl))) ↔
      ((∀ a : Fin n, a ≠ targ → y a = z a) ∧ y targ = xor (z targ) (z ctrl)) := by
    constructor
    · rintro ⟨hoff, hctrl, htarg⟩
      refine ⟨fun a ha => ?_, htarg⟩
      by_cases hac : a = ctrl
      · subst hac; exact hctrl
      · apply hoff a
        rintro ⟨i, hi⟩
        fin_cases i
        · exact hac (cnotWires_zero ctrl targ hne ▸ hi).symm
        · exact ha (cnotWires_one ctrl targ hne ▸ hi).symm
    · rintro ⟨hall, htarg⟩
      refine ⟨fun a ha => hall a (fun h => ha ⟨1, h ▸ cnotWires_one ctrl targ hne⟩),
        hall ctrl hne, htarg⟩
  split_ifs with hA hB hC <;> tauto

private lemma cnot_mul_cnot_self {n : ℕ} (ctrl targ : Fin n) (hne : ctrl ≠ targ) :
    embedOp cnotMat (cnotWires ctrl targ hne) *
      embedOp cnotMat (cnotWires ctrl targ hne) = 1 := by
  ext y z
  rw [Matrix.mul_apply]
  let x₀ : Qubits n := Function.update z targ (xor (z targ) (z ctrl))
  have hsum :
      ∑ x : Qubits n,
        embedOp cnotMat (cnotWires ctrl targ hne) y x *
        embedOp cnotMat (cnotWires ctrl targ hne) x z =
      embedOp cnotMat (cnotWires ctrl targ hne) y x₀ *
      embedOp cnotMat (cnotWires ctrl targ hne) x₀ z := by
    refine Finset.sum_eq_single x₀ ?_ (fun h => absurd (Finset.mem_univ x₀) h)
    intro x _ hxne
    rw [cnotApp_unitary ctrl targ hne x z]
    split_ifs with hx
    · exfalso; apply hxne; funext a
      by_cases ha : a = targ
      · subst ha; simp [x₀, hx.2]
      · simp [x₀, ha, hx.1 a ha]
    · simp
  rw [hsum, cnotApp_unitary, cnotApp_unitary]
  have hx₀_ok : (∀ a : Fin n, a ≠ targ → x₀ a = z a) ∧ x₀ targ = xor (z targ) (z ctrl) := by
    exact ⟨fun a ha => by simp [x₀, ha], by simp [x₀]⟩
  rw [if_pos hx₀_ok, mul_one]
  have hy_iff :
      ((∀ a : Fin n, a ≠ targ → y a = x₀ a) ∧ y targ = xor (x₀ targ) (x₀ ctrl)) ↔ y = z := by
    have hx₀_ctrl : x₀ ctrl = z ctrl := by simp [x₀, hne]
    constructor
    · rintro ⟨hall, ht⟩
      funext a
      by_cases ha : a = targ
      · subst ha
        rw [ht, hx₀_ok.2, hx₀_ctrl]
        cases z a <;> cases z ctrl <;> rfl
      · rw [hall a ha, hx₀_ok.1 a ha]
    · rintro rfl
      refine ⟨fun a ha => (hx₀_ok.1 a ha).symm, ?_⟩
      rw [hx₀_ok.2, hx₀_ctrl]
      cases y targ <;> cases y ctrl <;> rfl
  simp only [Matrix.one_apply]
  split_ifs with h1 h2 <;> tauto

private lemma cnot_comm_same_target {n : ℕ} (c₁ c₂ targ : Fin n)
    (h₁ : c₁ ≠ targ) (h₂ : c₂ ≠ targ) :
    embedOp cnotMat (cnotWires c₁ targ h₁) * embedOp cnotMat (cnotWires c₂ targ h₂) =
    embedOp cnotMat (cnotWires c₂ targ h₂) * embedOp cnotMat (cnotWires c₁ targ h₁) := by
  have hform : ∀ (a b : Fin n) (ha : a ≠ targ) (hb : b ≠ targ) (y z : Qubits n),
      (embedOp cnotMat (cnotWires a targ ha) *
        embedOp cnotMat (cnotWires b targ hb)) y z =
      if (∀ i : Fin n, i ≠ targ → y i = z i) ∧
        y targ = xor (xor (z targ) (z b)) (z a) then 1 else 0 := by
    intro a b ha hb y z
    rw [Matrix.mul_apply]
    let x₀ : Qubits n := Function.update z targ (xor (z targ) (z b))
    have hsum :
        ∑ x : Qubits n,
          embedOp cnotMat (cnotWires a targ ha) y x *
          embedOp cnotMat (cnotWires b targ hb) x z =
        embedOp cnotMat (cnotWires a targ ha) y x₀ *
        embedOp cnotMat (cnotWires b targ hb) x₀ z := by
      refine Finset.sum_eq_single x₀ ?_ (fun h => absurd (Finset.mem_univ x₀) h)
      intro x _ hxne
      rw [cnotApp_unitary b targ hb x z]
      split_ifs with hx
      · exfalso; apply hxne; funext i
        by_cases hi : i = targ
        · subst hi; simp [x₀, hx.2]
        · simp [x₀, hi, hx.1 i hi]
      · simp
    rw [hsum, cnotApp_unitary, cnotApp_unitary]
    have hx₀_ok : (∀ i : Fin n, i ≠ targ → x₀ i = z i) ∧ x₀ targ = xor (z targ) (z b) :=
      ⟨fun i hi => by simp [x₀, hi], by simp [x₀]⟩
    rw [if_pos hx₀_ok, mul_one]
    have hiff :
        ((∀ i : Fin n, i ≠ targ → y i = x₀ i) ∧ y targ = xor (x₀ targ) (x₀ a)) ↔
        ((∀ i : Fin n, i ≠ targ → y i = z i) ∧ y targ = xor (xor (z targ) (z b)) (z a)) := by
      have hx₀_a : x₀ a = z a := by simp [x₀, ha]
      rw [hx₀_ok.2, hx₀_a]
      constructor
      · rintro ⟨h, ht⟩; exact ⟨fun i hi => (h i hi).trans (hx₀_ok.1 i hi), ht⟩
      · rintro ⟨h, ht⟩; exact ⟨fun i hi => (h i hi).trans (hx₀_ok.1 i hi).symm, ht⟩
    split_ifs with hA hB <;> tauto
  ext y z
  rw [hform c₁ c₂ h₁ h₂ y z, hform c₂ c₁ h₂ h₁ y z]
  have hxor : xor (xor (z targ) (z c₂)) (z c₁) = xor (xor (z targ) (z c₁)) (z c₂) := by
    cases z targ <;> cases z c₁ <;> cases z c₂ <;> rfl
  rw [hxor]

private def splitQ (k : ℕ) : Qubits (k + 2) ≃ Bool × (Bool × Qubits k) where
  toFun y := (y 0, (y 1, Fin.tail (Fin.tail y)))
  invFun p := Fin.cons p.1 (Fin.cons p.2.1 p.2.2)
  left_inv y := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun m => ?_) j) i
    · rfl
    · rfl
    · rfl
  right_inv p := by
    rcases p with ⟨a, b, r⟩
    ext
    · rfl
    · rfl
    · rfl

private lemma submatrix_mul_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A B : Matrix β β ℂ) :
    (A * B).submatrix e e = A.submatrix e e * B.submatrix e e := by
  ext y z
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm

private lemma splitQ_cnotFromSelect (k : ℕ) :
    (cnotFromSelect (σ := Qubits k)).submatrix (splitQ k) (splitQ k) =
      embedOp cnotMat (cnotWires (1 : Fin (k + 2)) (0 : Fin (k + 2)) fin1_ne_0) := by
  ext y z
  rw [Matrix.submatrix_apply, cnotFromSelect, Matrix.of_apply, cnotApp_unitary]
  have hiff :
      ((splitQ k y).2 = (splitQ k z).2 ∧ (splitQ k y).1 = xor (splitQ k z).1 (splitQ k z).2.1) ↔
      ((∀ a : Fin (k + 2), a ≠ 0 → y a = z a) ∧ y 0 = xor (z 0) (z 1)) := by
    simp only [splitQ, Equiv.coe_fn_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, htail⟩, h0⟩
      refine ⟨fun a ha => ?_, h0⟩
      refine Fin.cases (fun h => absurd rfl h) (fun j _ => Fin.cases ?_ (fun m => ?_) j) a ha
      · exact h1
      · exact congrFun htail m
    · rintro ⟨hall, h0⟩
      refine ⟨⟨hall 1 fin1_ne_0, funext fun m => hall m.succ.succ (by simp)⟩, h0⟩
  split_ifs with hA hB <;> tauto

private lemma splitQ_muxRot (k : ℕ) (R : ℝ → Matrix Bool Bool ℂ) (θ : Qubits (k + 1) → ℝ) :
    (muxRot R (fun p : Bool × Qubits k => θ (Fin.cons p.1 p.2))).submatrix (splitQ k) (splitQ k) =
      muxRotQ R θ := by
  ext y z
  simp only [Matrix.submatrix_apply, muxRotQ, muxRot, Matrix.of_apply, splitTop, splitQ,
    Equiv.coe_fn_mk]
  have hcons : ∀ w : Qubits (k + 2), Fin.cons (w 1) (Fin.tail (Fin.tail w)) = Fin.tail w := by
    intro w; funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  have heq : ((y 1, Fin.tail (Fin.tail y)) = (z 1, Fin.tail (Fin.tail z))) ↔
      Fin.tail y = Fin.tail z := by
    constructor
    · intro h
      rw [← hcons y, ← hcons z]
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      rw [h1, h2]
    · intro h
      have h1 : y 1 = z 1 := congrFun h 0
      have h2 : Fin.tail (Fin.tail y) = Fin.tail (Fin.tail z) := by
        funext j; exact congrFun h j.succ
      exact Prod.ext h1 h2
  rw [hcons y]
  split_ifs with h1 h2 <;> tauto

private lemma splitQ_muxRot_snd (k : ℕ) (R : ℝ → Matrix Bool Bool ℂ) (φ : Qubits k → ℝ) :
    (muxRot R (φ ∘ Prod.snd : Bool × Qubits k → ℝ)).submatrix (splitQ k) (splitQ k) =
      embedOp (muxRotQ R φ) (Fin.succAboveEmb (1 : Fin (k + 2))) := by
  ext y z
  simp only [Matrix.submatrix_apply, muxRot, embedOp, muxRotQ, Matrix.of_apply, splitQ, splitTop,
    Equiv.coe_fn_mk, Function.comp_apply]
  have hcomp_zero : ∀ w : Qubits (k + 2), w (Fin.succAboveEmb (1 : Fin (k + 2)) 0) = w 0 := by
    intro w; rfl
  have hcomp_tail : ∀ w : Qubits (k + 2),
      Fin.tail (w ∘ Fin.succAboveEmb (1 : Fin (k + 2))) = Fin.tail (Fin.tail w) := by
    intro w; funext j
    simp only [Fin.tail, Function.comp_apply, Fin.succAboveEmb_apply]
    congr 1
  have hiff :
      ((y 1, Fin.tail (Fin.tail y)) = (z 1, Fin.tail (Fin.tail z))) ↔
      ((∀ a : Fin (k + 2), a ∉ Set.range (Fin.succAboveEmb (1 : Fin (k + 2))) → y a = z a) ∧
        Fin.tail (y ∘ Fin.succAboveEmb (1 : Fin (k + 2))) =
        Fin.tail (z ∘ Fin.succAboveEmb (1 : Fin (k + 2)))) := by
    rw [hcomp_tail y, hcomp_tail z]
    have hrange : ∀ a : Fin (k + 2),
        a ∉ Set.range (Fin.succAboveEmb (1 : Fin (k + 2))) ↔ a = 1 := by
      intro a
      simp [Fin.range_succAbove]
    simp only [hrange, Prod.mk.injEq, forall_eq]
  rw [hcomp_zero y, hcomp_zero z, hcomp_tail y]
  split_ifs with h1 h2 h3 <;> tauto

private lemma embed_rotApp_zero (R : ℝ → Matrix Bool Bool ℂ) (hR : R = rz ∨ R = ry) (α : ℝ) :
    embedOp (rotApp 2 R hR α 0).gate.mat (rotApp 2 R hR α 0).wires =
      embedOp (muxRotQ R (fun _ : Qubits 0 => α)) (Fin.succAboveEmb (1 : Fin 2)) := by
  ext y z
  dsimp only [rotApp, Gate.ofMatrix1]
  simp only [embedOp, muxRotQ, muxRot, Matrix.submatrix_apply, Matrix.of_apply, Function.comp_apply,
    splitTop]
  have h1 : ∀ a : Fin 2, a ∉ Set.range (singleWire (0 : Fin 2)) ↔ a = 1 := by
    intro a
    fin_cases a
    · simp [singleWire_apply]
    · simp only [Set.mem_range, not_exists, singleWire_apply]
      exact ⟨fun _ => rfl, fun _ _ => by decide⟩
  have h2 : ∀ a : Fin 2, a ∉ Set.range (Fin.succAboveEmb (1 : Fin 2)) ↔ a = 1 := by
    intro a; simp [Fin.range_succAbove]
  have hsw : singleWire (0 : Fin 2) 0 = 0 := rfl
  have htail : Fin.tail (y ∘ Fin.succAboveEmb (1 : Fin 2)) =
      Fin.tail (z ∘ Fin.succAboveEmb (1 : Fin 2)) := Subsingleton.elim _ _
  have hzero : y (Fin.succAboveEmb (1 : Fin 2) 0) = y 0 := rfl
  have hzero' : z (Fin.succAboveEmb (1 : Fin 2) 0) = z 0 := rfl
  simp only [h1, h2, hsw, htail, hzero, hzero', ↓reduceIte, forall_eq]

/-- Strong inductive invariant: for every `k ≥ 1` and `θ : Qubits k → ℝ`, `muxRotQ R θ` can be
implemented with `2^k` CNOTs both ending in `CNOT(1 → 0)` and starting with `CNOT(1 → 0)`. -/
private lemma muxRot_cnot_both (R : ℝ → Matrix Bool Bool ℂ) (hR : R = rz ∨ R = ry) :
    ∀ (k : ℕ) (θ : Qubits (k + 1) → ℝ),
      (∃ c_pre : Circuit gateLib (k + 2),
        embedOp cnotMat (cnotWires (1 : Fin (k + 2)) (0 : Fin (k + 2)) fin1_ne_0) *
          c_pre.unitary = muxRotQ R θ ∧
        cnotCount c_pre = 2 ^ (k + 1) - 1) ∧
      (∃ c_post : Circuit gateLib (k + 2),
        c_post.unitary *
          embedOp cnotMat (cnotWires (1 : Fin (k + 2)) (0 : Fin (k + 2)) fin1_ne_0) =
          muxRotQ R θ ∧
        cnotCount c_post = 2 ^ (k + 1) - 1)
  | 0, θ => by
      let θs : Bool × Qubits 0 → ℝ := fun p => θ (Fin.cons p.1 p.2)
      refine ⟨?_, ?_⟩
      · obtain ⟨θ', θ'', hdemux⟩ := (demux_rot (σ := Qubits 0) R hR).1 θs
        have hsub := congrArg (fun M => M.submatrix (splitQ 0) (splitQ 0)) hdemux
        dsimp only [θs] at hsub
        simp only [submatrix_mul_equiv, splitQ_muxRot, splitQ_cnotFromSelect,
          splitQ_muxRot_snd] at hsub
        have hθ' : θ' = fun _ : Qubits 0 => θ' Fin.elim0 := by
          funext x; rw [Subsingleton.elim x Fin.elim0]
        have hθ'' : θ'' = fun _ : Qubits 0 => θ'' Fin.elim0 := by
          funext x; rw [Subsingleton.elim x Fin.elim0]
        rw [hθ', hθ'', ← embed_rotApp_zero R hR (θ' Fin.elim0),
          ← embed_rotApp_zero R hR (θ'' Fin.elim0)] at hsub
        let c_pre : Circuit gateLib 2 :=
          [rotApp 2 R hR (θ' Fin.elim0) 0,
           cnotApp (1 : Fin 2) (0 : Fin 2) (by decide),
           rotApp 2 R hR (θ'' Fin.elim0) 0]
        refine ⟨c_pre, ?_, ?_⟩
        · rw [hsub]
          simp [c_pre, Circuit.unitary, cnotApp, cnotGate, Gate.ofMatrix2, cnotMat,
            Matrix.mul_assoc]
        · simp [c_pre, cnotCount, rotApp, cnotApp, Gate.ofMatrix1, cnotGate, Gate.ofMatrix2]
      · obtain ⟨θ', θ'', hdemux⟩ := (demux_rot (σ := Qubits 0) R hR).2.2.1 θs
        have hsub := congrArg (fun M => M.submatrix (splitQ 0) (splitQ 0)) hdemux
        dsimp only [θs] at hsub
        simp only [submatrix_mul_equiv, splitQ_muxRot, splitQ_cnotFromSelect,
          splitQ_muxRot_snd] at hsub
        have hθ' : θ' = fun _ : Qubits 0 => θ' Fin.elim0 := by
          funext x; rw [Subsingleton.elim x Fin.elim0]
        have hθ'' : θ'' = fun _ : Qubits 0 => θ'' Fin.elim0 := by
          funext x; rw [Subsingleton.elim x Fin.elim0]
        rw [hθ', hθ'', ← embed_rotApp_zero R hR (θ' Fin.elim0),
          ← embed_rotApp_zero R hR (θ'' Fin.elim0)] at hsub
        let c_post : Circuit gateLib 2 :=
          [rotApp 2 R hR (θ'' Fin.elim0) 0,
           cnotApp (1 : Fin 2) (0 : Fin 2) (by decide),
           rotApp 2 R hR (θ' Fin.elim0) 0]
        refine ⟨c_post, ?_, ?_⟩
        · rw [hsub]
          simp [c_post, Circuit.unitary, cnotApp, cnotGate, Gate.ofMatrix2, cnotMat,
            Matrix.mul_assoc]
        · simp [c_post, cnotCount, rotApp, cnotApp, Gate.ofMatrix1, cnotGate, Gate.ofMatrix2]
  | k + 1, θ => by
      let θs : Bool × Qubits (k + 1) → ℝ := fun p => θ (Fin.cons p.1 p.2)
      let e : Fin (k + 2) ↪ Fin (k + 3) := Fin.succAboveEmb (1 : Fin (k + 3))
      have h10 : (1 : Fin (k + 3)) ≠ 0 := fin1_ne_0
      have h20 : (2 : Fin (k + 3)) ≠ 0 := fin2_ne_0
      have he_cnot :
          (cnotWires (1 : Fin (k + 2)) (0 : Fin (k + 2)) fin1_ne_0).trans e =
          cnotWires (2 : Fin (k + 3)) (0 : Fin (k + 3)) h20 := by
        ext i
        refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun m => Fin.elim0 m) j) i
        · simp only [Function.Embedding.trans_apply, cnotWires_zero, e, Fin.succAboveEmb_apply]
          have hle : (1 : Fin (k + 3)) ≤ (1 : Fin (k + 2)).castSucc := by
            change (1 : ℕ) ≤ 1; omega
          rw [Fin.succAbove_of_le_castSucc _ _ hle]
          rfl
        · simp only [Function.Embedding.trans_apply, e, Fin.succAboveEmb_apply]
          rfl
      have hC1_eq :
          embedOp (embedOp cnotMat (cnotWires (1 : Fin (k + 2)) (0 : Fin (k + 2)) fin1_ne_0)) e =
          embedOp cnotMat (cnotWires (2 : Fin (k + 3)) (0 : Fin (k + 3)) h20) := by
        rw [embedOp_embedOp, he_cnot]
      have hcancel :
          embedOp cnotMat (cnotWires (2 : Fin (k + 3)) (0 : Fin (k + 3)) h20) *
          embedOp cnotMat (cnotWires (1 : Fin (k + 3)) (0 : Fin (k + 3)) h10) *
          embedOp cnotMat (cnotWires (2 : Fin (k + 3)) (0 : Fin (k + 3)) h20) =
          embedOp cnotMat (cnotWires (1 : Fin (k + 3)) (0 : Fin (k + 3)) h10) := by
        rw [cnot_comm_same_target (2 : Fin (k + 3)) (1 : Fin (k + 3)) (0 : Fin (k + 3)) h20 h10,
          Matrix.mul_assoc, cnot_mul_cnot_self, mul_one]
      have hpow : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      refine ⟨?_, ?_⟩
      · obtain ⟨θ', θ'', hdemux⟩ := (demux_rot (σ := Qubits (k + 1)) R hR).1 θs
        have hsub := congrArg (fun M => M.submatrix (splitQ (k + 1)) (splitQ (k + 1))) hdemux
        dsimp only [θs] at hsub
        simp only [submatrix_mul_equiv, splitQ_muxRot, splitQ_cnotFromSelect,
          splitQ_muxRot_snd] at hsub
        obtain ⟨c'_pre, hc'_u, hc'_cnt⟩ := (muxRot_cnot_both R hR k θ').1
        obtain ⟨c''_post, hc''_u, hc''_cnt⟩ := (muxRot_cnot_both R hR k θ'').2
        have hM' : embedOp (muxRotQ R θ') e =
            embedOp cnotMat (cnotWires (2 : Fin (k + 3)) (0 : Fin (k + 3)) h20) *
            (mapCircuit e c'_pre).unitary := by
          rw [← hc'_u, embedOp_mul, hC1_eq, mapCircuit_unitary]
        have hM'' : embedOp (muxRotQ R θ'') e =
            (mapCircuit e c''_post).unitary *
            embedOp cnotMat (cnotWires (2 : Fin (k + 3)) (0 : Fin (k + 3)) h20) := by
          rw [← hc''_u, embedOp_mul, hC1_eq, mapCircuit_unitary]
        let c_pre : Circuit gateLib (k + 3) :=
          mapCircuit e c'_pre ++ [cnotApp (1 : Fin (k + 3)) (0 : Fin (k + 3)) h10] ++
          mapCircuit e c''_post
        refine ⟨c_pre, ?_, ?_⟩
        · rw [hsub]
          have hcu : c_pre.unitary =
              (mapCircuit e c''_post).unitary *
              embedOp cnotMat (cnotWires (1 : Fin (k + 3)) (0 : Fin (k + 3)) h10) *
              (mapCircuit e c'_pre).unitary := by
            simp [c_pre, Circuit.unitary, cnotApp, cnotGate, Gate.ofMatrix2,
              cnotMat, Matrix.mul_assoc]
          rw [hcu, hM', hM'']
          calc
            embedOp cnotMat (cnotWires 1 0 h10) *
                ((mapCircuit e c''_post).unitary *
                  embedOp cnotMat (cnotWires 1 0 h10) *
                  (mapCircuit e c'_pre).unitary)
                = embedOp cnotMat (cnotWires 1 0 h10) *
                  (mapCircuit e c''_post).unitary *
                  (embedOp cnotMat (cnotWires 2 0 h20) *
                    embedOp cnotMat (cnotWires 1 0 h10) *
                    embedOp cnotMat (cnotWires 2 0 h20)) *
                  (mapCircuit e c'_pre).unitary := by
                  rw [hcancel]; simp only [Matrix.mul_assoc]
            _ = embedOp cnotMat (cnotWires 1 0 h10) *
                  ((mapCircuit e c''_post).unitary *
                    embedOp cnotMat (cnotWires 2 0 h20)) *
                  embedOp cnotMat (cnotWires 1 0 h10) *
                  (embedOp cnotMat (cnotWires 2 0 h20) *
                    (mapCircuit e c'_pre).unitary) := by
                  simp only [Matrix.mul_assoc]
        · simp only [c_pre, cnotCount_append, cnotCount_mapCircuit, hc'_cnt, hc''_cnt]
          have h1c : cnotCount [cnotApp (1 : Fin (k + 3)) (0 : Fin (k + 3)) h10] = 1 := by
            simp [cnotCount, cnotApp, cnotGate, Gate.ofMatrix2]
          rw [h1c, pow_succ]
          omega
      · obtain ⟨θ', θ'', hdemux⟩ := (demux_rot (σ := Qubits (k + 1)) R hR).2.2.1 θs
        have hsub := congrArg (fun M => M.submatrix (splitQ (k + 1)) (splitQ (k + 1))) hdemux
        dsimp only [θs] at hsub
        simp only [submatrix_mul_equiv, splitQ_muxRot, splitQ_cnotFromSelect,
          splitQ_muxRot_snd] at hsub
        obtain ⟨c'_post, hc'_u, hc'_cnt⟩ := (muxRot_cnot_both R hR k θ').2
        obtain ⟨c''_pre, hc''_u, hc''_cnt⟩ := (muxRot_cnot_both R hR k θ'').1
        have hM' : embedOp (muxRotQ R θ') e =
            (mapCircuit e c'_post).unitary *
            embedOp cnotMat (cnotWires (2 : Fin (k + 3)) (0 : Fin (k + 3)) h20) := by
          rw [← hc'_u, embedOp_mul, hC1_eq, mapCircuit_unitary]
        have hM'' : embedOp (muxRotQ R θ'') e =
            embedOp cnotMat (cnotWires (2 : Fin (k + 3)) (0 : Fin (k + 3)) h20) *
            (mapCircuit e c''_pre).unitary := by
          rw [← hc''_u, embedOp_mul, hC1_eq, mapCircuit_unitary]
        let c_post : Circuit gateLib (k + 3) :=
          mapCircuit e c''_pre ++ [cnotApp (1 : Fin (k + 3)) (0 : Fin (k + 3)) h10] ++
          mapCircuit e c'_post
        refine ⟨c_post, ?_, ?_⟩
        · rw [hsub]
          have hcu : c_post.unitary =
              (mapCircuit e c'_post).unitary *
              embedOp cnotMat (cnotWires (1 : Fin (k + 3)) (0 : Fin (k + 3)) h10) *
              (mapCircuit e c''_pre).unitary := by
            simp [c_post, Circuit.unitary, cnotApp, cnotGate, Gate.ofMatrix2,
              cnotMat, Matrix.mul_assoc]
          rw [hcu, hM', hM'']
          calc
            (mapCircuit e c'_post).unitary *
                embedOp cnotMat (cnotWires 1 0 h10) *
                (mapCircuit e c''_pre).unitary *
                embedOp cnotMat (cnotWires 1 0 h10)
                = (mapCircuit e c'_post).unitary *
                  (embedOp cnotMat (cnotWires 2 0 h20) *
                    embedOp cnotMat (cnotWires 1 0 h10) *
                    embedOp cnotMat (cnotWires 2 0 h20)) *
                  (mapCircuit e c''_pre).unitary *
                  embedOp cnotMat (cnotWires 1 0 h10) := by
                  rw [hcancel]
            _ = (mapCircuit e c'_post).unitary *
                  embedOp cnotMat (cnotWires 2 0 h20) *
                  embedOp cnotMat (cnotWires 1 0 h10) *
                  (embedOp cnotMat (cnotWires 2 0 h20) *
                    (mapCircuit e c''_pre).unitary) *
                  embedOp cnotMat (cnotWires 1 0 h10) := by
                  simp only [Matrix.mul_assoc]
        · simp only [c_post, cnotCount_append, cnotCount_mapCircuit, hc'_cnt, hc''_cnt]
          have h1c : cnotCount [cnotApp (1 : Fin (k + 3)) (0 : Fin (k + 3)) h10] = 1 := by
            simp [cnotCount, cnotApp, cnotGate, Gate.ofMatrix2]
          rw [h1c, pow_succ]
          omega

end SolMuxRotCount

theorem solution (R : ℝ → Matrix Bool Bool ℂ) (hR : R = rz ∨ R = ry) (k : ℕ)
    (hk : 1 ≤ k) (θ : Qubits k → ℝ) :
    ∃ c : Circuit gateLib (k + 1), c.unitary = muxRotQ R θ ∧ cnotCount c = 2 ^ k := by
  cases k with
  | zero => omega
  | succ m =>
      obtain ⟨c_pre, hu, hcnt⟩ := (SolMuxRotCount.muxRot_cnot_both R hR m θ).1
      let c : Circuit gateLib (m + 2) :=
        c_pre ++ [SolMuxRotCount.cnotApp (1 : Fin (m + 2)) (0 : Fin (m + 2)) SolMuxRotCount.fin1_ne_0]
      refine ⟨c, ?_, ?_⟩
      · dsimp only [c]
        rw [SolMuxRotCount.circuit_unitary_append]
        have h1 : Circuit.unitary ([SolMuxRotCount.cnotApp (1 : Fin (m + 2)) (0 : Fin (m + 2))
            SolMuxRotCount.fin1_ne_0] : Circuit gateLib (m + 2)) =
            embedOp SolMuxRotCount.cnotMat
              (SolMuxRotCount.cnotWires (1 : Fin (m + 2)) (0 : Fin (m + 2))
                SolMuxRotCount.fin1_ne_0) := by
          simp [Circuit.unitary, SolMuxRotCount.cnotApp, cnotGate, Gate.ofMatrix2,
            SolMuxRotCount.cnotMat]
        rw [h1]
        exact hu
      · simp only [c, SolMuxRotCount.cnotCount_append, hcnt]
        have h1c :
            cnotCount [SolMuxRotCount.cnotApp (1 : Fin (m + 2)) (0 : Fin (m + 2))
              SolMuxRotCount.fin1_ne_0] = 1 := by
          simp [cnotCount, SolMuxRotCount.cnotApp, cnotGate, Gate.ofMatrix2]
        rw [h1c]
        have hpow : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
        omega
