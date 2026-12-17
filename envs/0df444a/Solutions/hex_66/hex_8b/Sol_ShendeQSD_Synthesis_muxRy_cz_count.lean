-- Prove2me | solution 1 for ShendeQSD.Synthesis.muxRy_cz_count
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-17T18:15:49.095281+00:00
-- url     : https://prove2.me/submissions/f7cf3a30-8616-4d0d-a5a3-e4729f407bc9

import Definitions.hex_b2.hex_da.Def_ShendeQSD_Synthesis_czLib
import Definitions.hex_a0.hex_3a.Def_ShendeQSD_Synthesis_muxRot
import Definitions.hex_cc.hex_c4.Def_ShendeQSD_Synthesis_ry
import Theorems.hex_cd.hex_3c.Thm_ShendeQSD_Synthesis_demux_rot

open scoped Matrix Kronecker
open QAlgorithms ShendeQSD.Synthesis

namespace SolMuxRyCz

private lemma circuit_unitary_append {S : Set Gate} {n : ℕ} (c₁ c₂ : Circuit S n) :
    (c₁ ++ c₂).unitary = c₂.unitary * c₁.unitary := by
  simp [Circuit.unitary, List.map_append, List.reverse_append, List.prod_append]

private lemma czCount_append {n : ℕ} (c₁ c₂ : Circuit czLib n) :
    czCount (c₁ ++ c₂) = czCount c₁ + czCount c₂ := by
  simp [czCount, List.countP_append]

private noncomputable def patchBits {k n : ℕ} (w : Fin k ↪ Fin n) (y : Qubits n) (u : Qubits k) :
    Qubits n :=
  fun a => if h : a ∈ Set.range w then u (Classical.choose h) else y a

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

private def mapCircuit {m n : ℕ} (e : Fin m ↪ Fin n) (c : Circuit czLib m) :
    Circuit czLib n :=
  c.map fun g => ⟨g.gate, g.mem, g.wires.trans e⟩

private lemma czCount_mapCircuit {m n : ℕ} (e : Fin m ↪ Fin n) (c : Circuit czLib m) :
    czCount (mapCircuit e c) = czCount c := by
  simp [czCount, mapCircuit, List.countP_map, Function.comp_def]

private lemma mapCircuit_unitary {m n : ℕ} (e : Fin m ↪ Fin n) (c : Circuit czLib m) :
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

private lemma ofMatrix1_mem_czLib {M : Matrix Bool Bool ℂ}
    (hM : M ∈ Matrix.unitaryGroup Bool ℂ) :
    Gate.ofMatrix1 M ∈ czLib := by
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

private noncomputable def ryApp (n : ℕ) (α : ℝ) (w : Fin n) : GateApp czLib n :=
  { gate := Gate.ofMatrix1 (ry α)
    mem := ofMatrix1_mem_czLib (ry_mem_unitaryGroup α)
    wires := singleWire w }

private lemma fin1_ne_0 {k : ℕ} : (1 : Fin (k + 2)) ≠ 0 := by
  intro h; have := congrArg Fin.val h; simp at this

private lemma fin2_ne_0 {k : ℕ} : (2 : Fin (k + 3)) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  change 2 % (k + 3) = 0 at hv
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  omega

private def czMatQ : Matrix (Qubits 2) (Qubits 2) ℂ :=
  czMat.submatrix (fun b => (b 0, b 1)) (fun b => (b 0, b 1))

private def czWires {n : ℕ} (w₀ w₁ : Fin n) (hne : w₀ ≠ w₁) : Fin 2 ↪ Fin n :=
  ⟨fun i => if i = 0 then w₀ else w₁, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

private lemma czWires_zero {n : ℕ} (w₀ w₁ : Fin n) (hne : w₀ ≠ w₁) :
    czWires w₀ w₁ hne 0 = w₀ := rfl

private lemma czWires_one {n : ℕ} (w₀ w₁ : Fin n) (hne : w₀ ≠ w₁) :
    czWires w₀ w₁ hne 1 = w₁ := rfl

private def czApp {n : ℕ} (w₀ w₁ : Fin n) (hne : w₀ ≠ w₁) : GateApp czLib n :=
  { gate := czGate
    mem := Or.inr rfl
    wires := czWires w₀ w₁ hne }

private lemma czApp_unitary {n : ℕ} (w₀ w₁ : Fin n) (hne : w₀ ≠ w₁) :
    embedOp czMatQ (czWires w₀ w₁ hne) =
      Matrix.diagonal (fun y : Qubits n => if y w₀ && y w₁ then (-1 : ℂ) else 1) := by
  ext y z
  simp only [embedOp, czMatQ, czMat, Matrix.submatrix_apply, Matrix.of_apply,
    Matrix.diagonal_apply, Function.comp_apply, czWires_zero, czWires_one, Prod.mk.injEq]
  have hiff :
      ((∀ a : Fin n, a ∉ Set.range (czWires w₀ w₁ hne) → y a = z a) ∧
        (y w₀ = z w₀ ∧ y w₁ = z w₁)) ↔ y = z := by
    constructor
    · rintro ⟨hoff, h0, h1⟩
      funext a
      by_cases ha0 : a = w₀
      · subst ha0; exact h0
      · by_cases ha1 : a = w₁
        · subst ha1; exact h1
        · apply hoff a
          rintro ⟨i, hi⟩
          fin_cases i
          · exact ha0 (czWires_zero w₀ w₁ hne ▸ hi).symm
          · exact ha1 (czWires_one w₀ w₁ hne ▸ hi).symm
    · rintro rfl
      exact ⟨fun _ _ => rfl, rfl, rfl⟩
  by_cases hyz : y = z
  · subst hyz
    simp
  · rw [if_neg hyz]
    split_ifs with h1 h2
    · exact absurd (hiff.mp ⟨h1, h2⟩) hyz
    · exact absurd (hiff.mp ⟨h1, h2⟩) hyz
    · rfl
    · rfl

private lemma cz_mul_cz_self {n : ℕ} (w₀ w₁ : Fin n) (hne : w₀ ≠ w₁) :
    embedOp czMatQ (czWires w₀ w₁ hne) * embedOp czMatQ (czWires w₀ w₁ hne) = 1 := by
  rw [czApp_unitary, Matrix.diagonal_mul_diagonal]
  ext y z
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h1 h2 <;> simp

private lemma cz_comm {n : ℕ} (a b c d : Fin n) (h₁ : a ≠ b) (h₂ : c ≠ d) :
    embedOp czMatQ (czWires a b h₁) * embedOp czMatQ (czWires c d h₂) =
    embedOp czMatQ (czWires c d h₂) * embedOp czMatQ (czWires a b h₁) := by
  rw [czApp_unitary, czApp_unitary, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext y
  exact mul_comm _ _

private lemma hadamard_mul_ry_mul_hadamard (α : ℝ) :
    hadamard * ry (-α) * hadamard = ry α := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  have h2i : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    rw [inv_pow, h2]; norm_num
  have h2im : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by
    rw [← sq, h2i]
  have hcos : Real.cos (-α / 2) = Real.cos (α / 2) := by
    rw [neg_div, Real.cos_neg]
  have hsin : Real.sin (-α / 2) = -Real.sin (α / 2) := by
    rw [neg_div, Real.sin_neg]
  ext a b
  cases a <;> cases b <;>
    simp only [hadamard, ry, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_bool,
      hcos, hsin, neg_neg, Complex.ofReal_neg, Bool.false_and, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte] <;>
    ring_nf <;> simp only [h2i, h2im, inv_pow, h2] <;> ring

private def czFromSelect {σ : Type*} [DecidableEq σ] :
    Matrix (Bool × (Bool × σ)) (Bool × (Bool × σ)) ℂ :=
  Matrix.diagonal fun p => if p.1 && p.2.1 then -1 else 1

private lemma hadamard_kronecker_one_mul_self {σ : Type*} [Fintype σ] [DecidableEq σ] :
    (hadamard ⊗ₖ (1 : Matrix (Bool × σ) (Bool × σ) ℂ)) *
      (hadamard ⊗ₖ (1 : Matrix (Bool × σ) (Bool × σ) ℂ)) = 1 := by
  rw [← Matrix.mul_kronecker_mul, hadamard_mul_self, mul_one, Matrix.one_kronecker_one]

private lemma hadamard_conj_muxRot_ry {σ : Type*} [Fintype σ] [DecidableEq σ] (θ : Bool × σ → ℝ) :
    (hadamard ⊗ₖ (1 : Matrix (Bool × σ) (Bool × σ) ℂ)) *
      muxRot ry (fun p => -θ p) *
      (hadamard ⊗ₖ (1 : Matrix (Bool × σ) (Bool × σ) ℂ)) =
    muxRot ry θ := by
  ext ⟨a, s⟩ ⟨b, t⟩
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, muxRot, Matrix.of_apply]
  have hinner : ∀ x : Bool × (Bool × σ),
      (∑ y : Bool × (Bool × σ),
        (hadamard a y.1 * if s = y.2 then (1 : ℂ) else 0) *
        (if y.2 = x.2 then ry (-θ y.2) y.1 x.1 else 0)) =
      if s = x.2 then (hadamard * ry (-θ s)) a x.1 else 0 := by
    intro ⟨c, u⟩
    by_cases hsu : s = u
    · subst hsu
      rw [if_pos rfl, Fintype.sum_prod_type]
      simp only [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_eq_single s]
      · simp
      · intro v _ hvs
        rw [if_neg (Ne.symm hvs), mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ s) h
    · rw [if_neg hsu]
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hsy : s = y.2
      · have hyu : y.2 ≠ u := fun h => hsu (hsy.trans h)
        rw [if_neg hyu, mul_zero]
      · rw [if_neg hsy, mul_zero, zero_mul]
  simp only [hinner]
  by_cases hst : s = t
  · subst hst
    rw [if_pos rfl, Fintype.sum_prod_type]
    have hcalc : (∑ c : Bool, ∑ u : Bool × σ,
        (if s = u then (hadamard * ry (-θ s)) a c else 0) *
        (hadamard c b * if u = s then (1 : ℂ) else 0)) =
        (hadamard * ry (-θ s) * hadamard) a b := by
      simp only [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single s]
      · simp
      · intro u _ hus
        rw [if_neg (Ne.symm hus), zero_mul]
      · intro h; exact absurd (Finset.mem_univ s) h
    rw [hcalc, hadamard_mul_ry_mul_hadamard]
  · rw [if_neg hst]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hsx : s = x.2
    · have hxt : x.2 ≠ t := fun h => hst (hsx.trans h)
      rw [if_neg hxt, mul_zero, mul_zero]
    · rw [if_neg hsx, zero_mul]

private lemma hadamard_conj_cnotFromSelect {σ : Type*} [Fintype σ] [DecidableEq σ] :
    (hadamard ⊗ₖ (1 : Matrix (Bool × σ) (Bool × σ) ℂ)) *
      cnotFromSelect (σ := σ) *
      (hadamard ⊗ₖ (1 : Matrix (Bool × σ) (Bool × σ) ℂ)) =
    czFromSelect (σ := σ) := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  ext ⟨a, s⟩ ⟨b, t⟩
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, cnotFromSelect,
    czFromSelect, Matrix.of_apply, Matrix.diagonal_apply]
  have hinner : ∀ x : Bool × (Bool × σ),
      (∑ y : Bool × (Bool × σ),
        (hadamard a y.1 * if s = y.2 then (1 : ℂ) else 0) *
        (if y.2 = x.2 ∧ y.1 = xor x.1 x.2.1 then (1 : ℂ) else 0)) =
      if s = x.2 then hadamard a (xor x.1 x.2.1) else 0 := by
    intro ⟨c, u⟩
    by_cases hsu : s = u
    · subst hsu
      rw [if_pos rfl]
      rw [Finset.sum_eq_single (xor c s.1, s)]
      · simp
      · intro ⟨d, v⟩ _ hne'
        by_cases h1 : s = v
        · subst h1
          have hd : d ≠ xor c s.1 := fun h => hne' (by simp [h])
          simp [hd]
        · simp [h1]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hsu]
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hsy : s = y.2
      · have hne2 : ¬ (y.2 = u ∧ y.1 = xor c u.1) := fun h => hsu (hsy.trans h.1)
        rw [if_neg hne2, mul_zero]
      · rw [if_neg hsy, mul_zero, zero_mul]
  simp only [hinner]
  by_cases hst : s = t
  · subst hst
    have hsum :
        (∑ x : Bool × (Bool × σ),
          (if s = x.2 then hadamard a (xor x.1 x.2.1) else 0) *
          (hadamard x.1 b * if x.2 = s then (1 : ℂ) else 0)) =
        ∑ c : Bool, hadamard a (xor c s.1) * hadamard c b := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single s]
      · simp
      · intro u _ hus
        rw [if_neg (Ne.symm hus), zero_mul]
      · intro h; exact absurd (Finset.mem_univ s) h
    rw [hsum]
    cases a <;> cases b <;> cases h : s.1 <;>
      simp only [hadamard, Matrix.of_apply, Fintype.sum_bool, Bool.xor_false, Bool.xor_true,
        Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and, Prod.mk.injEq, and_true,
        Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;>
      field_simp [hne] <;> ring_nf <;> simp [h2]
  · have hne_p : (a, s) ≠ (b, t) := fun h => hst (congrArg Prod.snd h)
    rw [if_neg hne_p]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hsx : s = x.2
    · have hxt : x.2 ≠ t := fun h => hst (hsx.trans h)
      rw [if_neg hxt, mul_zero, mul_zero]
    · rw [if_neg hsx, zero_mul]

private lemma demux_ry_cz {σ : Type*} [Fintype σ] [DecidableEq σ] (θ : Bool × σ → ℝ) :
    (∃ θ' θ'' : σ → ℝ,
      muxRot ry θ = czFromSelect (σ := σ) * muxRot ry (θ'' ∘ Prod.snd) *
        czFromSelect (σ := σ) * muxRot ry (θ' ∘ Prod.snd)) ∧
    (∃ θ' θ'' : σ → ℝ,
      muxRot ry θ = muxRot ry (θ' ∘ Prod.snd) * czFromSelect (σ := σ) *
        muxRot ry (θ'' ∘ Prod.snd) * czFromSelect (σ := σ)) := by
  let H : Matrix (Bool × (Bool × σ)) (Bool × (Bool × σ)) ℂ :=
    hadamard ⊗ₖ (1 : Matrix (Bool × σ) (Bool × σ) ℂ)
  have hH2 : H * H = 1 := hadamard_kronecker_one_mul_self
  constructor
  · obtain ⟨φ', φ'', h⟩ := (demux_rot (σ := σ) ry (Or.inr rfl)).1 (fun p => -θ p)
    refine ⟨fun s => -φ' s, fun s => -φ'' s, ?_⟩
    have hconj : H * muxRot ry (fun p => -θ p) * H =
        (H * cnotFromSelect (σ := σ) * H) *
        (H * muxRot ry (φ'' ∘ Prod.snd) * H) *
        (H * cnotFromSelect (σ := σ) * H) *
        (H * muxRot ry (φ' ∘ Prod.snd) * H) := by
      rw [h]
      calc H * (cnotFromSelect * muxRot ry (φ'' ∘ Prod.snd) * cnotFromSelect *
              muxRot ry (φ' ∘ Prod.snd)) * H
          = H * cnotFromSelect * (H * H) * muxRot ry (φ'' ∘ Prod.snd) * (H * H) *
              cnotFromSelect * (H * H) * muxRot ry (φ' ∘ Prod.snd) * H := by
              simp only [hH2, Matrix.mul_one, Matrix.mul_assoc]
        _ = (H * cnotFromSelect * H) * (H * muxRot ry (φ'' ∘ Prod.snd) * H) *
              (H * cnotFromSelect * H) * (H * muxRot ry (φ' ∘ Prod.snd) * H) := by
              simp only [Matrix.mul_assoc]
    rw [hadamard_conj_muxRot_ry, hadamard_conj_cnotFromSelect] at hconj
    have h1 : (fun p : Bool × σ => -(fun s => -φ' s) p.2) = φ' ∘ Prod.snd := by
      funext p; simp
    have h2 : (fun p : Bool × σ => -(fun s => -φ'' s) p.2) = φ'' ∘ Prod.snd := by
      funext p; simp
    rw [← h1, ← h2] at hconj
    rw [hadamard_conj_muxRot_ry (fun p : Bool × σ => (fun s => -φ' s) p.2),
      hadamard_conj_muxRot_ry (fun p : Bool × σ => (fun s => -φ'' s) p.2)] at hconj
    exact hconj
  · obtain ⟨φ', φ'', h⟩ := (demux_rot (σ := σ) ry (Or.inr rfl)).2.2.1 (fun p => -θ p)
    refine ⟨fun s => -φ' s, fun s => -φ'' s, ?_⟩
    have hconj : H * muxRot ry (fun p => -θ p) * H =
        (H * muxRot ry (φ' ∘ Prod.snd) * H) *
        (H * cnotFromSelect (σ := σ) * H) *
        (H * muxRot ry (φ'' ∘ Prod.snd) * H) *
        (H * cnotFromSelect (σ := σ) * H) := by
      rw [h]
      calc H * (muxRot ry (φ' ∘ Prod.snd) * cnotFromSelect *
              muxRot ry (φ'' ∘ Prod.snd) * cnotFromSelect) * H
          = H * muxRot ry (φ' ∘ Prod.snd) * (H * H) * cnotFromSelect * (H * H) *
              muxRot ry (φ'' ∘ Prod.snd) * (H * H) * cnotFromSelect * H := by
              simp only [hH2, Matrix.mul_one, Matrix.mul_assoc]
        _ = (H * muxRot ry (φ' ∘ Prod.snd) * H) * (H * cnotFromSelect * H) *
              (H * muxRot ry (φ'' ∘ Prod.snd) * H) * (H * cnotFromSelect * H) := by
              simp only [Matrix.mul_assoc]
    rw [hadamard_conj_muxRot_ry, hadamard_conj_cnotFromSelect] at hconj
    have h1 : (fun p : Bool × σ => -(fun s => -φ' s) p.2) = φ' ∘ Prod.snd := by
      funext p; simp
    have h2 : (fun p : Bool × σ => -(fun s => -φ'' s) p.2) = φ'' ∘ Prod.snd := by
      funext p; simp
    rw [← h1, ← h2] at hconj
    rw [hadamard_conj_muxRot_ry (fun p : Bool × σ => (fun s => -φ' s) p.2),
      hadamard_conj_muxRot_ry (fun p : Bool × σ => (fun s => -φ'' s) p.2)] at hconj
    exact hconj

private def splitQ (k : ℕ) : Qubits (k + 2) ≃ Bool × (Bool × Qubits k) where
  toFun y := (y 0, (y 1, Fin.tail (Fin.tail y)))
  invFun p := Fin.cons p.1 (Fin.cons p.2.1 p.2.2)
  left_inv y := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun m => ?_) j) i <;> rfl
  right_inv p := by
    rcases p with ⟨a, b, r⟩
    ext <;> rfl

private lemma submatrix_mul_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A B : Matrix β β ℂ) :
    (A * B).submatrix e e = A.submatrix e e * B.submatrix e e := by
  ext y z
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm

private lemma splitQ_czFromSelect (k : ℕ) :
    (czFromSelect (σ := Qubits k)).submatrix (splitQ k) (splitQ k) =
      embedOp czMatQ (czWires (1 : Fin (k + 2)) (0 : Fin (k + 2)) fin1_ne_0) := by
  rw [czApp_unitary]
  ext y z
  simp only [Matrix.submatrix_apply, czFromSelect, Matrix.diagonal_apply, splitQ, Equiv.coe_fn_mk]
  have heq : ((y 0, y 1, Fin.tail (Fin.tail y)) = (z 0, z 1, Fin.tail (Fin.tail z))) ↔ y = z :=
    (splitQ k).injective.eq_iff
  simp only [heq]
  have hand : (y 0 && y 1) = (y 1 && y 0) := Bool.and_comm (y 0) (y 1)
  rw [hand]

private lemma splitQ_muxRot (k : ℕ) (θ : Qubits (k + 1) → ℝ) :
    (muxRot ry (fun p : Bool × Qubits k => θ (Fin.cons p.1 p.2))).submatrix (splitQ k) (splitQ k) =
      muxRotQ ry θ := by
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
      exact Prod.ext (congrFun h 0) (funext fun j => congrFun h j.succ)
  rw [hcons y]
  split_ifs with h1 h2 <;> tauto

private lemma splitQ_muxRot_snd (k : ℕ) (φ : Qubits k → ℝ) :
    (muxRot ry (φ ∘ Prod.snd : Bool × Qubits k → ℝ)).submatrix (splitQ k) (splitQ k) =
      embedOp (muxRotQ ry φ) (Fin.succAboveEmb (1 : Fin (k + 2))) := by
  ext y z
  simp only [Matrix.submatrix_apply, muxRot, embedOp, muxRotQ, Matrix.of_apply, splitQ, splitTop,
    Equiv.coe_fn_mk, Function.comp_apply]
  have hcomp_zero : ∀ w : Qubits (k + 2), w (Fin.succAboveEmb (1 : Fin (k + 2)) 0) = w 0 :=
    fun _ => rfl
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
        a ∉ Set.range (Fin.succAboveEmb (1 : Fin (k + 2))) ↔ a = 1 := fun a => by
      simp [Fin.range_succAbove]
    simp only [hrange, Prod.mk.injEq, forall_eq]
  rw [hcomp_zero y, hcomp_zero z, hcomp_tail y]
  split_ifs with h1 h2 h3 <;> tauto

private lemma embed_ryApp_zero (α : ℝ) :
    embedOp (ryApp 2 α 0).gate.mat (ryApp 2 α 0).wires =
      embedOp (muxRotQ ry (fun _ : Qubits 0 => α)) (Fin.succAboveEmb (1 : Fin 2)) := by
  ext y z
  dsimp only [ryApp, Gate.ofMatrix1]
  simp only [embedOp, muxRotQ, muxRot, Matrix.submatrix_apply, Matrix.of_apply, Function.comp_apply,
    splitTop]
  have h1 : ∀ a : Fin 2, a ∉ Set.range (singleWire (0 : Fin 2)) ↔ a = 1 := by
    intro a; fin_cases a
    · simp [singleWire_apply]
    · simp only [Set.mem_range, not_exists, singleWire_apply]
      exact ⟨fun _ => rfl, fun _ _ => by decide⟩
  have h2 : ∀ a : Fin 2, a ∉ Set.range (Fin.succAboveEmb (1 : Fin 2)) ↔ a = 1 := fun a => by
    simp [Fin.range_succAbove]
  have hsw : singleWire (0 : Fin 2) 0 = 0 := rfl
  have htail : Fin.tail (y ∘ Fin.succAboveEmb (1 : Fin 2)) =
      Fin.tail (z ∘ Fin.succAboveEmb (1 : Fin 2)) := Subsingleton.elim _ _
  have hzero : y (Fin.succAboveEmb (1 : Fin 2) 0) = y 0 := rfl
  have hzero' : z (Fin.succAboveEmb (1 : Fin 2) 0) = z 0 := rfl
  simp only [h1, h2, hsw, htail, hzero, hzero', ↓reduceIte, forall_eq]

private lemma muxRy_cz_both :
    ∀ (k : ℕ) (θ : Qubits (k + 1) → ℝ),
      (∃ c_pre : Circuit czLib (k + 2),
        embedOp czMatQ (czWires (1 : Fin (k + 2)) (0 : Fin (k + 2)) fin1_ne_0) *
          c_pre.unitary = muxRotQ ry θ ∧
        czCount c_pre = 2 ^ (k + 1) - 1) ∧
      (∃ c_post : Circuit czLib (k + 2),
        c_post.unitary *
          embedOp czMatQ (czWires (1 : Fin (k + 2)) (0 : Fin (k + 2)) fin1_ne_0) =
          muxRotQ ry θ ∧
        czCount c_post = 2 ^ (k + 1) - 1)
  | 0, θ => by
      let θs : Bool × Qubits 0 → ℝ := fun p => θ (Fin.cons p.1 p.2)
      refine ⟨?_, ?_⟩
      · obtain ⟨θ', θ'', hdemux⟩ := (demux_ry_cz (σ := Qubits 0) θs).1
        have hsub := congrArg (fun M => M.submatrix (splitQ 0) (splitQ 0)) hdemux
        dsimp only [θs] at hsub
        simp only [submatrix_mul_equiv, splitQ_muxRot, splitQ_czFromSelect,
          splitQ_muxRot_snd] at hsub
        have hθ' : θ' = fun _ : Qubits 0 => θ' Fin.elim0 := by
          funext x; rw [Subsingleton.elim x Fin.elim0]
        have hθ'' : θ'' = fun _ : Qubits 0 => θ'' Fin.elim0 := by
          funext x; rw [Subsingleton.elim x Fin.elim0]
        rw [hθ', hθ'', ← embed_ryApp_zero (θ' Fin.elim0),
          ← embed_ryApp_zero (θ'' Fin.elim0)] at hsub
        let c_pre : Circuit czLib 2 :=
          [ryApp 2 (θ' Fin.elim0) 0,
           czApp (1 : Fin 2) (0 : Fin 2) (by decide),
           ryApp 2 (θ'' Fin.elim0) 0]
        refine ⟨c_pre, ?_, ?_⟩
        · rw [hsub]
          simp [c_pre, Circuit.unitary, czApp, czGate, Gate.ofMatrix2, czMatQ, Matrix.mul_assoc]
        · simp [c_pre, czCount, ryApp, czApp, Gate.ofMatrix1, czGate, Gate.ofMatrix2]
      · obtain ⟨θ', θ'', hdemux⟩ := (demux_ry_cz (σ := Qubits 0) θs).2
        have hsub := congrArg (fun M => M.submatrix (splitQ 0) (splitQ 0)) hdemux
        dsimp only [θs] at hsub
        simp only [submatrix_mul_equiv, splitQ_muxRot, splitQ_czFromSelect,
          splitQ_muxRot_snd] at hsub
        have hθ' : θ' = fun _ : Qubits 0 => θ' Fin.elim0 := by
          funext x; rw [Subsingleton.elim x Fin.elim0]
        have hθ'' : θ'' = fun _ : Qubits 0 => θ'' Fin.elim0 := by
          funext x; rw [Subsingleton.elim x Fin.elim0]
        rw [hθ', hθ'', ← embed_ryApp_zero (θ' Fin.elim0),
          ← embed_ryApp_zero (θ'' Fin.elim0)] at hsub
        let c_post : Circuit czLib 2 :=
          [ryApp 2 (θ'' Fin.elim0) 0,
           czApp (1 : Fin 2) (0 : Fin 2) (by decide),
           ryApp 2 (θ' Fin.elim0) 0]
        refine ⟨c_post, ?_, ?_⟩
        · rw [hsub]
          simp [c_post, Circuit.unitary, czApp, czGate, Gate.ofMatrix2, czMatQ, Matrix.mul_assoc]
        · simp [c_post, czCount, ryApp, czApp, Gate.ofMatrix1, czGate, Gate.ofMatrix2]
  | k + 1, θ => by
      let θs : Bool × Qubits (k + 1) → ℝ := fun p => θ (Fin.cons p.1 p.2)
      let e : Fin (k + 2) ↪ Fin (k + 3) := Fin.succAboveEmb (1 : Fin (k + 3))
      have h10 : (1 : Fin (k + 3)) ≠ 0 := fin1_ne_0
      have h20 : (2 : Fin (k + 3)) ≠ 0 := fin2_ne_0
      have he_cz :
          (czWires (1 : Fin (k + 2)) (0 : Fin (k + 2)) fin1_ne_0).trans e =
          czWires (2 : Fin (k + 3)) (0 : Fin (k + 3)) h20 := by
        ext i
        refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun m => Fin.elim0 m) j) i
        · simp only [Function.Embedding.trans_apply, czWires_zero, e, Fin.succAboveEmb_apply]
          have hle : (1 : Fin (k + 3)) ≤ (1 : Fin (k + 2)).castSucc := by
            change (1 : ℕ) ≤ 1; omega
          rw [Fin.succAbove_of_le_castSucc _ _ hle]
          rfl
        · simp only [Function.Embedding.trans_apply, e, Fin.succAboveEmb_apply]
          rfl
      have hC1_eq :
          embedOp (embedOp czMatQ (czWires (1 : Fin (k + 2)) (0 : Fin (k + 2)) fin1_ne_0)) e =
          embedOp czMatQ (czWires (2 : Fin (k + 3)) (0 : Fin (k + 3)) h20) := by
        rw [embedOp_embedOp, he_cz]
      have hcancel :
          embedOp czMatQ (czWires (2 : Fin (k + 3)) (0 : Fin (k + 3)) h20) *
          embedOp czMatQ (czWires (1 : Fin (k + 3)) (0 : Fin (k + 3)) h10) *
          embedOp czMatQ (czWires (2 : Fin (k + 3)) (0 : Fin (k + 3)) h20) =
          embedOp czMatQ (czWires (1 : Fin (k + 3)) (0 : Fin (k + 3)) h10) := by
        rw [cz_comm (2 : Fin (k + 3)) (0 : Fin (k + 3)) (1 : Fin (k + 3)) (0 : Fin (k + 3)) h20 h10,
          Matrix.mul_assoc, cz_mul_cz_self, mul_one]
      have hpow : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      refine ⟨?_, ?_⟩
      · obtain ⟨θ', θ'', hdemux⟩ := (demux_ry_cz (σ := Qubits (k + 1)) θs).1
        have hsub := congrArg (fun M => M.submatrix (splitQ (k + 1)) (splitQ (k + 1))) hdemux
        dsimp only [θs] at hsub
        simp only [submatrix_mul_equiv, splitQ_muxRot, splitQ_czFromSelect,
          splitQ_muxRot_snd] at hsub
        obtain ⟨c'_pre, hc'_u, hc'_cnt⟩ := (muxRy_cz_both k θ').1
        obtain ⟨c''_post, hc''_u, hc''_cnt⟩ := (muxRy_cz_both k θ'').2
        have hM' : embedOp (muxRotQ ry θ') e =
            embedOp czMatQ (czWires (2 : Fin (k + 3)) (0 : Fin (k + 3)) h20) *
            (mapCircuit e c'_pre).unitary := by
          rw [← hc'_u, embedOp_mul, hC1_eq, mapCircuit_unitary]
        have hM'' : embedOp (muxRotQ ry θ'') e =
            (mapCircuit e c''_post).unitary *
            embedOp czMatQ (czWires (2 : Fin (k + 3)) (0 : Fin (k + 3)) h20) := by
          rw [← hc''_u, embedOp_mul, hC1_eq, mapCircuit_unitary]
        let c_pre : Circuit czLib (k + 3) :=
          mapCircuit e c'_pre ++ [czApp (1 : Fin (k + 3)) (0 : Fin (k + 3)) h10] ++
          mapCircuit e c''_post
        refine ⟨c_pre, ?_, ?_⟩
        · rw [hsub]
          have hcu : c_pre.unitary =
              (mapCircuit e c''_post).unitary *
              embedOp czMatQ (czWires (1 : Fin (k + 3)) (0 : Fin (k + 3)) h10) *
              (mapCircuit e c'_pre).unitary := by
            simp [c_pre, Circuit.unitary, czApp, czGate, Gate.ofMatrix2, czMatQ, Matrix.mul_assoc]
          rw [hcu, hM', hM'']
          calc
            embedOp czMatQ (czWires 1 0 h10) *
                ((mapCircuit e c''_post).unitary *
                  embedOp czMatQ (czWires 1 0 h10) *
                  (mapCircuit e c'_pre).unitary)
                = embedOp czMatQ (czWires 1 0 h10) *
                  (mapCircuit e c''_post).unitary *
                  (embedOp czMatQ (czWires 2 0 h20) *
                    embedOp czMatQ (czWires 1 0 h10) *
                    embedOp czMatQ (czWires 2 0 h20)) *
                  (mapCircuit e c'_pre).unitary := by
                  rw [hcancel]; simp only [Matrix.mul_assoc]
            _ = embedOp czMatQ (czWires 1 0 h10) *
                  ((mapCircuit e c''_post).unitary *
                    embedOp czMatQ (czWires 2 0 h20)) *
                  embedOp czMatQ (czWires 1 0 h10) *
                  (embedOp czMatQ (czWires 2 0 h20) *
                    (mapCircuit e c'_pre).unitary) := by
                  simp only [Matrix.mul_assoc]
        · simp only [c_pre, czCount_append, czCount_mapCircuit, hc'_cnt, hc''_cnt]
          have h1c : czCount [czApp (1 : Fin (k + 3)) (0 : Fin (k + 3)) h10] = 1 := by
            simp [czCount, czApp, czGate, Gate.ofMatrix2]
          rw [h1c, pow_succ]
          omega
      · obtain ⟨θ', θ'', hdemux⟩ := (demux_ry_cz (σ := Qubits (k + 1)) θs).2
        have hsub := congrArg (fun M => M.submatrix (splitQ (k + 1)) (splitQ (k + 1))) hdemux
        dsimp only [θs] at hsub
        simp only [submatrix_mul_equiv, splitQ_muxRot, splitQ_czFromSelect,
          splitQ_muxRot_snd] at hsub
        obtain ⟨c'_post, hc'_u, hc'_cnt⟩ := (muxRy_cz_both k θ').2
        obtain ⟨c''_pre, hc''_u, hc''_cnt⟩ := (muxRy_cz_both k θ'').1
        have hM' : embedOp (muxRotQ ry θ') e =
            (mapCircuit e c'_post).unitary *
            embedOp czMatQ (czWires (2 : Fin (k + 3)) (0 : Fin (k + 3)) h20) := by
          rw [← hc'_u, embedOp_mul, hC1_eq, mapCircuit_unitary]
        have hM'' : embedOp (muxRotQ ry θ'') e =
            embedOp czMatQ (czWires (2 : Fin (k + 3)) (0 : Fin (k + 3)) h20) *
            (mapCircuit e c''_pre).unitary := by
          rw [← hc''_u, embedOp_mul, hC1_eq, mapCircuit_unitary]
        let c_post : Circuit czLib (k + 3) :=
          mapCircuit e c''_pre ++ [czApp (1 : Fin (k + 3)) (0 : Fin (k + 3)) h10] ++
          mapCircuit e c'_post
        refine ⟨c_post, ?_, ?_⟩
        · rw [hsub]
          have hcu : c_post.unitary =
              (mapCircuit e c'_post).unitary *
              embedOp czMatQ (czWires (1 : Fin (k + 3)) (0 : Fin (k + 3)) h10) *
              (mapCircuit e c''_pre).unitary := by
            simp [c_post, Circuit.unitary, czApp, czGate, Gate.ofMatrix2, czMatQ, Matrix.mul_assoc]
          rw [hcu, hM', hM'']
          calc
            (mapCircuit e c'_post).unitary *
                embedOp czMatQ (czWires 1 0 h10) *
                (mapCircuit e c''_pre).unitary *
                embedOp czMatQ (czWires 1 0 h10)
                = (mapCircuit e c'_post).unitary *
                  (embedOp czMatQ (czWires 2 0 h20) *
                    embedOp czMatQ (czWires 1 0 h10) *
                    embedOp czMatQ (czWires 2 0 h20)) *
                  (mapCircuit e c''_pre).unitary *
                  embedOp czMatQ (czWires 1 0 h10) := by
                  rw [hcancel]
            _ = (mapCircuit e c'_post).unitary *
                  embedOp czMatQ (czWires 2 0 h20) *
                  embedOp czMatQ (czWires 1 0 h10) *
                  (embedOp czMatQ (czWires 2 0 h20) *
                    (mapCircuit e c''_pre).unitary) *
                  embedOp czMatQ (czWires 1 0 h10) := by
                  simp only [Matrix.mul_assoc]
        · simp only [c_post, czCount_append, czCount_mapCircuit, hc'_cnt, hc''_cnt]
          have h1c : czCount [czApp (1 : Fin (k + 3)) (0 : Fin (k + 3)) h10] = 1 := by
            simp [czCount, czApp, czGate, Gate.ofMatrix2]
          rw [h1c, pow_succ]
          omega

end SolMuxRyCz

theorem solution (k : ℕ) (hk : 1 ≤ k) (θ : Qubits k → ℝ) :
    (∃ c : Circuit czLib (k + 1), c.unitary = muxRotQ ry θ ∧ czCount c = 2 ^ k ∧
      ∃ g ∈ c.head?, g.gate.arity = 2) ∧
    (∃ c : Circuit czLib (k + 1), c.unitary = muxRotQ ry θ ∧ czCount c = 2 ^ k ∧
      ∃ g ∈ c.getLast?, g.gate.arity = 2) := by
  cases k with
  | zero => omega
  | succ m =>
      let cz0 : GateApp czLib (m + 2) :=
        SolMuxRyCz.czApp (1 : Fin (m + 2)) (0 : Fin (m + 2)) SolMuxRyCz.fin1_ne_0
      have hcz0_u : Circuit.unitary ([cz0] : Circuit czLib (m + 2)) =
          embedOp SolMuxRyCz.czMatQ
            (SolMuxRyCz.czWires (1 : Fin (m + 2)) (0 : Fin (m + 2)) SolMuxRyCz.fin1_ne_0) := by
        simp [Circuit.unitary, cz0, SolMuxRyCz.czApp, czGate, Gate.ofMatrix2, SolMuxRyCz.czMatQ]
      have hcz0_cnt : czCount ([cz0] : Circuit czLib (m + 2)) = 1 := by
        simp [czCount, cz0, SolMuxRyCz.czApp, czGate, Gate.ofMatrix2]
      have hcz0_ar : cz0.gate.arity = 2 := rfl
      have hpow : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
      constructor
      · obtain ⟨c_post, hu, hcnt⟩ := (SolMuxRyCz.muxRy_cz_both m θ).2
        let c : Circuit czLib (m + 2) := cz0 :: c_post
        refine ⟨c, ?_, ?_, cz0, ?_, hcz0_ar⟩
        · change Circuit.unitary ([cz0] ++ c_post) = muxRotQ ry θ
          rw [SolMuxRyCz.circuit_unitary_append, hcz0_u]
          exact hu
        · change czCount ([cz0] ++ c_post) = 2 ^ (m + 1)
          rw [SolMuxRyCz.czCount_append, hcz0_cnt, hcnt]
          omega
        · simp [c]
      · obtain ⟨c_pre, hu, hcnt⟩ := (SolMuxRyCz.muxRy_cz_both m θ).1
        let c : Circuit czLib (m + 2) := c_pre ++ [cz0]
        refine ⟨c, ?_, ?_, cz0, ?_, hcz0_ar⟩
        · dsimp only [c]
          rw [SolMuxRyCz.circuit_unitary_append, hcz0_u]
          exact hu
        · simp only [c, SolMuxRyCz.czCount_append, hcnt, hcz0_cnt]
          omega
        · simp [c]
