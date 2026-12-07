-- Prove2me | solution 1 for RevisitXor.Supplement.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-07T06:21:58.975597+00:00
-- url     : https://prove2.me/submissions/9877090c-1262-4f51-9a13-83247e025967

import Mathlib
import Definitions.hex_72.hex_c6.Def_RevisitXor_corr
import Definitions.hex_af.hex_aa.Def_AffDisp4n_Circuit
import Definitions.hex_00.hex_b4.Def_AffDisp4n_Acyclic_eval

set_option autoImplicit false

open RevisitXor AffDisp4n

namespace RevisitXorThm2

/-! ### Signs, majority, correlation -/

lemma sgn_zero : sgn 0 = 1 := by simp [sgn]

lemma sgn_one : sgn 1 = -1 := by simp [sgn, ZMod.val_one]

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

lemma one_add_one : (1 + 1 : ZMod 2) = 0 := by decide

lemma sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [sgn_zero, sgn_one, one_add_one]

lemma abs_sgn (a : ZMod 2) : |sgn a| = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> simp [sgn_zero, sgn_one]

/-- The majority of three bits, as the polynomial `a + (a + b)(a + c)` over `𝔽₂`. -/
def maj (a b c : ZMod 2) : ZMod 2 := a + (a + b) * (a + c)

/-- `Maj₃(z₁, z₂, z₃) = (z₁ + z₂ + z₃ - z₁ z₂ z₃) / 2` over `{-1, 1}`. -/
lemma sgn_maj (a b c : ZMod 2) :
    sgn (maj a b c) = (sgn a + sgn b + sgn c - sgn a * sgn b * sgn c) / 2 := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    rcases zmod2_cases c with rfl | rfl <;>
    simp [maj, sgn_zero, sgn_one, one_add_one] <;> norm_num

lemma abs_corr_le_one {α : Type*} [Fintype α] (f g : α → ZMod 2) : |corr f g| ≤ 1 := by
  unfold corr
  rw [abs_mul, abs_inv, Nat.abs_cast]
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | hpos
  · simp [h0]
  · have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast hpos
    rw [inv_mul_le_iff₀ hc, mul_one]
    calc |∑ x, sgn (f x + g x)| ≤ ∑ x, |sgn (f x + g x)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _x : α, (1 : ℝ) := by simp [abs_sgn]
      _ = Fintype.card α := by simp

lemma corr_add_one_left {α : Type*} [Fintype α] (f g : α → ZMod 2) :
    corr (fun a => f a + 1) g = -corr f g := by
  unfold corr
  have : ∀ x, sgn (f x + 1 + g x) = -sgn (f x + g x) := fun x => by
    rw [add_right_comm, sgn_add, sgn_one]; ring
  simp [this, Finset.sum_neg_distrib]

/-- The two-copy correlation is the average over `x` of `(-1)^{f(x)}` times the one-copy
correlation of `C(x, ·)` with `f`. -/
lemma corr_two_copy {α : Type*} [Fintype α] (G : α → α → ZMod 2) (f : α → ZMod 2) :
    corr (fun xy : α × α => G xy.1 xy.2) (fun xy => f xy.1 + f xy.2) =
      (Fintype.card α : ℝ)⁻¹ * ∑ x, sgn (f x) * corr (G x) f := by
  have key : ∀ x y, sgn (G x y + (f x + f y)) = sgn (f x) * sgn (G x y + f y) := by
    intro x y
    rw [← sgn_add]; congr 1; ring
  unfold corr
  rw [Fintype.card_prod, Fintype.sum_prod_type, Nat.cast_mul, mul_inv, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [key]; ring

lemma sum_triple {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    ∑ p : ι × ι × ι, (a p.1 + a p.2.1 + a p.2.2 - a p.1 * a p.2.1 * a p.2.2) =
      3 * (Fintype.card ι : ℝ) ^ 2 * ∑ i, a i - (∑ i, a i) ^ 3 := by
  simp only [Fintype.sum_prod_type, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul,
    Fintype.card_prod, Nat.cast_mul]
  ring

/-- Averaging the correlation of the majority of three copies over the three hardwired inputs. -/
lemma sum_corr_maj {α : Type*} [Fintype α] [Nonempty α] (G : α → α → ZMod 2) (f : α → ZMod 2) :
    ∑ y : α × α × α,
        corr (fun x => maj (G x y.1 + f y.1) (G x y.2.1 + f y.2.1) (G x y.2.2 + f y.2.2)) f =
      (Fintype.card α : ℝ) ^ 3 * ((Fintype.card α : ℝ)⁻¹ *
        ∑ x, sgn (f x) * ((3 * corr (G x) f - corr (G x) f ^ 3) / 2)) := by
  have hN : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hpt : ∀ x, ∑ y : α × α × α,
      sgn (maj (G x y.1 + f y.1) (G x y.2.1 + f y.2.1) (G x y.2.2 + f y.2.2) + f x) =
      sgn (f x) * ((3 * (Fintype.card α : ℝ) ^ 2 * ∑ y, sgn (G x y + f y) -
        (∑ y, sgn (G x y + f y)) ^ 3) / 2) := by
    intro x
    rw [← sum_triple (fun y => sgn (G x y + f y)), Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [sgn_add, sgn_maj]; ring
  have hT : ∀ x, ∑ y, sgn (G x y + f y) = (Fintype.card α : ℝ) * corr (G x) f := by
    intro x; unfold corr; field_simp
  calc ∑ y : α × α × α,
        corr (fun x => maj (G x y.1 + f y.1) (G x y.2.1 + f y.2.1) (G x y.2.2 + f y.2.2)) f
      = ∑ y : α × α × α, (Fintype.card α : ℝ)⁻¹ * ∑ x,
          sgn (maj (G x y.1 + f y.1) (G x y.2.1 + f y.2.1) (G x y.2.2 + f y.2.2) + f x) := rfl
    _ = (Fintype.card α : ℝ)⁻¹ * ∑ x, ∑ y : α × α × α,
          sgn (maj (G x y.1 + f y.1) (G x y.2.1 + f y.2.1) (G x y.2.2 + f y.2.2) + f x) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ = (Fintype.card α : ℝ)⁻¹ * ∑ x, sgn (f x) *
          ((3 * (Fintype.card α : ℝ) ^ 2 * ((Fintype.card α : ℝ) * corr (G x) f) -
            ((Fintype.card α : ℝ) * corr (G x) f) ^ 3) / 2) := by
        simp only [hpt, hT]
    _ = _ := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        field_simp

/-! ### The real number `α` -/

lemma exists_root (ε : ℝ) : ∃ α : ℝ, 3 * ε - α ^ 3 = 2 * α := by
  set K : ℝ := |3 * ε| + 1 with hK
  have hK0 : 0 ≤ K := by positivity
  have hcont : ContinuousOn (fun β : ℝ => β ^ 3 + 2 * β) (Set.Icc (-K) K) := by fun_prop
  have h1 := le_abs_self (3 * ε)
  have h2 := neg_abs_le (3 * ε)
  have h3 : 0 ≤ K ^ 3 := by positivity
  have h4 : (-K) ^ 3 = -K ^ 3 := by ring
  have hmem : 3 * ε ∈ Set.Icc ((fun β : ℝ => β ^ 3 + 2 * β) (-K))
      ((fun β : ℝ => β ^ 3 + 2 * β) K) := by
    constructor
    · show (-K) ^ 3 + 2 * (-K) ≤ 3 * ε
      rw [h4]; linarith
    · show 3 * ε ≤ K ^ 3 + 2 * K
      linarith
  obtain ⟨α, -, hα⟩ := intermediate_value_Icc (by linarith) hcont hmem
  refine ⟨α, ?_⟩
  have hα' : α ^ 3 + 2 * α = 3 * ε := hα
  linarith

lemma root_unique {ε α β : ℝ} (hβ : 3 * ε - β ^ 3 = 2 * β) (hα : 3 * ε - α ^ 3 = 2 * α) :
    β = α := by
  have h : (β - α) * (β ^ 2 + β * α + α ^ 2 + 2) = 0 := by linear_combination hα - hβ
  rcases mul_eq_zero.mp h with h | h
  · linarith
  · nlinarith [sq_nonneg (β + α), sq_nonneg β, sq_nonneg α]

/-! ### Circuit constructions -/

variable {V V' : Type}

/-- Replace each input of a source by a constant or by another input. -/
def srcSubst {k : ℕ} (σ : V → ZMod 2 ⊕ V') : Src V k → Src V' k
  | .const c => .const c
  | .input v => Sum.elim Src.const Src.input (σ v)
  | .gate j => .gate j

lemma srcSubst_val {k : ℕ} (σ : V → ZMod 2 ⊕ V') (x : V' → ZMod 2) (y : Fin k → ZMod 2)
    (a : Src V k) : (srcSubst σ a).val x y = a.val (fun v => Sum.elim id x (σ v)) y := by
  cases a with
  | const c => rfl
  | input v =>
    simp only [srcSubst, Src.val]
    cases σ v <;> rfl
  | gate j => rfl

/-- Renumber the gates of a source. -/
def srcLift {k k' : ℕ} (φ : Fin k → Fin k') : Src V k → Src V k'
  | .const c => .const c
  | .input v => .input v
  | .gate j => .gate (φ j)

lemma srcLift_val {k k' : ℕ} (φ : Fin k → Fin k') (x : V → ZMod 2) (y : Fin k' → ZMod 2)
    (a : Src V k) : (srcLift φ a).val x y = a.val x (fun j => y (φ j)) := by
  cases a <;> rfl

/-- Hardwire some inputs of a circuit and add `b` to its output. The size is unchanged. -/
@[reducible] def subst (C : Acyclic V) (σ : V → ZMod 2 ⊕ V') (b : ZMod 2) : Acyclic V' where
  size := C.size
  op := C.op
  in₁ := fun g => srcSubst σ (C.in₁ g)
  in₂ := fun g => srcSubst σ (C.in₂ g)
  out := srcSubst σ C.out
  outNeg := C.outNeg + b

lemma subst_gateVal (C : Acyclic V) (σ : V → ZMod 2 ⊕ V') (b : ZMod 2) (x : V' → ZMod 2) :
    ∀ (k : ℕ) (hk : k < C.size),
      (subst C σ b).gateVal x ⟨k, hk⟩ = C.gateVal (fun v => Sum.elim id x (σ v)) ⟨k, hk⟩ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rw [Acyclic.gateVal, Acyclic.gateVal]
    show C.op ⟨k, hk⟩ ((srcSubst σ (C.in₁ ⟨k, hk⟩)).val x _)
      ((srcSubst σ (C.in₂ ⟨k, hk⟩)).val x _) = _
    rw [srcSubst_val, srcSubst_val]
    congr 2 <;> (funext j; exact ih j j.isLt _)

lemma subst_eval (C : Acyclic V) (σ : V → ZMod 2 ⊕ V') (b : ZMod 2) (x : V' → ZMod 2) :
    (subst C σ b).eval x = C.eval (fun v => Sum.elim id x (σ v)) + b := by
  show (srcSubst σ C.out).val x ((subst C σ b).gateVal x) + (C.outNeg + b) =
    C.out.val _ (C.gateVal _) + C.outNeg + b
  rw [srcSubst_val, add_assoc]
  congr 2
  funext g
  exact subst_gateVal C σ b x g.val g.isLt

/-- The value of a source of `C`: a constant, an input, or a gate of `C`. -/
def srcVal (C : Acyclic V) (x : V → ZMod 2) (c : Src V C.size) : ZMod 2 :=
  c.val x (C.gateVal x)

/-- The gates of `C₁` followed by the gates of `C₂`. -/
@[reducible] def append (C₁ C₂ : Acyclic V) : Acyclic V where
  size := C₁.size + C₂.size
  op := fun g => if h : g.val < C₁.size then C₁.op ⟨g.val, h⟩
    else C₂.op ⟨g.val - C₁.size, by have := g.isLt; omega⟩
  in₁ := fun g => if h : g.val < C₁.size then C₁.in₁ ⟨g.val, h⟩
    else srcLift (fun j => ⟨j.val + C₁.size, by
        have hj : j.val < g.val - C₁.size := j.isLt
        show j.val + C₁.size < g.val
        omega⟩)
      (C₂.in₁ ⟨g.val - C₁.size, by have := g.isLt; omega⟩)
  in₂ := fun g => if h : g.val < C₁.size then C₁.in₂ ⟨g.val, h⟩
    else srcLift (fun j => ⟨j.val + C₁.size, by
        have hj : j.val < g.val - C₁.size := j.isLt
        show j.val + C₁.size < g.val
        omega⟩)
      (C₂.in₂ ⟨g.val - C₁.size, by have := g.isLt; omega⟩)
  out := .const 0
  outNeg := 0

lemma append_gateVal_left (C₁ C₂ : Acyclic V) (x : V → ZMod 2) :
    ∀ (k : ℕ) (hk : k < C₁.size),
      (append C₁ C₂).gateVal x ⟨k, Nat.lt_add_right _ hk⟩ = C₁.gateVal x ⟨k, hk⟩ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rw [Acyclic.gateVal, Acyclic.gateVal]
    have hop : (append C₁ C₂).op ⟨k, Nat.lt_add_right _ hk⟩ = C₁.op ⟨k, hk⟩ := dif_pos hk
    have h1 : (append C₁ C₂).in₁ ⟨k, Nat.lt_add_right _ hk⟩ = C₁.in₁ ⟨k, hk⟩ := dif_pos hk
    have h2 : (append C₁ C₂).in₂ ⟨k, Nat.lt_add_right _ hk⟩ = C₁.in₂ ⟨k, hk⟩ := dif_pos hk
    rw [hop, h1, h2]
    congr 2 <;> (funext j; exact ih j j.isLt _)

lemma append_gateVal_right (C₁ C₂ : Acyclic V) (x : V → ZMod 2) :
    ∀ (g : ℕ) (hg : g < C₁.size + C₂.size) (hge : C₁.size ≤ g),
      (append C₁ C₂).gateVal x ⟨g, hg⟩ = C₂.gateVal x ⟨g - C₁.size, by omega⟩ := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    intro hg hge
    have hlt : ¬ g < C₁.size := by omega
    rw [Acyclic.gateVal, Acyclic.gateVal]
    have hop : (append C₁ C₂).op ⟨g, hg⟩ = C₂.op ⟨g - C₁.size, by omega⟩ := dif_neg hlt
    have h1 : (append C₁ C₂).in₁ ⟨g, hg⟩ =
        srcLift (fun j => ⟨j.val + C₁.size, by
            have hj : j.val < g - C₁.size := j.isLt
            show j.val + C₁.size < g
            omega⟩)
          (C₂.in₁ ⟨g - C₁.size, by omega⟩) := dif_neg hlt
    have h2 : (append C₁ C₂).in₂ ⟨g, hg⟩ =
        srcLift (fun j => ⟨j.val + C₁.size, by
            have hj : j.val < g - C₁.size := j.isLt
            show j.val + C₁.size < g
            omega⟩)
          (C₂.in₂ ⟨g - C₁.size, by omega⟩) := dif_neg hlt
    rw [hop, h1, h2, srcLift_val, srcLift_val]
    congr 2 <;>
    · funext j
      have hj : j.val < g - C₁.size := j.isLt
      have := ih (j.val + C₁.size) (by omega) (by omega) (by omega)
      simpa using this

lemma append_srcVal_left (C₁ C₂ : Acyclic V) (x : V → ZMod 2) (c : Src V C₁.size) :
    srcVal (append C₁ C₂) x
      (srcLift (fun j => (⟨j.val, Nat.lt_add_right _ j.isLt⟩ : Fin (C₁.size + C₂.size))) c) =
      srcVal C₁ x c := by
  unfold srcVal
  rw [srcLift_val]
  congr 1
  funext j
  exact append_gateVal_left C₁ C₂ x j.val j.isLt

lemma append_srcVal_right (C₁ C₂ : Acyclic V) (x : V → ZMod 2) (c : Src V C₂.size) :
    srcVal (append C₁ C₂) x
      (srcLift (fun j => (⟨j.val + C₁.size, by have := j.isLt; omega⟩ :
        Fin (C₁.size + C₂.size))) c) = srcVal C₂ x c := by
  unfold srcVal
  rw [srcLift_val]
  congr 1
  funext j
  have hj := j.isLt
  have := append_gateVal_right C₁ C₂ x (j.val + C₁.size) (by omega) (by omega)
  simpa using this

/-- One more gate, reading two sources of `C`; it is the output. -/
@[reducible] def snoc (C : Acyclic V) (op : ZMod 2 → ZMod 2 → ZMod 2) (a b : Src V C.size) : Acyclic V where
  size := C.size + 1
  op := fun g => if h : g.val < C.size then C.op ⟨g.val, h⟩ else op
  in₁ := fun g => if h : g.val < C.size then C.in₁ ⟨g.val, h⟩
    else srcLift (fun j => ⟨j.val, by have := g.isLt; have := j.isLt; omega⟩) a
  in₂ := fun g => if h : g.val < C.size then C.in₂ ⟨g.val, h⟩
    else srcLift (fun j => ⟨j.val, by have := g.isLt; have := j.isLt; omega⟩) b
  out := .gate ⟨C.size, Nat.lt_succ_self _⟩
  outNeg := 0

lemma snoc_gateVal_old (C : Acyclic V) (op : ZMod 2 → ZMod 2 → ZMod 2) (a b : Src V C.size)
    (x : V → ZMod 2) :
    ∀ (k : ℕ) (hk : k < C.size),
      (snoc C op a b).gateVal x ⟨k, Nat.lt_succ_of_lt hk⟩ = C.gateVal x ⟨k, hk⟩ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rw [Acyclic.gateVal, Acyclic.gateVal]
    have hop : (snoc C op a b).op ⟨k, Nat.lt_succ_of_lt hk⟩ = C.op ⟨k, hk⟩ := dif_pos hk
    have h1 : (snoc C op a b).in₁ ⟨k, Nat.lt_succ_of_lt hk⟩ = C.in₁ ⟨k, hk⟩ := dif_pos hk
    have h2 : (snoc C op a b).in₂ ⟨k, Nat.lt_succ_of_lt hk⟩ = C.in₂ ⟨k, hk⟩ := dif_pos hk
    rw [hop, h1, h2]
    congr 2 <;> (funext j; exact ih j j.isLt _)

lemma snoc_gateVal_last (C : Acyclic V) (op : ZMod 2 → ZMod 2 → ZMod 2) (a b : Src V C.size)
    (x : V → ZMod 2) :
    (snoc C op a b).gateVal x ⟨C.size, Nat.lt_succ_self _⟩ = op (srcVal C x a) (srcVal C x b) := by
  have hlt : ¬ C.size < C.size := lt_irrefl _
  rw [Acyclic.gateVal]
  have hop : (snoc C op a b).op ⟨C.size, Nat.lt_succ_self _⟩ = op := dif_neg hlt
  have h1 : (snoc C op a b).in₁ ⟨C.size, Nat.lt_succ_self _⟩ =
      srcLift (fun j => ⟨j.val, j.isLt⟩) a := dif_neg hlt
  have h2 : (snoc C op a b).in₂ ⟨C.size, Nat.lt_succ_self _⟩ =
      srcLift (fun j => ⟨j.val, j.isLt⟩) b := dif_neg hlt
  rw [hop, h1, h2, srcLift_val, srcLift_val]
  unfold srcVal
  congr 2 <;> (funext j; exact snoc_gateVal_old C op a b x j.val j.isLt)

lemma snoc_srcVal_old (C : Acyclic V) (op : ZMod 2 → ZMod 2 → ZMod 2) (a b : Src V C.size)
    (x : V → ZMod 2) (c : Src V C.size) :
    srcVal (snoc C op a b) x
      (srcLift (fun j => (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (C.size + 1))) c) =
      srcVal C x c := by
  unfold srcVal
  rw [srcLift_val]
  congr 1
  funext j
  exact snoc_gateVal_old C op a b x j.val j.isLt

/-- `F` is the value of some source of `C`. -/
def Avail (C : Acyclic V) (F : (V → ZMod 2) → ZMod 2) : Prop :=
  ∃ c : Src V C.size, ∀ x, srcVal C x c = F x

lemma avail_out (C : Acyclic V) : Avail C (fun x => srcVal C x C.out) := ⟨C.out, fun _ => rfl⟩

lemma avail_append_left {C₁ : Acyclic V} (C₂ : Acyclic V) {F : (V → ZMod 2) → ZMod 2}
    (h : Avail C₁ F) : Avail (append C₁ C₂) F := by
  obtain ⟨c, hc⟩ := h
  exact ⟨_, fun x => (append_srcVal_left C₁ C₂ x c).trans (hc x)⟩

lemma avail_append_right (C₁ : Acyclic V) {C₂ : Acyclic V} {F : (V → ZMod 2) → ZMod 2}
    (h : Avail C₂ F) : Avail (append C₁ C₂) F := by
  obtain ⟨c, hc⟩ := h
  exact ⟨_, fun x => (append_srcVal_right C₁ C₂ x c).trans (hc x)⟩

/-- Add one gate computing `op (F₁ x) (F₂ x)` from two available values. -/
lemma exists_gate {C : Acyclic V} {F₁ F₂ : (V → ZMod 2) → ZMod 2} (h₁ : Avail C F₁)
    (h₂ : Avail C F₂) (op : ZMod 2 → ZMod 2 → ZMod 2) :
    ∃ C' : Acyclic V, C'.size = C.size + 1 ∧ (∀ F, Avail C F → Avail C' F) ∧
      Avail C' (fun x => op (F₁ x) (F₂ x)) ∧ ∀ x, C'.eval x = op (F₁ x) (F₂ x) := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  have hlast : ∀ x, (snoc C op a b).gateVal x ⟨C.size, Nat.lt_succ_self _⟩ =
      op (F₁ x) (F₂ x) := fun x => by rw [snoc_gateVal_last, ha, hb]
  refine ⟨snoc C op a b, rfl, ?_, ⟨.gate ⟨C.size, Nat.lt_succ_self _⟩, hlast⟩, ?_⟩
  · rintro F ⟨c, hc⟩
    exact ⟨_, fun x => (snoc_srcVal_old C op a b x c).trans (hc x)⟩
  · intro x
    show (snoc C op a b).gateVal x ⟨C.size, Nat.lt_succ_self _⟩ + 0 = _
    rw [add_zero, hlast]

/-- Three circuits and four more gates compute the majority of the three outputs. -/
lemma exists_maj (D₁ D₂ D₃ : Acyclic V) :
    ∃ C' : Acyclic V, C'.size = D₁.size + D₂.size + D₃.size + 4 ∧
      ∀ x, C'.eval x = maj (D₁.eval x) (D₂.eval x) (D₃.eval x) := by
  have h1 : Avail (append (append D₁ D₂) D₃) (fun x => srcVal D₁ x D₁.out) :=
    avail_append_left _ (avail_append_left _ (avail_out D₁))
  have h2 : Avail (append (append D₁ D₂) D₃) (fun x => srcVal D₂ x D₂.out) :=
    avail_append_left _ (avail_append_right _ (avail_out D₂))
  have h3 : Avail (append (append D₁ D₂) D₃) (fun x => srcVal D₃ x D₃.out) :=
    avail_append_right _ (avail_out D₃)
  obtain ⟨E₁, hs₁, hold₁, hA, -⟩ :=
    exists_gate h1 h2 (fun u v => (u + D₁.outNeg) + (v + D₂.outNeg))
  obtain ⟨E₂, hs₂, hold₂, hB, -⟩ :=
    exists_gate (hold₁ _ h1) (hold₁ _ h3) (fun u v => (u + D₁.outNeg) + (v + D₃.outNeg))
  obtain ⟨E₃, hs₃, hold₃, hC, -⟩ := exists_gate (hold₂ _ hA) hB (fun u v => u * v)
  obtain ⟨E₄, hs₄, -, -, hev⟩ :=
    exists_gate (hold₃ _ (hold₂ _ (hold₁ _ h1))) hC (fun u v => (u + D₁.outNeg) + v)
  refine ⟨E₄, ?_, fun x => ?_⟩
  · rw [hs₄, hs₃, hs₂, hs₁]
  · rw [hev]; rfl

/-- Hardwire the first block of inputs to `x₀`. -/
def hard0 {n : ℕ} (x₀ : Cube n) : Fin 2 × Fin n → ZMod 2 ⊕ Fin n :=
  fun ji => if ji.1 = 0 then Sum.inl (x₀ ji.2) else Sum.inr ji.2

/-- Hardwire the second block of inputs to `y₀`. -/
def hard1 {n : ℕ} (y₀ : Cube n) : Fin 2 × Fin n → ZMod 2 ⊕ Fin n :=
  fun ji => if ji.1 = 0 then Sum.inr ji.2 else Sum.inl (y₀ ji.2)

lemma hard0_eval {n : ℕ} (C : Acyclic (Fin 2 × Fin n)) (x₀ : Cube n) (b : ZMod 2) (y : Cube n) :
    (subst C (hard0 x₀) b).eval y =
      C.eval (fun ji => if ji.1 = 0 then x₀ ji.2 else y ji.2) + b := by
  rw [subst_eval]
  congr 2
  funext ji
  unfold hard0
  split_ifs <;> rfl

lemma hard1_eval {n : ℕ} (C : Acyclic (Fin 2 × Fin n)) (y₀ : Cube n) (b : ZMod 2) (x : Cube n) :
    (subst C (hard1 y₀) b).eval x =
      C.eval (fun ji => if ji.1 = 0 then x ji.2 else y₀ ji.2) + b := by
  rw [subst_eval]
  congr 2
  funext ji
  unfold hard1
  split_ifs <;> rfl

end RevisitXorThm2

open RevisitXorThm2 in
theorem solution {n s : ℕ} (f : Cube n → ZMod 2)
    (C : AffDisp4n.Acyclic (Fin 2 × Fin n)) (ε : ℝ) (hsize : C.size = s)
    (hcorr : ε ≤ corr
      (fun xy : Cube n × Cube n ↦
        C.eval (fun ji ↦ if ji.1 = 0 then xy.1 ji.2 else xy.2 ji.2))
      (fun xy ↦ f xy.1 + f xy.2)) :
    ∃ α : ℝ, 3 * ε - α ^ 3 = 2 * α ∧
      (∀ β : ℝ, 3 * ε - β ^ 3 = 2 * β → β = α) ∧
      ∃ C' : AffDisp4n.Circuit n, C'.size ≤ 3 * s + 5 ∧ α ≤ corr C'.eval f := by
  subst hsize
  obtain ⟨α, hα⟩ := exists_root ε
  refine ⟨α, hα, fun β hβ => root_unique hβ hα, ?_⟩
  -- `G x y = C(x, y)`, and `t x` is the correlation of `C(x, ·)` with `f`
  set G : Cube n → Cube n → ZMod 2 :=
    fun x y => C.eval (fun ji => if ji.1 = 0 then x ji.2 else y ji.2) with hG
  have hN : (0 : ℝ) < Fintype.card (Cube n) := by exact_mod_cast Fintype.card_pos
  have hε : ε ≤ (Fintype.card (Cube n) : ℝ)⁻¹ * ∑ x, sgn (f x) * corr (G x) f := by
    rw [← corr_two_copy]; exact hcorr
  by_cases hx : ∃ x₀, α ≤ |corr (G x₀) f|
  · -- some `C(x₀, ·)` or its complement already has correlation `≥ α`
    obtain ⟨x₀, hx₀⟩ := hx
    rcases le_abs.mp hx₀ with h | h
    · refine ⟨subst C (hard0 x₀) 0, by show C.size ≤ _; omega, ?_⟩
      have : (subst C (hard0 x₀) 0).eval = G x₀ := by
        funext y; rw [hard0_eval, add_zero]
      rw [this]; exact h
    · refine ⟨subst C (hard0 x₀) 1, by show C.size ≤ _; omega, ?_⟩
      have : (subst C (hard0 x₀) 1).eval = fun y => G x₀ y + 1 := by
        funext y; rw [hard0_eval]
      rw [this, corr_add_one_left]; exact h
  · -- otherwise the majority of three copies works for some `y₁, y₂, y₃`
    push Not at hx
    have hα0 : 0 ≤ α := (abs_nonneg _).trans (hx 0).le
    have hB : (Fintype.card (Cube n) : ℝ)⁻¹ * ∑ x, sgn (f x) * corr (G x) f ^ 3 ≤ α ^ 3 := by
      rw [inv_mul_le_iff₀ hN]
      calc ∑ x, sgn (f x) * corr (G x) f ^ 3 ≤ ∑ _x : Cube n, α ^ 3 := by
            refine Finset.sum_le_sum fun x _ => ?_
            calc sgn (f x) * corr (G x) f ^ 3 ≤ |sgn (f x) * corr (G x) f ^ 3| := le_abs_self _
              _ = |corr (G x) f| ^ 3 := by rw [abs_mul, abs_sgn, one_mul, abs_pow]
              _ ≤ α ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (hx x).le 3
        _ = (Fintype.card (Cube n) : ℝ) * α ^ 3 := by simp
    have hsplit : ∑ x, sgn (f x) * ((3 * corr (G x) f - corr (G x) f ^ 3) / 2) =
        (3 * ∑ x, sgn (f x) * corr (G x) f - ∑ x, sgn (f x) * corr (G x) f ^ 3) / 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun x _ => by ring
    have hmain : α ≤ (Fintype.card (Cube n) : ℝ)⁻¹ *
        ∑ x, sgn (f x) * ((3 * corr (G x) f - corr (G x) f ^ 3) / 2) := by
      rw [hsplit]
      have : (Fintype.card (Cube n) : ℝ)⁻¹ *
          ((3 * ∑ x, sgn (f x) * corr (G x) f - ∑ x, sgn (f x) * corr (G x) f ^ 3) / 2) =
          (3 * ((Fintype.card (Cube n) : ℝ)⁻¹ * ∑ x, sgn (f x) * corr (G x) f) -
            (Fintype.card (Cube n) : ℝ)⁻¹ * ∑ x, sgn (f x) * corr (G x) f ^ 3) / 2 := by ring
      rw [this]
      linarith
    have hsum : ∑ _y : Cube n × Cube n × Cube n, α ≤ ∑ y : Cube n × Cube n × Cube n,
        corr (fun x => maj (G x y.1 + f y.1) (G x y.2.1 + f y.2.1) (G x y.2.2 + f y.2.2)) f := by
      rw [sum_corr_maj]
      have hN3 : (0 : ℝ) ≤ (Fintype.card (Cube n) : ℝ) ^ 3 := by positivity
      have : ∑ _y : Cube n × Cube n × Cube n, α = (Fintype.card (Cube n) : ℝ) ^ 3 * α := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
          Fintype.card_prod]
        push_cast; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hmain hN3
    obtain ⟨y, -, hy⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
    obtain ⟨C', hC's, hC'e⟩ := exists_maj (subst C (hard1 y.1) (f y.1))
      (subst C (hard1 y.2.1) (f y.2.1)) (subst C (hard1 y.2.2) (f y.2.2))
    refine ⟨C', ?_, ?_⟩
    · rw [hC's]; show C.size + C.size + C.size + 4 ≤ _; omega
    · have : C'.eval =
          fun x => maj (G x y.1 + f y.1) (G x y.2.1 + f y.2.1) (G x y.2.2 + f y.2.2) := by
        funext x; rw [hC'e, hard1_eval, hard1_eval, hard1_eval]
      rw [this]; exact hy
