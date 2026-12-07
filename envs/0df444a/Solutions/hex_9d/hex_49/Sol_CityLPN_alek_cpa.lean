-- Prove2me | solution 1 for CityLPN.alek_cpa
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:39:23.577052+00:00
-- url     : https://prove2.me/submissions/5d1066d5-aff2-4d48-bee8-54be9d03ff05

import Mathlib
import Definitions.hex_db.hex_ed.Def_CityLPN

namespace CityLPNAux
open CityLPN

theorem prob_def {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold prob; congr!

theorem prob_eq_sum {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = (∑ ω, if E ω then (1 : ℝ) else 0) / (Fintype.card Ω : ℝ) := by
  rw [prob_def, Finset.sum_boole]

theorem prob_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : 0 ≤ prob E := by
  classical
  rw [prob_def]; positivity

theorem prob_le_one {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : prob E ≤ 1 := by
  classical
  rw [prob_def]
  apply div_le_one_of_le₀ _ (by positivity)
  exact_mod_cast Finset.card_le_univ _

theorem prob_congr {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ ω, E ω ↔ F ω) :
    prob E = prob F := by
  have : E = F := funext fun ω => propext (h ω)
  rw [this]

theorem prob_mono {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    prob E ≤ prob F := by
  classical
  rw [prob_def, prob_def]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (fun ω hω => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢; exact h ω hω)

theorem prob_or_le {Ω : Type*} [Fintype Ω] {E F G : Ω → Prop} (h : ∀ ω, E ω → F ω ∨ G ω) :
    prob E ≤ prob F + prob G := by
  classical
  rw [prob_def, prob_def, prob_def, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 : (Finset.univ.filter E).card ≤ (Finset.univ.filter F ∪ Finset.univ.filter G).card :=
    Finset.card_le_card (fun ω hω => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hω ⊢
      exact h ω hω)
  exact_mod_cast h1.trans (Finset.card_union_le _ _)

theorem prob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (E : Ω' → Prop) :
    prob (fun ω => E (e ω)) = prob E := by
  classical
  rw [prob_def, prob_def, Fintype.card_congr e]
  congr 2
  exact Finset.card_equiv e (by simp)

theorem prob_of_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') {E : Ω → Prop}
    {E' : Ω' → Prop} (h : ∀ ω, E ω ↔ E' (e ω)) : prob E = prob E' :=
  (prob_congr h).trans (prob_equiv e E')

theorem prob_and_indep {α β : Type*} [Fintype α] [Fintype β] (E : α → Prop) (F : β → Prop) :
    prob (fun w : α × β => E w.1 ∧ F w.2) = prob E * prob F := by
  classical
  rw [prob_def, prob_def, prob_def]
  have : (Finset.univ.filter fun w : α × β => E w.1 ∧ F w.2) =
      (Finset.univ.filter E) ×ˢ (Finset.univ.filter F) := by
    ext ⟨a, b⟩; simp
  rw [this, Finset.card_product, Fintype.card_prod]
  push_cast
  rw [div_mul_div_comm]

theorem prob_true {Ω : Type*} [Fintype Ω] [Nonempty Ω] : prob (fun _ : Ω => True) = 1 := by
  classical
  rw [prob_def]
  simp

theorem prob_fst {α β : Type*} [Fintype α] [Fintype β] [Nonempty β] (E : α → Prop) :
    prob (fun w : α × β => E w.1) = prob E := by
  have := prob_and_indep E (fun _ : β => True)
  rw [prob_true, mul_one] at this
  rw [← this]; exact prob_congr (by simp)

theorem prob_snd {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] (F : β → Prop) :
    prob (fun w : α × β => F w.2) = prob F := by
  have := prob_and_indep (fun _ : α => True) F
  rw [prob_true, one_mul] at this
  rw [← this]; exact prob_congr (by simp)

theorem prob_snd_le {α β : Type*} [Fintype α] [Fintype β] (F : β → Prop) :
    prob (fun w : α × β => F w.2) ≤ prob F := by
  have := prob_and_indep (fun _ : α => True) F
  have h2 : prob (fun w : α × β => F w.2) = prob (fun _ : α => True) * prob F := by
    rw [← this]; exact prob_congr (by simp)
  rw [h2]
  exact mul_le_of_le_one_left (prob_nonneg _) (prob_le_one _)

/-- If every slice has probability at most `p`, so does the whole event. -/
theorem prob_prod_le {α β : Type*} [Fintype α] [Fintype β] (E : α × β → Prop) (p : ℝ)
    (hp : 0 ≤ p) (h : ∀ a, prob (fun b => E (a, b)) ≤ p) : prob E ≤ p := by
  classical
  rw [prob_eq_sum, Fintype.sum_prod_type, Fintype.card_prod]
  push_cast
  rcases Nat.eq_zero_or_pos (Fintype.card β) with hβ | hβ
  · simp [hβ, hp]
  rcases Nat.eq_zero_or_pos (Fintype.card α) with hα | hα
  · simp [hα, hp]
  have hβ' : (0 : ℝ) < Fintype.card β := by exact_mod_cast hβ
  have hα' : (0 : ℝ) < Fintype.card α := by exact_mod_cast hα
  rw [div_le_iff₀ (by positivity)]
  have h' : ∀ a, (∑ b, if E (a, b) then (1 : ℝ) else 0) ≤ p * Fintype.card β := by
    intro a
    have := h a
    rw [prob_eq_sum, div_le_iff₀ hβ'] at this
    exact this
  calc (∑ a, ∑ b, if E (a, b) then (1 : ℝ) else 0) ≤ ∑ _a : α, p * Fintype.card β :=
        Finset.sum_le_sum (fun a _ => h' a)
    _ = p * (Fintype.card α * Fintype.card β) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-! ### Characters of `ZMod 2` -/

theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

theorem zmod2_ne_zero (x : ZMod 2) : x ≠ 0 ↔ x = 1 := by revert x; decide

theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by revert x; decide

theorem zmod2_neg (x : ZMod 2) : -x = x := by revert x; decide

theorem zmod2_sub (x y : ZMod 2) : x - y = x + y := by revert x y; decide

noncomputable def chi (x : ZMod 2) : ℝ := if x = 1 then -1 else 1

theorem chi_add (x y : ZMod 2) : chi (x + y) = chi x * chi y := by
  have h2 : ((1 : ZMod 2) + 1 = 1) = False := by simp
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;>
    simp [chi, h2]

theorem chi_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    chi (∑ i ∈ s, f i) = ∏ i ∈ s, chi (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chi]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, chi_add, ih]

theorem ind_eq_chi (x : ZMod 2) : (if x = 1 then (1 : ℝ) else 0) = (1 - chi x) / 2 := by
  unfold chi; split_ifs <;> norm_num

/-- The bias `E[(-1)^X]` of a bit. -/
noncomputable def bias {Ω : Type*} [Fintype Ω] (X : Ω → ZMod 2) : ℝ :=
  (∑ ω, chi (X ω)) / (Fintype.card Ω : ℝ)

theorem prob_eq_bias {Ω : Type*} [Fintype Ω] [Nonempty Ω] (X : Ω → ZMod 2) :
    prob (fun ω => X ω = 1) = (1 - bias X) / 2 := by
  classical
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [prob_eq_sum, bias]
  simp_rw [ind_eq_chi]
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  field_simp

theorem bias_eq {Ω : Type*} [Fintype Ω] [Nonempty Ω] (X : Ω → ZMod 2) :
    bias X = 1 - 2 * prob (fun ω => X ω = 1) := by
  rw [prob_eq_bias]; ring

theorem bias_pi {ι : Type*} [Fintype ι] [DecidableEq ι] (Ω : ι → Type*) [∀ i, Fintype (Ω i)]
    (X : ∀ i, Ω i → ZMod 2) :
    bias (fun ω : ∀ i, Ω i => ∑ i, X i (ω i)) = ∏ i, bias (X i) := by
  unfold bias
  have hχ : ∀ ω : ∀ i, Ω i, chi (∑ i, X i (ω i)) = ∏ i, chi (X i (ω i)) :=
    fun ω => chi_sum _ _
  simp_rw [hχ]
  rw [Finset.prod_div_distrib, Fintype.card_pi, Nat.cast_prod, Finset.prod_univ_sum,
    Fintype.piFinset_univ]

theorem bias_prod_add {α β : Type*} [Fintype α] [Fintype β] (X : α → ZMod 2) (Y : β → ZMod 2) :
    bias (fun w : α × β => X w.1 + Y w.2) = bias X * bias Y := by
  unfold bias
  simp_rw [chi_add]
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, div_mul_div_comm,
    Finset.sum_mul_sum]

theorem bias_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (X : Ω' → ZMod 2) :
    bias (fun ω => X (e ω)) = bias X := by
  unfold bias
  rw [Fintype.card_congr e, Equiv.sum_comp e (fun ω' => chi (X ω'))]

theorem bias_of_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') {X : Ω → ZMod 2}
    {X' : Ω' → ZMod 2} (h : ∀ ω, X ω = X' (e ω)) : bias X = bias X' := by
  have : X = fun ω => X' (e ω) := funext h
  rw [this, bias_equiv]

theorem bias_snd {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] (Y : β → ZMod 2) :
    bias (fun w : α × β => Y w.2) = bias Y := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold bias
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_div_mul_left _ _ hc]

/-! ### Noise -/

theorem bias_bit (N : Noise) : bias N.bit = 1 - 2 * N.rate := by
  rw [bias_eq]; rfl

theorem bias_bit_mul (N : Noise) :
    bias (fun c : N.NC × N.NC => N.bit c.1 * N.bit c.2) = 1 - 2 * N.rate ^ 2 := by
  rw [bias_eq]
  have : prob (fun c : N.NC × N.NC => N.bit c.1 * N.bit c.2 = 1) = N.rate * N.rate := by
    unfold Noise.rate
    rw [← prob_and_indep]
    apply prob_congr
    intro c
    generalize N.bit c.1 = x
    generalize N.bit c.2 = y
    revert x y; decide
  rw [this]; ring

end CityLPNAux

namespace CityLPNAux
open CityLPN Matrix

theorem zmod2_add_cancel (x y : ZMod 2) : x + y + y = x := by revert x y; decide

/-- `(Option J → X) ≃ (J → X) × X`. -/
def optFun (X J : Type) : (Option J → X) ≃ (J → X) × X where
  toFun f := (fun j => f (some j), f none)
  invFun p := fun o => Option.elim o p.2 p.1
  left_inv f := by funext o; cases o <;> rfl
  right_inv _ := rfl

/-- A matrix with rows `Option J` and columns `I`, read as `[A | b]ᵀ`. -/
def optMat (I J : Type) : Matrix (Option J) I (ZMod 2) ≃ Matrix I J (ZMod 2) × (I → ZMod 2) where
  toFun M := (fun i j => M (some j) i, fun i => M none i)
  invFun p := fun o i => Option.elim o (p.2 i) (fun j => p.1 i j)
  left_inv M := by funext o i; cases o <;> rfl
  right_inv _ := rfl

section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Real world of `alekRed1`. -/
noncomputable def P1 (N : Noise) (A : CPAAdv I J) (μ : ZMod 2) : ℝ :=
  prob (fun w : (A.Ω × EC N I J) × Matrix I J (ZMod 2) × (J → N.NC) × (I → N.NC) =>
    A.run w.1.1 (w.2.1, w.2.1 *ᵥ N.vec w.2.2.1 + N.vec w.2.2.2)
      (alekEnc N (w.2.1, w.2.1 *ᵥ N.vec w.2.2.1 + N.vec w.2.2.2) μ w.1.2) = true)

/-- Hybrid: uniform public key, honest ciphertext. -/
noncomputable def H1 (N : Noise) (A : CPAAdv I J) (μ : ZMod 2) : ℝ :=
  prob (fun w : (A.Ω × EC N I J) × Matrix I J (ZMod 2) × (I → ZMod 2) =>
    A.run w.1.1 (w.2.1, w.2.2) (alekEnc N (w.2.1, w.2.2) μ w.1.2) = true)

/-- Real world of `alekRed2`. -/
noncomputable def P2 (N : Noise) (A : CPAAdv I J) (μ : ZMod 2) : ℝ :=
  prob (fun w : A.Ω × Matrix (Option J) I (ZMod 2) × (I → N.NC) × (Option J → N.NC) =>
    A.run w.1 (fun i j => w.2.1 (some j) i, fun i => w.2.1 none i)
      (fun j => (w.2.1 *ᵥ N.vec w.2.2.1 + N.vec w.2.2.2) (some j),
        (w.2.1 *ᵥ N.vec w.2.2.1 + N.vec w.2.2.2) none + μ) = true)

/-- Uniform world of `alekRed2`. -/
noncomputable def U2 (A : CPAAdv I J) (μ : ZMod 2) : ℝ :=
  prob (fun w : A.Ω × Matrix (Option J) I (ZMod 2) × (Option J → ZMod 2) =>
    A.run w.1 (fun i j => w.2.1 (some j) i, fun i => w.2.1 none i)
      (fun j => w.2.2 (some j), w.2.2 none + μ) = true)

theorem advNF_red1 (N : Noise) (A : CPAAdv I J) (μ : ZMod 2) :
    advNF N (alekRed1 N A μ) = |P1 N A μ - H1 N A μ| := rfl

theorem advNF_red2 (N : Noise) (A : CPAAdv I J) (μ : ZMod 2) :
    advNF N (alekRed2 A μ) = |P2 N A μ - U2 A μ| := rfl

def e1 (W K E : Type) : ((W × E) × K) ≃ (W × K × E) where
  toFun w := (w.1.1, w.2, w.1.2)
  invFun p := ((p.1, p.2.2), p.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem P1_eq (N : Noise) (A : CPAAdv I J) (μ : ZMod 2) : P1 N A μ = cpaReal N A μ :=
  prob_of_equiv (e1 A.Ω (KC N I J) (EC N I J)) (fun _ => Iff.rfl)

def e2 (W C I J : Type) :
    (W × Matrix (Option J) I (ZMod 2) × (I → C) × (Option J → C)) ≃
      ((W × ((I → C) × (J → C) × C)) × Matrix I J (ZMod 2) × (I → ZMod 2)) where
  toFun w := ((w.1, (w.2.2.1, (optFun C J w.2.2.2).1, (optFun C J w.2.2.2).2)), optMat I J w.2.1)
  invFun p := (p.1.1, (optMat I J).symm p.2, p.1.2.1, (optFun C J).symm (p.1.2.2.1, p.1.2.2.2))
  left_inv w := by
    obtain ⟨ω, M, cr, ce⟩ := w
    simp
  right_inv p := by
    obtain ⟨⟨ω, cr, c1, c2⟩, Ab⟩ := p
    simp

theorem P2_eq (N : Noise) (A : CPAAdv I J) (μ : ZMod 2) : P2 N A μ = H1 N A μ := by
  refine prob_of_equiv (e2 A.Ω N.NC I J) ?_
  rintro ⟨ω, M, cr, ce⟩
  simp only [e2, optMat, optFun, Equiv.coe_fn_mk]
  have hct : ((fun j => (M *ᵥ N.vec cr + N.vec ce) (some j),
        (M *ᵥ N.vec cr + N.vec ce) none + μ) : CT J) =
      alekEnc N ((fun i j => M (some j) i, fun i => M none i) : PK I J) μ
        (cr, fun j => ce (some j), ce none) := by
    unfold alekEnc
    refine Prod.ext ?_ ?_
    · funext j
      simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Noise.vec, mul_comm]
    · simp [Matrix.mulVec, dotProduct, Noise.vec, mul_comm]
  rw [hct]
  exact Iff.rfl

def e3 (W I J : Type) (μ : ZMod 2) :
    (W × Matrix (Option J) I (ZMod 2) × (Option J → ZMod 2)) ≃
      (W × (Matrix I J (ZMod 2) × (I → ZMod 2)) × ((J → ZMod 2) × ZMod 2)) where
  toFun w := (w.1, optMat I J w.2.1, ((optFun (ZMod 2) J w.2.2).1, (optFun (ZMod 2) J w.2.2).2 + μ))
  invFun p := (p.1, (optMat I J).symm p.2.1, (optFun (ZMod 2) J).symm (p.2.2.1, p.2.2.2 + μ))
  left_inv w := by
    obtain ⟨ω, M, y⟩ := w
    simp [zmod2_add_cancel]
  right_inv p := by
    obtain ⟨ω, Ab, c1, c2⟩ := p
    simp [zmod2_add_cancel]

theorem U2_eq (A : CPAAdv I J) (μ : ZMod 2) : U2 A μ = cpaRand A :=
  prob_of_equiv (e3 A.Ω I J μ) (fun _ => Iff.rfl)

theorem alek_ror' (N : Noise) (A : CPAAdv I J) (μ : ZMod 2) :
    advROR N A μ ≤ advNF N (alekRed1 N A μ) + advNF N (alekRed2 A μ) := by
  rw [advNF_red1, advNF_red2, P1_eq, P2_eq, U2_eq]
  exact abs_sub_le _ _ _

end

end CityLPNAux

open CityLPN CityLPNAux in
theorem solution (N : Noise) {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (A : CPAAdv I J) :
    advCPA N A ≤ advNF N (alekRed1 N A 0) + advNF N (alekRed2 A 0) +
      (advNF N (alekRed1 N A 1) + advNF N (alekRed2 A 1)) := by
  have h0 := alek_ror' N A 0
  have h1 := alek_ror' N A 1
  have h : advCPA N A ≤ advROR N A 0 + advROR N A 1 := by
    unfold advCPA advROR
    rw [abs_sub_comm (cpaReal N A 1) (cpaRand A)]
    exact abs_sub_le _ _ _
  linarith
