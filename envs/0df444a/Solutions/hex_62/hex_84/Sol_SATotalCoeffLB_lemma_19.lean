-- Prove2me | solution 1 for SATotalCoeffLB.lemma_19
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:19:01.216183+00:00
-- url     : https://prove2.me/submissions/11bc0a03-8eb8-4bdb-b0cf-a22c69077267

import Mathlib
import Definitions.hex_8c.hex_55.Def_SATotalCoeffLB_coeffNorm
import Definitions.hex_b6.hex_d8.Def_SATotalCoeffLB_DependsOnAtMost
import Definitions.hex_50.hex_4f.Def_SATotalCoeffLB_andCheck
import Definitions.hex_0f.hex_0d.Def_SATotalCoeffLB_parityCheckH
import Theorems.hex_0a.hex_30.Thm_SATotalCoeffLB_lemma_17
import Theorems.hex_91.hex_b2.Thm_SATotalCoeffLB_lemma_16

namespace SATotalCoeffLB
namespace L19B

noncomputable def chi (a : ZMod 2) : ℝ := (-1 : ℝ) ^ a.val

lemma chi_zero : chi 0 = 1 := by simp [chi]
lemma chi_one : chi 1 = -1 := by simp [chi, ZMod.val_one]
lemma chi_add (a b : ZMod 2) : chi (a + b) = chi a * chi b := by
  simp only [chi, ZMod.val_add, ← pow_add]
  rw [neg_one_pow_eq_pow_mod_two (n := (a.val + b.val) % 2), Nat.mod_mod,
    ← neg_one_pow_eq_pow_mod_two]
lemma chi_mul_self (a : ZMod 2) : chi a * chi a = 1 := by
  simp only [chi, ← pow_add]; exact Even.neg_one_pow ⟨_, rfl⟩
lemma chi_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    chi (∑ i ∈ s, f i) = ∏ i ∈ s, chi (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chi_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, chi_add, ih]
lemma chi_add_one (a : ZMod 2) : chi (a + 1) = - chi a := by
  rw [chi_add, chi_one]; ring
lemma sum_chi : ∑ x : ZMod 2, chi x = 0 := by
  have : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [this]; simp [chi_zero, chi_one]
lemma var_eq_chi {V : Type*} (v : V) (x : V → ZMod 2) : var v x = chi (x v) := rfl

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl

/-- orthogonality of characters -/
lemma sum_chi_dot {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ZMod 2) :
    ∑ tb : ι → ZMod 2, chi (w ⬝ᵥ tb) = if w = 0 then (2 : ℝ) ^ Fintype.card ι else 0 := by
  classical
  have : ∀ tb : ι → ZMod 2, chi (w ⬝ᵥ tb) = ∏ i, chi (w i * tb i) := by
    intro tb; simp [dotProduct, chi_sum]
  simp_rw [this]
  rw [← Fintype.prod_sum (fun i b => chi (w i * b))]
  have h1 : ∀ i, ∑ b : ZMod 2, chi (w i * b) = if w i = 0 then 2 else 0 := by
    intro i
    rcases zmod2_cases (w i) with h | h <;> simp [h, chi_zero, sum_chi]
  simp_rw [h1]
  split_ifs with hw
  · subst hw; simp
  · obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra hc; push Not at hc; exact hw (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma monomial_eq {V : Type*} (S : Finset V) (x : V → ZMod 2) :
    monomial S x = ∏ v ∈ S, chi (x v) := rfl

/-- Fourier expansion. -/
lemma sum_monomial_mul {V : Type*} [Fintype V] [DecidableEq V] (x y : V → ZMod 2) :
    ∑ S : Finset V, monomial S y * monomial S x = if y = x then (2 : ℝ) ^ Fintype.card V else 0 := by
  have h1 : ∀ S : Finset V, monomial S y * monomial S x = ∏ v ∈ S, (chi (y v) * chi (x v)) := by
    intro S; simp [monomial_eq, Finset.prod_mul_distrib]
  simp_rw [h1]
  rw [← Finset.powerset_univ, ← Finset.prod_one_add]
  have h2 : ∀ v, 1 + chi (y v) * chi (x v) = if y v = x v then 2 else 0 := by
    intro v
    rcases zmod2_cases (y v) with h | h <;> rcases zmod2_cases (x v) with h' | h' <;>
      simp [h, h', chi_zero, chi_one] <;> norm_num
  simp_rw [h2]
  split_ifs with hxy
  · subst hxy; simp
  · obtain ⟨v, hv⟩ : ∃ v, y v ≠ x v := by
      by_contra hc; push Not at hc; exact hxy (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])

lemma expansion {V : Type*} [Fintype V] [DecidableEq V] (f : CubeFn V) :
    f = ∑ S : Finset V, coeff f S • monomial S := by
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coeff, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ y, ∑ S : Finset V, ((2:ℝ) ^ Fintype.card V)⁻¹ * (f y * monomial S y) * monomial S x
      = ((2:ℝ) ^ Fintype.card V)⁻¹ * f y * (if y = x then (2 : ℝ) ^ Fintype.card V else 0) := by
    intro y; rw [← sum_monomial_mul, Finset.mul_sum]; congr 1; funext S; ring
  simp_rw [this]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  field_simp

/-- flipping a coordinate -/
lemma coeff_eq_zero_of_junta {V : Type*} [Fintype V] [DecidableEq V] (f : CubeFn V)
    (S : Finset V) (hS : ∀ x y : V → ZMod 2, (∀ v ∈ S, x v = y v) → f x = f y)
    (U : Finset V) (hU : ¬ U ⊆ S) : coeff f U = 0 := by
  obtain ⟨v, hvU, hvS⟩ := Finset.not_subset.1 hU
  let fl : (V → ZMod 2) → (V → ZMod 2) := fun x => Function.update x v (x v + 1)
  have hinv : Function.Involutive fl := by
    intro x; funext w; by_cases hw : w = v
    · subst hw; simp [fl]; ring_nf; rw [show (2 : ZMod 2) = 0 from rfl]; simp
    · simp [fl, hw]
  have hf : ∀ x, f (fl x) = f x := by
    intro x; apply hS; intro w hw
    have : w ≠ v := fun h => hvS (h ▸ hw)
    simp [fl, this]
  have hm : ∀ x, monomial U (fl x) = - monomial U x := by
    intro x
    simp only [monomial_eq]
    rw [← Finset.mul_prod_erase U _ hvU, ← Finset.mul_prod_erase U _ hvU]
    have : ∏ w ∈ U.erase v, chi (fl x w) = ∏ w ∈ U.erase v, chi (x w) := by
      apply Finset.prod_congr rfl; intro w hw
      simp [fl, Finset.ne_of_mem_erase hw]
    rw [this]; simp [fl, chi_add_one]
  have hsum : ∑ x, f x * monomial U x = - ∑ x, f x * monomial U x := by
    have h1 := (Equiv.sum_comp (hinv.toPerm _) (fun x => f x * monomial U x)).symm
    simp only [Function.Involutive.coe_toPerm, hf, hm] at h1
    simp only [mul_neg, Finset.sum_neg_distrib] at h1; exact h1
  have : ∑ x, f x * monomial U x = 0 := by linarith
  simp [coeff, this]


lemma ite_chi (a c : ZMod 2) (r : ℝ) (hr : r = chi c) : (if a = 1 then r else 1) = chi (a * c) := by
  rcases zmod2_cases a with h | h <;> simp [h, hr, chi_zero]

lemma zmod2_neg (u : ZMod 2) : -u = u := by
  rcases zmod2_cases u with h | h <;> subst h <;> rfl

lemma fun_add_eq_zero_iff {ι : Type*} (u v : ι → ZMod 2) : v + u = 0 ↔ u = v := by
  constructor
  · intro h; funext i; have := congrFun h i; simp at this
    rcases zmod2_cases (u i) with h1 | h1 <;> rcases zmod2_cases (v i) with h2 | h2 <;>
      simp_all
  · rintro rfl; funext i; simp; rcases zmod2_cases (u i) with h1 | h1 <;> simp [h1]; rfl

lemma add_self_fun {ι : Type*} (u : ι → ZMod 2) : u + u = 0 := (fun_add_eq_zero_iff u u).2 rfl

section VarLayer
variable {n t : ℕ}

def join (xy : Fin n ⊕ Pair n → ZMod 2) (tb : Fin t → ZMod 2) : Var n t → ZMod 2 :=
  Sum.elim (fun i => xy (Sum.inl i)) (Sum.elim (fun e => xy (Sum.inr e)) tb)

def αU (U : Finset (Var n t)) : Fin n → ZMod 2 := fun i => if (Sum.inl i : Var n t) ∈ U then 1 else 0
def bU (U : Finset (Var n t)) : QForm n := fun e => if (Sum.inr (Sum.inl e) : Var n t) ∈ U then 1 else 0
def vU (U : Finset (Var n t)) : Fin t → ZMod 2 := fun l => if (Sum.inr (Sum.inr l) : Var n t) ∈ U then 1 else 0

lemma monoXY_chi (α : Fin n → ZMod 2) (b : QForm n) (xy : Fin n ⊕ Pair n → ZMod 2) :
    monoXY α b xy = chi (∑ i, α i * xy (Sum.inl i) + ∑ e, b e * xy (Sum.inr e)) := by
  rw [chi_add, chi_sum, chi_sum, monoXY]
  congr 1
  · exact Finset.prod_congr rfl (fun i _ => ite_chi _ _ _ rfl)
  · exact Finset.prod_congr rfl (fun e _ => ite_chi _ _ _ rfl)

lemma monoXY_mul (α α' : Fin n → ZMod 2) (b b' : QForm n) :
    monoXY α b * monoXY α' b' = monoXY (α + α') (b + b') := by
  funext xy
  simp only [Pi.mul_apply, monoXY_chi, ← chi_add]
  congr 1
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring

lemma monomial_join (U : Finset (Var n t)) (xy : Fin n ⊕ Pair n → ZMod 2) (tb : Fin t → ZMod 2) :
    monomial U (join xy tb) = monoXY (αU U) (bU U) xy * chi (vU U ⬝ᵥ tb) := by
  classical
  have h1 : monomial U (join xy tb) =
      ∏ v : Var n t, chi ((if v ∈ U then 1 else 0) * join xy tb v) := by
    rw [monomial_eq, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v => v ∈ U)]
    have : ∏ v ∈ Finset.univ.filter (fun v => ¬ v ∈ U), chi ((if v ∈ U then 1 else 0) * join xy tb v) = 1 := by
      apply Finset.prod_eq_one; intro v hv; simp at hv; simp [hv, chi_zero]
    rw [this, mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter]
    apply Finset.prod_congr rfl; intro v hv; simp [hv]
  rw [h1, ← chi_sum, monoXY_chi, ← chi_add]
  congr 1
  simp only [Fintype.sum_sum_type, join, Sum.elim_inl, Sum.elim_inr, αU, bU, vU, dotProduct]
  ring

lemma var_join_Y (e : Pair n) (xy) (tb : Fin t → ZMod 2) :
    var (Sum.inr (Sum.inl e) : Var n t) (join xy tb) = var (Sum.inr e : Fin n ⊕ Pair n) xy := rfl
lemma var_join_X (i : Fin n) (xy) (tb : Fin t → ZMod 2) :
    var (Sum.inl i : Var n t) (join xy tb) = var (Sum.inl i : Fin n ⊕ Pair n) xy := rfl
lemma var_join_T (l : Fin t) (xy : Fin n ⊕ Pair n → ZMod 2) (tb : Fin t → ZMod 2) :
    var (Sum.inr (Sum.inr l) : Var n t) (join xy tb) = chi (tb l) := rfl

lemma monoXY_single (e : Pair n) (xy : Fin n ⊕ Pair n → ZMod 2) :
    monoXY 0 (Pi.single e 1) xy = var (Sum.inr e : Fin n ⊕ Pair n) xy := by
  classical
  rw [monoXY_chi, var_eq_chi]; congr 1
  simp [Pi.single_apply]

lemma andCheck_join (e : Pair n) (xy) (tb : Fin t → ZMod 2) :
    andCheck t e (join xy tb) = (monoXY 0 (Pi.single e 1) xy * Ae e xy) / 2 := by
  rw [monoXY_single, andCheck, Ae, var_join_Y]
  simp only [omegaAND, var_join_X]
  have := chi_mul_self (xy (Sum.inr e))
  simp only [var_eq_chi] at *
  congr 1
  linear_combination -this

/-- T-character transform -/
noncomputable def Th (u : Fin t → ZMod 2) : CubeFn (Var n t) →ₗ[ℝ] CubeFn (Fin n ⊕ Pair n) where
  toFun f xy := ((2 : ℝ) ^ t)⁻¹ * ∑ tb, f (join xy tb) * chi (u ⬝ᵥ tb)
  map_add' f g := by funext xy; simp [add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' c f := by funext xy; simp [Finset.mul_sum, mul_assoc, mul_left_comm]

lemma Th_apply (u : Fin t → ZMod 2) (f : CubeFn (Var n t)) (xy) :
    Th u f xy = ((2 : ℝ) ^ t)⁻¹ * ∑ tb, f (join xy tb) * chi (u ⬝ᵥ tb) := rfl

lemma Th_sep (u v : Fin t → ZMod 2) (f : CubeFn (Var n t)) (g : CubeFn (Fin n ⊕ Pair n))
    (hf : ∀ xy tb, f (join xy tb) = g xy * chi (v ⬝ᵥ tb)) :
    Th u f = if u = v then g else 0 := by
  funext xy
  rw [Th_apply]
  have : ∀ tb, f (join xy tb) * chi (u ⬝ᵥ tb) = g xy * chi ((v + u) ⬝ᵥ tb) := by
    intro tb; rw [hf, add_dotProduct, chi_add]; ring
  simp_rw [this, ← Finset.mul_sum, sum_chi_dot, fun_add_eq_zero_iff]
  split_ifs with h <;> simp [Fintype.card_fin]
  field_simp

end VarLayer


section Signs
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma signProd_add (s : ι → ℝ) (hs : ∀ e, s e = 1 ∨ s e = -1) (z z' : ι → ZMod 2) :
    signProd s (z + z') = signProd s z * signProd s z' := by
  unfold signProd; rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro e _
  simp only [Pi.add_apply]
  have h11 : (1 + 1 : ZMod 2) = 0 := rfl
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have hss : s e * s e = 1 := by rcases hs e with h | h <;> simp [h]
  rcases zmod2_cases (z e) with h | h <;> rcases zmod2_cases (z' e) with h' | h' <;>
    simp [h, h', h11, h01, hss]

lemma signProd_mul_self (s : ι → ℝ) (hs : ∀ e, s e = 1 ∨ s e = -1) (z : ι → ZMod 2) :
    signProd s z * signProd s z = 1 := by
  rw [← signProd_add s hs, add_self_fun]; simp [signProd]

lemma abs_signProd (s : ι → ℝ) (hs : ∀ e, s e = 1 ∨ s e = -1) (z : ι → ZMod 2) :
    |signProd s z| = 1 := by
  unfold signProd; rw [Finset.abs_prod]; apply Finset.prod_eq_one; intro e _
  split_ifs <;> rcases hs e with h | h <;> simp [h]

lemma signProd_single (s : ι → ℝ) (e : ι) : signProd s (Pi.single e 1) = s e := by
  unfold signProd
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e)]
  rw [Finset.prod_eq_one]; · simp
  intro x hx; simp [Pi.single_apply, Finset.ne_of_mem_erase hx]

noncomputable def sbit (s : ι → ℝ) : ι → ZMod 2 := fun e => if s e = 1 then 0 else 1

lemma signProd_eq_chi (s : ι → ℝ) (hs : ∀ e, s e = 1 ∨ s e = -1) (z : ι → ZMod 2) :
    signProd s z = chi (z ⬝ᵥ sbit s) := by
  unfold signProd; rw [dotProduct, chi_sum]
  apply Finset.prod_congr rfl; intro e _
  apply ite_chi; unfold sbit; rcases hs e with h | h <;> simp [h, chi_zero, chi_one, show (-1:ℝ) ≠ 1 by norm_num]

end Signs

section Forms
variable {n : ℕ}

lemma formOf_add (E : Finset (Pair n)) (z z' : E → ZMod 2) :
    formOf E (z + z') = formOf E z + formOf E z' := by
  funext e; by_cases h : e ∈ E <;> simp [formOf, h]

lemma formOf_single (E : Finset (Pair n)) (e : E) :
    formOf E (Pi.single e 1) = Pi.single (e : Pair n) 1 := by
  classical
  funext e'; unfold formOf
  split_ifs with h
  · by_cases he : e' = e
    · subst he; simp
    · have : (⟨e', h⟩ : E) ≠ e := fun h' => he (by rw [← h'])
      simp [Pi.single_apply, this, he]
  · have : e' ≠ (e : Pair n) := fun h' => h (h' ▸ e.2)
    simp [Pi.single_apply, this]

lemma eval_add (b b' : QForm n) (xb : Fin n → ZMod 2) :
    (b + b').eval xb = b.eval xb + b'.eval xb := by
  simp [QForm.eval, add_mul, Finset.sum_add_distrib]

end Forms

section Functional
variable {n t : ℕ} {E : Finset (Pair n)}

noncomputable def cardC (H : Matrix (Fin t) E (ZMod 2)) : ℝ :=
  ((Finset.univ.filter fun z : E → ZMod 2 => H.mulVec z = 0).card : ℝ)

noncomputable def Lt (L0 : CubeFn (Fin n ⊕ Pair n) →ₗ[ℝ] ℝ) (H : Matrix (Fin t) E (ZMod 2))
    (s : E → ℝ) : CubeFn (Var n t) →ₗ[ℝ] ℝ :=
  (cardC H)⁻¹ • ∑ z : E → ZMod 2, signProd s z •
    (L0 ∘ₗ LinearMap.mulRight ℝ (monoXY 0 (formOf E z)) ∘ₗ Th (H.mulVec z))

lemma Lt_apply (L0 : CubeFn (Fin n ⊕ Pair n) →ₗ[ℝ] ℝ) (H : Matrix (Fin t) E (ZMod 2))
    (s : E → ℝ) (f : CubeFn (Var n t)) :
    Lt L0 H s f = (cardC H)⁻¹ * ∑ z : E → ZMod 2,
      signProd s z * L0 (Th (H.mulVec z) f * monoXY 0 (formOf E z)) := by
  simp [Lt, LinearMap.sum_apply]

lemma Lt_sep (L0 : CubeFn (Fin n ⊕ Pair n) →ₗ[ℝ] ℝ) (H : Matrix (Fin t) E (ZMod 2))
    (s : E → ℝ) (f : CubeFn (Var n t)) (g : CubeFn (Fin n ⊕ Pair n)) (v : Fin t → ZMod 2)
    (hf : ∀ xy tb, f (join xy tb) = g xy * chi (v ⬝ᵥ tb)) :
    Lt L0 H s f = (cardC H)⁻¹ * ∑ z : E → ZMod 2,
      signProd s z * (if H.mulVec z = v then L0 (g * monoXY 0 (formOf E z)) else 0) := by
  rw [Lt_apply]; congr 1; apply Finset.sum_congr rfl; intro z _
  rw [Th_sep _ v f g hf]; split_ifs <;> simp

lemma card_pre_le (H : Matrix (Fin t) E (ZMod 2)) (v : Fin t → ZMod 2) :
    ((Finset.univ.filter fun z : E → ZMod 2 => H.mulVec z = v).card : ℝ) ≤ cardC H := by
  unfold cardC; norm_cast
  by_cases hne : (Finset.univ.filter fun z : E → ZMod 2 => H.mulVec z = v).Nonempty
  · obtain ⟨z0, hz0⟩ := hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz0
    apply Finset.card_le_card_of_injOn (fun z => z + z0)
    · intro z hz; simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hz ⊢
      rw [Matrix.mulVec_add, hz, hz0, add_self_fun]
    · intro a _ b _ h; simpa using h
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp

lemma card_pre_eq (H : Matrix (Fin t) E (ZMod 2)) (z0 : E → ZMod 2) :
    ((Finset.univ.filter fun z : E → ZMod 2 => H.mulVec z = H.mulVec z0).card : ℝ) = cardC H := by
  apply le_antisymm (card_pre_le H _)
  unfold cardC; norm_cast
  apply Finset.card_le_card_of_injOn (fun z => z + z0)
  · intro z hz; simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hz ⊢
    rw [Matrix.mulVec_add, hz]; simp
  · intro a _ b _ h; simpa using h

lemma cardC_pos (H : Matrix (Fin t) E (ZMod 2)) : 0 < cardC H := by
  unfold cardC; norm_cast; apply Finset.card_pos.2; exact ⟨0, by simp⟩

end Functional


section Props
variable {n t : ℕ} {E : Finset (Pair n)}

lemma Lt_one (L0 : CubeFn (Fin n ⊕ Pair n) →ₗ[ℝ] ℝ) (H : Matrix (Fin t) E (ZMod 2))
    (s : E → ℝ) (hs : ∀ e, s e = 1 ∨ s e = -1) (hL1 : L0 1 = 1)
    (hL2 : ∀ z, H.mulVec z = 0 → ∀ f, L0 (f * monoXY 0 (formOf E z)) = signProd s z * L0 f) :
    Lt L0 H s 1 = 1 := by
  rw [Lt_sep L0 H s 1 1 0 (fun xy tb => by simp [chi_zero])]
  have : ∀ z : E → ZMod 2, signProd s z * (if H.mulVec z = 0 then L0 (1 * monoXY 0 (formOf E z)) else 0)
      = if H.mulVec z = 0 then 1 else 0 := by
    intro z; split_ifs with h
    · rw [hL2 z h, hL1, mul_one, signProd_mul_self s hs]
    · simp
  simp_rw [this]; rw [Finset.sum_boole]
  have := cardC_pos H; unfold cardC at *; field_simp

lemma Lt_and (L0 : CubeFn (Fin n ⊕ Pair n) →ₗ[ℝ] ℝ) (H : Matrix (Fin t) E (ZMod 2))
    (s : E → ℝ) (hs : ∀ e, s e = 1 ∨ s e = -1) (ε : ℝ)
    (hL4 : ∀ (e : Pair n) (α : Fin n → ZMod 2) (b : QForm n), |L0 (monoXY α b * Ae e)| ≤ ε)
    (e : Pair n) (Cf : CubeFn (Var n t)) :
    |Lt L0 H s (Cf * andCheck t e)| ≤ ε / 2 * coeffNorm Cf := by
  have key : ∀ U : Finset (Var n t), |Lt L0 H s (monomial U * andCheck t e)| ≤ ε / 2 := by
    intro U
    set g : CubeFn (Fin n ⊕ Pair n) := (1/2 : ℝ) • (monoXY (αU U) (bU U + Pi.single e 1) * Ae e)
    have hf : ∀ xy tb, (monomial U * andCheck t e) (join xy tb) = g xy * chi (vU U ⬝ᵥ tb) := by
      intro xy tb
      have hm := congrFun (monoXY_mul (αU U) 0 (bU U) (Pi.single e 1)) xy
      simp only [Pi.mul_apply, add_zero] at hm
      simp only [Pi.mul_apply, monomial_join, andCheck_join, g, Pi.smul_apply, smul_eq_mul, ← hm]
      ring
    rw [Lt_sep L0 H s _ g (vU U) hf]
    have hb : ∀ z : E → ZMod 2, |signProd s z * (if H.mulVec z = vU U then L0 (g * monoXY 0 (formOf E z)) else 0)|
        ≤ if H.mulVec z = vU U then ε / 2 else 0 := by
      intro z
      rw [abs_mul, abs_signProd s hs, one_mul]
      split_ifs
      · have : g * monoXY 0 (formOf E z) = (1/2 : ℝ) • (monoXY (αU U) (bU U + Pi.single e 1 + formOf E z) * Ae e) := by
          simp only [g, smul_mul_assoc]; congr 1
          have h3 := monoXY_mul (αU U) 0 (bU U + Pi.single e 1) (formOf E z)
          rw [add_zero] at h3; rw [← h3]; ring
        rw [this, map_smul, smul_eq_mul, abs_mul]
        have := hL4 e (αU U) (bU U + Pi.single e 1 + formOf E z)
        rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]; linarith
      · simp
    have hε : 0 ≤ ε := le_trans (abs_nonneg _) (hL4 e 0 0)
    have hC := cardC_pos H
    rw [abs_mul, abs_inv, abs_of_pos hC]
    calc (cardC H)⁻¹ * |∑ z : E → ZMod 2, _| ≤ (cardC H)⁻¹ * ∑ z : E → ZMod 2,
          (if H.mulVec z = vU U then ε / 2 else 0) := by
          gcongr; exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun z _ => hb z)
      _ = (cardC H)⁻¹ * ((Finset.univ.filter fun z : E → ZMod 2 => H.mulVec z = vU U).card * (ε / 2)) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (cardC H)⁻¹ * (cardC H * (ε / 2)) := by
          gcongr; exact card_pre_le H _
      _ = ε / 2 := by field_simp
  conv_lhs => rw [expansion Cf]
  rw [Finset.sum_mul, map_sum]
  simp_rw [smul_mul_assoc, map_smul, smul_eq_mul]
  unfold coeffNorm; rw [Finset.mul_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun U _ => ?_)
  rw [abs_mul, mul_comm (ε / 2)]
  exact mul_le_mul_of_nonneg_left (key U) (abs_nonneg _)

lemma pc_join (H : Matrix (Fin t) E (ZMod 2)) (s : E → ℝ) (e : E) (xy) (tb : Fin t → ZMod 2) :
    parityCheckH H s e (join xy tb) =
      (1 - s e * var (Sum.inr e.1 : Fin n ⊕ Pair n) xy * chi ((fun l => H l e) ⬝ᵥ tb)) / 2 := by
  unfold parityCheckH parityCheck
  rw [var_join_Y]; congr 3
  rw [Finset.prod_filter, dotProduct, chi_sum]
  apply Finset.prod_congr rfl; intro l _
  exact ite_chi _ _ _ (var_join_T l xy tb)

lemma Lt_parity (L0 : CubeFn (Fin n ⊕ Pair n) →ₗ[ℝ] ℝ) (H : Matrix (Fin t) E (ZMod 2))
    (s : E → ℝ) (hs : ∀ e, s e = 1 ∨ s e = -1) (e : E) (D : CubeFn (Var n t)) :
    Lt L0 H s (D * parityCheckH H s e) = 0 := by
  classical
  set col : Fin t → ZMod 2 := fun l => H l e
  set Yf : CubeFn (Fin n ⊕ Pair n) := var (Sum.inr e.1 : Fin n ⊕ Pair n)
  have hTh : ∀ u, Th u (D * parityCheckH H s e) =
      (1/2 : ℝ) • Th u D - (s e / 2) • (Yf * Th (u + col) D) := by
    intro u; funext xy
    simp only [Th_apply, Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pc_join, Yf,
      add_dotProduct, chi_add, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro tb _; ring
  have hcol : H.mulVec (Pi.single e 1) = col := by
    funext l; simp [Matrix.mulVec, dotProduct, Pi.single_apply, col]
  set F : (E → ZMod 2) → ℝ := fun z => signProd s z * L0 (Th (H.mulVec z) D * monoXY 0 (formOf E z))
  have hterm : ∀ z, signProd s z * L0 (Th (H.mulVec z) (D * parityCheckH H s e) * monoXY 0 (formOf E z))
      = (1/2) * F z - (1/2) * F (z + Pi.single e 1) := by
    intro z
    have hm : monoXY 0 (formOf E (z + Pi.single e 1)) = monoXY 0 (formOf E z) * Yf := by
      have h3 := monoXY_mul 0 0 (formOf E z) (Pi.single (e : Pair n) 1)
      rw [add_zero] at h3
      rw [formOf_add, formOf_single, ← h3]; congr 1; funext xy; exact monoXY_single _ _
    simp only [F, Matrix.mulVec_add, hcol, hm, signProd_add s hs, signProd_single, hTh]
    rw [sub_mul, map_sub, smul_mul_assoc, smul_mul_assoc, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have : Yf * Th (H.mulVec z + col) D * monoXY 0 (formOf E z) =
        Th (H.mulVec z + col) D * (monoXY 0 (formOf E z) * Yf) := by ring
    rw [this]; ring
  rw [Lt_apply]; simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have : ∑ z, F (z + Pi.single e 1) = ∑ z, F z :=
    Fintype.sum_equiv (Equiv.addRight (Pi.single e 1)) _ _ (fun z => rfl)
  rw [this]; ring

end Props


section Aux

lemma hamming_add_le {ι : Type*} [Fintype ι] (x y : ι → ZMod 2) :
    hammingNorm (x + y) ≤ hammingNorm x + hammingNorm y := by
  classical
  unfold hammingNorm
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Pi.add_apply] at hi ⊢
  by_contra hc; push Not at hc; rw [hc.1, hc.2] at hi; simp at hi

lemma rep_of_linear {t : ℕ} (g : (Fin t → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    ∀ x, g x = x ⬝ᵥ (fun l => g (fun j => if l = j then 1 else 0)) := by
  intro x; rw [LinearMap.pi_apply_eq_sum_univ g x, dotProduct]; simp [smul_eq_mul]

lemma dual_rep {t : ℕ} (U : Submodule (ZMod 2) (Fin t → ZMod 2)) (φ : U →ₗ[ZMod 2] ZMod 2) :
    ∃ w, ∀ u : U, φ u = (u : Fin t → ZMod 2) ⬝ᵥ w := by
  obtain ⟨g, hg⟩ := LinearMap.exists_extend φ
  refine ⟨fun l => g (fun j => if l = j then 1 else 0), fun u => ?_⟩
  rw [← hg, LinearMap.comp_apply, Submodule.subtype_apply, rep_of_linear g]

lemma dual_sep {t : ℕ} (U : Submodule (ZMod 2) (Fin t → ZMod 2)) (v : Fin t → ZMod 2) (hv : v ∉ U) :
    ∃ r, (∀ u ∈ U, u ⬝ᵥ r = 0) ∧ v ⬝ᵥ r = 1 := by
  obtain ⟨g, hg, hgv⟩ := LinearMap.exists_extend_of_notMem (0 : U →ₗ[ZMod 2] ZMod 2) hv 1
  refine ⟨fun l => g (fun j => if l = j then 1 else 0), fun u hu => ?_, ?_⟩
  · rw [← rep_of_linear g]
    have := congrArg (fun f => f ⟨u, hu⟩) hg; simpa using this
  · rw [← rep_of_linear g, hgv]

lemma qrank_le {n : ℕ} (c : QForm n) :
    qrank c ≤ 2 * (Finset.univ.filter fun e => c e ≠ 0).card := by
  classical
  set J := (Finset.univ.filter fun e => c e ≠ 0).biUnion (fun e : Pair n => ({e.1.1, e.1.2} : Finset (Fin n)))
  set d : Fin n → ZMod 2 := fun j => if j ∈ J then 1 else 0
  have hpd : polar c = polar c * Matrix.diagonal d := by
    ext i j; rw [Matrix.mul_diagonal]
    by_cases hj : j ∈ J
    · simp [d, hj]
    · simp only [d, hj, if_false, mul_zero]
      unfold polar
      split_ifs with h1 h2
      · by_contra hc
        exact hj (Finset.mem_biUnion.2 ⟨⟨(i, j), h1⟩, by simp [hc], by simp⟩)
      · by_contra hc
        exact hj (Finset.mem_biUnion.2 ⟨⟨(j, i), h2⟩, by simp [hc], by simp⟩)
      · rfl
  have h1 : qrank c ≤ J.card := by
    unfold qrank; rw [hpd]
    refine le_trans (Matrix.rank_mul_le_right _ _) ?_
    rw [Matrix.rank_diagonal, Fintype.card_subtype]
    apply Finset.card_le_card; intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and, d] at hj
    by_contra hc; simp [hc] at hj
  refine le_trans h1 (le_trans Finset.card_biUnion_le ?_)
  calc ∑ e ∈ Finset.univ.filter (fun e => c e ≠ 0), ({e.1.1, e.1.2} : Finset (Fin n)).card
      ≤ ∑ e ∈ Finset.univ.filter (fun e => c e ≠ 0), 2 := Finset.sum_le_sum fun e _ => Finset.card_le_two
    _ = 2 * _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

lemma supp_formOf_le {n : ℕ} (E : Finset (Pair n)) (b : QForm n) (z : E → ZMod 2) :
    (Finset.univ.filter fun e => (b + formOf E z) e ≠ 0).card ≤
      (Finset.univ.filter fun e => b e ≠ 0).card + hammingNorm z := by
  classical
  refine le_trans (Finset.card_le_card ?_) (le_trans (Finset.card_union_le
    (Finset.univ.filter fun e => b e ≠ 0) ((Finset.univ.filter fun e : E => z e ≠ 0).map
      (Function.Embedding.subtype _))) ?_)
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Finset.mem_union,
      Finset.mem_map, Function.Embedding.coe_subtype] at he ⊢
    by_cases hb : b e = 0
    · right; rw [hb, zero_add] at he; unfold formOf at he
      split_ifs at he with h
      · exact ⟨⟨e, h⟩, he, rfl⟩
      · exact absurd rfl he
    · left; exact hb
  · rw [Finset.card_map]; rfl

end Aux

section Honest
variable {n : ℕ}

def honest (xb : Fin n → ZMod 2) : Fin n ⊕ Pair n → ZMod 2 :=
  Sum.elim xb (fun e => xb e.1.1 * xb e.1.2)

lemma monoXY_honest (α : Fin n → ZMod 2) (b : QForm n) (xb : Fin n → ZMod 2) :
    monoXY α b (honest xb) = chi (α ⬝ᵥ xb + b.eval xb) := by
  rw [monoXY_chi]; congr 1
  simp [honest, dotProduct, QForm.eval, mul_assoc]

end Honest


section Pos
variable {n t : ℕ} {E : Finset (Pair n)}

noncomputable def zlow (H : Matrix (Fin t) E (ZMod 2)) (A : ℝ) (u : Fin t → ZMod 2) : E → ZMod 2 := by
  classical
  exact if h : ∃ z, H.mulVec z = u ∧ (hammingNorm z : ℝ) ≤ A * hammingNorm u then h.choose else 0

lemma zlow_spec (H : Matrix (Fin t) E (ZMod 2)) (A : ℝ)
    (h26 : ∀ z : E → ZMod 2, ∃ c : E → ZMod 2, H.mulVec c = 0 ∧
      (hammingNorm (z + c) : ℝ) ≤ A * (hammingNorm (H.mulVec z) : ℝ))
    (u : Fin t → ZMod 2) (hu : ∃ z0, H.mulVec z0 = u) :
    H.mulVec (zlow H A u) = u ∧ (hammingNorm (zlow H A u) : ℝ) ≤ A * hammingNorm u := by
  have hex : ∃ z, H.mulVec z = u ∧ (hammingNorm z : ℝ) ≤ A * hammingNorm u := by
    obtain ⟨z0, rfl⟩ := hu
    obtain ⟨c, hc, hw⟩ := h26 z0
    exact ⟨z0 + c, by rw [Matrix.mulVec_add, hc, add_zero], hw⟩
  unfold zlow; rw [dif_pos hex]; exact hex.choose_spec

set_option maxHeartbeats 2000000 in
lemma Lt_pos (L0 : CubeFn (Fin n ⊕ Pair n) →ₗ[ℝ] ℝ) (H : Matrix (Fin t) E (ZMod 2))
    (s : E → ℝ) (hs : ∀ e, s e = 1 ∨ s e = -1) (δ A τ : ℝ) (hA : 1 ≤ A) (hτ : 0 < τ) (hδ : 0 < δ)
    (hm : 2 * n ≤ E.card)
    (hdist : ∀ z : E → ZMod 2, H.mulVec z = 0 → z ≠ 0 → δ * E.card ≤ (hammingNorm z : ℝ))
    (h26 : ∀ z : E → ZMod 2, ∃ c : E → ZMod 2, H.mulVec c = 0 ∧
      (hammingNorm (z + c) : ℝ) ≤ A * (hammingNorm (H.mulVec z) : ℝ))
    (hL2 : ∀ z, H.mulVec z = 0 → ∀ f, L0 (f * monoXY 0 (formOf E z)) = signProd s z * L0 f)
    (hL3 : ∀ (α : Fin n → ZMod 2) (b : QForm n), (qrank b : ℝ) ≤ τ * n → L0 (monoXY α b) = phaseExp α b)
    (k : ℕ) (hk : (k : ℝ) ≤ min (δ / (6 * A)) (τ / (4 * (A + 1))) * n)
    (h : CubeFn (Var n t)) (hj : DependsOnAtMost k h) (hnn : ∀ x, 0 ≤ h x) :
    0 ≤ Lt L0 H s h := by
  classical
  obtain ⟨S, hSk, hSdep⟩ := hj
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hA0 : 0 < A := by linarith
  have hk1 : 6 * A * k ≤ δ * n := by
    have := le_trans hk (mul_le_mul_of_nonneg_right (min_le_left _ _) hn0)
    calc 6 * A * k ≤ 6 * A * (δ / (6 * A) * n) := by gcongr
      _ = δ * n := by field_simp
  have hk2 : 4 * (A + 1) * k ≤ τ * n := by
    have := le_trans hk (mul_le_mul_of_nonneg_right (min_le_right _ _) hn0)
    calc 4 * (A + 1) * k ≤ 4 * (A + 1) * (τ / (4 * (A + 1)) * n) := by gcongr
      _ = τ * n := by field_simp
  set ST : Finset (Fin t) := Finset.univ.filter (fun l => (Sum.inr (Sum.inr l) : Var n t) ∈ S) with hSTdef
  have hST : ST.card ≤ k := le_trans (Finset.card_le_card_of_injOn (fun l => (Sum.inr (Sum.inr l) : Var n t))
      (fun l hl => by simpa [ST] using hl) (fun a _ b _ hab => by simpa using hab)) hSk
  set SY : Finset (Pair n) := Finset.univ.filter (fun e => (Sum.inr (Sum.inl e) : Var n t) ∈ S) with hSYdef
  have hSY : SY.card ≤ k := le_trans (Finset.card_le_card_of_injOn (fun e => (Sum.inr (Sum.inl e) : Var n t))
      (fun l hl => by simpa [SY] using hl) (fun a _ b _ hab => by simpa using hab)) hSk
  let supp : Submodule (ZMod 2) (Fin t → ZMod 2) :=
    { carrier := {u | ∀ l, u l ≠ 0 → l ∈ ST}
      add_mem' := by
        intro a b ha hb l hl
        by_contra hc
        have h1 : a l = 0 := by by_contra h'; exact hc (ha l h')
        have h2 : b l = 0 := by by_contra h'; exact hc (hb l h')
        simp [h1, h2] at hl
      zero_mem' := by intro l hl; simp at hl
      smul_mem' := by intro c a ha l hl; apply ha l; intro h0; simp [h0] at hl }
  set Usub := LinearMap.range H.mulVecLin ⊓ supp with hUsub
  have hwt : ∀ u ∈ supp, hammingNorm u ≤ k := by
    intro u hu; refine le_trans (Finset.card_le_card ?_) hST
    intro l hl; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl; exact hu l hl
  have hsmall : ∀ c : E → ZMod 2, H.mulVec c = 0 → (hammingNorm c : ℝ) ≤ 3 * A * k → c = 0 := by
    intro c hc hw
    by_contra hne
    have h1 := hdist c hc hne
    have hEc : (2 * n : ℝ) ≤ E.card := by exact_mod_cast hm
    have h2 : δ * (2 * n) ≤ δ * E.card := mul_le_mul_of_nonneg_left hEc hδ.le
    have h3 : δ * E.card ≤ 0 := by linarith
    have h4 : (E.card : ℝ) ≤ 0 := by nlinarith
    have hE0 : E.card = 0 := by exact_mod_cast le_antisymm h4 (Nat.cast_nonneg _)
    have hE : E = ∅ := Finset.card_eq_zero.1 hE0
    apply hne; funext x; exfalso
    exact absurd x.2 (by simp [hE])
  have hmemU : ∀ u, u ∈ Usub ↔ (∃ z0, H.mulVec z0 = u) ∧ u ∈ supp := by
    intro u; rw [hUsub, Submodule.mem_inf, LinearMap.mem_range]; simp [Matrix.mulVecLin_apply]
  have hzl : ∀ u ∈ Usub, H.mulVec (zlow H A u) = u ∧ (hammingNorm (zlow H A u) : ℝ) ≤ A * k := by
    intro u hu
    obtain ⟨hr, hsu⟩ := (hmemU u).1 hu
    obtain ⟨h1, h2⟩ := zlow_spec H A h26 u hr
    refine ⟨h1, le_trans h2 ?_⟩
    have : (hammingNorm u : ℝ) ≤ k := by exact_mod_cast hwt u hsu
    nlinarith
  have hadd : ∀ u ∈ Usub, ∀ v ∈ Usub, zlow H A (u + v) = zlow H A u + zlow H A v := by
    intro u hu v hv
    have huv : u + v ∈ Usub := Usub.add_mem hu hv
    obtain ⟨h1, w1⟩ := hzl _ huv
    obtain ⟨h2, w2⟩ := hzl u hu
    obtain ⟨h3, w3⟩ := hzl v hv
    have hc : H.mulVec (zlow H A (u+v) + zlow H A u + zlow H A v) = 0 := by
      rw [Matrix.mulVec_add, Matrix.mulVec_add, h1, h2, h3]
      have : u + v + u + v = (u + u) + (v + v) := by abel
      rw [this, add_self_fun, add_self_fun, add_zero]
    have hw : (hammingNorm (zlow H A (u+v) + zlow H A u + zlow H A v) : ℝ) ≤ 3 * A * k := by
      have e1 := hamming_add_le (zlow H A (u+v) + zlow H A u) (zlow H A v)
      have e2 := hamming_add_le (zlow H A (u+v)) (zlow H A u)
      have e3 : (hammingNorm (zlow H A (u+v) + zlow H A u + zlow H A v) : ℝ) ≤
          hammingNorm (zlow H A (u+v)) + hammingNorm (zlow H A u) + hammingNorm (zlow H A v) := by
        exact_mod_cast (by omega : hammingNorm (zlow H A (u+v) + zlow H A u + zlow H A v) ≤ _)
      linarith
    have h0 := hsmall _ hc hw
    have : zlow H A u + zlow H A v + zlow H A (u + v) = 0 := by rw [← h0]; abel
    exact (fun_add_eq_zero_iff _ _).1 this
  let cf : (Fin n → ZMod 2) → (Usub →+ ZMod 2) := fun xb =>
    AddMonoidHom.mk' (fun u => zlow H A u ⬝ᵥ sbit s + (formOf E (zlow H A u)).eval xb) (by
      intro u v; simp only [Submodule.coe_add]
      rw [hadd u u.2 v v.2, add_dotProduct, formOf_add, eval_add]; ring)
  have hwex : ∀ xb, ∃ w : Fin t → ZMod 2, ∀ u : Usub, cf xb u = (u : Fin t → ZMod 2) ⬝ᵥ w := by
    intro xb
    obtain ⟨w, hw⟩ := dual_rep Usub (AddMonoidHom.toZModLinearMap 2 (cf xb))
    exact ⟨w, fun u => hw u⟩
  choose w hw using hwex
  set R : Finset (Fin t → ZMod 2) := Finset.univ.filter (fun r => ∀ u ∈ Usub, u ⬝ᵥ r = 0) with hRdef
  have hR0 : (0 : Fin t → ZMod 2) ∈ R := by simp [R]
  have hRpos : (0:ℝ) < R.card := by exact_mod_cast Finset.card_pos.2 ⟨0, hR0⟩
  let Eh : CubeFn (Var n t) →ₗ[ℝ] ℝ := ∑ xb : Fin n → ZMod 2, ∑ r ∈ R,
    (((2:ℝ)^n)⁻¹ * (R.card : ℝ)⁻¹) •
      (LinearMap.proj (join (honest xb) (w xb + r)) : CubeFn (Var n t) →ₗ[ℝ] ℝ)
  have hEapp : ∀ g, Eh g = ((2:ℝ)^n)⁻¹ * ∑ xb : Fin n → ZMod 2, (R.card : ℝ)⁻¹ *
      ∑ r ∈ R, g (join (honest xb) (w xb + r)) := by
    intro g
    simp only [Eh, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro xb _; apply Finset.sum_congr rfl; intro r _; ring
  have hmono : ∀ U : Finset (Var n t), U ⊆ S → Lt L0 H s (monomial U) = Eh (monomial U) := by
    intro U hU
    set α := αU U
    set b := bU U
    set v := vU U
    have hvs : v ∈ supp := by
      intro l hl
      simp only [v, vU] at hl
      split_ifs at hl with h1
      · simpa [ST] using hU h1
      · exact absurd rfl hl
    have hbk : (Finset.univ.filter fun e => b e ≠ 0).card ≤ k := by
      refine le_trans (Finset.card_le_card ?_) hSY
      intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, b, bU] at he
      split_ifs at he with h1
      · simpa [SY] using hU h1
      · exact absurd rfl he
    have hLt := Lt_sep L0 H s (monomial U) (monoXY α b) v (fun xy tb => monomial_join U xy tb)
    have hEm : Eh (monomial U) = ((2:ℝ)^n)⁻¹ * ∑ xb, (R.card : ℝ)⁻¹ *
        ∑ r ∈ R, monoXY α b (honest xb) * chi (v ⬝ᵥ (w xb + r)) := by
      simp only [hEapp, monomial_join, α, b, v]
    rw [hLt, hEm]
    by_cases hvr : ∃ z0, H.mulVec z0 = v
    · have hvU : v ∈ Usub := (hmemU v).2 ⟨hvr, hvs⟩
      obtain ⟨hzv, hwz⟩ := hzl v hvU
      set zv := zlow H A v
      have hrank : (qrank (b + formOf E zv) : ℝ) ≤ τ * n := by
        have h1 := qrank_le (b + formOf E zv)
        have h2 := supp_formOf_le E b zv
        have h5 : qrank (b + formOf E zv) ≤
            2 * ((Finset.univ.filter fun e => b e ≠ 0).card + hammingNorm zv) := le_trans h1 (by omega)
        have h3 : (qrank (b + formOf E zv) : ℝ) ≤
            2 * (((Finset.univ.filter fun e => b e ≠ 0).card : ℝ) + hammingNorm zv) := by
          exact_mod_cast h5
        have h4 : ((Finset.univ.filter fun e => b e ≠ 0).card : ℝ) ≤ k := by exact_mod_cast hbk
        have := mul_nonneg hτ.le hn0
        linarith
      have hterm : ∀ z : E → ZMod 2, signProd s z *
          (if H.mulVec z = v then L0 (monoXY α b * monoXY 0 (formOf E z)) else 0) =
          if H.mulVec z = v then signProd s zv * phaseExp α (b + formOf E zv) else 0 := by
        intro z; split_ifs with hz
        · set c := z + zv with hcdef
          have hc : H.mulVec c = 0 := by rw [hcdef, Matrix.mulVec_add, hz, hzv, add_self_fun]
          have hzc : z = zv + c := by
            rw [hcdef, show zv + (z + zv) = z + (zv + zv) by abel, add_self_fun, add_zero]
          rw [hzc, formOf_add, signProd_add s hs]
          have hm2 : monoXY α b * monoXY 0 (formOf E zv + formOf E c) =
              monoXY α (b + formOf E zv) * monoXY 0 (formOf E c) := by
            rw [monoXY_mul, monoXY_mul, add_assoc]
          rw [hm2, hL2 c hc, hL3 α _ hrank]
          have := signProd_mul_self s hs c
          calc signProd s zv * signProd s c * (signProd s c * phaseExp α (b + formOf E zv))
              = signProd s zv * (signProd s c * signProd s c) * phaseExp α (b + formOf E zv) := by ring
            _ = _ := by rw [this, mul_one]
        · simp
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      rw [show (Finset.univ.filter fun z : E → ZMod 2 => H.mulVec z = v) =
          (Finset.univ.filter fun z => H.mulVec z = H.mulVec zv) by rw [hzv]]
      rw [card_pre_eq H zv]
      have hinner : ∀ xb, (R.card:ℝ)⁻¹ * ∑ r ∈ R, monoXY α b (honest xb) * chi (v ⬝ᵥ (w xb + r)) =
          signProd s zv * chi (α ⬝ᵥ xb + (b + formOf E zv).eval xb) := by
        intro xb
        have hr : ∀ r ∈ R, monoXY α b (honest xb) * chi (v ⬝ᵥ (w xb + r)) =
            signProd s zv * chi (α ⬝ᵥ xb + (b + formOf E zv).eval xb) := by
          intro r hr
          have hvr0 : v ⬝ᵥ r = 0 := (Finset.mem_filter.1 hr).2 v hvU
          have hvw : v ⬝ᵥ w xb = zv ⬝ᵥ sbit s + (formOf E zv).eval xb := (hw xb ⟨v, hvU⟩).symm
          rw [dotProduct_add, hvr0, add_zero, hvw, monoXY_honest, signProd_eq_chi s hs, eval_add,
            ← chi_add, ← chi_add]
          congr 1; ring
        rw [Finset.sum_congr rfl hr, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hRpos.ne', one_mul]
      simp_rw [hinner]
      have hC := cardC_pos H
      rw [← Finset.mul_sum]
      have hph : phaseExp α (b + formOf E zv) =
          ((2:ℝ)^n)⁻¹ * ∑ xb : Fin n → ZMod 2, chi (α ⬝ᵥ xb + (b + formOf E zv).eval xb) := rfl
      rw [hph]; field_simp
    · have hz0 : ∀ z : E → ZMod 2, ¬ H.mulVec z = v := fun z hz => hvr ⟨z, hz⟩
      simp only [hz0, if_false, mul_zero, Finset.sum_const_zero]
      have hvU : v ∉ Usub := fun h' => hvr ((hmemU v).1 h').1
      obtain ⟨r0, hr0U, hr0v⟩ := dual_sep Usub v hvU
      have hzero : ∀ xb, ∑ r ∈ R, monoXY α b (honest xb) * chi (v ⬝ᵥ (w xb + r)) = 0 := by
        intro xb
        set G : (Fin t → ZMod 2) → ℝ := fun r => monoXY α b (honest xb) * chi (v ⬝ᵥ (w xb + r))
        have hmem : ∀ r ∈ R, r + r0 ∈ R := by
          intro r hr
          simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          intro u hu; rw [dotProduct_add, hr u hu, hr0U u hu, add_zero]
        have hsh : ∑ r ∈ R, G r = ∑ r ∈ R, G (r + r0) :=
          Finset.sum_nbij' (fun r => r + r0) (fun r => r + r0) hmem hmem
            (fun a _ => by rw [add_assoc, add_self_fun, add_zero])
            (fun a _ => by rw [add_assoc, add_self_fun, add_zero])
            (fun a _ => by simp only [G]; rw [add_assoc, add_self_fun, add_zero])
        have hneg : ∀ r, G (r + r0) = - G r := by
          intro r; simp only [G]
          rw [show w xb + (r + r0) = (w xb + r) + r0 by abel, dotProduct_add, hr0v, chi_add_one]; ring
        simp_rw [hneg, Finset.sum_neg_distrib] at hsh
        change ∑ r ∈ R, G r = 0
        linarith
      rw [Finset.sum_congr rfl (fun xb _ => by rw [hzero xb, mul_zero])]; simp
  have heq : Lt L0 H s h = Eh h := by
    rw [expansion h, map_sum, map_sum]
    apply Finset.sum_congr rfl; intro U _
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    by_cases hU : U ⊆ S
    · rw [hmono U hU]
    · rw [coeff_eq_zero_of_junta h S hSdep U hU]; simp
  rw [heq, hEapp]
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg; intro xb _
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg fun r _ => hnn _

end Pos

end L19B
end SATotalCoeffLB

open SATotalCoeffLB SATotalCoeffLB.L19B

theorem solution (n t : ℕ) (E : Finset (Pair n)) (H : Matrix (Fin t) E (ZMod 2))
    (s : E → ℝ) (hs : ∀ e, s e = 1 ∨ s e = -1) (δ A τ : ℝ) (hA : 1 ≤ A)
    (hτ : 0 < τ) (hτδ : τ < δ / 64)
    (hdeg : ∀ v : Fin n, (E.filter fun e => e.1.1 = v ∨ e.1.2 = v).card ≤ 8) (hm : 2 * n ≤ E.card)
    (hdist : ∀ z : E → ZMod 2, H.mulVec z = 0 → z ≠ 0 → δ * E.card ≤ (hammingNorm z : ℝ))
    (h26 : ∀ z : E → ZMod 2, ∃ c : E → ZMod 2, H.mulVec c = 0 ∧
      (hammingNorm (z + c) : ℝ) ≤ A * (hammingNorm (H.mulVec z) : ℝ)) :
    ∃ Lt : CubeFn (Var n t) →ₗ[ℝ] ℝ,
      Lt 1 = 1 ∧
      (∀ (e : E) (D : CubeFn (Var n t)), Lt (D * parityCheckH H s e) = 0) ∧
      (∀ (e : Pair n) (Cf : CubeFn (Var n t)),
        |Lt (Cf * andCheck t e)| ≤ 3 * (2 : ℝ) ^ (-(τ * n / 2)) / 2 * coeffNorm Cf) ∧
      ∀ k : ℕ, (k : ℝ) ≤ min (δ / (6 * A)) (τ / (4 * (A + 1))) * n →
        ∀ h : CubeFn (Var n t), DependsOnAtMost k h → (∀ x, 0 ≤ h x) → 0 ≤ Lt h := by
  have hδ : 0 < δ := by linarith
  set C : Submodule (ZMod 2) (E → ZMod 2) := LinearMap.ker H.mulVecLin with hCdef
  have hmemC : ∀ z, z ∈ C ↔ H.mulVec z = 0 := by
    intro z; rw [hCdef, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  have hrank := lemma_16 n E hdeg hm δ hδ C (fun z hz hz0 => hdist z ((hmemC z).1 hz) hz0)
  obtain ⟨L0, hL1, hL2, hL3, hL4⟩ := lemma_17 n E C s hs δ τ hτ hτδ hrank
  have hL2' : ∀ z, H.mulVec z = 0 → ∀ f, L0 (f * monoXY 0 (formOf E z)) = signProd s z * L0 f :=
    fun z hz f => hL2 z ((hmemC z).2 hz) f
  refine ⟨Lt L0 H s, Lt_one L0 H s hs hL1 hL2', fun e D => Lt_parity L0 H s hs e D,
    fun e Cf => Lt_and L0 H s hs _ hL4 e Cf, ?_⟩
  intro k hk h hj hnn
  exact Lt_pos L0 H s hs δ A τ hA hτ hδ hm hdist h26 hL2' hL3 k hk h hj hnn
