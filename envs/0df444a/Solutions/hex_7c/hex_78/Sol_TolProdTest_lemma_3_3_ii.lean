-- Prove2me | solution 1 for TolProdTest.lemma_3_3_ii
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:03:03.455553+00:00
-- url     : https://prove2.me/submissions/99614f2c-520e-4984-b0b0-f942d1016893

import Mathlib
import Definitions.hex_32.hex_a2.Def_TolProdTest_fprod
import Definitions.hex_ff.hex_43.Def_TolProdTest_zk
import Definitions.hex_d4.hex_07.Def_TolProdTest_fC
import Definitions.hex_ae.hex_d6.Def_TolProdTest_lambdaCc
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator

set_option autoImplicit false
open Matrix
open scoped ComplexOrder

namespace LQ
open TolProdTest

variable {d : ℕ}

def sw (u : Fin 2 → Fin d) : Fin 2 → Fin d := fun j => u (Equiv.swap 0 1 j)

lemma sw_sw (u : Fin 2 → Fin d) : sw (sw u) = u := by
  funext j; simp [sw]

lemma eq_sw_iff (u v : Fin 2 → Fin d) : u = sw v ↔ v = sw u := by
  constructor
  · rintro rfl; exact (sw_sw v).symm
  · rintro rfl; exact (sw_sw u).symm

noncomputable def sgnB (e : Bool) : ℂ := if e then -1 else 1

noncomputable def loc (e : Bool) (u v : Fin 2 → Fin d) : ℂ :=
  ((if u = v then 1 else 0) + sgnB e * (if u = sw v then 1 else 0)) / 2

lemma loc_symm (e : Bool) (u v : Fin 2 → Fin d) : loc e u v = loc e v u := by
  unfold loc
  simp only [eq_sw_iff u v]
  by_cases h : u = v
  · subst h; simp
  · have h' : ¬ v = u := fun h'' => h h''.symm
    simp [h, h']

lemma loc_star (e : Bool) (u v : Fin 2 → Fin d) : star (loc e u v) = loc e u v := by
  unfold loc sgnB
  cases e <;> split_ifs <;> simp

lemma loc_add (u v : Fin 2 → Fin d) :
    loc false u v + loc true u v = if u = v then 1 else 0 := by
  unfold loc sgnB
  simp only [Bool.false_eq_true, if_true, if_false]
  split_ifs <;> ring

lemma ite_sw (u w : Fin 2 → Fin d) :
    (if u = sw w then (1 : ℂ) else 0) = if w = sw u then 1 else 0 := by
  simp only [eq_sw_iff u w]

lemma loc_mul_sum (e e' : Bool) (u v : Fin 2 → Fin d) :
    ∑ w, loc e u w * loc e' w v = if e = e' then loc e u v else 0 := by
  unfold loc
  have h1 : ∀ w : Fin 2 → Fin d,
      ((if u = w then (1:ℂ) else 0) + sgnB e * (if u = sw w then 1 else 0)) / 2 *
        (((if w = v then (1:ℂ) else 0) + sgnB e' * (if w = sw v then 1 else 0)) / 2) =
      ((if u = w then (if w = v then (1:ℂ) else 0) else 0)
        + sgnB e' * (if u = w then (if w = sw v then (1:ℂ) else 0) else 0)
        + sgnB e * (if w = sw u then (if w = v then (1:ℂ) else 0) else 0)
        + sgnB e * sgnB e' * (if w = sw u then (if w = sw v then (1:ℂ) else 0) else 0)) / 4 := by
    intro w
    rw [ite_sw u w]
    split_ifs <;> first | contradiction | ring
  simp only [h1, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h2 : (sw u = sw v) ↔ u = v := by
    constructor
    · intro h; have := congrArg sw h; simpa [sw_sw] using this
    · rintro rfl; rfl
  have h3 : (sw u = v) ↔ u = sw v := by
    rw [eq_sw_iff u v, eq_comm]
  simp only [h2, h3]
  cases e <;> cases e' <;> simp only [sgnB, Bool.false_eq_true, if_true, if_false] <;>
    split_ifs <;> first | contradiction | ring


noncomputable def piE {S : Type} [Fintype S] (d : ℕ) (ε : S → Bool) :
    Matrix (Fin 2 → S → Fin d) (Fin 2 → S → Fin d) ℂ :=
  Matrix.of fun x y => ∏ i, loc (ε i) (fun j => x j i) (fun j => y j i)

variable {S : Type} [Fintype S] [DecidableEq S]

lemma sum_prod_split (F : S → (Fin 2 → Fin d) → ℂ) :
    ∑ y : Fin 2 → S → Fin d, ∏ i, F i (fun j => y j i) = ∏ i, ∑ w, F i w := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.piComm fun (_ : Fin 2) (_ : S) => Fin d) _ _ (fun y => rfl)

lemma piE_mul_apply (ε ε' : S → Bool) (x z : Fin 2 → S → Fin d) :
    (piE d ε * piE d ε') x z = if ε = ε' then piE d ε x z else 0 := by
  simp only [piE, mul_apply, of_apply, ← Finset.prod_mul_distrib]
  have key : (∑ y : Fin 2 → S → Fin d, ∏ i, (loc (ε i) (fun j => x j i) (fun j => y j i) *
      loc (ε' i) (fun j => y j i) (fun j => z j i))) =
      ∏ i, ∑ w, loc (ε i) (fun j => x j i) w * loc (ε' i) w (fun j => z j i) :=
    sum_prod_split (fun i w => loc (ε i) (fun j => x j i) w * loc (ε' i) w (fun j => z j i))
  rw [key]
  simp only [loc_mul_sum]
  by_cases h : ε = ε'
  · subst h; simp
  · obtain ⟨i, hi⟩ : ∃ i, ε i ≠ ε' i := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]
    simp [h]

lemma piE_mul (ε ε' : S → Bool) :
    piE d ε * piE d ε' = if ε = ε' then piE d ε else 0 := by
  ext x z
  rw [piE_mul_apply]
  split_ifs <;> simp

lemma piE_conjTranspose (ε : S → Bool) : (piE d ε)ᴴ = piE d ε := by
  ext x y
  simp only [conjTranspose_apply, piE, of_apply, star_prod, loc_star]
  exact Finset.prod_congr rfl (fun i _ => loc_symm _ _ _)

lemma piE_posSemidef (ε : S → Bool) : (piE d ε).PosSemidef := by
  have h : piE d ε = (piE d ε)ᴴ * piE d ε := by
    rw [piE_conjTranspose, piE_mul, if_pos rfl]
  rw [h]; exact posSemidef_conjTranspose_mul_self _

lemma sum_piE : ∑ ε : S → Bool, piE d ε = 1 := by
  ext x y
  simp only [Matrix.sum_apply, piE, of_apply]
  rw [← Fintype.prod_sum (fun i e => loc e (fun j => x j i) (fun j => y j i))]
  simp only [Fintype.sum_bool, add_comm (loc true _ _), loc_add]
  rw [Finset.prod_boole, one_apply]
  congr 1
  apply propext
  constructor
  · intro h; funext j i; exact congrFun (h i (Finset.mem_univ i)) j
  · rintro rfl i _; rfl

noncomputable def sgnP (e : Bool) (s : Equiv.Perm (Fin 2)) : ℂ :=
  if e = true ∧ s ≠ 1 then -1 else 1

lemma perm2_cases (s : Equiv.Perm (Fin 2)) : s = 1 ∨ s = Equiv.swap 0 1 := by
  revert s; decide

lemma loc_perm (s : Equiv.Perm (Fin 2)) (u v : Fin 2 → Fin d) :
    (if u = (fun j => v (s.symm j)) then (1:ℂ) else 0) = ∑ e, sgnP e s * loc e u v := by
  rcases perm2_cases s with rfl | rfl
  · simp only [Fintype.sum_bool, sgnP]
    rw [show (fun j => v ((1 : Equiv.Perm (Fin 2)).symm j)) = v from rfl, ← loc_add]
    simp; ring
  · simp only [Fintype.sum_bool, sgnP]
    rw [show (fun j => v ((Equiv.swap (0 : Fin 2) 1).symm j)) = sw v from by
      funext j; simp [sw]]
    have hne : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by decide
    simp only [hne, ne_eq, not_false_eq_true, and_true, if_true, Bool.false_eq_true, and_false,
      if_false, loc, sgnB]
    split_ifs <;> ring

lemma regPermOp_eq (τ : S → Equiv.Perm (Fin 2)) :
    regPermOp d τ = ∑ ε : S → Bool, (∏ i, sgnP (ε i) (τ i)) • piE d ε := by
  ext x y
  simp only [regPermOp, Matrix.sum_apply, Matrix.smul_apply, piE, of_apply, smul_eq_mul]
  have h1 : (x = fun j i => y ((τ i).symm j) i) ↔
      ∀ i ∈ (Finset.univ : Finset S), (fun j => x j i) = (fun j => y ((τ i).symm j) i) := by
    constructor
    · rintro rfl i _; rfl
    · intro h; funext j i; exact congrFun (h i (Finset.mem_univ i)) j
  rw [show (if x = (fun j i => y ((τ i).symm j) i) then (1:ℂ) else 0) =
      ∏ i, (if (fun j => x j i) = (fun j => y ((τ i).symm j) i) then (1:ℂ) else 0) from by
    by_cases hx : x = (fun j i => y ((τ i).symm j) i)
    · rw [if_pos hx]; symm
      exact Finset.prod_eq_one (fun i hi => if_pos (h1.mp hx i hi))
    · rw [if_neg hx]; symm
      have : ¬ ∀ i ∈ (Finset.univ : Finset S),
          (fun j => x j i) = (fun j => y ((τ i).symm j) i) := fun h => hx (h1.mpr h)
      push_neg at this
      obtain ⟨i, hi, hne⟩ := this
      exact Finset.prod_eq_zero hi (if_neg hne)]
  have hloc : ∀ i, (if (fun j => x j i) = (fun j => y ((τ i).symm j) i) then (1:ℂ) else 0) =
      ∑ e, sgnP e (τ i) * loc e (fun j => x j i) (fun j => y j i) :=
    fun i => loc_perm (τ i) (fun j => x j i) (fun j => y j i)
  simp only [hloc]
  rw [Fintype.prod_sum]
  simp only [← Finset.prod_mul_distrib]


lemma sum_perm2 (f : Equiv.Perm (Fin 2) → ℂ) : ∑ s, f s = f 1 + f (Equiv.swap 0 1) := by
  rw [show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} from by decide]
  rw [Finset.sum_pair (by decide)]

/-- the 0/1 coefficient of `piE ε` in `symProjOn d C T 2` -/
noncomputable def chiR {ι : Type} [Fintype ι] [DecidableEq ι] (C : S → ι) (T : Finset ι)
    (ε : S → Bool) : ℝ :=
  if ∀ c ∈ T, Even (Finset.univ.filter fun i => C i = c ∧ ε i = true).card then 1 else 0

lemma coeff_eq {ι : Type} [Fintype ι] [DecidableEq ι] (C : S → ι) (T : Finset ι)
    (ε : S → Bool) :
    ((2 : ℂ) ^ Fintype.card ι)⁻¹ *
      ∑ σ : ι → Equiv.Perm (Fin 2), ∏ i, sgnP (ε i) (if C i ∈ T then σ (C i) else 1) =
      (chiR C T ε : ℂ) := by
  have h1 : ∀ σ : ι → Equiv.Perm (Fin 2),
      ∏ i, sgnP (ε i) (if C i ∈ T then σ (C i) else 1) =
      ∏ c, ∏ i ∈ Finset.univ.filter (fun i => C i = c),
        sgnP (ε i) (if c ∈ T then σ c else 1) := by
    intro σ
    rw [← Finset.prod_fiberwise Finset.univ C]
    refine Finset.prod_congr rfl (fun c _ => Finset.prod_congr rfl (fun i hi => ?_))
    rw [(Finset.mem_filter.mp hi).2]
  simp only [h1]
  rw [← Fintype.prod_sum (fun c s => ∏ i ∈ Finset.univ.filter (fun i => C i = c),
        sgnP (ε i) (if c ∈ T then s else 1))]
  simp only [sum_perm2]
  have hsw : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by decide
  have h2 : ∀ c : ι, (∏ i ∈ Finset.univ.filter (fun i => C i = c),
        sgnP (ε i) (if c ∈ T then (1 : Equiv.Perm (Fin 2)) else 1)) +
      (∏ i ∈ Finset.univ.filter (fun i => C i = c),
        sgnP (ε i) (if c ∈ T then Equiv.swap 0 1 else 1)) =
      2 * (if c ∈ T → Even (Finset.univ.filter fun i => C i = c ∧ ε i = true).card
        then 1 else 0) := by
    intro c
    by_cases hc : c ∈ T
    · simp only [hc, if_true, true_implies]
      have e1 : ∏ i ∈ Finset.univ.filter (fun i => C i = c), sgnP (ε i) 1 = 1 :=
        Finset.prod_eq_one (fun i _ => by simp [sgnP])
      have e2 : ∏ i ∈ Finset.univ.filter (fun i => C i = c), sgnP (ε i) (Equiv.swap 0 1) =
          (-1) ^ (Finset.univ.filter fun i => C i = c ∧ ε i = true).card := by
        simp only [sgnP, hsw, ne_eq, not_false_eq_true, and_true]
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
          Finset.filter_filter]
      rw [e1, e2]
      split_ifs with he
      · rw [he.neg_one_pow]; ring
      · rw [(Nat.not_even_iff_odd.mp he).neg_one_pow]; ring
    · simp only [hc, if_false, false_implies, if_true]
      rw [Finset.prod_eq_one (fun i _ => by simp [sgnP])]
      ring
  simp only [h2, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul, Finset.prod_boole]
  simp only [chiR, Finset.mem_univ, true_implies]
  split_ifs <;> simp

lemma symProjOn_eq {ι : Type} [Fintype ι] [DecidableEq ι] (C : S → ι) (T : Finset ι) :
    symProjOn d C T 2 = ∑ ε : S → Bool, (chiR C T ε : ℂ) • piE d ε := by
  unfold symProjOn
  simp only [regPermOp_eq, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ε _ => ?_)
  rw [← Finset.sum_smul, ← Finset.mul_sum, ← coeff_eq C T ε]
  norm_num

/-- products of diagonal combinations -/
lemma diag_mul (α β : (S → Bool) → ℂ) :
    (∑ ε, α ε • piE d ε) * (∑ ε, β ε • piE d ε) = ∑ ε, (α ε * β ε) • piE d ε := by
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, piE_mul, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma diag_posSemidef (r : (S → Bool) → ℝ) (hr : ∀ ε, 0 ≤ r ε) :
    (∑ ε, (r ε : ℂ) • piE d ε).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro ε _
  exact (piE_posSemidef ε).smul (by exact_mod_cast hr ε)

end LQ

namespace LQ
open TolProdTest
variable {d : ℕ} {S : Type} [Fintype S] [DecidableEq S]

lemma chiR_id (T : Finset S) (ε : S → Bool) :
    chiR (id : S → S) T ε = if ∀ i ∈ T, ε i = false then 1 else 0 := by
  unfold chiR
  have h : ∀ i, (Finset.univ.filter fun j => id j = i ∧ ε j = true).card =
      if ε i = true then 1 else 0 := by
    intro i
    by_cases hi : ε i = true
    · rw [if_pos hi, Finset.card_eq_one]; exact ⟨i, by ext j; simp; rintro rfl; exact hi⟩
    · rw [if_neg hi, Finset.card_eq_zero]; ext j; simp; rintro rfl; simpa using hi
  simp only [h]
  congr 1
  apply propext
  constructor
  · intro H i hi; have := H i hi; split_ifs at this with h1
    · simp at this
    · simpa using h1
  · intro H i hi; simp [H i hi]


end LQ

namespace E40
open TolProdTest LQ

variable {d : ℕ} {S : Type} [Fintype S] [DecidableEq S]

/-- the two-copy vector `w ⊗ w` -/
def twoVec (w : (S → Fin d) → ℂ) : (Fin 2 → S → Fin d) → ℂ := fun x => ∏ j, w (x j)

/-- the all-symmetric projector -/
noncomputable abbrev Q0 (d : ℕ) (S : Type) [Fintype S] : Matrix (Fin 2 → S → Fin d) (Fin 2 → S → Fin d) ℂ :=
  piE d (fun _ : S => false)

lemma qk_two : qk S d 2 = Q0 d S := by
  unfold qk symProjBlocks
  rw [symProjOn_eq]
  have h : ∀ ε : S → Bool, (chiR (id : S → S) Finset.univ ε : ℂ) =
      if ε = (fun _ => false) then 1 else 0 := by
    intro ε
    rw [chiR_id]
    simp only [Finset.mem_univ, true_implies]
    by_cases hε : ε = fun _ => false
    · subst hε; simp
    · rw [if_neg hε]
      have : ¬ ∀ s, ε s = false := fun h' => hε (funext h')
      rw [if_neg this]; simp
  simp only [h, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma zk_eq (w : (S → Fin d) → ℂ) :
    zk (Matrix.vecMulVec w (star w)) 2 = (star (twoVec w) ⬝ᵥ (Q0 d S *ᵥ twoVec w)).re := by
  unfold zk zkC
  rw [show symProjBlocks d (id : S → S) 2 = qk S d 2 from rfl, qk_two]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct, Matrix.mulVec,
    ShadowTomography.UpperBound.tensorPow, Matrix.vecMulVec_apply, twoVec, Pi.star_apply,
    Finset.mul_sum, Finset.prod_mul_distrib]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  rw [star_prod]; ring

/-- `0 ≤ ⟨X|Q0|X⟩ ≤ ⟨X|X⟩` -/
lemma Q0_bounds (X : (Fin 2 → S → Fin d) → ℂ) :
    0 ≤ (star X ⬝ᵥ (Q0 d S *ᵥ X)).re ∧
      (star X ⬝ᵥ (Q0 d S *ᵥ X)).re ≤ (star X ⬝ᵥ X).re := by
  refine ⟨(piE_posSemidef _).re_dotProduct_nonneg X, ?_⟩
  have hsum := sum_piE (d := d) (S := S)
  have hrest : (1 - Q0 d S).PosSemidef := by
    rw [← hsum, ← Finset.sum_erase_add _ _ (Finset.mem_univ (fun _ : S => false))]
    simp only [add_sub_cancel_right]
    exact Matrix.posSemidef_sum _ (fun ε _ => piE_posSemidef ε)
  have h2 : 0 ≤ (star X ⬝ᵥ ((1 - Q0 d S) *ᵥ X)).re := hrest.re_dotProduct_nonneg X
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, Matrix.one_mulVec] at h2
  linarith

end E40

namespace E40
open TolProdTest LQ

variable {d : ℕ} {S : Type} [Fintype S] [DecidableEq S]

/-- splitting the two-copy basis at a site -/
def sp2 (s₀ : S) : (Fin 2 → S → Fin d) ≃ (Fin 2 → Fin d) × (Fin 2 → {s // s ≠ s₀} → Fin d) where
  toFun x := (fun j => x j s₀, fun j s => x j s.1)
  invFun p := fun j => (Equiv.funSplitAt s₀ (Fin d)).symm (p.1 j, p.2 j)
  left_inv x := by
    funext j s
    by_cases h : s = s₀
    · subst h; simp [Equiv.funSplitAt, Equiv.piSplitAt]
    · simp [Equiv.funSplitAt, Equiv.piSplitAt, h]
  right_inv p := by
    obtain ⟨α, x'⟩ := p
    simp only [Prod.mk.injEq]
    constructor
    · funext j; simp [Equiv.funSplitAt, Equiv.piSplitAt]
    · funext j s; simp [Equiv.funSplitAt, Equiv.piSplitAt, s.2]

lemma sp2_symm_apply (s₀ : S) (α : Fin 2 → Fin d) (x' : Fin 2 → {s // s ≠ s₀} → Fin d)
    (j : Fin 2) : (sp2 s₀).symm (α, x') j = (Equiv.funSplitAt s₀ (Fin d)).symm (α j, x' j) := rfl

lemma Q0_split (s₀ : S) (α β : Fin 2 → Fin d) (x' y' : Fin 2 → {s // s ≠ s₀} → Fin d) :
    Q0 d S ((sp2 s₀).symm (α, x')) ((sp2 s₀).symm (β, y')) =
      loc false α β * Q0 d {s // s ≠ s₀} x' y' := by
  simp only [Q0, piE, Matrix.of_apply]
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ s₀]
  congr 1
  · congr 1 <;> funext j <;> simp [sp2_symm_apply, Equiv.funSplitAt, Equiv.piSplitAt]
  · refine Finset.prod_congr rfl (fun s _ => ?_)
    congr 1 <;> funext j <;> simp [sp2_symm_apply, Equiv.funSplitAt, Equiv.piSplitAt, s.2]

lemma qf_split (s₀ : S) (X : (Fin 2 → S → Fin d) → ℂ) :
    star X ⬝ᵥ (Q0 d S *ᵥ X) =
      ∑ α : Fin 2 → Fin d, ∑ x' : Fin 2 → {s // s ≠ s₀} → Fin d,
        ∑ β : Fin 2 → Fin d, ∑ y' : Fin 2 → {s // s ≠ s₀} → Fin d,
          star (X ((sp2 s₀).symm (α, x'))) * (loc false α β * Q0 d {s // s ≠ s₀} x' y') *
            X ((sp2 s₀).symm (β, y')) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  rw [← (sp2 s₀).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun α _ => Finset.sum_congr rfl (fun x' _ => ?_))
  rw [← (sp2 s₀).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun β _ => Finset.sum_congr rfl (fun y' _ => ?_))
  rw [Q0_split]; ring

end E40

namespace E40
open TolProdTest LQ

variable {d : ℕ} {S : Type} [Fintype S] [DecidableEq S]

section decomp
variable (s₀ : S) (w : (S → Fin d) → ℂ) (U : Matrix (Fin d) (Fin d) ℂ)

/-- the branch vectors `w_i(y) = Σ_a conj(U a i) w(a, y)` -/
noncomputable def wi (i : Fin d) : ({s // s ≠ s₀} → Fin d) → ℂ := fun y =>
  ∑ a, star (U a i) * w ((Equiv.funSplitAt s₀ (Fin d)).symm (a, y))

/-- the two-copy branch vectors -/
noncomputable def Wf (f : Fin 2 → Fin d) : (Fin 2 → {s // s ≠ s₀} → Fin d) → ℂ := fun x' =>
  ∏ j, wi s₀ w U (f j) (x' j)

variable {s₀ w U}

lemma w_expand (hU : U * Uᴴ = 1) (a : Fin d) (y : {s // s ≠ s₀} → Fin d) :
    w ((Equiv.funSplitAt s₀ (Fin d)).symm (a, y)) = ∑ i, U a i * wi s₀ w U i y := by
  simp only [wi, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  have h : ∀ b : Fin d, ∑ i, U a i * star (U b i) = if a = b then 1 else 0 := by
    intro b
    have := congrFun (congrFun hU a) b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at this
    exact this
  simp only [← Finset.sum_mul, h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]

lemma twoVec_expand (hU : U * Uᴴ = 1) (α : Fin 2 → Fin d) (x' : Fin 2 → {s // s ≠ s₀} → Fin d) :
    twoVec w ((sp2 s₀).symm (α, x')) =
      ∑ f : Fin 2 → Fin d, (∏ j, U (α j) (f j)) * Wf s₀ w U f x' := by
  simp only [twoVec, sp2_symm_apply, w_expand hU, Wf]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  rw [Finset.prod_mul_distrib]

lemma A_orth (hU : Uᴴ * U = 1) (f h : Fin 2 → Fin d) :
    ∑ α : Fin 2 → Fin d, star (∏ j, U (α j) (f j)) * ∏ j, U (α j) (h j) =
      if f = h then 1 else 0 := by
  have hUU : ∀ i k : Fin d, ∑ a, star (U a i) * U a k = if i = k then 1 else 0 := by
    intro i k
    have := congrFun (congrFun hU i) k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at this
    exact this
  have h1 : ∀ α : Fin 2 → Fin d, star (∏ j, U (α j) (f j)) * ∏ j, U (α j) (h j) =
      ∏ j, (star (U (α j) (f j)) * U (α j) (h j)) := by
    intro α; rw [star_prod, ← Finset.prod_mul_distrib]
  simp only [h1]
  rw [← Fintype.prod_sum (fun j a => star (U a (f j)) * U a (h j))]
  simp only [hUU]
  rw [Finset.prod_boole]
  congr 1
  apply propext
  simp only [Finset.mem_univ, true_implies]
  exact ⟨fun hh => funext hh, fun hh j => by rw [hh]⟩

lemma loc_sum (α : Fin 2 → Fin d) (G : (Fin 2 → Fin d) → ℂ) :
    ∑ β, loc false α β * G β = (G α + G (sw α)) / 2 := by
  have h : ∀ β, loc false α β * G β =
      ((if β = α then G β else 0) + (if β = sw α then G β else 0)) / 2 := by
    intro β
    unfold loc sgnB
    simp only [Bool.false_eq_true, if_false, one_mul, eq_sw_iff α β]
    by_cases h1 : β = α
    · subst h1; split_ifs <;> ring
    · have h1' : ¬ α = β := fun h => h1 h.symm
      split_ifs <;> first | ring | (exfalso; tauto)
  simp only [h, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]

/-- the first-site form factor -/
lemma ell_eq (hU : Uᴴ * U = 1) (f g : Fin 2 → Fin d) :
    ∑ α : Fin 2 → Fin d, ∑ β : Fin 2 → Fin d,
      star (∏ j, U (α j) (f j)) * loc false α β * ∏ j, U (β j) (g j) =
      ((if f = g then 1 else 0) + (if f = fun j => g (Equiv.swap 0 1 j) then 1 else 0)) / 2 := by
  have h1 : ∀ α : Fin 2 → Fin d, ∑ β : Fin 2 → Fin d,
      star (∏ j, U (α j) (f j)) * loc false α β * ∏ j, U (β j) (g j) =
      star (∏ j, U (α j) (f j)) * ((∏ j, U (α j) (g j)) +
        ∏ j, U (α j) (g (Equiv.swap 0 1 j))) / 2 := by
    intro α
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [loc_sum α (fun β => ∏ j, U (β j) (g j))]
    have : ∏ j, U (sw α j) (g j) = ∏ j, U (α j) (g (Equiv.swap 0 1 j)) := by
      simp only [sw]
      exact Fintype.prod_equiv (Equiv.swap 0 1) _ _ (fun j => by simp)
    rw [this]; ring
  simp only [h1, mul_add, add_div, Finset.sum_add_distrib, ← Finset.sum_div]
  rw [A_orth hU f g, A_orth hU f (fun j => g (Equiv.swap 0 1 j))]



lemma sum_comm3 {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (T : A → B → C → ℂ) :
    ∑ a, ∑ b, ∑ c, T a b c = ∑ b, ∑ c, ∑ a, T a b c := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_comm]

lemma bilin {P F : Type} [Fintype P] [Fintype F] (c : F → P → ℂ) (M : P → P → ℂ) :
    ∑ p, ∑ q, star (∑ f, c f p) * M p q * ∑ g, c g q =
      ∑ f, ∑ g, ∑ p, ∑ q, star (c f p) * M p q * c g q := by
  calc ∑ p, ∑ q, star (∑ f, c f p) * M p q * ∑ g, c g q
      = ∑ p, ∑ q, ∑ g, ∑ f, star (c f p) * M p q * c g q := by
        simp only [star_sum, Finset.sum_mul, Finset.mul_sum]
    _ = ∑ p, ∑ q, ∑ f, ∑ g, star (c f p) * M p q * c g q :=
        Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => Finset.sum_comm))
    _ = ∑ p, ∑ f, ∑ g, ∑ q, star (c f p) * M p q * c g q :=
        Finset.sum_congr rfl (fun p _ => sum_comm3 (fun q f g => star (c f p) * M p q * c g q))
    _ = _ := sum_comm3 (fun p f g => ∑ q, star (c f p) * M p q * c g q)

lemma qf_split' (X : (Fin 2 → S → Fin d) → ℂ) :
    star X ⬝ᵥ (Q0 d S *ᵥ X) =
      ∑ p : (Fin 2 → Fin d) × (Fin 2 → {s // s ≠ s₀} → Fin d),
        ∑ q : (Fin 2 → Fin d) × (Fin 2 → {s // s ≠ s₀} → Fin d),
          star (X ((sp2 s₀).symm p)) * (loc false p.1 q.1 * Q0 d {s // s ≠ s₀} p.2 q.2) *
            X ((sp2 s₀).symm q) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  rw [← (sp2 s₀).symm.sum_comp]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [← (sp2 s₀).symm.sum_comp]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  obtain ⟨α, x'⟩ := p
  obtain ⟨β, y'⟩ := q
  rw [Q0_split]; ring

/-- the exact first-SWAP identity -/
lemma main_id (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) :
    star (twoVec w) ⬝ᵥ (Q0 d S *ᵥ twoVec w) =
      ∑ f : Fin 2 → Fin d, ∑ g : Fin 2 → Fin d,
        ((if f = g then 1 else 0) + (if f = fun j => g (Equiv.swap 0 1 j) then 1 else 0)) / 2 *
          (star (Wf s₀ w U f) ⬝ᵥ (Q0 d {s // s ≠ s₀} *ᵥ Wf s₀ w U g)) := by
  rw [qf_split' (s₀ := s₀)]
  have hexp : ∀ p : (Fin 2 → Fin d) × (Fin 2 → {s // s ≠ s₀} → Fin d),
      twoVec w ((sp2 s₀).symm p) = ∑ f : Fin 2 → Fin d, (∏ j, U (p.1 j) (f j)) * Wf s₀ w U f p.2 := by
    intro p; obtain ⟨α, x'⟩ := p; exact twoVec_expand hU1 α x'
  simp only [hexp]
  have hb := bilin (fun f (p : (Fin 2 → Fin d) × (Fin 2 → {s // s ≠ s₀} → Fin d)) =>
      (∏ j, U (p.1 j) (f j)) * Wf s₀ w U f p.2)
    (fun p q => loc false p.1 q.1 * Q0 d {s // s ≠ s₀} p.2 q.2)
  beta_reduce at hb
  rw [hb]
  refine Finset.sum_congr rfl (fun f _ => Finset.sum_congr rfl (fun g _ => ?_))
  rw [← ell_eq hU2 f g]
  have hG : star (Wf s₀ w U f) ⬝ᵥ (Q0 d {s // s ≠ s₀} *ᵥ Wf s₀ w U g) =
      ∑ x' : Fin 2 → {s // s ≠ s₀} → Fin d, ∑ y' : Fin 2 → {s // s ≠ s₀} → Fin d,
        star (Wf s₀ w U f x') * Q0 d {s // s ≠ s₀} x' y' * Wf s₀ w U g y' := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x' _ => Finset.sum_congr rfl (fun y' _ => ?_))
    ring
  rw [hG, Finset.sum_mul]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  rw [Finset.sum_mul]
  have h2 : ∀ x' : Fin 2 → {s // s ≠ s₀} → Fin d,
      ∑ q : (Fin 2 → Fin d) × (Fin 2 → {s // s ≠ s₀} → Fin d),
        star ((∏ j, U (α j) (f j)) * Wf s₀ w U f x') *
          (loc false α q.1 * Q0 d {s // s ≠ s₀} x' q.2) *
          ((∏ j, U (q.1 j) (g j)) * Wf s₀ w U g q.2) =
      ∑ β : Fin 2 → Fin d, ∑ y' : Fin 2 → {s // s ≠ s₀} → Fin d,
        (star (∏ j, U (α j) (f j)) * loc false α β * ∏ j, U (β j) (g j)) *
          (star (Wf s₀ w U f x') * Q0 d {s // s ≠ s₀} x' y' * Wf s₀ w U g y') := by
    intro x'
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun β _ => Finset.sum_congr rfl (fun y' _ => ?_))
    rw [star_mul]; ring
  simp only [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun β _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x' _ => ?_)
  rw [Finset.mul_sum]

end decomp

end E40

namespace E40
open TolProdTest LQ

variable {d : ℕ} {S : Type} [Fintype S] [DecidableEq S]

section bound
variable (s₀ : S) (w : (S → Fin d) → ℂ)

noncomputable def Mw : Matrix (Fin d) ({s // s ≠ s₀} → Fin d) ℂ :=
  fun a y => w ((Equiv.funSplitAt s₀ (Fin d)).symm (a, y))

lemma Kw_psd : (Mw s₀ w * (Mw s₀ w)ᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose _

noncomputable def Uw : Matrix (Fin d) (Fin d) ℂ := ((Kw_psd s₀ w).1.eigenvectorUnitary : _)

noncomputable def lam : Fin d → ℝ := (Kw_psd s₀ w).1.eigenvalues

variable {s₀ w}

lemma Uw_mul_star : Uw s₀ w * (Uw s₀ w)ᴴ = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff.mp ((Kw_psd s₀ w).1.eigenvectorUnitary).2

lemma star_mul_Uw : (Uw s₀ w)ᴴ * Uw s₀ w = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.mp ((Kw_psd s₀ w).1.eigenvectorUnitary).2

lemma diag_eq : (Uw s₀ w)ᴴ * (Mw s₀ w * (Mw s₀ w)ᴴ) * Uw s₀ w =
    Matrix.diagonal (fun i => ((lam s₀ w i : ℝ) : ℂ)) := by
  have h := (Kw_psd s₀ w).1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  conv_lhs => rw [h]
  simp only [Uw, lam, ← Matrix.star_eq_conjTranspose]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff'.mp
    ((Kw_psd s₀ w).1.eigenvectorUnitary).2, Matrix.one_mul, Matrix.mul_assoc,
    Matrix.mem_unitaryGroup_iff'.mp ((Kw_psd s₀ w).1.eigenvectorUnitary).2, Matrix.mul_one]
  rfl

lemma lam_nonneg (i : Fin d) : 0 ≤ lam s₀ w i := (Kw_psd s₀ w).eigenvalues_nonneg i

lemma wi_eq (i : Fin d) (y : {s // s ≠ s₀} → Fin d) :
    wi s₀ w (Uw s₀ w) i y = ((Uw s₀ w)ᴴ * Mw s₀ w) i y := by
  simp [wi, Mw, Matrix.mul_apply, Matrix.conjTranspose_apply]

lemma innerW (i j : Fin d) :
    ∑ y, star (wi s₀ w (Uw s₀ w) i y) * wi s₀ w (Uw s₀ w) j y =
      if i = j then ((lam s₀ w i : ℝ) : ℂ) else 0 := by
  have h := congrFun (congrFun (diag_eq (s₀ := s₀) (w := w)) j) i
  have e : ((Uw s₀ w)ᴴ * (Mw s₀ w * (Mw s₀ w)ᴴ) * Uw s₀ w) =
      ((Uw s₀ w)ᴴ * Mw s₀ w) * ((Uw s₀ w)ᴴ * Mw s₀ w)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [e, Matrix.mul_apply, Matrix.diagonal_apply] at h
  simp only [Matrix.conjTranspose_apply] at h
  simp only [wi_eq]
  rw [show (∑ y, star (((Uw s₀ w)ᴴ * Mw s₀ w) i y) * ((Uw s₀ w)ᴴ * Mw s₀ w) j y) =
      ∑ y, ((Uw s₀ w)ᴴ * Mw s₀ w) j y * star (((Uw s₀ w)ᴴ * Mw s₀ w) i y) from
    Finset.sum_congr rfl (fun y _ => mul_comm _ _), h]
  by_cases hij : i = j
  · subst hij; simp
  · rw [if_neg (Ne.symm hij), if_neg hij]



lemma sum_lam : ∑ i, lam s₀ w i = ∑ x, ‖w x‖ ^ 2 := by
  have h1 : ((∑ i, lam s₀ w i : ℝ) : ℂ) = (Mw s₀ w * (Mw s₀ w)ᴴ).trace := by
    have := congrArg Matrix.trace (diag_eq (s₀ := s₀) (w := w))
    rw [Matrix.trace_diagonal] at this
    push_cast
    rw [← this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Uw_mul_star, Matrix.one_mul]
  have h2 : (Mw s₀ w * (Mw s₀ w)ᴴ).trace = ((∑ x, ‖w x‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Mw]
    rw [Complex.ofReal_sum, ← (Equiv.funSplitAt s₀ (Fin d)).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun y _ => ?_))
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  exact_mod_cast h1.trans h2

end bound

end E40

namespace E40
open TolProdTest LQ

variable {d : ℕ} {S : Type} [Fintype S] [DecidableEq S]

def swf (f : Fin 2 → Fin d) : Fin 2 → Fin d := fun j => f (Equiv.swap 0 1 j)

lemma swf_swf (f : Fin 2 → Fin d) : swf (swf f) = f := by
  funext j; simp [swf]

def swE : (Fin 2 → Fin d) ≃ (Fin 2 → Fin d) := ⟨swf, swf, swf_swf, swf_swf⟩

lemma swf_const (f : Fin 2 → Fin d) (h : f 0 = f 1) : swf f = f := by
  funext j; fin_cases j <;> simp [swf, h]

lemma sum_pairs (F : (Fin 2 → Fin d) → ℝ) :
    ∑ f, F f = ∑ a : Fin d, ∑ b : Fin d, F ![a, b] := by
  rw [← (piFinTwoEquiv fun _ => Fin d).symm.sum_comp, Fintype.sum_prod_type]
  rfl

section bound2
variable {s₀ : S} {w : (S → Fin d) → ℂ}

lemma innerWf (f g : Fin 2 → Fin d) :
    ∑ x', star (Wf s₀ w (Uw s₀ w) f x') * Wf s₀ w (Uw s₀ w) g x' =
      ∏ j, (if f j = g j then ((lam s₀ w (f j) : ℝ) : ℂ) else 0) := by
  simp only [Wf, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j y => star (wi s₀ w (Uw s₀ w) (f j) y) *
    wi s₀ w (Uw s₀ w) (g j) y)]
  exact Finset.prod_congr rfl (fun j _ => innerW (f j) (g j))

/-- the symmetrized vectors -/
noncomputable def Sv (s₀ : S) (w : (S → Fin d) → ℂ) (f : Fin 2 → Fin d) :
    (Fin 2 → {s // s ≠ s₀} → Fin d) → ℂ :=
  (1 / 2 : ℂ) • (Wf s₀ w (Uw s₀ w) f + Wf s₀ w (Uw s₀ w) (swf f))

lemma quad_Sv (f : Fin 2 → Fin d) (M : Matrix (Fin 2 → {s // s ≠ s₀} → Fin d)
    (Fin 2 → {s // s ≠ s₀} → Fin d) ℂ) :
    star (Sv s₀ w f) ⬝ᵥ (M *ᵥ Sv s₀ w f) =
      (1 / 4 : ℂ) * (star (Wf s₀ w (Uw s₀ w) f) ⬝ᵥ (M *ᵥ Wf s₀ w (Uw s₀ w) f) +
        star (Wf s₀ w (Uw s₀ w) f) ⬝ᵥ (M *ᵥ Wf s₀ w (Uw s₀ w) (swf f)) +
        star (Wf s₀ w (Uw s₀ w) (swf f)) ⬝ᵥ (M *ᵥ Wf s₀ w (Uw s₀ w) f) +
        star (Wf s₀ w (Uw s₀ w) (swf f)) ⬝ᵥ (M *ᵥ Wf s₀ w (Uw s₀ w) (swf f))) := by
  unfold Sv
  rw [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, star_add,
    Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
  simp only [smul_eq_mul]
  have : star (1 / 2 : ℂ) = 1 / 2 := by simp
  rw [this]; ring

end bound2

end E40

namespace E40
open TolProdTest LQ

variable {d : ℕ} {S : Type} [Fintype S] [DecidableEq S]

section bound3
variable {s₀ : S} {w : (S → Fin d) → ℂ}

lemma Wf_const (a : Fin d) : Wf s₀ w (Uw s₀ w) ![a, a] = twoVec (wi s₀ w (Uw s₀ w) a) := by
  funext x'
  simp only [Wf, twoVec]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  fin_cases j <;> rfl

lemma per_f_bound (f : Fin 2 → Fin d) :
    (star (Sv s₀ w f) ⬝ᵥ (Q0 d {s // s ≠ s₀} *ᵥ Sv s₀ w f)).re ≤
      if f 0 = f 1 then
        (star (Wf s₀ w (Uw s₀ w) f) ⬝ᵥ (Q0 d {s // s ≠ s₀} *ᵥ Wf s₀ w (Uw s₀ w) f)).re
      else lam s₀ w (f 0) * lam s₀ w (f 1) / 2 := by
  by_cases h : f 0 = f 1
  · rw [if_pos h]
    have hs : Sv s₀ w f = Wf s₀ w (Uw s₀ w) f := by
      unfold Sv; rw [swf_const f h]
      funext x'; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
    rw [hs]
  · rw [if_neg h]
    have hb := (Q0_bounds (Sv s₀ w f)).2
    have hq := quad_Sv (s₀ := s₀) (w := w) f 1
    simp only [Matrix.one_mulVec] at hq
    rw [hq] at hb
    have e1 : star (Wf s₀ w (Uw s₀ w) f) ⬝ᵥ Wf s₀ w (Uw s₀ w) f =
        ∏ j, (if f j = f j then ((lam s₀ w (f j) : ℝ) : ℂ) else 0) := innerWf f f
    have e2 : star (Wf s₀ w (Uw s₀ w) f) ⬝ᵥ Wf s₀ w (Uw s₀ w) (swf f) =
        ∏ j, (if f j = swf f j then ((lam s₀ w (f j) : ℝ) : ℂ) else 0) := innerWf f (swf f)
    have e3 : star (Wf s₀ w (Uw s₀ w) (swf f)) ⬝ᵥ Wf s₀ w (Uw s₀ w) f =
        ∏ j, (if swf f j = f j then ((lam s₀ w (swf f j) : ℝ) : ℂ) else 0) := innerWf (swf f) f
    have e4 : star (Wf s₀ w (Uw s₀ w) (swf f)) ⬝ᵥ Wf s₀ w (Uw s₀ w) (swf f) =
        ∏ j, (if swf f j = swf f j then ((lam s₀ w (swf f j) : ℝ) : ℂ) else 0) :=
      innerWf (swf f) (swf f)
    rw [e1, e2, e3, e4] at hb
    simp only [Fin.prod_univ_two, swf, Equiv.swap_apply_left, Equiv.swap_apply_right,
      if_true, h, Ne.symm h, if_false, mul_zero, zero_mul, add_zero] at hb
    have : ((1 / 4 : ℂ) * (((lam s₀ w (f 0) : ℝ) : ℂ) * ((lam s₀ w (f 1) : ℝ) : ℂ) +
        ((lam s₀ w (f 1) : ℝ) : ℂ) * ((lam s₀ w (f 0) : ℝ) : ℂ))).re =
        lam s₀ w (f 0) * lam s₀ w (f 1) / 2 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
      rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_mul,
        Complex.ofReal_re]
      ring
    linarith

end bound3

end E40

namespace E40
open TolProdTest LQ

variable {d : ℕ} {S : Type} [Fintype S] [DecidableEq S]

section bound4
variable {s₀ : S} {w : (S → Fin d) → ℂ}

noncomputable def Gq (s₀ : S) (w : (S → Fin d) → ℂ) (f g : Fin 2 → Fin d) : ℂ :=
  star (Wf s₀ w (Uw s₀ w) f) ⬝ᵥ (Q0 d {s // s ≠ s₀} *ᵥ Wf s₀ w (Uw s₀ w) g)

lemma Gq_def (f g : Fin 2 → Fin d) : Gq s₀ w f g =
    star (Wf s₀ w (Uw s₀ w) f) ⬝ᵥ (Q0 d {s // s ≠ s₀} *ᵥ Wf s₀ w (Uw s₀ w) g) := rfl

lemma step_bound :
    (star (twoVec w) ⬝ᵥ (Q0 d S *ᵥ twoVec w)).re ≤
      ∑ i, (star (twoVec (wi s₀ w (Uw s₀ w) i)) ⬝ᵥ
        (Q0 d {s // s ≠ s₀} *ᵥ twoVec (wi s₀ w (Uw s₀ w) i))).re +
      ((∑ i, lam s₀ w i) ^ 2 - ∑ i, lam s₀ w i ^ 2) / 2 := by
  rw [main_id (s₀ := s₀) (w := w) (U := Uw s₀ w) (Uw_mul_star (s₀ := s₀) (w := w))
    (star_mul_Uw (s₀ := s₀) (w := w))]
  simp only [← Gq_def]
  -- row sums
  have hrow : ∀ f : Fin 2 → Fin d, ∑ g : Fin 2 → Fin d,
      ((if f = g then 1 else 0) + (if f = fun j => g (Equiv.swap 0 1 j) then 1 else 0)) / 2 * Gq s₀ w f g
      = (Gq s₀ w f f + Gq s₀ w f (swf f)) / 2 := by
    intro f
    have hc : ∀ g : Fin 2 → Fin d, (f = fun j => g (Equiv.swap 0 1 j)) ↔ (g = swf f) := by
      intro g
      constructor
      · intro h; rw [h]; funext j; simp [swf]
      · intro h; rw [h]; funext j; simp [swf]
    simp only [hc, add_div, add_mul, Finset.sum_add_distrib, ite_div, ite_mul, zero_div, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  simp only [hrow]
  -- symmetrization
  have hsym : ∑ f : Fin 2 → Fin d, (Gq s₀ w f f + Gq s₀ w f (swf f)) / 2 =
      ∑ f : Fin 2 → Fin d, star (Sv s₀ w f) ⬝ᵥ (Q0 d {s // s ≠ s₀} *ᵥ Sv s₀ w f) := by
    simp only [quad_Sv, ← Gq_def]
    have r1 : ∑ f : Fin 2 → Fin d, Gq s₀ w (swf f) f = ∑ f : Fin 2 → Fin d, Gq s₀ w f (swf f) :=
      Fintype.sum_equiv swE _ _ (fun f => by simp only [swE, Equiv.coe_fn_mk, swf_swf])
    have r2 : ∑ f : Fin 2 → Fin d, Gq s₀ w (swf f) (swf f) = ∑ f : Fin 2 → Fin d, Gq s₀ w f f :=
      Fintype.sum_equiv swE _ _ (fun f => rfl)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      r1, r2, ← Finset.sum_div, Finset.sum_add_distrib]
    ring
  rw [hsym, Complex.re_sum]
  -- per-f bound and summation
  calc ∑ f : Fin 2 → Fin d, (star (Sv s₀ w f) ⬝ᵥ (Q0 d {s // s ≠ s₀} *ᵥ Sv s₀ w f)).re
      ≤ ∑ f : Fin 2 → Fin d, (if f 0 = f 1 then
          (star (Wf s₀ w (Uw s₀ w) f) ⬝ᵥ (Q0 d {s // s ≠ s₀} *ᵥ Wf s₀ w (Uw s₀ w) f)).re
          else lam s₀ w (f 0) * lam s₀ w (f 1) / 2) :=
        Finset.sum_le_sum (fun f _ => per_f_bound f)
    _ = _ := by
        rw [sum_pairs]
        have hsplit : ∀ a b : Fin d, (if (![a, b] : Fin 2 → Fin d) 0 = ![a, b] 1 then
            (star (Wf s₀ w (Uw s₀ w) ![a, b]) ⬝ᵥ
              (Q0 d {s // s ≠ s₀} *ᵥ Wf s₀ w (Uw s₀ w) ![a, b])).re
            else lam s₀ w ((![a, b] : Fin 2 → Fin d) 0) * lam s₀ w ((![a, b] : Fin 2 → Fin d) 1) / 2) =
            (if a = b then (star (twoVec (wi s₀ w (Uw s₀ w) a)) ⬝ᵥ
              (Q0 d {s // s ≠ s₀} *ᵥ twoVec (wi s₀ w (Uw s₀ w) a))).re - lam s₀ w a * lam s₀ w a / 2
              else 0) + lam s₀ w a * lam s₀ w b / 2 := by
          intro a b
          show (if a = b then _ else lam s₀ w a * lam s₀ w b / 2) = _
          by_cases hab : a = b
          · subst hab; rw [if_pos rfl, if_pos rfl, Wf_const]; ring
          · rw [if_neg hab, if_neg hab, zero_add]
        refine (Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => hsplit a b))).trans ?_
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        rw [Finset.sum_sub_distrib]
        have h1 : ∑ a : Fin d, ∑ b : Fin d, lam s₀ w a * lam s₀ w b / 2 = (∑ i, lam s₀ w i) ^ 2 / 2 := by
          rw [sq, Finset.sum_mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.sum_div]
        have h2 : ∑ a : Fin d, lam s₀ w a * lam s₀ w a / 2 = (∑ i, lam s₀ w i ^ 2) / 2 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          ring
        rw [h1, h2]
        ring

end bound4

end E40

namespace E40
open TolProdTest LQ

variable {d : ℕ}

/-- value of the quadratic form of `|w⟩⟨w|` at a vector `P` -/
lemma val_eq {X : Type} [Fintype X] (w P : X → ℂ) :
    (star P ⬝ᵥ (Matrix.vecMulVec w (star w) *ᵥ P)).re = ‖∑ y, star (w y) * P y‖ ^ 2 := by
  have h : star P ⬝ᵥ (Matrix.vecMulVec w (star w) *ᵥ P) =
      star (∑ y, star (w y) * P y) * (∑ y, star (w y) * P y) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, star_sum, star_mul,
      star_star, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    ring
  rw [h, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact Complex.ofReal_re _

/-- Cauchy–Schwarz -/
lemma cs {X : Type} [Fintype X] (a b : X → ℂ) :
    ‖∑ y, star (a y) * b y‖ ^ 2 ≤ (∑ y, ‖a y‖ ^ 2) * (∑ y, ‖b y‖ ^ 2) := by
  have h1 : ‖∑ y, star (a y) * b y‖ ≤ ∑ y, ‖a y‖ * ‖b y‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [norm_mul, norm_star]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun y => ‖a y‖) (fun y => ‖b y‖)
  have h0 : 0 ≤ ‖∑ y, star (a y) * b y‖ := norm_nonneg _
  calc ‖∑ y, star (a y) * b y‖ ^ 2 ≤ (∑ y, ‖a y‖ * ‖b y‖) ^ 2 := by gcongr
    _ ≤ _ := h2

variable {S : Type} [Fintype S] [DecidableEq S]

lemma prodVec_norm (π : S → Fin d → ℂ) (hπ : ∀ i, IsUnitVec (π i)) :
    ∑ y, ‖prodVec π y‖ ^ 2 = 1 := by
  simp only [prodVec, norm_prod, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun i a => ‖π i a‖ ^ 2)]
  exact Finset.prod_eq_one (fun i _ => hπ i)


lemma val_le (w : (S → Fin d) → ℂ) (π : S → Fin d → ℂ) (hπ : ∀ i, IsUnitVec (π i)) :
    (star (prodVec π) ⬝ᵥ (Matrix.vecMulVec w (star w) *ᵥ prodVec π)).re ≤ ∑ x, ‖w x‖ ^ 2 := by
  rw [val_eq]
  have := cs w (prodVec π)
  rw [prodVec_norm π hπ, mul_one] at this
  exact this

lemma fprod_bdd (w : (S → Fin d) → ℂ) :
    BddAbove {r : ℝ | ∃ π : S → Fin d → ℂ, (∀ i, IsUnitVec (π i)) ∧
      r = (star (prodVec π) ⬝ᵥ (Matrix.vecMulVec w (star w) *ᵥ prodVec π)).re} := by
  refine ⟨∑ x, ‖w x‖ ^ 2, ?_⟩
  rintro r ⟨π, hπ, rfl⟩
  exact val_le w π hπ

lemma fprod_nonneg (w : (S → Fin d) → ℂ) : 0 ≤ fprod (Matrix.vecMulVec w (star w)) := by
  unfold fprod
  apply Real.sSup_nonneg
  rintro r ⟨π, hπ, rfl⟩
  rw [val_eq]; positivity

lemma fprod_le_norm (w : (S → Fin d) → ℂ) :
    fprod (Matrix.vecMulVec w (star w)) ≤ ∑ x, ‖w x‖ ^ 2 := by
  unfold fprod
  apply Real.sSup_le
  · rintro r ⟨π, hπ, rfl⟩
    exact val_le w π hπ
  · positivity

lemma le_fprod (w : (S → Fin d) → ℂ) (π : S → Fin d → ℂ) (hπ : ∀ i, IsUnitVec (π i)) :
    ‖∑ y, star (w y) * prodVec π y‖ ^ 2 ≤ fprod (Matrix.vecMulVec w (star w)) := by
  unfold fprod
  refine le_csSup (fprod_bdd w) ⟨π, hπ, ?_⟩
  rw [val_eq]

end E40

namespace E40
open TolProdTest LQ

variable {d : ℕ}

/-- the elementary inequality behind the induction step -/
lemma elem (lam x : Fin d → ℝ) (ω : ℝ) (hl : ∀ i, 0 ≤ lam i) (hx0 : ∀ i, 0 ≤ x i)
    (hxl : ∀ i, x i ≤ lam i) (hxw : ∀ i, x i ≤ ω) :
    ∑ i, lam i ^ 2 + 2 * ∑ i, x i ^ 2 ≤ (∑ i, lam i) ^ 2 + 2 * ω ^ 2 := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp; positivity
  obtain ⟨i₁, -, hmax⟩ := Finset.exists_max_image Finset.univ lam
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
  set t := ∑ i, lam i with ht
  have hω0 : 0 ≤ ω := (hx0 i₁).trans (hxw i₁)
  have hsq_le : ∀ (s : Finset (Fin d)) (a : Fin d → ℝ), (∀ i, 0 ≤ a i) →
      ∑ i ∈ s, a i ^ 2 ≤ (∑ i ∈ s, a i) ^ 2 := by
    intro s a ha
    rw [sq (∑ i ∈ s, a i), Finset.sum_mul]
    refine Finset.sum_le_sum (fun i hi => ?_)
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => ha j) hi) (ha i)
  have hl1t : lam i₁ ≤ t := Finset.single_le_sum (fun j _ => hl j) (Finset.mem_univ i₁)
  by_cases hbig : t / 2 ≤ lam i₁
  · have e1 : ∑ i, lam i ^ 2 = lam i₁ ^ 2 + ∑ i ∈ Finset.univ.erase i₁, lam i ^ 2 :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i₁)).symm
    have e2 : ∑ i, x i ^ 2 = x i₁ ^ 2 + ∑ i ∈ Finset.univ.erase i₁, x i ^ 2 :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i₁)).symm
    have e3 : t = lam i₁ + ∑ i ∈ Finset.univ.erase i₁, lam i :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i₁)).symm
    have h1 := hsq_le (Finset.univ.erase i₁) lam hl
    have h2 : ∑ i ∈ Finset.univ.erase i₁, x i ^ 2 ≤ ∑ i ∈ Finset.univ.erase i₁, lam i ^ 2 :=
      Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (hx0 i) (hxl i) 2)
    have h3 : x i₁ ^ 2 ≤ ω ^ 2 := pow_le_pow_left₀ (hx0 i₁) (hxw i₁) 2
    set r := ∑ i ∈ Finset.univ.erase i₁, lam i
    have hr : r = t - lam i₁ := by linarith
    rw [hr] at h1
    rw [e1, e2]
    nlinarith
  · push_neg at hbig
    have h1 : ∑ i, lam i ^ 2 ≤ lam i₁ * t := by
      rw [ht, Finset.mul_sum]
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [sq]; exact mul_le_mul_of_nonneg_right (hmax i (Finset.mem_univ i)) (hl i)
    have h2 : ∑ i, x i ^ 2 ≤ ω * t := by
      rw [ht, Finset.mul_sum]
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [sq]
      calc x i * x i ≤ ω * x i := mul_le_mul_of_nonneg_right (hxw i) (hx0 i)
        _ ≤ ω * lam i := mul_le_mul_of_nonneg_left (hxl i) hω0
    have ht0 : 0 ≤ t := Finset.sum_nonneg (fun i _ => hl i)
    nlinarith [sq_nonneg (t - 2 * ω)]

end E40

namespace E40
open TolProdTest LQ

variable {d : ℕ} {S : Type} [Fintype S] [DecidableEq S]

lemma norm_wi (s₀ : S) (w : (S → Fin d) → ℂ) (i : Fin d) :
    ∑ y, ‖wi s₀ w (Uw s₀ w) i y‖ ^ 2 = lam s₀ w i := by
  have h := innerW (s₀ := s₀) (w := w) i i
  rw [if_pos rfl] at h
  have h2 : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [h2] at h
  exact_mod_cast h

/-- branch-overlap constraint -/
lemma branch_overlap (s₀ : S) (w : (S → Fin d) → ℂ) (i : Fin d) :
    fprod (Matrix.vecMulVec (wi s₀ w (Uw s₀ w) i) (star (wi s₀ w (Uw s₀ w) i))) ≤
      fprod (Matrix.vecMulVec w (star w)) := by
  conv_lhs => unfold fprod
  apply Real.sSup_le _ (fprod_nonneg w)
  rintro r ⟨π', hπ', rfl⟩
  rw [val_eq]
  -- the extended product state
  let π : S → Fin d → ℂ := fun s => if h : s = s₀ then (fun a => Uw s₀ w a i) else π' ⟨s, h⟩
  have hπ : ∀ s, IsUnitVec (π s) := by
    intro s
    by_cases h : s = s₀
    · have hU := congrFun (congrFun (star_mul_Uw (s₀ := s₀) (w := w)) i) i
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, if_true] at hU
      have : ∑ a, ‖Uw s₀ w a i‖ ^ 2 = 1 := by
        have h2 : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
          intro z
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp only [h2] at hU
        exact_mod_cast hU
      unfold IsUnitVec; simp only [π, dif_pos h]; exact this
    · unfold IsUnitVec; simp only [π, dif_neg h]; exact hπ' ⟨s, h⟩
  have key : ∑ y, star (w y) * prodVec π y =
      ∑ y, star (wi s₀ w (Uw s₀ w) i y) * prodVec π' y := by
    rw [← (Equiv.funSplitAt s₀ (Fin d)).symm.sum_comp, Fintype.sum_prod_type]
    simp only [wi, star_sum, star_mul, star_star, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun a _ => ?_))
    have hp : prodVec π ((Equiv.funSplitAt s₀ (Fin d)).symm (a, y)) =
        Uw s₀ w a i * prodVec π' y := by
      unfold prodVec
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ s₀]
      congr 1
      · simp [π, Equiv.funSplitAt, Equiv.piSplitAt]
      · refine Finset.prod_congr rfl (fun s _ => ?_)
        simp [π, Equiv.funSplitAt, Equiv.piSplitAt, s.2]
    rw [hp]; ring
  rw [← key]
  exact le_fprod w π hπ

/-- `Z(w) ≤ ‖w‖⁴` -/
lemma Z_le (w : (S → Fin d) → ℂ) :
    (star (twoVec w) ⬝ᵥ (Q0 d S *ᵥ twoVec w)).re ≤ (∑ x, ‖w x‖ ^ 2) ^ 2 := by
  refine (Q0_bounds (twoVec w)).2.trans (le_of_eq ?_)
  have h2 : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [dotProduct, Pi.star_apply, twoVec, star_prod, ← Finset.prod_mul_distrib, h2]
  rw [← Fintype.prod_sum (fun (_ : Fin 2) (z : S → Fin d) => ((‖w z‖ ^ 2 : ℝ) : ℂ))]
  rw [Fin.prod_univ_two, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re, sq]

end E40

namespace E40
open TolProdTest LQ

variable {d : ℕ}

theorem main_ineq (k : ℕ) : ∀ (S : Type) [Fintype S] [DecidableEq S], Fintype.card S = k →
    ∀ w : (S → Fin d) → ℂ,
      3 * zk (Matrix.vecMulVec w (star w)) 2 ≤
        2 * (∑ x, ‖w x‖ ^ 2) ^ 2 + fprod (Matrix.vecMulVec w (star w)) ^ 2 := by
  induction k with
  | zero =>
    intro S _ _ hS w
    haveI : IsEmpty S := Fintype.card_eq_zero_iff.mp hS
    rw [zk_eq]
    have hZ := Z_le w
    -- the overlap with the empty product state is the full norm
    have hF : ∑ x, ‖w x‖ ^ 2 ≤ fprod (Matrix.vecMulVec w (star w)) := by
      have h := le_fprod w (fun s => isEmptyElim s) (fun s => isEmptyElim s)
      have hp : ∀ y : S → Fin d, prodVec (fun s : S => (isEmptyElim s : Fin d → ℂ)) y = 1 := by
        intro y; unfold prodVec; exact Finset.prod_of_isEmpty _
      simp only [hp, mul_one] at h
      haveI : Unique (S → Fin d) := Pi.uniqueOfIsEmpty _
      rw [Fintype.sum_unique, norm_star] at h
      rw [Fintype.sum_unique]
      exact h
    have ht0 : 0 ≤ ∑ x, ‖w x‖ ^ 2 := by positivity
    nlinarith
  | succ k ih =>
    intro S _ _ hS w
    have hne : Nonempty S := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨s₀⟩ := hne
    have hcard : Fintype.card {s // s ≠ s₀} = k := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hS]; rfl
    have IH := ih {s // s ≠ s₀} hcard
    -- branch data
    have hZ' : ∀ i, 3 * (star (twoVec (wi s₀ w (Uw s₀ w) i)) ⬝ᵥ
        (Q0 d {s // s ≠ s₀} *ᵥ twoVec (wi s₀ w (Uw s₀ w) i))).re ≤
        2 * lam s₀ w i ^ 2 +
          fprod (Matrix.vecMulVec (wi s₀ w (Uw s₀ w) i) (star (wi s₀ w (Uw s₀ w) i))) ^ 2 := by
      intro i
      have := IH (wi s₀ w (Uw s₀ w) i)
      rw [zk_eq, norm_wi] at this
      exact this
    have hstep := step_bound (s₀ := s₀) (w := w)
    have helem := elem (lam s₀ w)
      (fun i => fprod (Matrix.vecMulVec (wi s₀ w (Uw s₀ w) i) (star (wi s₀ w (Uw s₀ w) i))))
      (fprod (Matrix.vecMulVec w (star w))) (lam_nonneg (s₀ := s₀) (w := w))
      (fun i => fprod_nonneg _)
      (fun i => (fprod_le_norm _).trans (le_of_eq (norm_wi s₀ w i)))
      (fun i => branch_overlap s₀ w i)
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hZ' i)
    rw [← Finset.mul_sum] at hsum
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    rw [zk_eq, ← sum_lam (s₀ := s₀) (w := w)]
    nlinarith

end E40

open TolProdTest in
theorem eq40_sol {S : Type} [Fintype S] [DecidableEq S] {d : ℕ} (hd : 2 ≤ d)
    (v : (S → Fin d) → ℂ) (hv : IsUnitVec v) :
    (1 - fprod (Matrix.vecMulVec v (star v)) ^ 2) / 3 ≤ 1 - zk (Matrix.vecMulVec v (star v)) 2 := by
  have h := E40.main_ineq (Fintype.card S) S rfl v
  unfold IsUnitVec at hv
  rw [hv] at h
  linarith

namespace L33
open TolProdTest LQ

variable {d : ℕ} {S : Type} [Fintype S] [DecidableEq S] {ι : Type} [Fintype ι] [DecidableEq ι]

section split
variable (C : S → ι) (c : ι)

/-- split of configurations into the block `c` and the rest -/
def spl (β : Type) : (S → β) ≃ ({i // C i = c} → β) × ({i // ¬ C i = c} → β) where
  toFun x := (fun b => x b.1, fun r => x r.1)
  invFun p := fun s => if h : C s = c then p.1 ⟨s, h⟩ else p.2 ⟨s, h⟩
  left_inv x := by
    funext s; by_cases h : C s = c <;> simp [h]
  right_inv p := by
    obtain ⟨u, z⟩ := p
    simp only [Prod.mk.injEq]
    constructor
    · funext b; simp [b.2]
    · funext r; simp [r.2]

def spl2 : (Fin 2 → S → Fin d) ≃ (Fin 2 → {i // C i = c} → Fin d) × (Fin 2 → {i // ¬ C i = c} → Fin d) where
  toFun x := (fun j b => x j b.1, fun j r => x j r.1)
  invFun p := fun j => (spl C c (Fin d)).symm (p.1 j, p.2 j)
  left_inv x := by
    funext j s; by_cases h : C s = c <;> simp [spl, h]
  right_inv p := by
    obtain ⟨u, z⟩ := p
    simp only [Prod.mk.injEq]
    constructor
    · funext j b; simp [spl, b.2]
    · funext j r; simp [spl, r.2]

lemma spl_symm_apply_B (β : Type) (u : {i // C i = c} → β) (z : {i // ¬ C i = c} → β)
    (b : {i // C i = c}) : (spl C c β).symm (u, z) b.1 = u b := by
  simp [spl, b.2]

lemma spl_symm_apply_R (β : Type) (u : {i // C i = c} → β) (z : {i // ¬ C i = c} → β)
    (r : {i // ¬ C i = c}) : (spl C c β).symm (u, z) r.1 = z r := by
  simp [spl, r.2]

end split

section blocks
variable {C : S → ι} {c : ι}

/-- the rest of a block-product vector -/
def Xr (x : ∀ c' : ι, ({i // C i = c'} → Fin d) → ℂ) (c : ι) :
    ({i // ¬ C i = c} → Fin d) → ℂ := fun z =>
  ∏ c' : {c' // c' ≠ c}, x c'.1 (fun i => z ⟨i.1, fun h => c'.2 (i.2.symm.trans h)⟩)

lemma blockProd_split (x : ∀ c' : ι, ({i // C i = c'} → Fin d) → ℂ)
    (u : {i // C i = c} → Fin d) (z : {i // ¬ C i = c} → Fin d) :
    blockProd C x ((spl C c (Fin d)).symm (u, z)) = x c u * Xr x c z := by
  unfold blockProd Xr
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ c]
  congr 1
  · congr 1; funext i; exact spl_symm_apply_B C c _ u z i
  · refine Finset.prod_congr rfl (fun c' _ => ?_)
    congr 1; funext i
    exact spl_symm_apply_R C c _ u z ⟨i.1, fun h => c'.2 (i.2.symm.trans h)⟩

/-- the embedding `u ↦ u ⊗ x_rest` -/
noncomputable def Vm (x : ∀ c' : ι, ({i // C i = c'} → Fin d) → ℂ) (c : ι) :
    Matrix (S → Fin d) ({i // C i = c} → Fin d) ℂ := Matrix.of fun s u =>
  if (spl C c (Fin d) s).1 = u then Xr x c (spl C c (Fin d) s).2 else 0

lemma Vm_mulVec (x : ∀ c' : ι, ({i // C i = c'} → Fin d) → ℂ) (v : ({i // C i = c} → Fin d) → ℂ)
    (s : S → Fin d) :
    (Vm x c *ᵥ v) s = v (spl C c (Fin d) s).1 * Xr x c (spl C c (Fin d) s).2 := by
  simp only [Matrix.mulVec, dotProduct, Vm, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  ring

lemma Vm_mulVec_update (x : ∀ c' : ι, ({i // C i = c'} → Fin d) → ℂ)
    (v : ({i // C i = c} → Fin d) → ℂ) :
    Vm x c *ᵥ v = blockProd C (Function.update x c v) := by
  funext s
  rw [Vm_mulVec]
  have hs : s = (spl C c (Fin d)).symm ((spl C c (Fin d) s).1, (spl C c (Fin d) s).2) := by
    simp
  conv_rhs => rw [hs]
  rw [blockProd_split]
  rw [Function.update_self]
  congr 1
  unfold Xr
  refine Finset.prod_congr rfl (fun c' _ => ?_)
  rw [Function.update_of_ne c'.2]

lemma blockProd_eq_Vm (x : ∀ c' : ι, ({i // C i = c'} → Fin d) → ℂ) :
    blockProd C x = Vm x c *ᵥ x c := by
  rw [Vm_mulVec_update, Function.update_eq_self]

end blocks

end L33

namespace L33
open TolProdTest LQ

variable {d : ℕ} {S : Type} [Fintype S] [DecidableEq S] {ι : Type} [Fintype ι] [DecidableEq ι]

lemma unit_entry_le {X : Type} [Fintype X] (v : X → ℂ) (hv : IsUnitVec v) (w : X) : ‖v w‖ ≤ 1 := by
  have h : ‖v w‖ ^ 2 ≤ 1 := by
    rw [← hv]
    exact Finset.single_le_sum (f := fun w => ‖v w‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ w)
  nlinarith [norm_nonneg (v w)]

lemma fC_bdd (C : S → ι) (ρ : Matrix (S → Fin d) (S → Fin d) ℂ) :
    BddAbove {r : ℝ | ∃ v : ∀ c : ι, ({i // C i = c} → Fin d) → ℂ, (∀ c, IsUnitVec (v c)) ∧
      r = (star (blockProd C v) ⬝ᵥ (ρ *ᵥ blockProd C v)).re} := by
  refine ⟨∑ x, ∑ y, ‖ρ x y‖, ?_⟩
  rintro r ⟨v, hv, rfl⟩
  have hb : ∀ x, ‖blockProd C v x‖ ≤ 1 := by
    intro x
    unfold blockProd
    rw [norm_prod]
    exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun c _ => unit_entry_le _ (hv c) _)
  refine (Complex.re_le_norm _).trans ?_
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun x _ => ?_))
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun y _ => ?_))
  rw [norm_mul, norm_mul, norm_star]
  have h1 := hb x
  have h2 := hb y
  have h3 := norm_nonneg (ρ x y)
  have h4 := norm_nonneg (blockProd C v x)
  have h5 := norm_nonneg (blockProd C v y)
  calc ‖blockProd C v x‖ * (‖ρ x y‖ * ‖blockProd C v y‖) ≤ 1 * (‖ρ x y‖ * 1) := by gcongr
    _ = ‖ρ x y‖ := by ring

lemma quad_conj {X Y : Type} [Fintype X] [Fintype Y] (V : Matrix X Y ℂ) (ρ : Matrix X X ℂ)
    (v : Y → ℂ) : star v ⬝ᵥ ((Vᴴ * ρ * V) *ᵥ v) = star (V *ᵥ v) ⬝ᵥ (ρ *ᵥ (V *ᵥ v)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]

lemma mul_vecMulVec' {X : Type} [Fintype X] (M : Matrix X X ℂ) (a b : X → ℂ) :
    M * Matrix.vecMulVec a b = Matrix.vecMulVec (M *ᵥ a) b := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k _ => ?_); ring

lemma vecMulVec_mul' {X : Type} [Fintype X] (M : Matrix X X ℂ) (a b : X → ℂ) :
    Matrix.vecMulVec a b * M = Matrix.vecMulVec a (b ᵥ* M) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.vecMul, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_); ring

section opt
variable {C : S → ι} {c : ι}

/-- the compressed operator `⟨x_{-c}|ρ|x_{-c}⟩` -/
noncomputable def Rm (x : ∀ c' : ι, ({i // C i = c'} → Fin d) → ℂ) (c : ι)
    (ρ : Matrix (S → Fin d) (S → Fin d) ℂ) : Matrix ({i // C i = c} → Fin d) ({i // C i = c} → Fin d) ℂ :=
  (Vm x c)ᴴ * ρ * Vm x c

lemma R_ge (ρ : Matrix (S → Fin d) (S → Fin d) ℂ) (hρ : ρ.PosSemidef)
    (x : ∀ c' : ι, ({i // C i = c'} → Fin d) → ℂ) (hx : ∀ c', IsUnitVec (x c'))
    (hopt : (star (blockProd C x) ⬝ᵥ (ρ *ᵥ blockProd C x)).re = fC C ρ) :
    (Rm x c ρ - ((fC C ρ : ℝ) : ℂ) • Matrix.vecMulVec (x c) (star (x c))).PosSemidef := by
  set R := Rm x c ρ with hRdef
  set f := fC C ρ with hfdef
  have hR : R.PosSemidef := hρ.conjTranspose_mul_mul_same (Vm x c)
  -- upper bound of the quadratic form
  have hle : ∀ v : ({i // C i = c} → Fin d) → ℂ,
      (star v ⬝ᵥ (R *ᵥ v)).re ≤ f * ∑ w, ‖v w‖ ^ 2 := by
    intro v
    set N := ∑ w, ‖v w‖ ^ 2 with hN
    have hN0 : 0 ≤ N := by positivity
    rcases eq_or_lt_of_le hN0 with h0 | hpos
    · have hv0 : v = 0 := by
        funext w
        have : ‖v w‖ ^ 2 = 0 := by
          have := Finset.sum_eq_zero_iff_of_nonneg (fun w (_ : w ∈ Finset.univ) =>
            (by positivity : 0 ≤ ‖v w‖ ^ 2)) |>.mp h0.symm w (Finset.mem_univ w)
          exact this
        simpa using this
      subst hv0; rw [← h0]; simp
    · set a : ℝ := (Real.sqrt N)⁻¹ with ha
      have hsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN0
      have hsqpos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hpos
      have hunit : IsUnitVec ((a : ℂ) • v) := by
        unfold IsUnitVec
        simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          mul_pow, ← Finset.mul_sum, ← hN]
        rw [abs_of_pos (inv_pos.mpr hsqpos), inv_pow, hsq, inv_mul_cancel₀ hpos.ne']
      have hmem : (star ((a : ℂ) • v) ⬝ᵥ (R *ᵥ ((a : ℂ) • v))).re ≤ f := by
        rw [hRdef, Rm, quad_conj, Vm_mulVec_update]
        apply le_csSup (fC_bdd C ρ)
        refine ⟨Function.update x c ((a : ℂ) • v), fun c' => ?_, rfl⟩
        by_cases hc : c' = c
        · subst hc; rw [Function.update_self]; exact hunit
        · rw [Function.update_of_ne hc]; exact hx c'
      have e : (star ((a : ℂ) • v) ⬝ᵥ (R *ᵥ ((a : ℂ) • v))).re =
          a ^ 2 * (star v ⬝ᵥ (R *ᵥ v)).re := by
        rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul]
        simp only [smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
        rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]; ring
      rw [e] at hmem
      have ha2 : a ^ 2 * N = 1 := by rw [ha, inv_pow, hsq, inv_mul_cancel₀ hpos.ne']
      have h3 := mul_le_mul_of_nonneg_left hmem hN0
      calc (star v ⬝ᵥ (R *ᵥ v)).re = (a ^ 2 * N) * (star v ⬝ᵥ (R *ᵥ v)).re := by rw [ha2, one_mul]
        _ = N * (a ^ 2 * (star v ⬝ᵥ (R *ᵥ v)).re) := by ring
        _ ≤ N * f := h3
        _ = f * N := by ring
  -- the optimizer value
  have hxc : star (x c) ⬝ᵥ (R *ᵥ x c) = (f : ℂ) := by
    have h1 : (star (x c) ⬝ᵥ (R *ᵥ x c)).re = f := by
      rw [hRdef, Rm, quad_conj, ← blockProd_eq_Vm]; exact hopt
    have h2 : (star (x c) ⬝ᵥ (R *ᵥ x c)).im = 0 := hR.1.im_star_dotProduct_mulVec_self (x c)
    exact Complex.ext (by simpa using h1) (by simpa using h2)
  -- `f - R ≥ 0`
  have hA : ((f : ℂ) • (1 : Matrix _ _ ℂ) - R).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun v => ?_)
    · unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hR.1.eq]
      simp only [Complex.star_def, Complex.conj_ofReal]
    · rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul]
      rw [Complex.nonneg_iff]
      have him : (star v ⬝ᵥ (R *ᵥ v)).im = 0 := hR.1.im_star_dotProduct_mulVec_self v
      have hvv : star v ⬝ᵥ v = ((∑ w, ‖v w‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hvv]
      simp only [Complex.sub_re, Complex.sub_im, smul_eq_mul, Complex.re_ofReal_mul,
        Complex.im_ofReal_mul, Complex.ofReal_re, Complex.ofReal_im, mul_zero, him, sub_zero]
      refine ⟨by linarith [hle v], ?_⟩
      simp
  have hev : R *ᵥ x c = (f : ℂ) • x c := by
    have h0 : star (x c) ⬝ᵥ (((f : ℂ) • (1 : Matrix _ _ ℂ) - R) *ᵥ x c) = 0 := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
        hxc]
      have hn : star (x c) ⬝ᵥ x c = 1 := by
        have := hx c
        unfold IsUnitVec at this
        simp only [dotProduct, Pi.star_apply]
        have e : ∀ w, star (x c w) * x c w = ((‖x c w‖ ^ 2 : ℝ) : ℂ) := by
          intro w; rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp only [e, ← Complex.ofReal_sum, this, Complex.ofReal_one]
      rw [hn, smul_eq_mul, mul_one, sub_self]
    have := (hA.dotProduct_mulVec_zero_iff (x c)).mp h0
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at this
    exact this.symm
  -- assemble
  set P := Matrix.vecMulVec (x c) (star (x c)) with hP
  have hn : star (x c) ⬝ᵥ x c = 1 := by
    have := hx c
    unfold IsUnitVec at this
    simp only [dotProduct, Pi.star_apply]
    have e : ∀ w, star (x c w) * x c w = ((‖x c w‖ ^ 2 : ℝ) : ℂ) := by
      intro w; rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [e, ← Complex.ofReal_sum, this, Complex.ofReal_one]
  have hRP : R * P = (f : ℂ) • P := by
    rw [hP, mul_vecMulVec', hev]
    ext i j; simp [Matrix.vecMulVec_apply, mul_assoc]
  have hPR : P * R = (f : ℂ) • P := by
    rw [hP, vecMulVec_mul']
    have : star (x c) ᵥ* R = (f : ℂ) • star (x c) := by
      conv_lhs => rw [← hR.1.eq]
      rw [← Matrix.star_mulVec, hev, star_smul]
      simp only [Complex.star_def, Complex.conj_ofReal]
    rw [this]
    ext i j; simp [Matrix.vecMulVec_apply]; ring
  have hPP : P * P = P := by
    rw [hP, mul_vecMulVec']
    have : Matrix.vecMulVec (x c) (star (x c)) *ᵥ x c = x c := by
      funext i
      simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct]
      rw [show ∑ j, x c i * star (x c) j * x c j = x c i * (star (x c) ⬝ᵥ x c) by
        rw [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => ?_); ring, hn, mul_one]
    rw [this]
  have hPh : Pᴴ = P := by
    rw [hP]; ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  have key : R - (f : ℂ) • P = (1 - P)ᴴ * R * (1 - P) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, hRP,
      hPR, Matrix.mul_smul, Matrix.smul_mul, hPP]
    abel
  rw [key]
  exact hR.conjTranspose_mul_mul_same _

end opt

end L33

namespace L33
open TolProdTest LQ

variable {d : ℕ} {S : Type} [Fintype S] [DecidableEq S] {ι : Type} [Fintype ι] [DecidableEq ι]

section fact
variable (C : S → ι) (c : ι)

/-- block part of `Λ_{C,c}` -/
noncomputable def Lc : Matrix (Fin 2 → {i // C i = c} → Fin d) (Fin 2 → {i // C i = c} → Fin d) ℂ :=
  symProjOn d (fun _ : {i // C i = c} => ()) Finset.univ 2 - qk {i // C i = c} d 2

/-- rest part of `Λ_{C,c}` -/
noncomputable def Pr : Matrix (Fin 2 → {i // ¬ C i = c} → Fin d) (Fin 2 → {i // ¬ C i = c} → Fin d) ℂ :=
  symProjOn d (fun r : {i // ¬ C i = c} => C r.1) (Finset.univ.erase c) 2

variable {C c}

lemma chi1 (εB : {i // C i = c} → Bool) (εR : {i // ¬ C i = c} → Bool) :
    chiR C {c} ((spl C c Bool).symm (εB, εR)) = chiR (fun _ : {i // C i = c} => ()) Finset.univ εB := by
  unfold chiR
  have hcard : (Finset.univ.filter fun i => C i = c ∧ (spl C c Bool).symm (εB, εR) i = true).card =
      (Finset.univ.filter fun b : {i // C i = c} => () = () ∧ εB b = true).card := by
    symm
    refine Finset.card_bij (fun b _ => b.1) ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact ⟨b.2, by rw [spl_symm_apply_B]; exact hb⟩
    · intro b1 _ b2 _ h; exact Subtype.ext h
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨⟨i, hi.1⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := hi.2
      rwa [show i = (⟨i, hi.1⟩ : {i // C i = c}).1 from rfl, spl_symm_apply_B] at this
  simp only [Finset.mem_singleton, forall_eq, Finset.mem_univ, forall_const, hcard]

lemma chi2 (εB : {i // C i = c} → Bool) (εR : {i // ¬ C i = c} → Bool) :
    chiR (id : S → S) (Finset.univ.filter fun i => C i = c) ((spl C c Bool).symm (εB, εR)) =
      chiR (id : {i // C i = c} → {i // C i = c}) Finset.univ εB := by
  rw [chiR_id, chiR_id]
  congr 1
  apply propext
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, true_implies]
  constructor
  · intro h b; have := h b.1 b.2; rwa [spl_symm_apply_B] at this
  · intro h i hi
    have := h ⟨i, hi⟩
    rwa [show i = (⟨i, hi⟩ : {i // C i = c}).1 from rfl, spl_symm_apply_B]

lemma chi3 (εB : {i // C i = c} → Bool) (εR : {i // ¬ C i = c} → Bool) :
    chiR C (Finset.univ.erase c) ((spl C c Bool).symm (εB, εR)) =
      chiR (fun r : {i // ¬ C i = c} => C r.1) (Finset.univ.erase c) εR := by
  unfold chiR
  have hcard : ∀ c' ∈ Finset.univ.erase c,
      (Finset.univ.filter fun i => C i = c' ∧ (spl C c Bool).symm (εB, εR) i = true).card =
      (Finset.univ.filter fun r : {i // ¬ C i = c} => C r.1 = c' ∧ εR r = true).card := by
    intro c' hc'
    have hne : c' ≠ c := Finset.ne_of_mem_erase hc'
    symm
    refine Finset.card_bij (fun r _ => r.1) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact ⟨hr.1, by rw [spl_symm_apply_R]; exact hr.2⟩
    · intro r1 _ r2 _ h; exact Subtype.ext h
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hic : ¬ C i = c := by rw [hi.1]; exact hne
      refine ⟨⟨i, hic⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := hi.2
      rw [show i = (⟨i, hic⟩ : {i // ¬ C i = c}).1 from rfl, spl_symm_apply_R] at this
      exact ⟨hi.1, this⟩
  congr 1
  apply propext
  constructor
  · intro h c' hc'; rw [← hcard c' hc']; exact h c' hc'
  · intro h c' hc'; rw [hcard c' hc']; exact h c' hc'

lemma piE_split (εB : {i // C i = c} → Bool) (εR : {i // ¬ C i = c} → Bool)
    (α β : Fin 2 → {i // C i = c} → Fin d) (z z' : Fin 2 → {i // ¬ C i = c} → Fin d) :
    piE d ((spl C c Bool).symm (εB, εR)) ((spl2 C c).symm (α, z)) ((spl2 C c).symm (β, z')) =
      piE d εB α β * piE d εR z z' := by
  simp only [piE, Matrix.of_apply]
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => C i = c)]
  congr 1
  · refine Finset.prod_congr rfl (fun b _ => ?_)
    rw [spl_symm_apply_B]
    congr 1 <;> funext j <;> exact spl_symm_apply_B C c _ _ _ b
  · refine Finset.prod_congr rfl (fun r _ => ?_)
    rw [spl_symm_apply_R]
    congr 1 <;> funext j <;> exact spl_symm_apply_R C c _ _ _ r

lemma lambda_fact (α β : Fin 2 → {i // C i = c} → Fin d) (z z' : Fin 2 → {i // ¬ C i = c} → Fin d) :
    lambdaCc d C c ((spl2 C c).symm (α, z)) ((spl2 C c).symm (β, z')) = Lc C c α β * Pr C c z z' := by
  unfold lambdaCc Lc Pr
  rw [symProjOn_eq, symProjOn_eq, symProjOn_eq, ← Finset.sum_sub_distrib]
  simp only [← sub_smul]
  rw [diag_mul]
  unfold qk symProjBlocks
  rw [symProjOn_eq, symProjOn_eq, symProjOn_eq, ← Finset.sum_sub_distrib]
  simp only [← sub_smul, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← (spl C c Bool).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun εB _ => Finset.sum_congr rfl (fun εR _ => ?_))
  rw [chi1, chi2, chi3, piE_split]
  ring

end fact

end L33

namespace L33
open TolProdTest LQ

variable {d : ℕ} {S : Type} [Fintype S] [DecidableEq S] {ι : Type} [Fintype ι] [DecidableEq ι]

lemma regPerm_fix {T : Type} [Fintype T] [DecidableEq T] (τ : T → Equiv.Perm (Fin 2))
    (X : (Fin 2 → T → Fin d) → ℂ) (hX : ∀ w, X (fun j i => w (τ i j) i) = X w) :
    regPermOp d τ *ᵥ X = X := by
  funext w
  simp only [Matrix.mulVec, dotProduct, regPermOp, Matrix.of_apply]
  have hc : ∀ y : Fin 2 → T → Fin d, (w = fun j i => y ((τ i).symm j) i) ↔
      (y = fun j i => w (τ i j) i) := by
    intro y
    constructor
    · intro h; subst h; funext j i; simp
    · intro h; subst h; funext j i; simp
  simp only [hc, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact hX w

lemma symProj_fix {T κ : Type} [Fintype T] [DecidableEq T] [Fintype κ] [DecidableEq κ]
    (D : T → κ) (Tset : Finset κ) (X : (Fin 2 → T → Fin d) → ℂ)
    (hX : ∀ σ : κ → Equiv.Perm (Fin 2), ∀ w,
      X (fun j i => w ((if D i ∈ Tset then σ (D i) else 1) j) i) = X w) :
    symProjOn d D Tset 2 *ᵥ X = X := by
  unfold symProjOn
  rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
  simp only [fun σ => regPerm_fix _ X (hX σ)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  push_cast
  rw [inv_mul_cancel₀ (pow_ne_zero _ (by norm_num)), one_smul]


section fixes
variable {C : S → ι} {c : ι}

/-- two-copy of the rest vector -/
noncomputable def X2 (x : ∀ c' : ι, ({i // C i = c'} → Fin d) → ℂ) (c : ι) :
    (Fin 2 → {i // ¬ C i = c} → Fin d) → ℂ := fun w => ∏ j, Xr x c (w j)

lemma Pr_fix (x : ∀ c' : ι, ({i // C i = c'} → Fin d) → ℂ) :
    Pr C c *ᵥ X2 x c = X2 x c := by
  unfold Pr
  apply symProj_fix
  intro σ w
  unfold X2 Xr
  rw [Finset.prod_comm, Finset.prod_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (j : Fin 2) (c'' : {c' // c' ≠ c}) => x c''.1 (fun i => w j ⟨i.1, _⟩))]
  refine Finset.prod_congr rfl (fun c'' _ => ?_)
  have hτ : ∀ (i : {i // C i = c''.1}) (j : Fin 2),
      (if C (⟨i.1, fun h => c''.2 (i.2.symm.trans h)⟩ : {i // ¬ C i = c}).1 ∈ Finset.univ.erase c
        then σ (C (⟨i.1, fun h => c''.2 (i.2.symm.trans h)⟩ : {i // ¬ C i = c}).1) else 1) j =
        σ c''.1 j := by
    intro i j
    have hmem' : c''.1 ∈ Finset.univ.erase c := Finset.mem_erase.mpr ⟨c''.2, Finset.mem_univ _⟩
    simp only [i.2, hmem', if_true]
  simp only [hτ]
  exact Fintype.prod_equiv (σ c''.1) _ _ (fun j => rfl)

/-- two-copy of a block vector -/
def twoB (v : ({i // C i = c} → Fin d) → ℂ) : (Fin 2 → {i // C i = c} → Fin d) → ℂ :=
  fun w => ∏ j, v (w j)

lemma QB_fix (v : ({i // C i = c} → Fin d) → ℂ) :
    symProjOn d (fun _ : {i // C i = c} => ()) Finset.univ 2 *ᵥ twoB v = twoB v := by
  apply symProj_fix
  intro σ w
  unfold twoB
  simp only [Finset.mem_univ, if_true]
  exact Fintype.prod_equiv (σ ()) _ _ (fun j => rfl)

lemma chiR_sq {T κ : Type} [Fintype T] [DecidableEq T] [Fintype κ] [DecidableEq κ] (D : T → κ)
    (Tset : Finset κ) (ε : T → Bool) : chiR D Tset ε * chiR D Tset ε = chiR D Tset ε := by
  unfold chiR; split_ifs <;> norm_num

lemma Pr_herm : (Pr (d := d) C c)ᴴ = Pr C c := by
  unfold Pr
  rw [symProjOn_eq, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl (fun ε _ => ?_)
  rw [Matrix.conjTranspose_smul, piE_conjTranspose]
  simp [Complex.star_def, Complex.conj_ofReal]

lemma Pr_idem : Pr (d := d) C c * Pr C c = Pr C c := by
  unfold Pr
  rw [symProjOn_eq, diag_mul]
  refine Finset.sum_congr rfl (fun ε _ => ?_)
  rw [← Complex.ofReal_mul, chiR_sq]

lemma Lc_eq : Lc (d := d) C c =
    ∑ ε : {i // C i = c} → Bool, (((chiR (fun _ : {i // C i = c} => ()) Finset.univ ε -
      chiR (id : {i // C i = c} → {i // C i = c}) Finset.univ ε : ℝ)) : ℂ) • piE d ε := by
  unfold Lc qk symProjBlocks
  rw [symProjOn_eq, symProjOn_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun ε _ => ?_)
  rw [← sub_smul]; push_cast; rfl

lemma Lc_psd : (Lc (d := d) C c).PosSemidef := by
  rw [Lc_eq]
  apply diag_posSemidef
  intro ε
  rw [chiR_id]
  unfold chiR
  by_cases h : ∀ i ∈ (Finset.univ : Finset {i // C i = c}), ε i = false
  · have h0 : ∀ u ∈ (Finset.univ : Finset Unit),
        Even (Finset.univ.filter fun i : {i // C i = c} => () = u ∧ ε i = true).card := by
      intro u _
      have : (Finset.univ.filter fun i : {i // C i = c} => () = u ∧ ε i = true) = ∅ := by
        ext i; simp [h i (Finset.mem_univ i)]
      rw [this]; simp
    rw [if_pos h0, if_pos h]; norm_num
  · rw [if_neg h]; split_ifs <;> norm_num

end fixes

end L33

namespace L33
open TolProdTest LQ

variable {d : ℕ} {S : Type} [Fintype S] [DecidableEq S] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- configurations as block configurations -/
def blockEquiv (C : S → ι) : (S → Fin d) ≃ (∀ c : ι, {i // C i = c} → Fin d) where
  toFun s c i := s i.1
  invFun g i := g (C i) ⟨i, rfl⟩
  left_inv s := rfl
  right_inv g := by
    funext c i
    obtain ⟨i, hi⟩ := i
    subst hi
    rfl

lemma norm_blockProd (C : S → ι) (x : ∀ c : ι, ({i // C i = c} → Fin d) → ℂ) :
    ∑ s, ‖blockProd C x s‖ ^ 2 = ∏ c, ∑ u, ‖x c u‖ ^ 2 := by
  calc ∑ s, ‖blockProd C x s‖ ^ 2 = ∑ s, ∏ c, ‖x c (blockEquiv C s c)‖ ^ 2 := by
        simp only [blockProd, norm_prod, ← Finset.prod_pow]; rfl
    _ = ∑ g : (∀ c : ι, {i // C i = c} → Fin d), ∏ c, ‖x c (g c)‖ ^ 2 :=
        (blockEquiv C).sum_comp (fun g => ∏ c, ‖x c (g c)‖ ^ 2)
    _ = ∏ c, ∑ u, ‖x c u‖ ^ 2 := (Fintype.prod_sum (fun c u => ‖x c u‖ ^ 2)).symm

lemma normsq_eq_dot {X : Type} [Fintype X] (v : X → ℂ) :
    star v ⬝ᵥ v = ((∑ w, ‖v w‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

section norms
variable {C : S → ι} {c : ι}

lemma norm_Xr (x : ∀ c' : ι, ({i // C i = c'} → Fin d) → ℂ) (hx : ∀ c', IsUnitVec (x c')) :
    ∑ z, ‖Xr x c z‖ ^ 2 = 1 := by
  have h1 := norm_blockProd C x
  rw [Finset.prod_eq_one (fun c' _ => hx c')] at h1
  rw [← (spl C c (Fin d)).symm.sum_comp, Fintype.sum_prod_type] at h1
  simp only [blockProd_split, norm_mul, mul_pow] at h1
  rw [← Finset.sum_mul_sum, hx c, one_mul] at h1
  exact h1

lemma norm_X2 (x : ∀ c' : ι, ({i // C i = c'} → Fin d) → ℂ) (hx : ∀ c', IsUnitVec (x c')) :
    star (X2 x c) ⬝ᵥ X2 x c = 1 := by
  rw [normsq_eq_dot]
  unfold X2
  simp only [norm_prod, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun (_ : Fin 2) z => ‖Xr x c z‖ ^ 2)]
  simp [norm_Xr x hx]

lemma norm_twoB (v : ({i // C i = c} → Fin d) → ℂ) (hv : IsUnitVec v) :
    star (twoB v) ⬝ᵥ twoB v = 1 := by
  rw [normsq_eq_dot]
  unfold twoB
  simp only [norm_prod, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun (_ : Fin 2) z => ‖v z‖ ^ 2)]
  unfold IsUnitVec at hv
  simp [hv]

end norms

end L33

namespace L33
open TolProdTest LQ
open scoped Kronecker

variable {d : ℕ} {S : Type} [Fintype S] [DecidableEq S] {ι : Type} [Fintype ι] [DecidableEq ι]

lemma trace_mul_vecMulVec {X : Type} [Fintype X] (A : Matrix X X ℂ) (a : X → ℂ) :
    (A * Matrix.vecMulVec a (star a)).trace = star a ⬝ᵥ (A *ᵥ a) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_)); ring

lemma trace_mul_psd {X : Type} [Fintype X] (A B : Matrix X X ℂ) (hA : A.PosSemidef)
    (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  obtain ⟨m, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hB
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_nonneg (fun i _ => ?_)
  rw [trace_mul_vecMulVec]
  exact hA.re_dotProduct_nonneg (v i)

lemma tensorPow2_eq {X : Type} [Fintype X] (M : Matrix X X ℂ) :
    ShadowTomography.UpperBound.tensorPow M 2 =
      (M ⊗ₖ M).submatrix (piFinTwoEquiv fun _ => X) (piFinTwoEquiv fun _ => X) := by
  ext x y
  simp [ShadowTomography.UpperBound.tensorPow, Matrix.kroneckerMap_apply, Fin.prod_univ_two]

lemma tensorPow2_psd {X : Type} [Fintype X] [DecidableEq X] (M : Matrix X X ℂ) (hM : M.PosSemidef) :
    (ShadowTomography.UpperBound.tensorPow M 2).PosSemidef := by
  rw [tensorPow2_eq]
  exact (hM.kronecker hM).submatrix _

section W
variable {C : S → ι} {c : ι}

noncomputable def Wm (x : ∀ c' : ι, ({i // C i = c'} → Fin d) → ℂ) (c : ι) :
    Matrix (Fin 2 → S → Fin d) (Fin 2 → {i // C i = c} → Fin d) ℂ :=
  Matrix.of fun w α => ∏ j, Vm x c (w j) (α j)

lemma Wm_apply (x : ∀ c' : ι, ({i // C i = c'} → Fin d) → ℂ) (w : Fin 2 → S → Fin d)
    (α : Fin 2 → {i // C i = c} → Fin d) :
    Wm x c w α = if (spl2 C c w).1 = α then X2 x c (spl2 C c w).2 else 0 := by
  simp only [Wm, Vm, X2, Matrix.of_apply]
  by_cases h : (spl2 C c w).1 = α
  · rw [if_pos h]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    have : (spl C c (Fin d) (w j)).1 = α j := by rw [← h]; rfl
    rw [if_pos this]; rfl
  · rw [if_neg h]
    have : ∃ j, ¬ (spl C c (Fin d) (w j)).1 = α j := by
      by_contra hc
      push_neg at hc
      exact h (funext fun j => hc j)
    obtain ⟨j, hj⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [if_neg hj])

lemma WTW (x : ∀ c' : ι, ({i // C i = c'} → Fin d) → ℂ) (ρ : Matrix (S → Fin d) (S → Fin d) ℂ) :
    (Wm x c)ᴴ * ShadowTomography.UpperBound.tensorPow ρ 2 * Wm x c =
      ShadowTomography.UpperBound.tensorPow (Rm x c ρ) 2 := by
  ext α β
  have lhs : ((Wm x c)ᴴ * ShadowTomography.UpperBound.tensorPow ρ 2 * Wm x c) α β =
      ∑ y : Fin 2 → S → Fin d, ∑ w : Fin 2 → S → Fin d,
        ∏ j, (star (Vm x c (w j) (α j)) * ρ (w j) (y j) * Vm x c (y j) (β j)) := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [Matrix.conjTranspose_apply]
    simp only [Wm, Matrix.of_apply, ShadowTomography.UpperBound.tensorPow, star_prod,
      Finset.prod_mul_distrib]
  have rhs : ShadowTomography.UpperBound.tensorPow (Rm x c ρ) 2 α β =
      ∑ y : Fin 2 → S → Fin d, ∑ w : Fin 2 → S → Fin d,
        ∏ j, (star (Vm x c (w j) (α j)) * ρ (w j) (y j) * Vm x c (y j) (β j)) := by
    have e : ∀ j, Rm x c ρ (α j) (β j) = ∑ s', ∑ s, star (Vm x c s (α j)) * ρ s s' * Vm x c s' (β j) := by
      intro j
      rw [Rm, Matrix.mul_apply]
      refine Finset.sum_congr rfl (fun s' _ => ?_)
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [Matrix.conjTranspose_apply]
    show ∏ j, Rm x c ρ (α j) (β j) = _
    simp only [e]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Fintype.prod_sum]
  rw [lhs, rhs]

lemma WLW_apply (x : ∀ c' : ι, ({i // C i = c'} → Fin d) → ℂ)
    (M : Matrix (Fin 2 → {i // C i = c} → Fin d) (Fin 2 → {i // C i = c} → Fin d) ℂ)
    (w w' : Fin 2 → S → Fin d) :
    (Wm x c * M * (Wm x c)ᴴ) w w' =
      M (spl2 C c w).1 (spl2 C c w').1 * (X2 x c (spl2 C c w).2 * star (X2 x c (spl2 C c w').2)) := by
  have hst : ∀ (p : Prop) [Decidable p] (a : ℂ), star (if p then a else 0) = if p then star a else 0 :=
    fun p _ a => by split_ifs <;> simp
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Wm_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, hst, mul_ite, mul_zero, Finset.sum_ite_eq']
  ring

end W

end L33

namespace L33
open TolProdTest LQ
open scoped Kronecker

variable {d : ℕ} {S : Type} [Fintype S] [DecidableEq S] {ι : Type} [Fintype ι] [DecidableEq ι]

section part29
variable {C : S → ι} {c : ι}

lemma PX_psd (x : ∀ c' : ι, ({i // C i = c'} → Fin d) → ℂ) (hx : ∀ c', IsUnitVec (x c')) :
    (Pr (d := d) C c - Matrix.vecMulVec (X2 x c) (star (X2 x c))).PosSemidef := by
  set P := Matrix.vecMulVec (X2 x c) (star (X2 x c)) with hP
  have hPh : Pᴴ = P := by rw [hP]; ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  have h1 : Pr C c * P = P := by rw [hP, mul_vecMulVec', Pr_fix]
  have h2 : P * Pr C c = P := by
    rw [hP, vecMulVec_mul']
    have : star (X2 x c) ᵥ* Pr C c = star (X2 x c) := by
      conv_lhs => rw [← Pr_herm]
      rw [← Matrix.star_mulVec, Pr_fix]
    rw [this]
  have h3 : P * P = P := by
    rw [hP, mul_vecMulVec']
    have : Matrix.vecMulVec (X2 x c) (star (X2 x c)) *ᵥ X2 x c = X2 x c := by
      funext i
      simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct]
      rw [show ∑ j, X2 x c i * star (X2 x c) j * X2 x c j = X2 x c i * (star (X2 x c) ⬝ᵥ X2 x c) by
        rw [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => ?_); ring,
        norm_X2 x hx, mul_one]
    rw [this]
  have key : Pr (d := d) C c - P = (Pr C c - P)ᴴ * (Pr C c - P) := by
    rw [Matrix.conjTranspose_sub, Pr_herm, hPh, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Pr_idem, h1, h2, h3]
    abel
  rw [key]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma lambda_sub (x : ∀ c' : ι, ({i // C i = c'} → Fin d) → ℂ) :
    lambdaCc d C c - Wm x c * Lc (d := d) C c * (Wm x c)ᴴ =
      (Lc (d := d) C c ⊗ₖ (Pr (d := d) C c - Matrix.vecMulVec (X2 x c) (star (X2 x c)))).submatrix
        (spl2 C c) (spl2 C c) := by
  ext w w'
  rw [Matrix.sub_apply, WLW_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.sub_apply, Matrix.vecMulVec_apply]
  have hw : w = (spl2 C c).symm ((spl2 C c w).1, (spl2 C c w).2) := by simp
  have hw' : w' = (spl2 C c).symm ((spl2 C c w').1, (spl2 C c w').2) := by simp
  conv_lhs => rw [hw, hw']
  rw [lambda_fact]
  simp only [Prod.mk.eta, Equiv.apply_symm_apply, Pi.star_apply]
  ring

lemma part29 (hd : 2 ≤ d) (ρ : Matrix (S → Fin d) (S → Fin d) ℂ) (hρ : ρ.PosSemidef)
    (x : ∀ c' : ι, ({i // C i = c'} → Fin d) → ℂ) (hx : ∀ c', IsUnitVec (x c'))
    (hopt : (star (blockProd C x) ⬝ᵥ (ρ *ᵥ blockProd C x)).re = fC C ρ) :
    fC C ρ ^ 2 / 3 * (1 - fprod (Matrix.vecMulVec (x c) (star (x c))) ^ 2) ≤
      (lambdaCc d C c * ShadowTomography.UpperBound.tensorPow ρ 2).trace.re := by
  set T := ShadowTomography.UpperBound.tensorPow ρ 2 with hT
  have hTpsd : T.PosSemidef := tensorPow2_psd ρ hρ
  set f := fC C ρ with hf
  have hf0 : 0 ≤ f := by rw [← hopt]; exact hρ.re_dotProduct_nonneg _
  set R := Rm x c ρ with hR
  have hRpsd : R.PosSemidef := hρ.conjTranspose_mul_mul_same (Vm x c)
  set P := Matrix.vecMulVec (x c) (star (x c)) with hP
  have hPpsd : P.PosSemidef := Matrix.posSemidef_vecMulVec_self_star (x c)
  have hRP : (R - (f : ℂ) • P).PosSemidef := R_ge ρ hρ x hx hopt
  -- step 1: drop the rest projector
  have s1 : (Wm x c * Lc (d := d) C c * (Wm x c)ᴴ * T).trace.re ≤ (lambdaCc d C c * T).trace.re := by
    have hpsd : (lambdaCc d C c - Wm x c * Lc (d := d) C c * (Wm x c)ᴴ).PosSemidef := by
      rw [lambda_sub]
      exact (Lc_psd.kronecker (PX_psd x hx)).submatrix _
    have := trace_mul_psd _ _ hpsd hTpsd
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at this
    linarith
  -- step 2: compress
  have s2 : (Wm x c * Lc (d := d) C c * (Wm x c)ᴴ * T).trace =
      (Lc (d := d) C c * ShadowTomography.UpperBound.tensorPow R 2).trace := by
    rw [← WTW, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, Matrix.mul_assoc (Lc (d := d) C c)]
  -- step 3: R ≥ f P
  have s3 : f ^ 2 * (Lc (d := d) C c * ShadowTomography.UpperBound.tensorPow P 2).trace.re ≤
      (Lc (d := d) C c * ShadowTomography.UpperBound.tensorPow R 2).trace.re := by
    have hpsd : (ShadowTomography.UpperBound.tensorPow R 2 -
        ((f ^ 2 : ℝ) : ℂ) • ShadowTomography.UpperBound.tensorPow P 2).PosSemidef := by
      have e : ShadowTomography.UpperBound.tensorPow R 2 -
          ((f ^ 2 : ℝ) : ℂ) • ShadowTomography.UpperBound.tensorPow P 2 =
          ((R - (f : ℂ) • P) ⊗ₖ R + ((f : ℂ) • P) ⊗ₖ (R - (f : ℂ) • P)).submatrix
            (piFinTwoEquiv fun _ => _) (piFinTwoEquiv fun _ => _) := by
        ext a b
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.submatrix_apply, Matrix.add_apply,
          Matrix.kroneckerMap_apply, ShadowTomography.UpperBound.tensorPow, Fin.prod_univ_two,
          smul_eq_mul, piFinTwoEquiv_apply]
        push_cast; ring
      rw [e]
      refine (Matrix.PosSemidef.add (hRP.kronecker hRpsd) ?_).submatrix _
      exact (hPpsd.smul (by exact_mod_cast hf0)).kronecker hRP
    have := trace_mul_psd _ _ (Lc_psd (d := d) (C := C) (c := c)) hpsd
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul, Complex.re_ofReal_mul] at this
    linarith
  -- step 4: the block value
  have s4 : (Lc (d := d) C c * ShadowTomography.UpperBound.tensorPow P 2).trace.re =
      1 - zk (Matrix.vecMulVec (x c) (star (x c))) 2 := by
    have eP : ShadowTomography.UpperBound.tensorPow P 2 =
        Matrix.vecMulVec (twoB (x c)) (star (twoB (x c))) := by
      ext a b
      simp only [ShadowTomography.UpperBound.tensorPow, hP, Matrix.vecMulVec_apply, twoB,
        Pi.star_apply, star_prod, Finset.prod_mul_distrib]
    rw [eP, trace_mul_vecMulVec, Lc, Matrix.sub_mulVec, dotProduct_sub, QB_fix, norm_twoB _ (hx c),
      E40.zk_eq, ← E40.qk_two]
    rfl
  have h40 := eq40_sol hd (x c) (hx c)
  rw [s2] at s1
  rw [s4] at s3
  have hf2 : 0 ≤ f ^ 2 := sq_nonneg f
  nlinarith

end part29

end L33

namespace L33
open TolProdTest LQ

variable {d : ℕ} {S : Type} [Fintype S] [DecidableEq S] {κ : Type} [Fintype κ] [DecidableEq κ]

/-- the quadratic-form value of a block family -/
noncomputable def bval (D : S → κ) (ρ : Matrix (S → Fin d) (S → Fin d) ℂ)
    (x : ∀ k : κ, ({i // D i = k} → Fin d) → ℂ) : ℝ :=
  (star (blockProd D x) ⬝ᵥ (ρ *ᵥ blockProd D x)).re

lemma bval_le_fC (D : S → κ) (ρ : Matrix (S → Fin d) (S → Fin d) ℂ)
    (x : ∀ k : κ, ({i // D i = k} → Fin d) → ℂ) (hx : ∀ k, IsUnitVec (x k)) :
    bval D ρ x ≤ fC D ρ :=
  le_csSup (fC_bdd D ρ) ⟨x, hx, rfl⟩

lemma continuous_bval (D : S → κ) (ρ : Matrix (S → Fin d) (S → Fin d) ℂ) :
    Continuous (bval D ρ) := by
  unfold bval blockProd
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  fun_prop

/-- existence of an optimizer -/
lemma exists_opt (hd : 1 ≤ d) (D : S → κ) (ρ : Matrix (S → Fin d) (S → Fin d) ℂ) :
    ∃ x : ∀ k : κ, ({i // D i = k} → Fin d) → ℂ, (∀ k, IsUnitVec (x k)) ∧ bval D ρ x = fC D ρ := by
  set K : Set (∀ k : κ, ({i // D i = k} → Fin d) → ℂ) :=
    Set.pi Set.univ (fun k => {v | IsUnitVec v}) with hK
  have hcomp : IsCompact K := by
    apply isCompact_univ_pi
    intro k
    apply Metric.isCompact_of_isClosed_isBounded
    · have : {v : ({i // D i = k} → Fin d) → ℂ | IsUnitVec v} =
          (fun v => ∑ w, ‖v w‖ ^ 2) ⁻¹' {1} := rfl
      rw [this]
      exact isClosed_singleton.preimage (by fun_prop)
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1, fun v hv => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro w
      exact L33.unit_entry_le v hv w
  have hne : K.Nonempty := by
    refine ⟨fun k w => if w = (fun _ => ⟨0, hd⟩) then 1 else 0, fun k _ => ?_⟩
    show IsUnitVec _
    unfold IsUnitVec
    rw [Finset.sum_eq_single (fun _ => (⟨0, hd⟩ : Fin d))]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  obtain ⟨x, hxK, hmax⟩ := hcomp.exists_isMaxOn hne (continuous_bval D ρ).continuousOn
  refine ⟨x, fun k => hxK k (Set.mem_univ k), ?_⟩
  apply le_antisymm (bval_le_fC D ρ x (fun k => hxK k (Set.mem_univ k)))
  apply csSup_le
  · exact ⟨_, x, fun k => hxK k (Set.mem_univ k), rfl⟩
  · rintro r ⟨y, hy, rfl⟩
    exact hmax (show y ∈ K from fun k _ => hy k)

end L33

namespace L33
open TolProdTest LQ

variable {d : ℕ} {S : Type} [Fintype S] [DecidableEq S]

lemma unit_on_empty {X : Type} [Fintype X] [Subsingleton X] (v : X → ℂ) (hv : IsUnitVec v) (w : X) :
    ‖v w‖ = 1 := by
  unfold IsUnitVec at hv
  have : ∑ w', ‖v w'‖ ^ 2 = ‖v w‖ ^ 2 := by
    rw [Finset.sum_eq_single w (fun b _ hb => absurd (Subsingleton.elim b w) hb)
      (fun h => absurd (Finset.mem_univ w) h)]
  rw [this] at hv
  nlinarith [norm_nonneg (v w)]

lemma bval_smul {κ : Type} [Fintype κ] [DecidableEq κ] (ρ : Matrix (S → Fin d) (S → Fin d) ℂ)
    (v : (S → Fin d) → ℂ) (γ : ℂ) (hγ : ‖γ‖ = 1) :
    (star (γ • v) ⬝ᵥ (ρ *ᵥ (γ • v))).re = (star v ⬝ᵥ (ρ *ᵥ v)).re := by
  rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc]
  have : star γ * γ = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hγ]; simp
  rw [this, one_mul]

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma blockProd_relabel (C : S → ι) (f : ι → κ) (hf : Function.Injective f)
    (x' : ∀ k : κ, ({i // f (C i) = k} → Fin d) → ℂ) (s : S → Fin d) :
    blockProd (fun i => f (C i)) x' s =
      (∏ k : {k // ¬ ∃ c, f c = k}, x' k.1 (fun i => (k.2 ⟨C i.1, i.2⟩).elim)) *
        ∏ c, x' (f c) (fun i => s i.1) := by
  unfold blockProd
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun k => ∃ c, f c = k), mul_comm]
  congr 1
  · refine Finset.prod_congr rfl (fun k _ => ?_)
    congr 1
    funext i
    exact (k.2 ⟨C i.1, i.2⟩).elim
  · exact (Fintype.prod_bijective (fun c => (⟨f c, c, rfl⟩ : {k // ∃ c, f c = k}))
      ⟨fun a b h => hf (congrArg Subtype.val h), fun k => by
        obtain ⟨k, c, rfl⟩ := k; exact ⟨c, rfl⟩⟩ (fun c => x' (f c) (fun i => s i.1))
      (fun k : {k // ∃ c, f c = k} => x' k.1 (fun i => s i.1)) (fun c => rfl)).symm

lemma fC_relabel (C : S → ι) (f : ι → κ) (hf : Function.Injective f)
    (ρ : Matrix (S → Fin d) (S → Fin d) ℂ) : fC (fun i => f (C i)) ρ = fC C ρ := by
  classical
  unfold fC
  congr 1
  ext r
  constructor
  · rintro ⟨x', hx', rfl⟩
    let x : ∀ c : ι, ({i // C i = c} → Fin d) → ℂ := fun c w =>
      x' (f c) (fun i => w ⟨i.1, hf i.2⟩)
    have hx : ∀ c, IsUnitVec (x c) := by
      intro c
      have h := hx' (f c)
      unfold IsUnitVec at h ⊢
      let e : ({i // f (C i) = f c} → Fin d) ≃ ({i // C i = c} → Fin d) :=
        Equiv.arrowCongr ⟨fun i => ⟨i.1, hf i.2⟩, fun i => ⟨i.1, by rw [i.2]⟩, fun _ => rfl,
          fun _ => rfl⟩ (Equiv.refl _)
      rw [← e.sum_comp]
      exact h
    refine ⟨x, hx, ?_⟩
    set γ : ℂ := ∏ k : {k // ¬ ∃ c, f c = k}, x' k.1 (fun i => (k.2 ⟨C i.1, i.2⟩).elim) with hγ
    have hγ1 : ‖γ‖ = 1 := by
      rw [hγ, norm_prod]
      refine Finset.prod_eq_one (fun k _ => ?_)
      haveI : IsEmpty {i // f (C i) = k.1} := ⟨fun i => k.2 ⟨C i.1, i.2⟩⟩
      exact unit_on_empty _ (hx' k.1) _
    have hv : blockProd (fun i => f (C i)) x' = γ • blockProd C x := by
      funext s
      rw [blockProd_relabel C f hf, Pi.smul_apply, smul_eq_mul]
      rfl
    rw [hv, bval_smul (κ := ι) ρ _ γ hγ1]
  · rintro ⟨x, hx, rfl⟩
    let x' : ∀ k : κ, ({i // f (C i) = k} → Fin d) → ℂ := fun k w =>
      if h : ∃ c, f c = k then
        x (Classical.choose h) (fun i => w ⟨i.1, by rw [i.2, Classical.choose_spec h]⟩)
      else 1
    have hx' : ∀ k, IsUnitVec (x' k) := by
      intro k
      by_cases h : ∃ c, f c = k
      · have hu := hx (Classical.choose h)
        unfold IsUnitVec at hu ⊢
        simp only [x', dif_pos h]
        let e : ({i // f (C i) = k} → Fin d) ≃ ({i // C i = Classical.choose h} → Fin d) :=
          Equiv.arrowCongr ⟨fun i => ⟨i.1, hf (i.2.trans (Classical.choose_spec h).symm)⟩,
            fun i => ⟨i.1, by rw [i.2, Classical.choose_spec h]⟩, fun _ => rfl, fun _ => rfl⟩
            (Equiv.refl _)
        rw [← e.sum_comp] at hu
        exact hu
      · unfold IsUnitVec
        simp only [x', dif_neg h, norm_one, one_pow]
        haveI : IsEmpty {i // f (C i) = k} := ⟨fun i => h ⟨C i.1, i.2⟩⟩
        simp
    refine ⟨x', hx', ?_⟩
    have hv : blockProd (fun i => f (C i)) x' = blockProd C x := by
      funext s
      rw [blockProd_relabel C f hf]
      have h1 : ∏ k : {k // ¬ ∃ c, f c = k}, x' k.1 (fun i => (k.2 ⟨C i.1, i.2⟩).elim) = 1 :=
        Finset.prod_eq_one (fun k _ => by simp only [x', dif_neg k.2])
      rw [h1, one_mul]
      unfold blockProd
      refine Finset.prod_congr rfl (fun c _ => ?_)
      have hr : ∃ c', f c' = f c := ⟨c, rfl⟩
      simp only [x', dif_pos hr]
      have hc : Classical.choose hr = c := hf (Classical.choose_spec hr)
      let g : ∀ c' : ι, f c' = f c → ℂ := fun c' hc' =>
        x c' (fun i => s i.1)
      have := congrArg (fun c' => x c' (fun i : {i // C i = c'} => s i.1)) hc
      exact this
    rw [hv]


lemma chiR_relabel (C : S → ι) (f : ι → κ) (hf : Function.Injective f) (ε : S → Bool) :
    chiR (fun i => f (C i)) Finset.univ ε = chiR C Finset.univ ε := by
  unfold chiR
  congr 1
  apply propext
  simp only [Finset.mem_univ, true_implies]
  constructor
  · intro h c
    have := h (f c)
    have e : (Finset.univ.filter fun i => f (C i) = f c ∧ ε i = true) =
        (Finset.univ.filter fun i => C i = c ∧ ε i = true) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨hf h.1, h.2⟩, fun h => ⟨by rw [h.1], h.2⟩⟩
    rwa [e] at this
  · intro h k
    by_cases hk : ∃ c, f c = k
    · obtain ⟨c, rfl⟩ := hk
      have e : (Finset.univ.filter fun i => f (C i) = f c ∧ ε i = true) =
          (Finset.univ.filter fun i => C i = c ∧ ε i = true) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨hf h.1, h.2⟩, fun h => ⟨by rw [h.1], h.2⟩⟩
      rw [e]; exact h c
    · have e : (Finset.univ.filter fun i => f (C i) = k ∧ ε i = true) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        intro h1; exact absurd ⟨C i, h1⟩ hk
      rw [e]; simp

lemma zkC_relabel (C : S → ι) (f : ι → κ) (hf : Function.Injective f)
    (ρ : Matrix (S → Fin d) (S → Fin d) ℂ) : zkC (fun i => f (C i)) ρ 2 = zkC C ρ 2 := by
  unfold zkC symProjBlocks
  rw [symProjOn_eq, symProjOn_eq]
  simp only [chiR_relabel C f hf]

lemma fC_id (ρ : Matrix (S → Fin d) (S → Fin d) ℂ) : fC (id : S → S) ρ = fprod ρ := by
  unfold fC fprod
  congr 1
  ext r
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun s a => x s (fun _ => a), fun s => ?_, ?_⟩
    · have h := hx s
      unfold IsUnitVec at h ⊢
      let e : Fin d ≃ ({i // id i = s} → Fin d) :=
        ⟨fun a _ => a, fun w => w ⟨s, rfl⟩, fun _ => rfl, fun w => by
          funext i; obtain ⟨i, hi⟩ := i; subst hi; rfl⟩
      rw [← e.sum_comp] at h
      exact h
    · have hv : blockProd (id : S → S) x = prodVec (fun s a => x s (fun _ => a)) := by
        funext t
        unfold blockProd prodVec
        refine Finset.prod_congr rfl (fun s _ => ?_)
        congr 1
        funext i
        obtain ⟨i, hi⟩ := i
        simp only [id] at hi
        subst hi
        rfl
      rw [hv]
  · rintro ⟨π, hπ, rfl⟩
    refine ⟨fun s w => π s (w ⟨s, rfl⟩), fun s => ?_, ?_⟩
    · have h := hπ s
      unfold IsUnitVec at h ⊢
      let e : ({i // id i = s} → Fin d) ≃ Fin d :=
        ⟨fun w => w ⟨s, rfl⟩, fun a _ => a, fun w => by
          funext i; obtain ⟨i, hi⟩ := i; subst hi; rfl, fun _ => rfl⟩
      rw [← e.sum_comp] at h
      exact h
    · rfl

end L33

namespace L33
open TolProdTest LQ

variable {d : ℕ} {S : Type} [Fintype S] [DecidableEq S] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- intermediate colorings: colours in `T` are refined into singletons -/
def DT (C : S → ι) (T : Finset ι) : S → ι × Option S :=
  fun i => (C i, if C i ∈ T then some i else none)

lemma DT_eq (C : S → ι) (T : Finset ι) (i : S) (k : ι × Option S) :
    DT C T i = k ↔ (C i = k.1 ∧ ((C i ∈ T ∧ k.2 = some i) ∨ (C i ∉ T ∧ k.2 = none))) := by
  obtain ⟨c', o⟩ := k
  unfold DT
  by_cases h : C i ∈ T
  · simp only [h, if_true, Prod.mk.injEq, true_and, not_true_eq_false, false_and, or_false]
    exact ⟨fun ⟨a, b⟩ => ⟨a, b.symm⟩, fun ⟨a, b⟩ => ⟨a, b.symm⟩⟩
  · simp only [h, if_false, Prod.mk.injEq, false_and, false_or, not_false_eq_true, true_and]
    exact ⟨fun ⟨a, b⟩ => ⟨a, b.symm⟩, fun ⟨a, b⟩ => ⟨a, b.symm⟩⟩

lemma even_card_iff (P : S → Prop) [DecidablePred P] (h : ∀ i j, P i → P j → i = j) :
    Even (Finset.univ.filter P).card ↔ ∀ i, ¬ P i := by
  constructor
  · intro he i hi
    have : (Finset.univ.filter P) = {i} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hj => h j i hj hi, fun hj => hj ▸ hi⟩
    rw [this, Finset.card_singleton] at he
    exact absurd he (by decide)
  · intro hn
    have : (Finset.univ.filter P) = ∅ := by
      ext j; simp [hn j]
    rw [this]; simp

lemma chi_univ_split {κ : Type} [Fintype κ] [DecidableEq κ] (D : S → κ) (k₀ : κ) (ε : S → Bool) :
    chiR D Finset.univ ε = chiR D {k₀} ε * chiR D (Finset.univ.erase k₀) ε := by
  unfold chiR
  by_cases h1 : ∀ k ∈ ({k₀} : Finset κ), Even (Finset.univ.filter fun i => D i = k ∧ ε i = true).card
  · by_cases h2 : ∀ k ∈ Finset.univ.erase k₀,
        Even (Finset.univ.filter fun i => D i = k ∧ ε i = true).card
    · have h3 : ∀ k ∈ (Finset.univ : Finset κ),
          Even (Finset.univ.filter fun i => D i = k ∧ ε i = true).card := by
        intro k _
        by_cases hk : k = k₀
        · exact h1 k (by simp [hk])
        · exact h2 k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩)
      rw [if_pos h3, if_pos h1, if_pos h2]; norm_num
    · have h3 : ¬ ∀ k ∈ (Finset.univ : Finset κ),
          Even (Finset.univ.filter fun i => D i = k ∧ ε i = true).card :=
        fun h => h2 (fun k _ => h k (Finset.mem_univ k))
      rw [if_neg h3, if_neg h2]; norm_num
  · have h3 : ¬ ∀ k ∈ (Finset.univ : Finset κ),
        Even (Finset.univ.filter fun i => D i = k ∧ ε i = true).card :=
      fun h => h1 (fun k _ => h k (Finset.mem_univ k))
    rw [if_neg h3, if_neg h1]; norm_num

lemma DT_agree (C : S → ι) (T : Finset ι) (c : ι) (k : ι × Option S) (hk : k.1 ≠ c) (i : S) :
    DT C (insert c T) i = k ↔ DT C T i = k := by
  rw [DT_eq, DT_eq]
  constructor
  · rintro ⟨h1, h2⟩
    have hne : C i ≠ c := h1 ▸ hk
    refine ⟨h1, ?_⟩
    rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · left; exact ⟨(Finset.mem_insert.mp h3).resolve_left hne, h4⟩
    · right; exact ⟨fun h => h3 (Finset.mem_insert_of_mem h), h4⟩
  · rintro ⟨h1, h2⟩
    have hne : C i ≠ c := h1 ▸ hk
    refine ⟨h1, ?_⟩
    rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · left; exact ⟨Finset.mem_insert_of_mem h3, h4⟩
    · right
      exact ⟨fun h => h3 ((Finset.mem_insert.mp h).resolve_left hne), h4⟩

lemma chiR_step (C : S → ι) (T : Finset ι) (c : ι) (hc : c ∉ T) (ε : S → Bool) :
    chiR (DT C (insert c T)) Finset.univ ε =
      chiR (id : S → S) (Finset.univ.filter fun i => DT C T i = (c, none)) ε *
        chiR (DT C T) (Finset.univ.erase (c, none)) ε := by
  rw [chiR_id]
  unfold chiR
  have hκ : ∀ i, DT C T i = (c, none) ↔ C i = c := by
    intro i; rw [DT_eq]
    constructor
    · rintro ⟨h1, _⟩; exact h1
    · intro h1; refine ⟨h1, Or.inr ⟨by rw [h1]; exact hc, rfl⟩⟩
  have hfilter : ∀ k : ι × Option S, k.1 ≠ c →
      (Finset.univ.filter fun i => DT C (insert c T) i = k ∧ ε i = true) =
        (Finset.univ.filter fun i => DT C T i = k ∧ ε i = true) := by
    intro k hk; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, DT_agree C T c k hk i]
  by_cases hL : ∀ k ∈ (Finset.univ : Finset (ι × Option S)),
      Even (Finset.univ.filter fun i => DT C (insert c T) i = k ∧ ε i = true).card
  · -- left condition holds: show both right conditions
    have ha : ∀ i ∈ Finset.univ.filter (fun i => DT C T i = (c, none)), ε i = false := by
      intro i hi
      have hci : C i = c := (hκ i).mp (Finset.mem_filter.mp hi).2
      have := hL (c, some i) (Finset.mem_univ _)
      rw [even_card_iff] at this
      · have h2 : DT C (insert c T) i = (c, some i) := by
          rw [DT_eq]; exact ⟨hci, Or.inl ⟨by rw [hci]; exact Finset.mem_insert_self _ _, rfl⟩⟩
        have := this i
        simp only [h2, true_and] at this
        simpa using this
      · intro a b ha hb
        have h1 := (DT_eq C _ a _).mp ha.1
        have h2 := (DT_eq C _ b _).mp hb.1
        rcases h1.2 with ⟨_, h1'⟩ | ⟨_, h1'⟩ <;> rcases h2.2 with ⟨_, h2'⟩ | ⟨_, h2'⟩ <;>
          simp_all
    have hb : ∀ k ∈ Finset.univ.erase ((c, none) : ι × Option S),
        Even (Finset.univ.filter fun i => DT C T i = k ∧ ε i = true).card := by
      intro k hk
      by_cases hk1 : k.1 = c
      · -- the block of `k` in `DT C T` is empty
        have : (Finset.univ.filter fun i => DT C T i = k ∧ ε i = true) = ∅ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
            not_and]
          intro h
          exfalso
          rw [DT_eq] at h
          rcases h.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · exact hc (by rw [← hk1, ← h.1]; exact h3)
          · apply (Finset.mem_erase.mp hk).1
            obtain ⟨k1, k2⟩ := k
            simp only at hk1 h4
            rw [hk1, h4]
        rw [this]; simp
      · rw [← hfilter k hk1]; exact hL k (Finset.mem_univ k)
    rw [if_pos hL, if_pos ha, if_pos hb]; norm_num
  · -- left condition fails: one of the right ones fails
    rw [if_neg hL]
    by_cases ha : ∀ i ∈ Finset.univ.filter (fun i => DT C T i = (c, none)), ε i = false
    · by_cases hb : ∀ k ∈ Finset.univ.erase ((c, none) : ι × Option S),
          Even (Finset.univ.filter fun i => DT C T i = k ∧ ε i = true).card
      · exfalso
        apply hL
        intro k _
        by_cases hk1 : k.1 = c
        · obtain ⟨k1, k2⟩ := k
          simp only at hk1
          subst hk1
          rw [even_card_iff]
          · intro i ⟨h1, h2⟩
            rw [DT_eq] at h1
            rcases h1.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
            · have := ha i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hκ i).mpr h1.1⟩)
              simp_all
            · exact h3 (by rw [h1.1]; exact Finset.mem_insert_self _ _)
          · intro a b ha' hb'
            have h1 := (DT_eq C _ a _).mp ha'.1
            have h2 := (DT_eq C _ b _).mp hb'.1
            rcases h1.2 with ⟨_, h1'⟩ | ⟨h1'', h1'⟩ <;> rcases h2.2 with ⟨_, h2'⟩ | ⟨h2'', h2'⟩
            · simp_all
            · simp_all
            · simp_all
            · exact absurd (by rw [h1.1]; exact Finset.mem_insert_self _ _) h1''
        · rw [hfilter k hk1]
          refine hb k (Finset.mem_erase.mpr ⟨fun h => hk1 (by rw [h]), Finset.mem_univ _⟩)
      · rw [if_neg hb]; norm_num
    · rw [if_neg ha]; norm_num

lemma zkC_step (C : S → ι) (T : Finset ι) (c : ι) (hc : c ∉ T)
    (ρ : Matrix (S → Fin d) (S → Fin d) ℂ) :
    zkC (DT C T) ρ 2 - zkC (DT C (insert c T)) ρ 2 =
      (lambdaCc d (DT C T) (c, none) * ShadowTomography.UpperBound.tensorPow ρ 2).trace.re := by
  unfold zkC
  rw [← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.sub_mul]
  congr 3
  unfold symProjBlocks lambdaCc
  rw [symProjOn_eq, symProjOn_eq, symProjOn_eq, symProjOn_eq, symProjOn_eq, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  simp only [← sub_smul]
  rw [diag_mul]
  refine Finset.sum_congr rfl (fun ε _ => ?_)
  rw [chi_univ_split (DT C T) (c, none) ε, chiR_step C T c hc ε]
  push_cast; ring_nf

end L33

namespace L33
open TolProdTest LQ

variable {d : ℕ} {S : Type} [Fintype S] [DecidableEq S] {ι : Type} [Fintype ι] [DecidableEq ι]

section refine
variable {C : S → ι} {T : Finset ι} {c : ι}

lemma DT_none_iff (hc : c ∉ T) (i : S) : DT C T i = (c, none) ↔ C i = c := by
  rw [DT_eq]
  constructor
  · rintro ⟨h1, _⟩; exact h1
  · intro h1; exact ⟨h1, Or.inr ⟨by rw [h1]; exact hc, rfl⟩⟩

lemma DT_some_empty (hc : c ∉ T) (s' j : S) : ¬ DT C T j = (c, some s') := by
  intro h
  rw [DT_eq] at h
  rcases h.2 with ⟨h3, _⟩ | ⟨_, h4⟩
  · have h1 := h.1
    simp only at h1
    rw [h1] at h3
    exact hc h3
  · exact absurd h4 (by simp)

lemma DT'_none_empty (j : S) : ¬ DT C (insert c T) j = (c, none) := by
  intro h
  rw [DT_eq] at h
  rcases h.2 with ⟨_, h4⟩ | ⟨h3, _⟩
  · exact absurd h4 (by simp)
  · exact h3 (h.1 ▸ Finset.mem_insert_self _ _)

lemma transport_none (c' : ι) (hc' : c' ≠ c) (j : S) (hj : DT C T j = (c', none)) :
    DT C (insert c T) j = (c', none) :=
  (DT_agree C T c (c', none) hc' j).mpr hj

lemma transport_some (hc : c ∉ T) (c' : ι) (s' j : S) (hj : DT C T j = (c', some s')) :
    DT C (insert c T) j = (c', some s') := by
  by_cases h : c' = c
  · subst h; exact absurd hj (DT_some_empty hc s' j)
  · exact (DT_agree C T c (c', some s') h j).mpr hj

lemma DT'_self (hc : c ∉ T) (s' : S) (hs : DT C T s' = (c, none)) :
    DT C (insert c T) s' = (c, some s') := by
  have h1 : C s' = c := (DT_none_iff hc s').mp hs
  rw [DT_eq]
  exact ⟨h1, Or.inl ⟨by rw [h1]; exact Finset.mem_insert_self _ _, rfl⟩⟩

/-- the refined family -/
noncomputable def yref (hc : c ∉ T) (x : ∀ k : ι × Option S, ({i // DT C T i = k} → Fin d) → ℂ)
    (π : {i // DT C T i = (c, none)} → Fin d → ℂ) :
    ∀ k : ι × Option S, ({i // DT C (insert c T) i = k} → Fin d) → ℂ
  | (c', none) => if hc' : c' = c then (fun _ => 1)
      else (fun w => x (c', none) (fun j => w ⟨j.1, transport_none c' hc' j.1 j.2⟩))
  | (c', some s') => if hcs : c' = c ∧ DT C T s' = (c, none) then
        (fun w => x (c', some s') (fun j => (DT_some_empty hc s' j.1
            (by rw [← hcs.1]; exact j.2)).elim) *
          π ⟨s', hcs.2⟩ (w ⟨s', by rw [hcs.1]; exact DT'_self hc s' hcs.2⟩))
      else (fun w => x (c', some s') (fun j => w ⟨j.1, transport_some hc c' s' j.1 j.2⟩))


lemma unit_transport {P Q : S → Prop} [DecidablePred P] [DecidablePred Q] (h : ∀ i, P i ↔ Q i) (v : ({i // Q i} → Fin d) → ℂ)
    (hv : IsUnitVec v) :
    IsUnitVec (fun w : {i // P i} → Fin d => v (fun j => w ⟨j.1, (h j.1).mpr j.2⟩)) := by
  unfold IsUnitVec at hv ⊢
  let e : ({i // P i} → Fin d) ≃ ({i // Q i} → Fin d) :=
    Equiv.arrowCongr (Equiv.subtypeEquivRight h) (Equiv.refl _)
  rw [← e.sum_comp] at hv
  exact hv

lemma yref_unit (hc : c ∉ T) (x : ∀ k : ι × Option S, ({i // DT C T i = k} → Fin d) → ℂ)
    (hx : ∀ k, IsUnitVec (x k)) (π : {i // DT C T i = (c, none)} → Fin d → ℂ)
    (hπ : ∀ b, IsUnitVec (π b)) : ∀ k, IsUnitVec (yref hc x π k) := by
  rintro ⟨c', o⟩
  cases o with
  | none =>
    by_cases hc' : c' = c
    · subst hc'
      simp only [yref, dif_pos rfl]
      haveI : IsEmpty {i // DT C (insert c' T) i = (c', none)} := ⟨fun j => DT'_none_empty j.1 j.2⟩
      unfold IsUnitVec; simp
    · simp only [yref, dif_neg hc']
      exact unit_transport (P := fun i => DT C (insert c T) i = (c', none))
        (Q := fun i => DT C T i = (c', none)) (fun i => DT_agree C T c (c', none) hc' i) _ (hx _)
  | some s' =>
    by_cases hcs : c' = c ∧ DT C T s' = (c, none)
    · simp only [yref, dif_pos hcs]
      obtain ⟨rfl, hs⟩ := hcs
      haveI hU : Unique {i // DT C (insert c' T) i = (c', some s')} :=
        { default := ⟨s', DT'_self hc s' hs⟩
          uniq := fun j => by
            apply Subtype.ext
            have h := (DT_eq C _ j.1 _).mp j.2
            rcases h.2 with ⟨_, h4⟩ | ⟨_, h4⟩
            · exact (Option.some_injective _ h4).symm
            · exact absurd h4 (by simp) }
      have hph : ‖x (c', some s') (fun j => (DT_some_empty hc s' j.1 j.2).elim)‖ = 1 := by
        haveI : IsEmpty {i // DT C T i = (c', some s')} := ⟨fun j => DT_some_empty hc s' j.1 j.2⟩
        exact unit_on_empty _ (hx _) _
      unfold IsUnitVec
      simp only [norm_mul, hph, one_mul]
      have := hπ ⟨s', hs⟩
      unfold IsUnitVec at this
      rw [← (Equiv.funUnique {i // DT C (insert c' T) i = (c', some s')} (Fin d)).symm.sum_comp]
      exact this
    · simp only [yref, dif_neg hcs]
      refine unit_transport (P := fun i => DT C (insert c T) i = (c', some s'))
        (Q := fun i => DT C T i = (c', some s')) (fun i => ?_) _ (hx _)
      constructor
      · intro h
        by_cases h' : c' = c
        · subst h'
          exfalso
          have h2 := (DT_eq C _ i _).mp h
          rcases h2.2 with ⟨_, h4⟩ | ⟨h3, _⟩
          · have hi : s' = i := Option.some_injective _ h4
            subst hi
            exact hcs ⟨rfl, (DT_none_iff hc s').mpr h2.1⟩
          · exact h3 (h2.1 ▸ Finset.mem_insert_self _ _)
        · exact (DT_agree C T c (c', some s') h' i).mp h
      · intro h; exact transport_some hc c' s' i h


lemma yref_blockProd (hc : c ∉ T) (x : ∀ k : ι × Option S, ({i // DT C T i = k} → Fin d) → ℂ)
    (π : {i // DT C T i = (c, none)} → Fin d → ℂ) :
    blockProd (DT C (insert c T)) (yref hc x π) =
      blockProd (DT C T) (Function.update x (c, none) (prodVec π)) := by
  funext s
  unfold blockProd
  rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl (fun c' _ => ?_)
  rw [Fintype.prod_option, Fintype.prod_option]
  by_cases hc' : c' = c
  · subst hc'
    have e1 : yref hc x π (c', none) (fun i => s i.1) = 1 := by simp [yref]
    have e2 : Function.update x (c', none) (prodVec π) (c', none) (fun i => s i.1) =
        ∏ b : {i // DT C T i = (c', none)}, π b (s b.1) := by
      rw [Function.update_self]; rfl
    have e3 : ∀ s' : S, Function.update x (c', none) (prodVec π) (c', some s') (fun i => s i.1) =
        x (c', some s') (fun i => s i.1) := by
      intro s'; rw [Function.update_of_ne (by simp)]
    have e4 : ∀ s' : S, yref hc x π (c', some s') (fun i => s i.1) =
        x (c', some s') (fun i => s i.1) *
          (if h : DT C T s' = (c', none) then π ⟨s', h⟩ (s s') else 1) := by
      intro s'
      by_cases hs : DT C T s' = (c', none)
      · simp only [yref, true_and, dif_pos hs]
        congr 1
        congr 1
        funext j
        exact (DT_some_empty hc s' j.1 j.2).elim
      · simp only [yref, true_and, dif_neg hs, mul_one]
    rw [e1, e2, one_mul]
    simp only [e3, e4, Finset.prod_mul_distrib]
    rw [mul_comm]
    congr 1
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun s' => DT C T s' = (c', none))]
    have h1 : ∏ i : {x // ¬ DT C T x = (c', none)},
        (if h : DT C T i.1 = (c', none) then π ⟨i.1, h⟩ (s i.1) else 1) = 1 :=
      Finset.prod_eq_one (fun i _ => by rw [dif_neg i.2])
    rw [h1, mul_one]
    refine Finset.prod_congr rfl (fun b _ => ?_)
    rw [dif_pos b.2]
  · have e1 : yref hc x π (c', none) (fun i => s i.1) = x (c', none) (fun i => s i.1) := by
      simp only [yref, dif_neg hc']
    have e2 : Function.update x (c, none) (prodVec π) (c', none) (fun i => s i.1) =
        x (c', none) (fun i => s i.1) := by
      rw [Function.update_of_ne (by simp [hc'])]
    have e3 : ∀ s' : S, yref hc x π (c', some s') (fun i => s i.1) =
        x (c', some s') (fun i => s i.1) := by
      intro s'
      have hcs : ¬ (c' = c ∧ DT C T s' = (c, none)) := fun h => hc' h.1
      simp only [yref, dif_neg hcs]
    have e4 : ∀ s' : S, Function.update x (c, none) (prodVec π) (c', some s') (fun i => s i.1) =
        x (c', some s') (fun i => s i.1) := by
      intro s'; rw [Function.update_of_ne (by simp)]
    rw [e1, e2]
    simp only [e3, e4]

end refine

end L33

namespace L33
open TolProdTest LQ

variable {d : ℕ} {S : Type} [Fintype S] [DecidableEq S] {ι : Type} [Fintype ι] [DecidableEq ι]

lemma fC_nonneg' {κ : Type} [Fintype κ] [DecidableEq κ] (D : S → κ)
    (ρ : Matrix (S → Fin d) (S → Fin d) ℂ) (hρ : ρ.PosSemidef) : 0 ≤ fC D ρ := by
  unfold fC
  apply Real.sSup_nonneg
  rintro r ⟨v, _, rfl⟩
  exact hρ.re_dotProduct_nonneg _

section chain
variable {C : S → ι} {T : Finset ι} {c : ι}

lemma refine_fC (hc : c ∉ T) (ρ : Matrix (S → Fin d) (S → Fin d) ℂ) (hρ : ρ.PosSemidef)
    (x : ∀ k : ι × Option S, ({i // DT C T i = k} → Fin d) → ℂ) (hx : ∀ k, IsUnitVec (x k))
    (hopt : bval (DT C T) ρ x = fC (DT C T) ρ) :
    fC (DT C T) ρ * fprod (Matrix.vecMulVec (x (c, none)) (star (x (c, none)))) ≤
      fC (DT C (insert c T)) ρ := by
  set f := fC (DT C T) ρ with hf
  have hf0 : 0 ≤ f := fC_nonneg' _ ρ hρ
  have hF0 : 0 ≤ fC (DT C (insert c T)) ρ := fC_nonneg' _ ρ hρ
  have hRP := R_ge (c := (c, none)) ρ hρ x hx hopt
  have key : ∀ π : {i // DT C T i = (c, none)} → Fin d → ℂ, (∀ b, IsUnitVec (π b)) →
      f * ‖∑ y, star (x (c, none) y) * prodVec π y‖ ^ 2 ≤ fC (DT C (insert c T)) ρ := by
    intro π hπ
    have h1 := bval_le_fC (DT C (insert c T)) ρ (yref hc x π) (yref_unit hc x hx π hπ)
    unfold bval at h1
    rw [yref_blockProd, ← Vm_mulVec_update, ← quad_conj] at h1
    have h2 : 0 ≤ (star (prodVec π) ⬝ᵥ ((Rm x (c, none) ρ - ((f : ℝ) : ℂ) •
        Matrix.vecMulVec (x (c, none)) (star (x (c, none)))) *ᵥ prodVec π)).re :=
      hRP.re_dotProduct_nonneg (prodVec π)
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, Complex.re_ofReal_mul, E40.val_eq] at h2
    have : (star (prodVec π) ⬝ᵥ (Rm x (c, none) ρ *ᵥ prodVec π)).re =
        (star (prodVec π) ⬝ᵥ (((Vm x (c, none))ᴴ * ρ * Vm x (c, none)) *ᵥ prodVec π)).re := rfl
    linarith
  rcases eq_or_lt_of_le hf0 with h0 | hpos
  · rw [← h0, zero_mul]; exact hF0
  · have hle : fprod (Matrix.vecMulVec (x (c, none)) (star (x (c, none)))) ≤
        fC (DT C (insert c T)) ρ / f := by
      unfold fprod
      apply Real.sSup_le _ (div_nonneg hF0 hf0)
      rintro r ⟨π, hπ, rfl⟩
      rw [E40.val_eq, le_div_iff₀ hpos, mul_comm]
      exact key π hπ
    calc f * fprod (Matrix.vecMulVec (x (c, none)) (star (x (c, none))))
        ≤ f * (fC (DT C (insert c T)) ρ / f) := mul_le_mul_of_nonneg_left hle hf0
      _ = fC (DT C (insert c T)) ρ := by field_simp

lemma one_step (hd : 2 ≤ d) (hc : c ∉ T) (ρ : Matrix (S → Fin d) (S → Fin d) ℂ)
    (hρ : ρ.PosSemidef) :
    (fC (DT C T) ρ ^ 2 - fC (DT C (insert c T)) ρ ^ 2) / 3 ≤
      zkC (DT C T) ρ 2 - zkC (DT C (insert c T)) ρ 2 := by
  obtain ⟨x, hx, hopt⟩ := exists_opt (by omega) (DT C T) ρ
  rw [zkC_step C T c hc ρ]
  have h29 := part29 (c := (c, none)) hd ρ hρ x hx hopt
  have href := refine_fC hc ρ hρ x hx hopt
  have hf0 : 0 ≤ fC (DT C T) ρ := fC_nonneg' _ ρ hρ
  have hF0 : 0 ≤ fprod (Matrix.vecMulVec (x (c, none)) (star (x (c, none)))) :=
    E40.fprod_nonneg _
  have hsq : (fC (DT C T) ρ * fprod (Matrix.vecMulVec (x (c, none)) (star (x (c, none))))) ^ 2 ≤
      fC (DT C (insert c T)) ρ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hf0 hF0) href 2
  nlinarith

lemma chain (hd : 2 ≤ d) (ρ : Matrix (S → Fin d) (S → Fin d) ℂ) (hρ : ρ.PosSemidef) (T : Finset ι) :
    (fC (DT C ∅) ρ ^ 2 - fC (DT C T) ρ ^ 2) / 3 ≤ zkC (DT C ∅) ρ 2 - zkC (DT C T) ρ 2 := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert c T hc ih =>
    have := one_step (C := C) hd hc ρ hρ
    linarith

end chain

lemma part30 (hd : 2 ≤ d) (C : S → ι) (ρ : Matrix (S → Fin d) (S → Fin d) ℂ) (hρ : ρ.PosSemidef) :
    (fC C ρ ^ 2 - fprod ρ ^ 2) / 3 ≤ zkC C ρ 2 - zk ρ 2 := by
  have h := chain (C := C) hd ρ hρ Finset.univ
  have e0 : DT C ∅ = fun i => (fun c' : ι => ((c', none) : ι × Option S)) (C i) := by
    funext i; simp [DT]
  have e1 : DT C Finset.univ = fun i => (fun s : S => ((C s, some s) : ι × Option S)) (id i) := by
    funext i; simp [DT]
  have inj0 : Function.Injective (fun c' : ι => ((c', none) : ι × Option S)) := by
    intro a b h; simpa using h
  have inj1 : Function.Injective (fun s : S => ((C s, some s) : ι × Option S)) := by
    intro a b h; simp only [Prod.mk.injEq, Option.some.injEq] at h; exact h.2
  rw [e0, e1, fC_relabel C _ inj0, zkC_relabel C _ inj0, fC_relabel id _ inj1,
    zkC_relabel id _ inj1, fC_id] at h
  unfold zk
  exact h

end L33

open TolProdTest in
theorem solution {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) {ι : Type} [Fintype ι] [DecidableEq ι]
    (C : Fin n → ι) (ρ : Matrix (Config n d) (Config n d) ℂ) (hρ : WildeQIT.IsDensityOperator ρ) :
    (∀ x : ∀ c : ι, ({i // C i = c} → Fin d) → ℂ, (∀ c, IsUnitVec (x c)) →
        (star (blockProd C x) ⬝ᵥ (ρ *ᵥ blockProd C x)).re = fC C ρ →
        ∀ c : ι, (∃ i, C i = c) →
          fC C ρ ^ 2 / 3 * (1 - fprod (Matrix.vecMulVec (x c) (star (x c))) ^ 2) ≤
            (lambdaCc d C c * ShadowTomography.UpperBound.tensorPow ρ 2).trace.re) ∧
    (fC C ρ ^ 2 - fprod ρ ^ 2) / 3 ≤ zkC C ρ 2 - zk ρ 2 := by
  refine ⟨fun x hx hopt c _ => L33.part29 hd ρ hρ.1 x hx hopt, L33.part30 hd C ρ hρ.1⟩
