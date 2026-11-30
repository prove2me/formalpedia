-- Prove2me | solution 1 for OddPermSum.Evaluation.boolean_border_identity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:00:06.923135+00:00
-- url     : https://prove2.me/submissions/68a1b6d0-d0d9-4687-abda-b650529fe65e

import Definitions.hex_ce.hex_a9.Def_OddPermSum_Evaluation_phi
import Definitions.hex_84.hex_04.Def_OddPermSum_Evaluation_border
import Definitions.hex_a7.hex_c4.Def_OddPermSum_Evaluation_gradient

set_option autoImplicit false
open Finset

namespace OPS.MC
open OddPermSum.Evaluation

theorem phi_eq_sum {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    phi A = ∑ π : Equiv.Perm (Fin n), if Equiv.Perm.sign π = -1 then ∏ i, A i (π i) else 0 := by
  simp [phi, oddPolynomial, map_sum, apply_ite, map_prod]


def eqv (n k : ℕ) : Fin n ≃ {x : Fin (n+k) // x.val < n} where
  toFun i := ⟨Fin.castAdd k i, i.isLt⟩
  invFun x := ⟨x.1.val, x.2⟩
  left_inv i := by ext; simp
  right_inv x := by ext; simp


def ext (n k : ℕ) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+k)) :=
  Equiv.Perm.ofSubtype ((eqv n k).permCongr σ)

theorem ext_castAdd (n k : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ext n k σ (Fin.castAdd k i) = Fin.castAdd k (σ i) := by
  unfold ext
  rw [Equiv.Perm.ofSubtype_apply_of_mem (p := fun x : Fin (n+k) => x.val < n) _ (show (Fin.castAdd k i).val < n from i.isLt)]
  simp [Equiv.permCongr_apply, eqv]

theorem ext_natAdd (n k : ℕ) (σ : Equiv.Perm (Fin n)) (a : Fin k) :
    ext n k σ (Fin.natAdd n a) = Fin.natAdd n a := by
  unfold ext
  rw [Equiv.Perm.ofSubtype_apply_of_not_mem (p := fun x : Fin (n+k) => x.val < n)]
  simp

theorem sign_ext (n k : ℕ) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (ext n k σ) = Equiv.Perm.sign σ := by
  unfold ext
  rw [Equiv.Perm.sign_ofSubtype, Equiv.Perm.sign_permCongr]

theorem ext_injective (n k : ℕ) : Function.Injective (ext n k) := by
  intro σ τ h
  ext i
  have := congrArg (fun π => π (Fin.castAdd k i)) h
  simp only [ext_castAdd] at this
  exact congrArg Fin.val (Fin.castAdd_injective _ _ this)

theorem mem_range_ext (n k : ℕ) (π : Equiv.Perm (Fin (n+k)))
    (hπ : ∀ a : Fin k, π (Fin.natAdd n a) = Fin.natAdd n a) : ∃ σ, ext n k σ = π := by
  have hfix : ∀ x : Fin (n+k), ¬ x.val < n → π x = x := by
    intro x hx
    have := hπ ⟨x.val - n, by omega⟩
    have hx' : Fin.natAdd n ⟨x.val - n, by omega⟩ = x := by ext; simp; omega
    rwa [hx'] at this
  have h₁ : ∀ x, (π x).val < n ↔ x.val < n := by
    intro x
    constructor
    · intro h
      by_contra hx
      have := hfix x hx
      rw [this] at h; exact hx h
    · intro h
      by_contra hx
      have h2 := hfix (π x) hx
      have := π.injective h2
      rw [this] at hx; exact hx h
  refine ⟨(eqv n k).symm.permCongr (π.subtypePerm h₁), ?_⟩
  unfold ext
  rw [← Equiv.permCongr_symm, Equiv.apply_symm_apply]
  exact Equiv.Perm.ofSubtype_subtypePerm h₁ (fun x hx => by
    by_contra h; exact hx (hfix x h))


theorem border_low {R : Type*} [CommRing R] {n k : ℕ} (cr cc : Fin k → Fin n)
    (X : Matrix (Fin n) (Fin n) R) (t : Fin k → R) (i : Fin n) (y : Fin (n+k)) :
    border cr cc X t (Fin.castAdd k i) y = border cr cc X 0 (Fin.castAdd k i) y := by
  simp [border]

theorem border_high {R : Type*} [CommRing R] {n k : ℕ} (cr cc : Fin k → Fin n)
    (X : Matrix (Fin n) (Fin n) R) (t : Fin k → R) (a : Fin k) (y : Fin (n+k)) :
    border cr cc X t (Fin.natAdd n a) y =
      if y = Fin.natAdd n a then t a else border cr cc X 0 (Fin.natAdd n a) y := by
  by_cases hy : y = Fin.natAdd n a
  · subst hy; simp [border]
  · rw [if_neg hy]
    unfold border
    simp only [Fin.val_natAdd, show ¬ (n + a.val < n) by omega, dite_false]
    by_cases hyn : y.val < n
    · simp [hyn]
    · simp only [hyn, dite_false, Pi.zero_apply]
      have : ¬ (n + a.val - n = y.val - n) := by
        intro h; apply hy; ext; simp; omega
      simp only [this, if_false]

theorem border_low' {R : Type*} [CommRing R] {n k : ℕ} (cr cc : Fin k → Fin n)
    (X : Matrix (Fin n) (Fin n) R) (ε : Fin k → Bool) (i : Fin n) (y : Fin (n+k)) :
    border cr cc X (fun a => if ε a then 1 else 0) (Fin.castAdd k i) y =
      border cr cc X 0 (Fin.castAdd k i) y := border_low cr cc X _ i y

theorem border_high' {R : Type*} [CommRing R] {n k : ℕ} (cr cc : Fin k → Fin n)
    (X : Matrix (Fin n) (Fin n) R) (ε : Fin k → Bool) (a : Fin k) (y : Fin (n+k)) :
    border cr cc X (fun a => if ε a then 1 else 0) (Fin.natAdd n a) y =
      if y = Fin.natAdd n a then (if ε a then 1 else 0) else border cr cc X 0 (Fin.natAdd n a) y :=
  border_high cr cc X _ a y

theorem bool_sum_prod {R : Type*} [CommRing R] [CharP R 2] {k : ℕ} (P : Fin k → Prop)
    [DecidablePred P] (d : Fin k → R) :
    ∑ ε : Fin k → Bool, ∏ a, (if P a then (if ε a then (1:R) else 0) else d a) =
      if ∀ a, P a then 1 else 0 := by
  rw [← Fintype.prod_sum (fun a (b : Bool) => if P a then (if b then (1:R) else 0) else d a)]
  have : ∀ a, (∑ b : Bool, if P a then (if b then (1:R) else 0) else d a) = if P a then 1 else 0 := by
    intro a
    simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
    split_ifs
    · simp
    · exact CharTwo.add_self_eq_zero _
  simp only [this]
  rw [Finset.prod_boole]
  simp

theorem border_phi_sum {R : Type*} [CommRing R] [CharP R 2] {n k : ℕ}
    (cr cc : Fin k → Fin n) (X : Matrix (Fin n) (Fin n) R) :
    phi X = ∑ ε : Fin k → Bool, phi (border cr cc X (fun a => if ε a then 1 else 0)) := by
  classical
  simp only [phi_eq_sum]
  rw [Finset.sum_comm]
  have key : ∀ π : Equiv.Perm (Fin (n+k)),
      (∑ ε : Fin k → Bool, if Equiv.Perm.sign π = -1 then
        ∏ i, border cr cc X (fun a => if ε a then 1 else 0) i (π i) else 0) =
      if Equiv.Perm.sign π = -1 then
        (∏ i : Fin n, border cr cc X 0 (Fin.castAdd k i) (π (Fin.castAdd k i))) *
          (if ∀ a, π (Fin.natAdd n a) = Fin.natAdd n a then 1 else 0) else 0 := by
    intro π
    by_cases hs : Equiv.Perm.sign π = -1
    · simp only [hs, if_true, Fin.prod_univ_add, border_low', border_high']
      rw [← Finset.mul_sum]
      congr 1
      exact bool_sum_prod _ _
    · simp [hs]
  simp only [key]
  apply Fintype.sum_of_injective (ext n k) (ext_injective n k)
  · intro π hπ
    have : ¬ ∀ a, π (Fin.natAdd n a) = Fin.natAdd n a := by
      intro h; obtain ⟨σ, hσ⟩ := mem_range_ext n k π h; exact hπ ⟨σ, hσ⟩
    simp [this]
  · intro σ
    rw [sign_ext]
    have hfix : ∀ a, ext n k σ (Fin.natAdd n a) = Fin.natAdd n a := ext_natAdd n k σ
    simp only [hfix, implies_true, if_true, mul_one, ext_castAdd]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    simp [border]


theorem pderiv_prod_X {F : Type*} [Field F] {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    MvPolynomial.pderiv (i, j) (∏ l : Fin n, (MvPolynomial.X (l, π l) : MvPolynomial (Fin n × Fin n) F)) =
      if π i = j then ∏ l ∈ univ.erase i, (MvPolynomial.X (l, π l) : MvPolynomial (Fin n × Fin n) F)
      else 0 := by
  classical
  rw [← Finset.mul_prod_erase univ _ (mem_univ i), Derivation.leibniz]
  have h0 : MvPolynomial.pderiv (i, j)
      (∏ l ∈ univ.erase i, (MvPolynomial.X (l, π l) : MvPolynomial (Fin n × Fin n) F)) = 0 := by
    apply MvPolynomial.pderiv_eq_zero_of_notMem_vars
    intro hm
    have := MvPolynomial.vars_prod (s := univ.erase i)
      (fun l => (MvPolynomial.X (l, π l) : MvPolynomial (Fin n × Fin n) F)) hm
    simp only [Finset.mem_biUnion, MvPolynomial.vars_X, Finset.mem_singleton] at this
    obtain ⟨l, hl, hl2⟩ := this
    simp only [Prod.mk.injEq] at hl2
    exact (Finset.mem_erase.1 hl).1 hl2.1.symm
  rw [h0, MvPolynomial.pderiv_X]
  by_cases h : π i = j
  · simp [h]
  · have : (i, j) ≠ (i, π i) := by intro e; simp only [Prod.mk.injEq] at e; exact h e.2.symm
    simp [Pi.single_apply, h, Ne.symm h]

theorem gradient_eq_sum {F : Type*} [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    gradient A j i = ∑ π : Equiv.Perm (Fin n), if Equiv.Perm.sign π = -1 then
      (if π i = j then ∏ l ∈ univ.erase i, A l (π l) else 0) else 0 := by
  classical
  simp only [OddPermSum.Evaluation.gradient, oddPolynomial, map_sum]
  apply Finset.sum_congr rfl
  intro π _
  split_ifs with h1 h2
  · rw [pderiv_prod_X, if_pos h2]; simp [map_prod]
  · rw [pderiv_prod_X, if_neg h2]; simp
  · simp

theorem phi_updateRow {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (r : Fin n)
    (w : Fin n → R) :
    phi (M.updateRow r w) = ∑ π : Equiv.Perm (Fin n), if Equiv.Perm.sign π = -1 then
      w (π r) * ∏ l ∈ univ.erase r, M l (π l) else 0 := by
  classical
  rw [phi_eq_sum]
  apply Finset.sum_congr rfl
  intro π _
  split_ifs
  · have : (fun l => M.updateRow r w l (π l)) = Function.update (fun l => M l (π l)) r (w (π r)) := by
      funext l
      by_cases hl : l = r
      · subst hl; simp
      · simp [Matrix.updateRow_ne hl, hl]
    rw [show (∏ i, M.updateRow r w i (π i)) = ∏ i, (fun l => M.updateRow r w l (π l)) i from rfl, this,
      Finset.prod_update_of_mem (mem_univ r), Finset.sdiff_singleton_eq_erase]
  · rfl

theorem gradient_eq_phi_updateRow {F : Type*} [Field F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    gradient A j i = phi (A.updateRow i (Pi.single j 1)) := by
  classical
  rw [gradient_eq_sum, phi_updateRow]
  apply Finset.sum_congr rfl
  intro π _
  split_ifs with h1 h2
  · simp [h2]
  · simp [Pi.single_apply, h2]
  · rfl

theorem phi_updateRow_add {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (r : Fin n)
    (u v : Fin n → R) :
    phi (M.updateRow r (u + v)) = phi (M.updateRow r u) + phi (M.updateRow r v) := by
  simp only [phi_updateRow, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro π _
  split_ifs <;> simp [add_mul]

theorem phi_updateRow_zero {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (r : Fin n) : phi (M.updateRow r 0) = 0 := by
  simp [phi_updateRow]



def brow {R : Type*} [CommRing R] {n k : ℕ} (cr : Fin k → Fin n) (i : Fin n) (w : Fin n → R) :
    Fin (n+k) → R :=
  fun c => if h : c.val < n then w ⟨c.val, h⟩ else
    if i = cr ⟨c.val - n, by omega⟩ then 1 else 0

theorem border_updateRow {R : Type*} [CommRing R] {n k : ℕ} (cr cc : Fin k → Fin n)
    (X : Matrix (Fin n) (Fin n) R) (t : Fin k → R) (i : Fin n) (w : Fin n → R) :
    border cr cc (X.updateRow i w) t = (border cr cc X t).updateRow (Fin.castAdd k i) (brow cr i w) := by
  funext a b
  by_cases ha : a = Fin.castAdd k i
  · subst ha
    simp only [Matrix.updateRow_self]
    unfold border brow
    simp
  · rw [Matrix.updateRow_ne ha]
    unfold border
    by_cases han : a.val < n
    · have : (⟨a.val, han⟩ : Fin n) ≠ i := by
        intro e; apply ha; ext; simp [← e]
      simp [han, Matrix.updateRow_ne this]
    · simp [han]

theorem brow_single {R : Type*} [CommRing R] {n k : ℕ} (cr : Fin k → Fin n) (i j : Fin n) :
    brow cr i (Pi.single j (1:R)) = Pi.single (Fin.castAdd k j) 1 + brow cr i 0 := by
  funext c
  unfold brow
  by_cases hc : c.val < n
  · simp only [hc, dite_true, Pi.add_apply, Pi.zero_apply, add_zero]
    by_cases hj : c = Fin.castAdd k j
    · subst hj; simp
    · have : (⟨c.val, hc⟩ : Fin n) ≠ j := by intro e; apply hj; ext; simp [← e]
      simp [Pi.single_apply, this, hj]
  · have : c ≠ Fin.castAdd k j := by intro e; apply hc; rw [e]; simp
    simp [hc, Pi.single_apply, this]

theorem border_gradient_sum {F : Type*} [Field F] [CharP F 2] {n k : ℕ}
    (cr cc : Fin k → Fin n) (X : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    gradient X j i = ∑ ε : Fin k → Bool,
      gradient (border cr cc X (fun a => if ε a then 1 else 0)) (Fin.castAdd k j) (Fin.castAdd k i) := by
  rw [gradient_eq_phi_updateRow, border_phi_sum cr cc]
  simp only [gradient_eq_phi_updateRow, border_updateRow, brow_single, phi_updateRow_add,
    Finset.sum_add_distrib]
  have h0 : ∑ ε : Fin k → Bool, phi ((border cr cc X (fun a => if ε a then 1 else 0)).updateRow
      (Fin.castAdd k i) (brow cr i 0)) = 0 := by
    simp only [← border_updateRow]
    rw [← border_phi_sum]
    exact phi_updateRow_zero X i
  rw [h0, add_zero]


theorem sum_bool_fun_eq_sum_range {M : Type*} [AddCommMonoid M] (k : ℕ) (f : (Fin k → Bool) → M) :
    ∑ ε : Fin k → Bool, f ε = ∑ e ∈ range (2 ^ k), f (fun a => e.testBit a.val) := by
  rw [← Fin.sum_univ_eq_sum_range (fun e => f (fun a => e.testBit a.val))]
  symm
  apply Fintype.sum_bijective (fun e : Fin (2^k) => fun a : Fin k => e.val.testBit a.val)
  · rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp⟩
    intro e1 e2 h
    ext; apply Nat.eq_of_testBit_eq; intro b
    by_cases hb : b < k
    · exact congrFun h ⟨b, hb⟩
    · have h2 : 2 ^ k ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le e1.isLt h2),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le e2.isLt h2)]
  · intro e; rfl

theorem border_castAdd_castAdd {R : Type*} [CommRing R] {n k : ℕ} (cr cc : Fin k → Fin n)
    (X : Matrix (Fin n) (Fin n) R) (t : Fin k → R) (i j : Fin n) :
    border cr cc X t (Fin.castAdd k i) (Fin.castAdd k j) = X i j := by simp [border]

theorem border_castAdd_natAdd {R : Type*} [CommRing R] {n k : ℕ} (cr cc : Fin k → Fin n)
    (X : Matrix (Fin n) (Fin n) R) (t : Fin k → R) (i : Fin n) (a : Fin k) :
    border cr cc X t (Fin.castAdd k i) (Fin.natAdd n a) = if i = cr a then 1 else 0 := by
  unfold border
  simp only [Fin.coe_castAdd, i.isLt, dite_true, Fin.val_natAdd,
    show ¬ (n + a.val < n) by omega, dite_false]
  congr 2; ext; simp

theorem border_natAdd_castAdd {R : Type*} [CommRing R] {n k : ℕ} (cr cc : Fin k → Fin n)
    (X : Matrix (Fin n) (Fin n) R) (t : Fin k → R) (a : Fin k) (j : Fin n) :
    border cr cc X t (Fin.natAdd n a) (Fin.castAdd k j) = if j = cc a then 1 else 0 := by
  unfold border
  simp only [Fin.coe_castAdd, j.isLt, dite_true, Fin.val_natAdd,
    show ¬ (n + a.val < n) by omega, dite_false]
  congr 2; ext; simp

theorem border_natAdd_natAdd {R : Type*} [CommRing R] {n k : ℕ} (cr cc : Fin k → Fin n)
    (X : Matrix (Fin n) (Fin n) R) (t : Fin k → R) (a b : Fin k) :
    border cr cc X t (Fin.natAdd n a) (Fin.natAdd n b) = if a = b then t a else 0 := by
  unfold border
  simp only [Fin.val_natAdd, show ¬ (n + a.val < n) by omega, show ¬ (n + b.val < n) by omega,
    dite_false, Nat.add_sub_cancel_left]
  by_cases h : a = b
  · subst h; simp
  · have : a.val ≠ b.val := fun e => h (Fin.ext e)
    simp [this, h]

open Matrix in
theorem border_isUnit {F : Type*} [Field F] {n r k : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (p q : Fin r → Fin n) (hZ : IsUnit (A.submatrix p q).det)
    (hspan : ∃ Lc : Matrix (Fin n) (Fin r) F, A = Lc * A.submatrix p id)
    (cr cc : Fin k → Fin n) (hcr : Function.Injective cr)
    (hcrr : ∀ i : Fin n, (∃ b, cr b = i) ↔ ∀ a, p a ≠ i)
    (hccr : ∀ j : Fin n, (∃ b, cc b = j) ↔ ∀ a, q a ≠ j)
    (t : Fin k → F) : IsUnit (border cr cc A t).det := by
  classical
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  apply hv0
  set x : Fin n → F := fun j => v (Fin.castAdd k j) with hxdef
  set y : Fin k → F := fun a => v (Fin.natAdd n a) with hydef
  have hrow : ∀ i : Fin n, (A *ᵥ x) i + ∑ a, (if i = cr a then y a else 0) = 0 := by
    intro i
    have := congrFun hv (Fin.castAdd k i)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, border_castAdd_castAdd,
      border_castAdd_natAdd, Pi.zero_apply] at this
    simpa [Matrix.mulVec, dotProduct, x, y, ite_mul] using this
  have hcol : ∀ a : Fin k, x (cc a) + t a * y a = 0 := by
    intro a
    have := congrFun hv (Fin.natAdd n a)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, border_natAdd_castAdd,
      border_natAdd_natAdd, Pi.zero_apply, ite_mul, one_mul, zero_mul] at this
    simpa [x, y, Finset.sum_ite_eq] using this
  have hpiv : ∀ b, (A *ᵥ x) (p b) = 0 := by
    intro b
    have h1 := hrow (p b)
    have : ∀ a, ¬ (p b = cr a) := by
      intro a e
      have := (hcrr (p b)).1 ⟨a, e.symm⟩ b
      exact this rfl
    simpa [this] using h1
  obtain ⟨Lc, hLc⟩ := hspan
  have hAx : A *ᵥ x = 0 := by
    have hs : A.submatrix p id *ᵥ x = 0 := by
      funext b; exact hpiv b
    rw [hLc, ← Matrix.mulVec_mulVec]
    simp only [← hLc, hs, Matrix.mulVec_zero]
  have hy : ∀ a, y a = 0 := by
    intro a
    have h1 := hrow (cr a)
    rw [hAx, Pi.zero_apply, zero_add] at h1
    simpa [hcr.eq_iff, Finset.sum_ite_eq] using h1
  have hxc : ∀ a, x (cc a) = 0 := by
    intro a; have := hcol a; rwa [hy a, mul_zero, add_zero] at this
  have hxoff : ∀ j, (∀ c, q c ≠ j) → x j = 0 := by
    intro j hj
    obtain ⟨b, hb⟩ := (hccr j).2 hj
    rw [← hb]; exact hxc b
  have hq : Function.Injective q := by
    intro c1 c2 e
    by_contra hne
    apply hZ.ne_zero
    exact Matrix.det_zero_of_column_eq hne (fun b => by simp [e])
  have hZx : (A.submatrix p q) *ᵥ (fun c => x (q c)) = 0 := by
    funext b
    have h1 := hpiv b
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.zero_apply] at h1 ⊢
    rw [← h1]
    apply Fintype.sum_of_injective q hq
    · intro j hj
      have : x j = 0 := hxoff j (fun c e => hj ⟨c, e⟩)
      simp [this]
    · intro c; rfl
  have hxq : (fun c => x (q c)) = 0 := by
    by_contra hne
    exact hZ.ne_zero (Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, hne, hZx⟩)
  have hx : ∀ j, x j = 0 := by
    intro j
    by_cases hj : ∃ c, q c = j
    · obtain ⟨c, rfl⟩ := hj; exact congrFun hxq c
    · exact hxoff j (fun c e => hj ⟨c, e⟩)
  funext c
  refine Fin.addCases (fun i => ?_) (fun a => ?_) c
  · exact hx i
  · exact hy a


open Matrix in
theorem span_of_rank {F : Type*} [Field F] {n r : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (p q : Fin r → Fin n) (hZ : IsUnit (A.submatrix p q).det) (hr : A.rank = r) :
    ∃ Lc : Matrix (Fin n) (Fin r) F, A = Lc * A.submatrix p id := by
  classical
  have hli : LinearIndependent F (fun a => A (p a)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hv : g ᵥ* (A.submatrix p q) = 0 := by
      funext c
      have := congrFun hg (q c)
      simpa [vecMul, dotProduct, Finset.sum_apply, mul_comm] using this
    by_contra hne
    push Not at hne
    obtain ⟨a, ha⟩ := hne
    exact hZ.ne_zero (Matrix.exists_vecMul_eq_zero_iff.1 ⟨g, fun h => ha (by rw [h]; rfl), hv⟩)
  have hle : Submodule.span F (Set.range (fun a => A (p a))) ≤ Submodule.span F (Set.range A.row) := by
    apply Submodule.span_mono
    rintro _ ⟨a, rfl⟩
    exact ⟨p a, rfl⟩
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by
    rw [finrank_span_eq_card hli, ← rank_eq_finrank_span_row, hr, Fintype.card_fin])
  have hmem : ∀ i, ∃ c : Fin r → F, ∑ a, c a • A (p a) = A i := by
    intro i
    have : A i ∈ Submodule.span F (Set.range (fun a => A (p a))) := by
      rw [heq]; exact Submodule.subset_span ⟨i, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun F).1 this
  choose c hc using hmem
  refine ⟨Matrix.of (fun i a => c i a), ?_⟩
  funext i j
  rw [Matrix.mul_apply]
  conv_lhs => rw [← hc i]
  simp [Finset.sum_apply]

theorem boolean_border_identity {F : Type*} [Field F] [CharP F 2]
    (n k : ℕ) (A : Matrix (Fin n) (Fin n) F) (b : RankBorder A k) :
    (∀ t : Fin k → F, IsUnit (border b.rows b.cols A t).det) ∧
    (oddPolynomial F n =
      ∑ ε : Fin k → Bool,
        phi (border b.rows b.cols
          (fun i j => (MvPolynomial.X (i,j) : MvPolynomial (Fin n × Fin n) F))
          (fun a => MvPolynomial.C (if ε a then (1 : F) else 0)))) := by
  classical
  constructor
  · intro t
    have hZ : IsUnit (A.submatrix (b.I.orderEmbOfFin b.rowCard) (b.J.orderEmbOfFin b.colCard)).det :=
      b.minorUnit
    refine border_isUnit A _ _ hZ (span_of_rank A _ _ hZ rfl) b.rows b.cols b.rows.injective ?_ ?_ t
    · intro i
      have h1 : (∃ b', b.rows b' = i) ↔ i ∉ b.I := by
        have := congrArg (fun s : Set (Fin n) => i ∈ s) b.rowRange
        simpa using this
      rw [h1]
      constructor
      · intro hi a e
        apply hi
        have : i ∈ Set.range (b.I.orderEmbOfFin b.rowCard) := ⟨a, e⟩
        rwa [Finset.range_orderEmbOfFin] at this
      · intro h hi
        have : i ∈ Set.range (b.I.orderEmbOfFin b.rowCard) := by
          rw [Finset.range_orderEmbOfFin]; exact hi
        obtain ⟨a, ha⟩ := this
        exact h a ha
    · intro j
      have h1 : (∃ b', b.cols b' = j) ↔ j ∉ b.J := by
        have := congrArg (fun s : Set (Fin n) => j ∈ s) b.colRange
        simpa using this
      rw [h1]
      constructor
      · intro hj a e
        apply hj
        have : j ∈ Set.range (b.J.orderEmbOfFin b.colCard) := ⟨a, e⟩
        rwa [Finset.range_orderEmbOfFin] at this
      · intro h hj
        have : j ∈ Set.range (b.J.orderEmbOfFin b.colCard) := by
          rw [Finset.range_orderEmbOfFin]; exact hj
        obtain ⟨a, ha⟩ := this
        exact h a ha
  · have h1 := border_phi_sum (R := MvPolynomial (Fin n × Fin n) F) b.rows b.cols
      (fun i j => (MvPolynomial.X (i,j) : MvPolynomial (Fin n × Fin n) F))
    have h2 : phi (fun i j => (MvPolynomial.X (i,j) : MvPolynomial (Fin n × Fin n) F)) =
        oddPolynomial F n := by
      unfold phi; simp [oddPolynomial, map_sum, apply_ite, map_prod]
    have h3 : ∀ ε : Fin k → Bool, (fun a => MvPolynomial.C (if ε a then (1 : F) else 0)) =
        (fun a => if ε a then (1 : MvPolynomial (Fin n × Fin n) F) else 0) := by
      intro ε; funext a; split_ifs <;> simp
    simp only [h3]
    rw [← h1, h2]

end OPS.MC


open OddPermSum.Evaluation

theorem solution {F : Type*} [Field F] [CharP F 2]
    (n k : ℕ) (A : Matrix (Fin n) (Fin n) F) (b : RankBorder A k) :
    (∀ t : Fin k → F, IsUnit (border b.rows b.cols A t).det) ∧
    (oddPolynomial F n =
      ∑ ε : Fin k → Bool,
        phi (border b.rows b.cols
          (fun i j => (MvPolynomial.X (i,j) : MvPolynomial (Fin n × Fin n) F))
          (fun a => MvPolynomial.C (if ε a then (1 : F) else 0)))) :=
  OPS.MC.boolean_border_identity n k A b
