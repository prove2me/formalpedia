-- Prove2me | solution 1 for JakulinBratko.condI_eq_alternating_sum
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:25:59.753613+00:00
-- url     : https://prove2.me/submissions/c6ad21a0-f70b-40f5-93e1-c99998444b72

import Definitions.hex_a0.hex_cc.Def_JakulinBratko_IsLaw
import Definitions.hex_40.hex_fe.Def_JakulinBratko_H
import Definitions.hex_b6.hex_36.Def_JakulinBratko_condI

set_option autoImplicit false
set_option maxHeartbeats 8000000

noncomputable section

namespace JakulinBratko

open Finset BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
  [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

/-- The assignments of `insert X U` are in bijection with pairs (assignment of `U`, value of
`X`), when `X ∉ U`. -/
def assignEquiv (U : Finset ι) {X : ι} (hXU : X ∉ U) :
    ((∀ i : ↥U, α i) × α X) ≃ (∀ i : ↥(insert X U), α i) where
  toFun := fun p i =>
    if h : i.1 = X then Eq.rec p.2 h.symm else p.1 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
  invFun := fun z => (fun u => z ⟨u.1, Finset.mem_insert_of_mem u.2⟩, z ⟨X, Finset.mem_insert_self X U⟩)
  left_inv := by
    intro p
    apply Prod.ext
    · funext u
      dsimp
      rw [dif_neg]
      · intro h; exact hXU (h ▸ u.2)
    · dsimp
      rw [dif_pos rfl]
  right_inv := by
    intro z
    funext i
    rcases i with ⟨ival, iprop⟩
    dsimp
    by_cases hi : ival = X
    · subst X
      rw [dif_pos rfl]
    · rw [dif_neg hi]

/-- The restriction of `a` to `insert X U` equals `assignEquiv (u, x)` iff `a` restricts to `u`
on `U` and takes the value `x` at `X`. -/
lemma restrict_assignEquiv_iff (U : Finset ι) {X : ι} (hXU : X ∉ U)
    (a : ∀ i, α i) (u : ∀ i : ↥U, α i) (x : α X) :
    ((insert X U).restrict a = assignEquiv U hXU (u, x)) ↔ U.restrict a = u ∧ a X = x := by
  constructor
  · intro h
    constructor
    · funext u'
      have h' := congrArg (fun f : (∀ i : ↥(insert X U), α i) => f ⟨u'.1, Finset.mem_insert_of_mem u'.2⟩) h
      unfold assignEquiv at h'
      dsimp [Finset.restrict] at h'
      have hne : u'.1 ≠ X := by intro hh; exact hXU (hh ▸ u'.2)
      rwa [dif_neg hne] at h'
    · have h' := congrArg (fun f : (∀ i : ↥(insert X U), α i) => f ⟨X, Finset.mem_insert_self X U⟩) h
      unfold assignEquiv at h'
      dsimp [Finset.restrict] at h'
      simpa using h'
  · rintro ⟨hu, hx⟩
    funext i
    rcases i with ⟨ival, iprop⟩
    dsimp [Finset.restrict]
    unfold assignEquiv
    dsimp
    by_cases hi : ival = X
    · rw [dif_pos hi]
      subst X
      simpa using hx
    · rw [dif_neg hi]
      have h' := congrArg (fun f : (∀ i : ↥U, α i) => f ⟨ival, (Finset.mem_insert.mp iprop).resolve_left hi⟩) hu
      simpa using h'

/-- The marginal of `P` on `insert X U` at the assignment `assignEquiv (u, x)` is the mass of the
fiber `U.restrict a = u ∧ a X = x`. -/
lemma marg_assignEquiv (P : (∀ i, α i) → ℝ) (U : Finset ι) {X : ι} (hXU : X ∉ U)
    (u : ∀ i : ↥U, α i) (x : α X) :
    marg P (insert X U) (assignEquiv U hXU (u, x)) = ∑ a with (U.restrict a = u ∧ a X = x), P a := by
  unfold marg
  congr 1
  ext a
  simpa [Finset.mem_filter] using restrict_assignEquiv_iff U hXU a u x

/-- Slicing the marginal on `S` at the attribute `X`: the total mass over the fiber `z ⟨X⟩ = x`
is the single-attribute marginal. -/
lemma sum_marg_slice (P : (∀ i, α i) → ℝ) (S : Finset ι) {X : ι} (hX : X ∈ S) (x : α X) :
    (∑ z : (∀ i : S, α i) with z ⟨X, hX⟩ = x, marg P S z) = attrMarg P X x := by
  classical
  unfold marg attrMarg
  calc
    (∑ z : (∀ i : S, α i) with z ⟨X, hX⟩ = x, ∑ a with S.restrict a = z, P a)
    = ∑ z : (∀ i : S, α i) with z ⟨X, hX⟩ = x, ∑ a, (if S.restrict a = z then P a else 0) := by
        refine Finset.sum_congr rfl (fun z hz => ?_)
        rw [Finset.sum_filter (fun a => S.restrict a = z) P]
    _ = ∑ a, ∑ z : (∀ i : S, α i) with z ⟨X, hX⟩ = x, (if S.restrict a = z then P a else 0) := by
        rw [Finset.sum_comm]
    _ = ∑ a, (if a X = x then P a else 0) := by
        refine Finset.sum_congr rfl (fun a ha => ?_)
        by_cases hx : a X = x
        · rw [if_pos hx]
          refine Eq.trans (Finset.sum_eq_single
            (s := Finset.univ.filter (fun z : (∀ i : S, α i) => z ⟨X, hX⟩ = x))
            (f := fun z => if S.restrict a = z then P a else 0) (S.restrict a) ?h0 ?h1) ?h2
          · intro b hb hbne
            rw [if_neg (fun h => hbne h.symm)]
          · intro hnotmem
            have : (S.restrict a) ⟨X, hX⟩ = x := by simpa [Finset.restrict] using hx
            exact (hnotmem (Finset.mem_filter.mpr ⟨Finset.mem_univ (S.restrict a), this⟩)).elim
          · simp
        · rw [if_neg hx]
          refine Finset.sum_eq_zero (fun z hz => ?_)
          rw [if_neg]
          intro h
          apply hx
          calc
            a X = (S.restrict a) ⟨X, hX⟩ := by simp [Finset.restrict]
            _ = z ⟨X, hX⟩ := congrArg (fun f : (∀ i : S, α i) => f ⟨X, hX⟩) h
            _ = x := (Finset.mem_filter.mp hz).2
    _ = ∑ a with a X = x, P a := by rw [Finset.sum_filter (fun a => a X = x) P]



/-- The mass of `condLaw P X x` is `1` when `attrMarg P X x > 0` and `0` otherwise. -/
lemma sum_condLaw (P : (∀ i, α i) → ℝ) (X : ι) (x : α X) :
    (∑ a, condLaw P X x a) = (if attrMarg P X x = 0 then 0 else 1) := by
  classical
  calc
    (∑ a, condLaw P X x a)
    = ∑ a, (if a X = x then P a / attrMarg P X x else 0) := rfl
    _ = ∑ a with a X = x, P a / attrMarg P X x := by
        rw [Finset.sum_filter (fun a => a X = x) (fun a => P a / attrMarg P X x)]
    _ = (∑ a with a X = x, P a) / attrMarg P X x := by rw [Finset.sum_div]
    _ = attrMarg P X x / attrMarg P X x := rfl
    _ = (if attrMarg P X x = 0 then 0 else 1) := by
        by_cases hp : attrMarg P X x = 0
        · rw [hp, div_zero, if_pos rfl]
        · rw [if_neg hp, div_self hp]

/-- The conditional law of a single attribute has entropy `0` when conditioning has no other
attributes. -/
lemma H_condLaw_empty (P : (∀ i, α i) → ℝ) (X : ι) (x : α X) : H (condLaw P X x) ∅ = 0 := by
  classical
  have hfil : ∀ s : (∀ i : ↥(∅ : Finset ι), α i),
      Finset.univ.filter (fun a : (∀ i, α i) => (∅ : Finset ι).restrict a = s) = Finset.univ := by
    intro s
    refine Finset.filter_true_of_mem (fun a _ => ?_)
    funext i
    exact ((Finset.eq_empty_iff_forall_notMem.mp rfl) (i : ι) i.2).elim
  simp only [H, marg]
  simp_rw [hfil]
  rw [sum_condLaw P X x]
  by_cases hp : attrMarg P X x = 0 <;> simp [hp, Real.logb_one, Real.logb_zero]

/-- Nonnegativity of the fiber masses `m`. -/
lemma marg_assignEquiv_nonneg (P : (∀ i, α i) → ℝ) (hP : IsLaw P) (U : Finset ι) {X : ι}
    (hXU : X ∉ U) (u : ∀ i : ↥U, α i) (x : α X) :
    0 ≤ marg P (insert X U) (assignEquiv U hXU (u, x)) := by
  rw [marg_assignEquiv P U hXU u x]
  exact Finset.sum_nonneg (fun a ha => hP.1 a)

/-- The fiber masses `m` are bounded by the single-attribute marginal. -/
lemma marg_assignEquiv_le (P : (∀ i, α i) → ℝ) (hP : IsLaw P) (U : Finset ι) {X : ι}
    (hXU : X ∉ U) (u : ∀ i : ↥U, α i) (x : α X) :
    marg P (insert X U) (assignEquiv U hXU (u, x)) ≤ attrMarg P X x := by
  rw [marg_assignEquiv P U hXU u x]
  unfold attrMarg
  refine Finset.sum_le_sum_of_subset_of_nonneg ?hsub (fun a ha has => hP.1 a)
  intro a ha
  rw [Finset.mem_filter] at ha ⊢
  exact ⟨Finset.mem_univ a, ha.2.2⟩

/-- The slice sum: summing the fiber masses over the `U`-assignments at a fixed value `x` of `X`
gives the single-attribute marginal. -/
lemma sum_marg_assignEquiv (P : (∀ i, α i) → ℝ) (U : Finset ι) {X : ι} (hXU : X ∉ U) (x : α X) :
    (∑ u : (∀ i : ↥U, α i), marg P (insert X U) (assignEquiv U hXU (u, x))) = attrMarg P X x := by
  classical
  calc
    (∑ u : (∀ i : ↥U, α i), marg P (insert X U) (assignEquiv U hXU (u, x)))
    = ∑ u : (∀ i : ↥U, α i), ∑ a with (U.restrict a = u ∧ a X = x), P a := by
        refine Finset.sum_congr rfl (fun u hu => ?_)
        rw [marg_assignEquiv P U hXU u x]
    _ = ∑ a, ∑ u : (∀ i : ↥U, α i), (if U.restrict a = u ∧ a X = x then P a else 0) := by
        calc
          (∑ u : (∀ i : ↥U, α i), ∑ a with (U.restrict a = u ∧ a X = x), P a)
          = ∑ u : (∀ i : ↥U, α i), ∑ a, (if U.restrict a = u ∧ a X = x then P a else 0) := by
              refine Finset.sum_congr rfl (fun u hu => ?_)
              rw [Finset.sum_filter (fun a => U.restrict a = u ∧ a X = x) P]
          _ = ∑ a, ∑ u : (∀ i : ↥U, α i), (if U.restrict a = u ∧ a X = x then P a else 0) := by
              rw [Finset.sum_comm]
    _ = ∑ a, (if a X = x then P a else 0) := by
        refine Finset.sum_congr rfl (fun a ha => ?_)
        by_cases hx : a X = x
        · rw [if_pos hx]
          refine Eq.trans (Finset.sum_eq_single (s := Finset.univ)
            (f := fun u : (∀ i : ↥U, α i) => if U.restrict a = u ∧ a X = x then P a else 0)
            (U.restrict a) ?h0 ?h1) ?h2
          · intro b hb hbne
            rw [if_neg]
            intro hbc
            exact hbne hbc.1.symm
          · intro hnotmem
            exact (hnotmem (Finset.mem_univ (U.restrict a))).elim
          · simp [hx]
        · rw [if_neg hx]
          refine Finset.sum_eq_zero (fun u hu => ?_)
          rw [if_neg]
          rintro ⟨h1, h2⟩
          exact hx h2
    _ = attrMarg P X x := by
        unfold attrMarg
        rw [Finset.sum_filter (fun a => a X = x) P]

/-- The conditional-entropy conversion: `Σ_x p(x) H(P|X=x) = H(P on X ∪ U) − H(X)` written in
the expanded form (with the single-attribute term left as a sum). -/
lemma condEntropy_eq' (P : (∀ i, α i) → ℝ) (hP : IsLaw P) (X : ι) (U : Finset ι) (hXU : X ∉ U) :
    (∑ x : α X, attrMarg P X x * H (condLaw P X x) U)
      = H P (insert X U) + ∑ x : α X, attrMarg P X x * Real.logb 2 (attrMarg P X x) := by
  classical
  let m : (∀ i : ↥U, α i) → α X → ℝ := fun u x => marg P (insert X U) (assignEquiv U hXU (u, x))
  have hmarg : ∀ x u, marg (condLaw P X x) U u = m u x / attrMarg P X x := by
    intro x u
    calc
      marg (condLaw P X x) U u
      = ∑ a with U.restrict a = u ∧ a X = x, P a / attrMarg P X x := by
          unfold marg condLaw
          rw [← Finset.sum_filter (fun a => a X = x) (fun a => P a / attrMarg P X x)]
          congr 1
          ext a
          simp [Finset.mem_filter]
      _ = (∑ a with U.restrict a = u ∧ a X = x, P a) / attrMarg P X x := by
          rw [Finset.sum_div]
      _ = m u x / attrMarg P X x := by
          dsimp [m]
          rw [marg_assignEquiv P U hXU u x]
  have hpx_nonneg : ∀ x, 0 ≤ attrMarg P X x := by
    intro x
    unfold attrMarg
    exact Finset.sum_nonneg (fun a ha => hP.1 a)
  have hLHS : (∑ x : α X, attrMarg P X x * H (condLaw P X x) U)
      = -∑ x : α X, ∑ u : (∀ i : ↥U, α i),
          m u x * Real.logb 2 (m u x / attrMarg P X x) := by
    rw [← Finset.sum_neg_distrib (fun x =>
      ∑ u : (∀ i : ↥U, α i), m u x * Real.logb 2 (m u x / attrMarg P X x))]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    unfold H
    rw [mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun u hu => ?_)
    rw [hmarg x u]
    by_cases hp : attrMarg P X x = 0
    · have hm0 : m u x = 0 := by
        exact le_antisymm (by simpa [hp] using marg_assignEquiv_le P hP U hXU u x)
          (by simpa [hp] using marg_assignEquiv_nonneg P hP U hXU u x)
      simp [hm0, hp]
    · rw [← mul_assoc, mul_div_cancel₀ (m u x) hp]
  have hH : H P (insert X U) = -∑ u : (∀ i : ↥U, α i), ∑ x : α X,
      m u x * Real.logb 2 (m u x) := by
    unfold H
    rw [← Fintype.sum_equiv (assignEquiv U hXU)
      (fun p : ((∀ i : ↥U, α i) × α X) =>
        marg P (insert X U) (assignEquiv U hXU p) * Real.logb 2 (marg P (insert X U) (assignEquiv U hXU p)))]
    rw [← Finset.sum_product' (Finset.univ : Finset ((∀ i : ↥U, α i))) (Finset.univ : Finset (α X))
      (fun u x => m u x * Real.logb 2 (m u x))]
    rw [Finset.univ_product_univ]
    intro x
    rfl
  have hlog : (∑ x : α X, ∑ u : (∀ i : ↥U, α i), m u x * Real.logb 2 (attrMarg P X x))
      = ∑ x : α X, attrMarg P X x * Real.logb 2 (attrMarg P X x) := by
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [← Finset.sum_mul, sum_marg_assignEquiv P U hXU x]
  calc
    (∑ x : α X, attrMarg P X x * H (condLaw P X x) U)
    = -∑ x : α X, ∑ u : (∀ i : ↥U, α i),
        m u x * Real.logb 2 (m u x / attrMarg P X x) := hLHS
    _ = -∑ x : α X, ∑ u : (∀ i : ↥U, α i),
        (m u x * Real.logb 2 (m u x) - m u x * Real.logb 2 (attrMarg P X x)) := by
        refine congrArg Neg.neg ?_
        refine Finset.sum_congr rfl (fun x hx => Finset.sum_congr rfl (fun u hu => ?_))
        by_cases hm0 : m u x = 0
        · rw [hm0]
          simp
        · have hpx0 : attrMarg P X x ≠ 0 := by
            intro hpx
            have hmle : m u x ≤ attrMarg P X x := by
              dsimp [m]
              exact marg_assignEquiv_le P hP U hXU u x
            exact hm0 (le_antisymm (by simpa [hpx] using hmle)
              (by simpa [hpx] using marg_assignEquiv_nonneg P hP U hXU u x))
          rw [Real.logb_div hm0 hpx0]
          ring
    _ = -∑ x : α X, ((∑ u : (∀ i : ↥U, α i), m u x * Real.logb 2 (m u x))
        - ∑ u : (∀ i : ↥U, α i), m u x * Real.logb 2 (attrMarg P X x)) := by
        refine congrArg Neg.neg (Finset.sum_congr rfl (fun x hx => ?_))
        rw [Finset.sum_sub_distrib]
    _ = (-∑ x : α X, ∑ u : (∀ i : ↥U, α i), m u x * Real.logb 2 (m u x))
        + ∑ x : α X, ∑ u : (∀ i : ↥U, α i), m u x * Real.logb 2 (attrMarg P X x) := by
        rw [Finset.sum_sub_distrib]
        ring
    _ = H P (insert X U) + ∑ x : α X, attrMarg P X x * Real.logb 2 (attrMarg P X x) := by
        rw [hlog, Finset.sum_comm, hH]

/-- The entropy of a single attribute is the binary entropy of its marginal, summed over all its
values. -/
lemma H_singleton (P : (∀ i, α i) → ℝ) (hP : IsLaw P) (X : ι) :
    H P {X} = -∑ x : α X, attrMarg P X x * Real.logb 2 (attrMarg P X x) := by
  classical
  have h0 : (∑ x : α X, attrMarg P X x * H (condLaw P X x) ∅) = 0 := by
    refine Finset.sum_eq_zero (fun x hx => ?_)
    rw [H_condLaw_empty P X x, mul_zero]
  have hL := condEntropy_eq' P hP X ∅ (by simp : X ∉ (∅ : Finset ι))
  rw [h0] at hL
  have hH' : H P (insert X ∅) = H P {X} := by simp
  rw [hH'] at hL
  linarith

/-- The conditional-entropy conversion: `Σ_x p(x) H(P|X=x) = H(P on X ∪ U) − H(X)`. -/
lemma condEntropy_eq (P : (∀ i, α i) → ℝ) (hP : IsLaw P) (X : ι) (U : Finset ι) (hXU : X ∉ U) :
    (∑ x : α X, attrMarg P X x * H (condLaw P X x) U) = H P (insert X U) - H P {X} := by
  rw [condEntropy_eq' P hP X U hXU, H_singleton P hP X]
  ring


end JakulinBratko

open JakulinBratko


theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (P : (∀ i, α i) → ℝ) (hP : IsLaw P)
    (X : ι) (R : Finset ι) (hX : X ∉ R) :
    condI P X R =
      -∑ T ∈ R.powerset, (-1 : ℝ) ^ (R.card - T.card) * (H P (T ∪ {X}) - H P {X}) := by
  classical
  calc
    condI P X R
    = ∑ x : α X, attrMarg P X x *
        (-∑ U ∈ R.powerset, (-1 : ℝ) ^ (R.card - U.card) * H (condLaw P X x) U) := by
        unfold condI I
        rfl
    _ = -∑ x : α X, ∑ U ∈ R.powerset,
        attrMarg P X x * ((-1 : ℝ) ^ (R.card - U.card) * H (condLaw P X x) U) := by
        rw [← Finset.sum_neg_distrib (fun x : α X => ∑ U ∈ R.powerset,
          attrMarg P X x * ((-1 : ℝ) ^ (R.card - U.card) * H (condLaw P X x) U))]
        refine Finset.sum_congr rfl (fun x hx => ?_)
        rw [mul_neg, Finset.mul_sum]
    _ = -∑ U ∈ R.powerset, ∑ x : α X,
        attrMarg P X x * ((-1 : ℝ) ^ (R.card - U.card) * H (condLaw P X x) U) := by
        rw [Finset.sum_comm]
    _ = -∑ U ∈ R.powerset,
        ((-1 : ℝ) ^ (R.card - U.card)) * (∑ x : α X, attrMarg P X x * H (condLaw P X x) U) := by
        refine congrArg Neg.neg (Finset.sum_congr rfl (fun U hU => ?_))
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x hx => ?_)
        rw [← mul_assoc]
        ring
    _ = -∑ U ∈ R.powerset,
        ((-1 : ℝ) ^ (R.card - U.card)) * (H P (insert X U) - H P {X}) := by
        refine congrArg Neg.neg (Finset.sum_congr rfl (fun U hU => ?_))
        rw [condEntropy_eq P hP X U (Finset.notMem_of_mem_powerset_of_notMem hU hX)]
    _ = _ := by simp only [Finset.union_singleton]




#print axioms solution
