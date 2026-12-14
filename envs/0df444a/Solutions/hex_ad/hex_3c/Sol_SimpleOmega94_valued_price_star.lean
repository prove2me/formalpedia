-- Prove2me | solution 1 for SimpleOmega94.valued_price_star
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T13:36:25.837324+00:00
-- url     : https://prove2.me/submissions/80f6fa87-b7fc-40fe-9582-d95a87a72320

import Mathlib.Data.Rat.Defs
import Mathlib.Order.WithBot
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic

set_option autoImplicit false

noncomputable section

open BigOperators Filter Topology
open scoped Classical

namespace SimpleOmega94.ValuedPriceStar

/-! ## Section 0: Coordinate tensor algebra -/

private def kronCoord {A : Type} [CommSemiring A] {k : ℕ} {n₁ n₂ : Fin k → ℕ}
    (c₁ : (∀ s, Fin (n₁ s)) → A) (c₂ : (∀ s, Fin (n₂ s)) → A) :
    (∀ s, Fin (n₁ s * n₂ s)) → A :=
  fun idx =>
    c₁ (fun s => (finProdFinEquiv.symm (idx s)).1) *
    c₂ (fun s => (finProdFinEquiv.symm (idx s)).2)

private def kronPowCoord {A : Type} [CommSemiring A] {k : ℕ} {dims : Fin k → ℕ}
    (c : (∀ s, Fin (dims s)) → A) : ∀ m : ℕ, (∀ s, Fin (dims s ^ m)) → A :=
  Nat.rec (motive := fun m => (∀ s, Fin (dims s ^ m)) → A)
    (fun _ => 1) (fun _ ih => kronCoord ih c)

private def addCoord {A : Type} [Zero A] {d : ℕ} {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s, Fin (n₁ s)) → A) (c₂ : (∀ s, Fin (n₂ s)) → A) :
    (∀ s, Fin (n₁ s + n₂ s)) → A :=
  fun idx =>
    if h1 : ∀ s, (idx s).1 < n₁ s then
      c₁ (fun s => ⟨(idx s).1, h1 s⟩)
    else if h2 : ∀ s, n₁ s ≤ (idx s).1 then
      c₂ (fun s => ⟨(idx s).1 - n₁ s, by have := (idx s).2; have := h2 s; omega⟩)
    else 0

private def diagCoord (A : Type) [Zero A] [One A] (d q : ℕ) : (∀ _ : Fin d, Fin q) → A :=
  fun idx => if ∀ s t : Fin d, idx s = idx t then 1 else 0

private def closeCoord {A : Type} [CommSemiring A] {d m : ℕ} {dims : Fin (d + m) → ℕ}
    (c : (∀ s : Fin (d + m), Fin (dims s)) → A)
    (ξ : ∀ r : Fin m, Fin (dims (Fin.natAdd d r)) → A) :
    (∀ i : Fin d, Fin (dims (Fin.castAdd m i))) → A :=
  fun idx_d =>
    ∑ idx_m : (∀ r : Fin m, Fin (dims (Fin.natAdd d r))),
      c (Fin.addCases (motive := fun s => Fin (dims s)) idx_d idx_m) *
      ∏ r : Fin m, ξ r (idx_m r)

private lemma kronPowCoord_zero {A : Type} [CommSemiring A] {k : ℕ} {dims : Fin k → ℕ}
    (c : (∀ s, Fin (dims s)) → A) :
    kronPowCoord c 0 = fun _ => 1 := rfl

private lemma kronPowCoord_succ {A : Type} [CommSemiring A] {k : ℕ} {dims : Fin k → ℕ}
    (c : (∀ s, Fin (dims s)) → A) (m : ℕ) :
    kronPowCoord c (m + 1) = kronCoord (kronPowCoord c m) c := rfl

private lemma map_kronCoord {A B : Type} [CommSemiring A] [CommSemiring B]
    (f : A →+* B) {k : ℕ} {n₁ n₂ : Fin k → ℕ}
    (c₁ : (∀ s, Fin (n₁ s)) → A) (c₂ : (∀ s, Fin (n₂ s)) → A) :
    (fun idx => f (kronCoord c₁ c₂ idx)) = kronCoord (fun idx => f (c₁ idx)) (fun idx => f (c₂ idx)) := by
  funext idx; simp [kronCoord, map_mul]

private lemma map_kronPowCoord {A B : Type} [CommSemiring A] [CommSemiring B]
    (f : A →+* B) {k : ℕ} {dims : Fin k → ℕ}
    (c : (∀ s, Fin (dims s)) → A) (m : ℕ) :
    (fun idx => f (kronPowCoord c m idx)) = kronPowCoord (fun idx => f (c idx)) m := by
  induction m with
  | zero => funext idx; simp [kronPowCoord_zero]
  | succ m ih =>
    funext idx
    change f (kronCoord (kronPowCoord c m) c idx) =
      kronCoord (kronPowCoord (fun i => f (c i)) m) (fun i => f (c i)) idx
    simp only [kronCoord, map_mul]
    rw [← congrFun ih]

private lemma map_addCoord {A B : Type} [CommSemiring A] [CommSemiring B]
    (f : A →+* B) {d : ℕ} {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s, Fin (n₁ s)) → A) (c₂ : (∀ s, Fin (n₂ s)) → A) :
    (fun idx => f (addCoord c₁ c₂ idx)) = addCoord (fun idx => f (c₁ idx)) (fun idx => f (c₂ idx)) := by
  funext idx
  simp only [addCoord]
  split_ifs <;> simp

private lemma kronCoord_ne_zero {A : Type} [CommRing A] [NoZeroDivisors A] {k : ℕ}
    {n₁ n₂ : Fin k → ℕ} {c₁ : (∀ s, Fin (n₁ s)) → A} {c₂ : (∀ s, Fin (n₂ s)) → A}
    (h₁ : ∃ idx, c₁ idx ≠ 0) (h₂ : ∃ idx, c₂ idx ≠ 0) :
    ∃ idx, kronCoord c₁ c₂ idx ≠ 0 := by
  obtain ⟨i₁, hi₁⟩ := h₁
  obtain ⟨i₂, hi₂⟩ := h₂
  refine ⟨fun s => finProdFinEquiv (i₁ s, i₂ s), ?_⟩
  simp [kronCoord, mul_ne_zero hi₁ hi₂]

private lemma kronPowCoord_ne_zero {A : Type} [CommRing A] [NoZeroDivisors A] [Nontrivial A]
    {k : ℕ} {dims : Fin k → ℕ} {c : (∀ s, Fin (dims s)) → A}
    (hc : ∃ idx, c idx ≠ 0) (m : ℕ) :
    ∃ idx, kronPowCoord c m idx ≠ 0 := by
  induction m with
  | zero => exact ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, one_ne_zero⟩
  | succ m ih => exact kronCoord_ne_zero ih hc

/-- Coordinate matrix restriction over a subset `S ⊆ A`. -/
private def CoordRestrictOver {A : Type} [CommSemiring A] (S : Set A) {d : ℕ}
    {n₁ n₂ : Fin d → ℕ} (c₁ : (∀ s, Fin (n₁ s)) → A) (c₂ : (∀ s, Fin (n₂ s)) → A) : Prop :=
  ∃ M : ∀ s : Fin d, Fin (n₁ s) → Fin (n₂ s) → A,
    (∀ s i j, M s i j ∈ S) ∧
    ∀ idx₁, c₁ idx₁ = ∑ idx₂, c₂ idx₂ * ∏ s, M s (idx₁ s) (idx₂ s)


private lemma coordRestrictOver_of_equiv {A : Type} [CommSemiring A] {S : Set A}
    (h0 : (0 : A) ∈ S) (h1 : (1 : A) ∈ S) {d : ℕ} {n₁ n₂ : Fin d → ℕ}
    (e : ∀ s : Fin d, Fin (n₁ s) ≃ Fin (n₂ s))
    (c₂ : (∀ s, Fin (n₂ s)) → A) :
    CoordRestrictOver S (fun idx₁ => c₂ (fun s => e s (idx₁ s))) c₂ := by
  refine ⟨fun s i j => if e s i = j then 1 else 0,
    fun s i j => by dsimp only; split_ifs <;> assumption, fun idx₁ => ?_⟩
  rw [Finset.sum_eq_single (fun s => e s (idx₁ s))]
  · simp
  · intro idx₂ _ hne
    have : ∃ s, e s (idx₁ s) ≠ idx₂ s := by
      by_contra h; push Not at h; exact hne (funext h).symm
    obtain ⟨s₀, hs₀⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hs₀]), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h


private lemma coordTensor_restrict_diag_prod {A : Type} [CommSemiring A] (S : Set A)
    (h0 : (0 : A) ∈ S) (h1 : (1 : A) ∈ S) {d : ℕ} (h0d : 0 < d) {n : Fin d → ℕ}
    (c : (∀ s, Fin (n s)) → A) (hcS : ∀ idx, c idx ∈ S) :
    CoordRestrictOver S c (diagCoord A d (∏ s : Fin d, n s)) := by
  let s₀ : Fin d := ⟨0, h0d⟩
  let e : (∀ s : Fin d, Fin (n s)) ≃ Fin (∏ s : Fin d, n s) :=
    (Fintype.equivFin (∀ s : Fin d, Fin (n s))).trans
      (finCongr (by simp [Fintype.card_pi]))
  refine ⟨fun s i j =>
      if (e.symm j) s = i then (if s = s₀ then c (e.symm j) else 1) else 0,
    fun s i j => by dsimp only; split_ifs; exact hcS _; exact h1; exact h0, fun idx₁ => ?_⟩
  rw [Finset.sum_eq_single (fun _ => e idx₁)]
  · simp [diagCoord]
  · intro idx₂ _ hne
    dsimp only [diagCoord]
    by_cases hall : ∀ s t : Fin d, idx₂ s = idx₂ t
    · rw [if_pos hall, one_mul]
      let q := idx₂ s₀
      have hq : e.symm q ≠ idx₁ := by
        intro heq
        apply hne; funext s
        rw [hall s s₀, ← heq, Equiv.apply_symm_apply]
      have hex : ∃ s, (e.symm q) s ≠ idx₁ s := by
        by_contra h; push Not at h; exact hq (funext h)
      obtain ⟨s, hs⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ s) (by rw [hall s s₀, if_neg hs])
    · rw [if_neg hall, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h


private def EquivCoord {A : Type} {d : ℕ} {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s, Fin (n₁ s)) → A) (c₂ : (∀ s, Fin (n₂ s)) → A) : Prop :=
  ∃ e : ∀ s : Fin d, Fin (n₁ s) ≃ Fin (n₂ s), ∀ idx, c₁ idx = c₂ (fun s => e s (idx s))

private lemma equivCoord_refl {A : Type} {d : ℕ} {n : Fin d → ℕ} (c : (∀ s, Fin (n s)) → A) :
    EquivCoord c c := ⟨fun _ => Equiv.refl _, fun _ => rfl⟩

private lemma equivCoord_symm {A : Type} {d : ℕ} {n₁ n₂ : Fin d → ℕ}
    {c₁ : (∀ s, Fin (n₁ s)) → A} {c₂ : (∀ s, Fin (n₂ s)) → A}
    (h : EquivCoord c₁ c₂) : EquivCoord c₂ c₁ := by
  obtain ⟨e, he⟩ := h
  refine ⟨fun s => (e s).symm, fun idx => ?_⟩
  rw [he]; simp


private def bigKronCoord {A : Type} [CommSemiring A] {d : ℕ} {dims : Fin d → ℕ} :
    {m : ℕ} → (Fin m → ((∀ s, Fin (dims s)) → A)) → ((∀ s, Fin (dims s ^ m)) → A)
  | 0, _ => fun _ => 1
  | m + 1, B => kronCoord (bigKronCoord (fun i => B i.castSucc)) (B (Fin.last m))


private def unrollEquiv (a : ℕ) : ∀ m : ℕ, Fin (a ^ m) ≃ (Fin m → Fin a)
  | 0 =>
    { toFun := fun _ q => Fin.elim0 q
      invFun := fun _ => ⟨0, Nat.zero_lt_one⟩
      left_inv := fun i => Fin.ext (by have := i.2; simp only [pow_zero] at this; dsimp only; omega)
      right_inv := fun f => funext fun q => Fin.elim0 q }
  | m + 1 =>
    { toFun := fun i =>
        let p := finProdFinEquiv.symm (Fin.cast (Nat.pow_succ a m) i)
        Fin.snoc (α := fun _ => Fin a) (unrollEquiv a m p.1) p.2
      invFun := fun f =>
        Fin.cast (Nat.pow_succ a m).symm
          (finProdFinEquiv ((unrollEquiv a m).symm (fun q => f q.castSucc), f (Fin.last m)))
      left_inv := fun i => by
        dsimp only
        have h1 : (fun q : Fin m =>
            Fin.snoc (α := fun _ => Fin a)
              (unrollEquiv a m (finProdFinEquiv.symm (Fin.cast (Nat.pow_succ a m) i)).1)
              (finProdFinEquiv.symm (Fin.cast (Nat.pow_succ a m) i)).2 q.castSucc) =
            unrollEquiv a m (finProdFinEquiv.symm (Fin.cast (Nat.pow_succ a m) i)).1 := by
          funext q; exact Fin.snoc_castSucc _ _ q
        rw [h1, Equiv.symm_apply_apply, Fin.snoc_last, Prod.mk.eta, Equiv.apply_symm_apply]
        exact Fin.ext rfl
      right_inv := fun f => by
        dsimp only
        have hcast : Fin.cast (Nat.pow_succ a m) (Fin.cast (Nat.pow_succ a m).symm
            (finProdFinEquiv ((unrollEquiv a m).symm (fun q => f q.castSucc), f (Fin.last m)))) =
            finProdFinEquiv ((unrollEquiv a m).symm (fun q => f q.castSucc), f (Fin.last m)) :=
          Fin.ext rfl
        rw [hcast, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
        funext q; refine Fin.lastCases ?_ ?_ q
        · exact Fin.snoc_last _ _
        · intro i; exact Fin.snoc_castSucc _ _ i }

private lemma bigKronCoord_eq_prod {d : ℕ} {A : Type} [CommSemiring A] {dims : Fin d → ℕ} :
    ∀ (m : ℕ) (B : Fin m → ((∀ s, Fin (dims s)) → A)) (idx : ∀ s, Fin (dims s ^ m)),
      bigKronCoord B idx = ∏ q : Fin m, B q (fun s => unrollEquiv (dims s) m (idx s) q)
  | 0, _, _ => by simp [bigKronCoord]
  | m + 1, B, idx => by
    change kronCoord (bigKronCoord (fun i => B i.castSucc)) (B (Fin.last m)) idx = _
    dsimp only [kronCoord]
    rw [bigKronCoord_eq_prod m (fun i => B i.castSucc), Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun q _ => ?_
      congr 1; funext s
      have hcast : Fin.cast (Nat.pow_succ (dims s) m) (idx s) = idx s := Fin.ext rfl
      show unrollEquiv (dims s) m (finProdFinEquiv.symm (idx s)).1 q =
        Fin.snoc (α := fun _ => Fin (dims s))
          (unrollEquiv (dims s) m (finProdFinEquiv.symm (Fin.cast (Nat.pow_succ (dims s) m) (idx s))).1)
          (finProdFinEquiv.symm (Fin.cast (Nat.pow_succ (dims s) m) (idx s))).2 q.castSucc
      rw [Fin.snoc_castSucc, hcast]
    · congr 1; funext s
      have hcast : Fin.cast (Nat.pow_succ (dims s) m) (idx s) = idx s := Fin.ext rfl
      show (finProdFinEquiv.symm (idx s)).2 =
        Fin.snoc (α := fun _ => Fin (dims s))
          (unrollEquiv (dims s) m (finProdFinEquiv.symm (Fin.cast (Nat.pow_succ (dims s) m) (idx s))).1)
          (finProdFinEquiv.symm (Fin.cast (Nat.pow_succ (dims s) m) (idx s))).2 (Fin.last m)
      rw [Fin.snoc_last, hcast]

private lemma kronPowCoord_eq_prod {d : ℕ} {A : Type} [CommSemiring A] {dims : Fin d → ℕ}
    (c : (∀ s, Fin (dims s)) → A) (m : ℕ) (idx : ∀ s, Fin (dims s ^ m)) :
    kronPowCoord c m idx = ∏ q : Fin m, c (fun s => unrollEquiv (dims s) m (idx s) q) := by
  have heq : ∀ k : ℕ, kronPowCoord c k = bigKronCoord (fun _ : Fin k => c) := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      funext i
      change kronCoord (kronPowCoord c k) c i = kronCoord (bigKronCoord (fun _ : Fin k => c)) c i
      rw [ih]
  rw [heq m, bigKronCoord_eq_prod]



/-! ## Section 1: Abstract valued-price context and basic closure lemmas -/

private structure ValuedPriceCtx (F U_idx K : Type) [Field F] [Field K] (d : ℕ) (hd : 1 < d) where
  ι : F →+* K
  tPow : ℚ → K
  varU : U_idx → K
  D : ℝ
  hD : 0 < D
  ν : K → WithTop ℚ
  σ_K : Equiv.Perm U_idx → (K ≃+* K)
  p : ∀ (n : Fin d → ℕ), ((∀ s : Fin d, Fin (n s)) → K) → ℝ
  ν_zero : ν 0 = ⊤
  ν_eq_top_iff : ∀ x : K, ν x = ⊤ ↔ x = 0
  ν_mul : ∀ x y : K, ν (x * y) = ν x + ν y
  ν_add : ∀ x y : K, min (ν x) (ν y) ≤ ν (x + y)
  ν_neg : ∀ x : K, ν (-x) = ν x
  ν_tPow : ∀ q : ℚ, ν (tPow q) = ↑q
  tPow_zero : tPow 0 = 1
  tPow_mul : ∀ q₁ q₂ : ℚ, tPow q₁ * tPow q₂ = tPow (q₁ + q₂)
  ν_ι : ∀ a : F, a ≠ 0 → ν (ι a) = 0
  ν_varU : ∀ u : U_idx, ν (varU u) = 0
  ν_varU_sub : ∀ {u₁ u₂ : U_idx}, u₁ ≠ u₂ → ν (varU u₁ - varU u₂) = 0
  σ_ι : ∀ π : Equiv.Perm U_idx, ∀ a : F, σ_K π (ι a) = ι a
  σ_tPow : ∀ π : Equiv.Perm U_idx, ∀ q : ℚ, σ_K π (tPow q) = tPow q
  σ_varU : ∀ π : Equiv.Perm U_idx, ∀ u : U_idx, σ_K π (varU u) = varU (π u)
  ν_σ : ∀ π : Equiv.Perm U_idx, ∀ x : K, ν (σ_K π x) = ν x
  σ_one : σ_K 1 = RingEquiv.refl K
  σ_mul : ∀ π₁ π₂ : Equiv.Perm U_idx, ∀ x : K, σ_K (π₁ * π₂) x = σ_K π₁ (σ_K π₂ x)
  p_σ : ∀ π : Equiv.Perm U_idx, ∀ (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → K),
    p n (fun idx => σ_K π (c idx)) = p n c
  p_mono : ∀ {n₁ n₂ : Fin d → ℕ} {c₁ : (∀ s, Fin (n₁ s)) → K} {c₂ : (∀ s, Fin (n₂ s)) → K},
    (∃ idx, c₁ idx ≠ 0) →
    CoordRestrictOver { x : K | (0 : WithTop ℚ) ≤ ν x } c₁ c₂ →
    p n₁ c₁ ≤ p n₂ c₂
  p_kron : ∀ {n₁ n₂ : Fin d → ℕ} {c₁ : (∀ s, Fin (n₁ s)) → K} {c₂ : (∀ s, Fin (n₂ s)) → K},
    (∃ idx, c₁ idx ≠ 0) → (∃ idx, c₂ idx ≠ 0) →
    p (fun s => n₁ s * n₂ s) (kronCoord c₁ c₂) = p n₁ c₁ + p n₂ c₂
  p_add : ∀ {n₁ n₂ : Fin d → ℕ} {c₁ : (∀ s, Fin (n₁ s)) → K} {c₂ : (∀ s, Fin (n₂ s)) → K},
    (∃ idx, c₁ idx ≠ 0) → (∃ idx, c₂ idx ≠ 0) →
    p (fun s => n₁ s + n₂ s) (addCoord c₁ c₂) =
      D * Real.log (Real.exp (p n₁ c₁ / D) + Real.exp (p n₂ c₂ / D))
  p_diag : ∀ q : ℕ, 0 < q → p (fun _ => q) (diagCoord K d q) = D * Real.log (q : ℝ)
  p_smul : ∀ {a : K} {q : ℚ}, ν a = ↑q →
    ∀ {n : Fin d → ℕ} {c : (∀ s, Fin (n s)) → K}, (∃ idx, c idx ≠ 0) →
    p n (fun idx => a * c idx) = p n c - (q : ℝ)

section CtxBasics

variable {F U_idx K : Type} [Field F] [Field K] {d : ℕ} {hd : 1 < d}
variable (ctx : ValuedPriceCtx F U_idx K d hd)

private def valRingO : Set K := { x : K | (0 : WithTop ℚ) ≤ ctx.ν x }

private lemma valK_eq_coe_of_ne_zero {x : K} (hx : x ≠ 0) : ∃ q : ℚ, ctx.ν x = ↑q := by
  have hnt : ctx.ν x ≠ ⊤ := fun h => hx ((ctx.ν_eq_top_iff x).mp h)
  obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.mp hnt
  exact ⟨q, hq.symm⟩

private lemma valK_one : ctx.ν (1 : K) = (0 : WithTop ℚ) := by
  rw [← ctx.tPow_zero, ctx.ν_tPow]; rfl

private lemma valK_inv {x : K} {q : ℚ} (hx : ctx.ν x = ↑q) : ctx.ν x⁻¹ = ↑(-q) := by
  have hx_ne : x ≠ 0 := fun h => WithTop.top_ne_coe (by rw [← hx, h, ctx.ν_zero])
  obtain ⟨q', hq'⟩ := valK_eq_coe_of_ne_zero ctx (inv_ne_zero hx_ne)
  have hmul : ctx.ν (x * x⁻¹) = ctx.ν x + ctx.ν x⁻¹ := ctx.ν_mul x x⁻¹
  rw [mul_inv_cancel₀ hx_ne, valK_one ctx, hx, hq', ← WithTop.coe_add] at hmul
  have hq0 : q + q' = 0 := by exact_mod_cast hmul.symm
  have : q' = -q := by linarith
  rw [hq', this]

private lemma valRingO_zero : (0 : K) ∈ valRingO ctx := by
  simp [valRingO, ctx.ν_zero]

private lemma valRingO_one : (1 : K) ∈ valRingO ctx := by
  simp [valRingO, valK_one ctx]

private lemma valRingO_add {x y : K} (hx : x ∈ valRingO ctx) (hy : y ∈ valRingO ctx) :
    x + y ∈ valRingO ctx :=
  le_trans (le_min hx hy) (ctx.ν_add x y)

private lemma valRingO_neg {x : K} (hx : x ∈ valRingO ctx) : -x ∈ valRingO ctx := by
  simpa [valRingO, ctx.ν_neg] using hx

private lemma valRingO_sub {x y : K} (hx : x ∈ valRingO ctx) (hy : y ∈ valRingO ctx) :
    x - y ∈ valRingO ctx := by
  rw [sub_eq_add_neg]; exact valRingO_add ctx hx (valRingO_neg ctx hy)

private lemma valRingO_mul {x y : K} (hx : x ∈ valRingO ctx) (hy : y ∈ valRingO ctx) :
    x * y ∈ valRingO ctx := by
  change (0 : WithTop ℚ) ≤ ctx.ν (x * y)
  have hx' : (0 : WithTop ℚ) ≤ ctx.ν x := hx
  have hy' : (0 : WithTop ℚ) ≤ ctx.ν y := hy
  rw [ctx.ν_mul]
  simpa using add_le_add hx' hy'

private lemma valRingO_pow {x : K} (hx : x ∈ valRingO ctx) : ∀ k : ℕ, x ^ k ∈ valRingO ctx
  | 0 => by simpa using valRingO_one ctx
  | k + 1 => by rw [pow_succ]; exact valRingO_mul ctx (valRingO_pow hx k) hx

private lemma valRingO_sum {ι' : Type} (s : Finset ι') (f : ι' → K)
    (hf : ∀ i ∈ s, f i ∈ valRingO ctx) : (∑ i ∈ s, f i) ∈ valRingO ctx := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using valRingO_zero ctx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact valRingO_add ctx (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma valRingO_prod {ι' : Type} (s : Finset ι') (f : ι' → K)
    (hf : ∀ i ∈ s, f i ∈ valRingO ctx) : (∏ i ∈ s, f i) ∈ valRingO ctx := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using valRingO_one ctx
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact valRingO_mul ctx (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma valRingO_ι (a : F) : ctx.ι a ∈ valRingO ctx := by
  by_cases ha : a = 0
  · rw [ha, map_zero]; exact valRingO_zero ctx
  · simp [valRingO, ctx.ν_ι a ha]

private lemma valRingO_varU (u : U_idx) : ctx.varU u ∈ valRingO ctx := by
  simp [valRingO, ctx.ν_varU u]

private lemma valRingO_tPow {q : ℚ} (hq : 0 ≤ q) : ctx.tPow q ∈ valRingO ctx := by
  change (0 : WithTop ℚ) ≤ ctx.ν (ctx.tPow q)
  rw [ctx.ν_tPow]
  exact WithTop.coe_le_coe.mpr hq

private lemma valRingO_inv_of_val_eq_zero {x : K} (hx : ctx.ν x = 0) : x⁻¹ ∈ valRingO ctx := by
  have hx0 : ctx.ν x = ↑(0 : ℚ) := hx
  change (0 : WithTop ℚ) ≤ ctx.ν x⁻¹
  rw [valK_inv ctx hx0]; simp

private lemma valRingO_σ (π : Equiv.Perm U_idx) {x : K} (hx : x ∈ valRingO ctx) :
    ctx.σ_K π x ∈ valRingO ctx := by
  simpa [valRingO, ctx.ν_σ] using hx

private lemma ne_zero_of_valK_eq_zero {x : K} (hx : ctx.ν x = 0) : x ≠ 0 := by
  intro h0; rw [h0, ctx.ν_zero] at hx; exact WithTop.top_ne_coe (a := (0 : ℚ)) hx

private lemma tPow_pow (q : ℚ) : ∀ n : ℕ, (ctx.tPow q) ^ n = ctx.tPow ((n : ℚ) * q)
  | 0 => by simp [ctx.tPow_zero]
  | n + 1 => by rw [pow_succ, tPow_pow q n, ctx.tPow_mul]; congr 1; push_cast; ring

private lemma tPow_ne_zero (q : ℚ) : ctx.tPow q ≠ 0 :=
  fun h0 => WithTop.top_ne_coe (by rw [← ctx.ν_tPow q, h0, ctx.ν_zero])

private lemma tPow_inv (q : ℚ) : (ctx.tPow q)⁻¹ = ctx.tPow (-q) := by
  apply inv_eq_of_mul_eq_one_right
  rw [ctx.tPow_mul, add_neg_cancel, ctx.tPow_zero]

private lemma valK_pow {x : K} {q : ℚ} (hx : ctx.ν x = ↑q) :
    ∀ n : ℕ, ctx.ν (x ^ n) = ↑((n : ℚ) * q)
  | 0 => by simp [valK_one ctx]
  | n + 1 => by
    rw [pow_succ, ctx.ν_mul, valK_pow hx n, hx, ← WithTop.coe_add]
    congr 1; push_cast; ring

private lemma valK_prod_zero {ι' : Type} (s : Finset ι') (f : ι' → K)
    (hf : ∀ i ∈ s, ctx.ν (f i) = 0) : ctx.ν (∏ i ∈ s, f i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using valK_one ctx
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ctx.ν_mul, hf a (Finset.mem_insert_self a s),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), zero_add]

private lemma valK_ι_sub {a₁ a₂ : F} (hne : a₁ ≠ a₂) :
    ctx.ν (ctx.ι a₁ - ctx.ι a₂) = 0 := by
  rw [← map_sub]; exact ctx.ν_ι (a₁ - a₂) (sub_ne_zero.mpr hne)

private lemma pK_equiv {n₁ n₂ : Fin d → ℕ}
    {c₁ : (∀ s, Fin (n₁ s)) → K} {c₂ : (∀ s, Fin (n₂ s)) → K}
    (h : EquivCoord c₁ c₂) (hc₁ : ∃ idx, c₁ idx ≠ 0) :
    ctx.p n₁ c₁ = ctx.p n₂ c₂ := by
  obtain ⟨e, he⟩ := h
  have hc₂ : ∃ idx, c₂ idx ≠ 0 := by
    obtain ⟨idx, hidx⟩ := hc₁
    exact ⟨fun s => e s (idx s), by rwa [← he]⟩
  have h1 : CoordRestrictOver (valRingO ctx) c₁ c₂ := by
    have hfun : c₁ = fun idx => c₂ (fun s => e s (idx s)) := funext he
    rw [hfun]; exact coordRestrictOver_of_equiv (valRingO_zero ctx) (valRingO_one ctx) e c₂
  have h2 : CoordRestrictOver (valRingO ctx) c₂ c₁ := by
    have hfun : c₂ = fun idx => c₁ (fun s => (e s).symm (idx s)) := funext fun idx => by
      rw [he]; simp
    rw [hfun]; exact coordRestrictOver_of_equiv (valRingO_zero ctx) (valRingO_one ctx) (fun s => (e s).symm) c₁
  exact le_antisymm (ctx.p_mono hc₁ h1) (ctx.p_mono hc₂ h2)

private lemma pK_kronPow {n : Fin d → ℕ} {c : (∀ s, Fin (n s)) → K}
    (hc : ∃ idx, c idx ≠ 0) : ∀ m : ℕ,
    ctx.p (fun s => n s ^ m) (kronPowCoord c m) = (m : ℝ) * ctx.p n c
  | 0 => by
    change ctx.p (fun _ => 1) (fun _ => 1) = _
    have h1 : (fun _ : ∀ _ : Fin d, Fin 1 => (1 : K)) = diagCoord K d 1 := by
      funext idx; simp only [diagCoord]; rw [if_pos (fun s t => Subsingleton.elim _ _)]
    rw [h1, ctx.p_diag 1 Nat.zero_lt_one]; simp
  | m + 1 => by
    have hpm := kronPowCoord_ne_zero hc m
    change ctx.p (fun s => n s ^ m * n s) (kronCoord (kronPowCoord c m) c) = _
    rw [ctx.p_kron hpm hc, pK_kronPow hc m]
    push_cast; ring

private def phiK (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → K) : ℝ :=
  if ∃ idx, c idx ≠ 0 then Real.exp (ctx.p n c / ctx.D) else 0

private lemma phiK_nonneg (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → K) :
    0 ≤ phiK ctx n c := by
  dsimp only [phiK]; split_ifs; exact le_of_lt (Real.exp_pos _); exact le_refl 0

private lemma phiK_add_le {n : Fin d → ℕ} (c₁ c₂ : (∀ s, Fin (n s)) → K) :
    phiK ctx n (fun idx => c₁ idx + c₂ idx) ≤ phiK ctx n c₁ + phiK ctx n c₂ := by
  by_cases h12 : ∃ idx, c₁ idx + c₂ idx ≠ 0
  · by_cases h1 : ∃ idx, c₁ idx ≠ 0
    · by_cases h2 : ∃ idx, c₂ idx ≠ 0
      · simp only [phiK, if_pos h12, if_pos h1, if_pos h2]
        have hres : CoordRestrictOver (valRingO ctx) (fun idx => c₁ idx + c₂ idx) (addCoord c₁ c₂) := by
          refine ⟨fun s i j => if j.1 = i.1 ∨ j.1 = n s + i.1 then 1 else 0,
            fun _ _ _ => by dsimp only; split_ifs; exact valRingO_one ctx; exact valRingO_zero ctx,
            fun idx₁ => ?_⟩
          let a₁ : ∀ s, Fin (n s + n s) := fun s => Fin.castAdd (n s) (idx₁ s)
          let a₂ : ∀ s, Fin (n s + n s) := fun s => Fin.natAdd (n s) (idx₁ s)
          have hne : a₁ ≠ a₂ := fun heq => by
            have := congrArg (fun f => (f ⟨0, Nat.zero_lt_of_lt hd⟩).1) heq
            simp only [a₁, a₂, Fin.val_castAdd, Fin.val_natAdd] at this
            have := (idx₁ ⟨0, Nat.zero_lt_of_lt hd⟩).2; omega
          have honly : ∀ idx₂ : ∀ s, Fin (n s + n s), idx₂ ≠ a₁ → idx₂ ≠ a₂ →
              addCoord c₁ c₂ idx₂ * ∏ s, (if (idx₂ s).1 = (idx₁ s).1 ∨ (idx₂ s).1 = n s + (idx₁ s).1 then (1 : K) else 0) = 0 := by
            intro idx₂ hne1 hne2
            by_cases hmatch : ∀ s, (idx₂ s).1 = (idx₁ s).1 ∨ (idx₂ s).1 = n s + (idx₁ s).1
            · have hnot1 : ¬ ∀ s, (idx₂ s).1 < n s := by
                intro hlt; apply hne1; funext s; apply Fin.ext
                rcases hmatch s with h | h
                · exact h
                · have := hlt s; omega
              have hnot2 : ¬ ∀ s, n s ≤ (idx₂ s).1 := by
                intro hge; apply hne2; funext s; apply Fin.ext
                rcases hmatch s with h | h
                · have := hge s; have := (idx₁ s).2; omega
                · exact h
              dsimp only [addCoord]; rw [dif_neg hnot1, dif_neg hnot2, zero_mul]
            · push Not at hmatch; obtain ⟨s, hs⟩ := hmatch
              rw [Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs.1, hs.2]), mul_zero]
          rw [Finset.sum_eq_add a₁ a₂ hne (fun idx₂ _ hne' => honly idx₂ hne'.1 hne'.2)
            (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
          have hval1 : addCoord c₁ c₂ a₁ * ∏ s, (if (a₁ s).1 = (idx₁ s).1 ∨ (a₁ s).1 = n s + (idx₁ s).1 then (1 : K) else 0) = c₁ idx₁ := by
            have hp : ∏ s, (if (a₁ s).1 = (idx₁ s).1 ∨ (a₁ s).1 = n s + (idx₁ s).1 then (1 : K) else 0) = 1 :=
              Finset.prod_eq_one fun s _ => by simp [a₁]
            rw [hp, mul_one]; dsimp only [addCoord, a₁]
            have hlt : ∀ s, (Fin.castAdd (n s) (idx₁ s)).1 < n s := fun s => (idx₁ s).2
            rw [dif_pos hlt]; rfl
          have hval2 : addCoord c₁ c₂ a₂ * ∏ s, (if (a₂ s).1 = (idx₁ s).1 ∨ (a₂ s).1 = n s + (idx₁ s).1 then (1 : K) else 0) = c₂ idx₁ := by
            have hp : ∏ s, (if (a₂ s).1 = (idx₁ s).1 ∨ (a₂ s).1 = n s + (idx₁ s).1 then (1 : K) else 0) = 1 :=
              Finset.prod_eq_one fun s _ => by simp [a₂, add_comm]
            rw [hp, mul_one]; dsimp only [addCoord, a₂]
            have hnot1 : ¬ ∀ s, (Fin.natAdd (n s) (idx₁ s)).1 < n s := fun h => by
              have := h ⟨0, Nat.zero_lt_of_lt hd⟩; simp only [Fin.val_natAdd] at this; omega
            have hge : ∀ s, n s ≤ (Fin.natAdd (n s) (idx₁ s)).1 := fun s => by
              simp only [Fin.val_natAdd]; exact Nat.le_add_right _ _
            rw [dif_neg hnot1, dif_pos hge]
            congr 1; funext s; apply Fin.ext; simp
          rw [hval1, hval2]
        have hle := le_trans (ctx.p_mono h12 hres) (le_of_eq (ctx.p_add h1 h2))
        have hdiv := div_le_div_of_nonneg_right hle (le_of_lt ctx.hD)
        rw [mul_div_cancel_left₀ _ (ne_of_gt ctx.hD)] at hdiv
        have hexp := Real.exp_le_exp.mpr hdiv
        rwa [Real.exp_log (by positivity)] at hexp
      · push Not at h2
        have heq : (fun idx => c₁ idx + c₂ idx) = c₁ := funext fun idx => by rw [h2 idx, add_zero]
        rw [heq]; linarith [phiK_nonneg ctx n c₂]
    · push Not at h1
      have heq : (fun idx => c₁ idx + c₂ idx) = c₂ := funext fun idx => by rw [h1 idx, zero_add]
      rw [heq]; linarith [phiK_nonneg ctx n c₁]
  · simp only [phiK, if_neg h12]
    exact add_nonneg (phiK_nonneg ctx n c₁) (phiK_nonneg ctx n c₂)

private lemma phiK_sum_le {ι' : Type} (s : Finset ι') {n : Fin d → ℕ}
    (f : ι' → ((∀ r, Fin (n r)) → K)) :
    phiK ctx n (fun idx => ∑ j ∈ s, f j idx) ≤ ∑ j ∈ s, phiK ctx n (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phiK]
  | insert a s ha ih =>
    have heq : (fun idx => ∑ j ∈ insert a s, f j idx) = fun idx => f a idx + ∑ j ∈ s, f j idx :=
      funext fun idx => Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha]
    exact le_trans (phiK_add_le ctx _ _) (add_le_add (le_refl _) ih)

private lemma pK_sum_le {ι' : Type} (s : Finset ι') {n : Fin d → ℕ}
    (f : ι' → ((∀ r, Fin (n r)) → K)) {B : ℝ}
    (hsum_ne : ∃ idx, (∑ j ∈ s, f j idx) ≠ 0)
    (hbound : ∀ j ∈ s, (∃ idx, f j idx ≠ 0) → ctx.p n (f j) ≤ B) :
    ctx.p n (fun idx => ∑ j ∈ s, f j idx) ≤ B + ctx.D * Real.log (s.card : ℝ) := by
  have hs_ne : s.Nonempty := by
    obtain ⟨idx, hidx⟩ := hsum_ne
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty.mp hemp] at hidx; simp at hidx
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs_ne.card_pos
  have hphi_le : Real.exp (ctx.p n (fun idx => ∑ j ∈ s, f j idx) / ctx.D) ≤
      (s.card : ℝ) * Real.exp (B / ctx.D) := by
    have h1 := phiK_sum_le ctx s f
    simp only [phiK, if_pos hsum_ne] at h1
    refine le_trans h1 ?_
    calc ∑ j ∈ s, phiK ctx n (f j)
        ≤ ∑ _j ∈ s, Real.exp (B / ctx.D) := by
          refine Finset.sum_le_sum fun j hj => ?_
          dsimp only [phiK]
          split_ifs with hfj
          · exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (hbound j hj hfj) (le_of_lt ctx.hD))
          · exact le_of_lt (Real.exp_pos _)
      _ = (s.card : ℝ) * Real.exp (B / ctx.D) := by simp
  have hlog := Real.log_le_log (Real.exp_pos _) hphi_le
  rw [Real.log_exp, Real.log_mul (ne_of_gt hcard_pos) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt ctx.hD)
  rw [mul_div_cancel₀ _ (ne_of_gt ctx.hD), mul_add, mul_div_cancel₀ _ (ne_of_gt ctx.hD)] at hmul
  linarith

private lemma pK_le_sum_log_of_O {n : Fin d → ℕ}
    {c : (∀ s, Fin (n s)) → K}
    (hc : ∃ idx, c idx ≠ 0) (hcO : ∀ idx, c idx ∈ valRingO ctx) :
    ctx.p n c ≤ ctx.D * ∑ s : Fin d, Real.log (n s : ℝ) := by
  have hns_pos : ∀ s : Fin d, 0 < n s := by
    obtain ⟨idx, _⟩ := hc; exact fun s => Nat.pos_of_ne_zero (Fin.pos (idx s) |>.ne')
  have hprod_pos : 0 < ∏ s : Fin d, n s := Finset.prod_pos fun s _ => hns_pos s
  have hres := coordTensor_restrict_diag_prod (valRingO ctx) (valRingO_zero ctx) (valRingO_one ctx)
    (Nat.zero_lt_of_lt hd) c hcO
  have hle := ctx.p_mono hc hres
  rw [ctx.p_diag (∏ s : Fin d, n s) hprod_pos] at hle
  have hlog_prod : Real.log ((∏ s : Fin d, n s : ℕ) : ℝ) = ∑ s : Fin d, Real.log (n s : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod fun s _ => Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hns_pos s))]
  rwa [hlog_prod] at hle

end CtxBasics

/-! ## Section 5: Valued-price `β_p`, bounds, and `F`-closure reduction -/

section BetaPAndFClosure

section GridLagrange

/-- Index equivalence `Fin ((a ^ n) ^ k) ≃ Fin (a ^ (n * k))` compatible with `unrollEquiv`. -/
private def mulPowEquiv (a n k : ℕ) : Fin ((a ^ n) ^ k) ≃ Fin (a ^ (n * k)) :=
  (unrollEquiv (a ^ n) k).trans
    ((Equiv.piCongrRight fun _ => unrollEquiv a n).trans
      ((Equiv.curry (Fin k) (Fin n) (Fin a)).symm.trans
        ((Equiv.arrowCongr (finProdFinEquiv.trans (finCongr (mul_comm k n))) (Equiv.refl (Fin a))).trans
          (unrollEquiv a (n * k)).symm)))

private lemma kronPowCoord_kronPowCoord {A : Type} [CommSemiring A] {r : ℕ} {dims : Fin r → ℕ}
    (c : (∀ s, Fin (dims s)) → A) (n k : ℕ) (idx : ∀ s, Fin ((dims s ^ n) ^ k)) :
    kronPowCoord (kronPowCoord c n) k idx =
      kronPowCoord c (n * k) (fun s => mulPowEquiv (dims s) n k (idx s)) := by
  rw [kronPowCoord_eq_prod, kronPowCoord_eq_prod]
  conv_lhs => arg 2; ext q; rw [kronPowCoord_eq_prod]
  rw [← Fintype.prod_prod_type']
  let e : (Fin k × Fin n) ≃ Fin (n * k) := finProdFinEquiv.trans (finCongr (mul_comm k n))
  rw [← Equiv.prod_comp e]
  refine Finset.prod_congr rfl fun p _ => ?_
  congr 1; funext s
  simp [mulPowEquiv, e, Function.uncurry]

/-- Kronecker power of a closed coordinate tensor is equivalent to closing a higher Kronecker power. -/
private lemma kronPowCoord_closeCoord {A : Type} [CommSemiring A] {d m : ℕ}
    {dims : Fin (d + m) → ℕ} (c : (∀ s : Fin (d + m), Fin (dims s)) → A)
    (n_pow k : ℕ)
    (ξ : ∀ j : Fin m, Fin (dims (Fin.natAdd d j) ^ n_pow) → A) :
    let ξ_k : ∀ j : Fin m, Fin (dims (Fin.natAdd d j) ^ (n_pow * k)) → A :=
      fun j a => ∏ q : Fin k, ξ j (unrollEquiv (dims (Fin.natAdd d j) ^ n_pow) k
        ((mulPowEquiv (dims (Fin.natAdd d j)) n_pow k).symm a) q)
    EquivCoord
      (kronPowCoord (closeCoord (kronPowCoord c n_pow) ξ) k)
      (closeCoord (kronPowCoord c (n_pow * k)) ξ_k) := by
  intro ξ_k
  refine ⟨fun i => mulPowEquiv (dims (Fin.castAdd m i)) n_pow k, fun idx_d => ?_⟩
  rw [kronPowCoord_eq_prod]
  dsimp only [closeCoord]
  rw [Fintype.prod_sum]
  let eM : (Fin k → (∀ j : Fin m, Fin (dims (Fin.natAdd d j) ^ n_pow))) ≃
      (∀ j : Fin m, Fin (dims (Fin.natAdd d j) ^ (n_pow * k))) :=
    (Equiv.piComm (fun _ (j : Fin m) => Fin (dims (Fin.natAdd d j) ^ n_pow))).trans
      (Equiv.piCongrRight fun j =>
        (unrollEquiv (dims (Fin.natAdd d j) ^ n_pow) k).symm.trans
          (mulPowEquiv (dims (Fin.natAdd d j)) n_pow k))
  rw [← Equiv.sum_comp eM]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  · let fullIdx : ∀ s : Fin (d + m), Fin ((dims s ^ n_pow) ^ k) :=
      Fin.addCases (motive := fun s => Fin ((dims s ^ n_pow) ^ k))
        idx_d (fun j => (unrollEquiv (dims (Fin.natAdd d j) ^ n_pow) k).symm (fun q => f q j))
    have hL : ∏ q : Fin k, kronPowCoord c n_pow
          (Fin.addCases (motive := fun s => Fin (dims s ^ n_pow))
            (fun i => unrollEquiv (dims (Fin.castAdd m i) ^ n_pow) k (idx_d i) q) (f q)) =
        kronPowCoord (kronPowCoord c n_pow) k fullIdx := by
      rw [kronPowCoord_eq_prod]
      refine Finset.prod_congr rfl fun q _ => ?_
      congr 1; funext s
      refine Fin.addCases (motive := fun s => Fin.addCases (motive := fun s => Fin (dims s ^ n_pow))
          (fun i => unrollEquiv (dims (Fin.castAdd m i) ^ n_pow) k (idx_d i) q) (f q) s =
          unrollEquiv (dims s ^ n_pow) k (fullIdx s) q) ?_ ?_ s
      · intro i; simp [fullIdx, Fin.addCases_left]
      · intro j; simp [fullIdx, Fin.addCases_right]
    rw [hL, kronPowCoord_kronPowCoord]
    congr 1; funext s
    refine Fin.addCases (motive := fun s =>
        mulPowEquiv (dims s) n_pow k (fullIdx s) =
        Fin.addCases (motive := fun s => Fin (dims s ^ (n_pow * k)))
          (fun i => mulPowEquiv (dims (Fin.castAdd m i)) n_pow k (idx_d i)) (eM f) s) ?_ ?_ s
    · intro i; simp [fullIdx, Fin.addCases_left]
    · intro j; simp [fullIdx, eM, Fin.addCases_right]; rfl
  · rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ => ?_
    dsimp only [ξ_k, eM]
    refine Finset.prod_congr rfl fun q _ => ?_
    simp

/-- Pick `N` distinct elements in any infinite type `F`. -/
private lemma exists_injective_fin (F : Type) [Infinite F] (N : ℕ) :
    ∃ a : Fin N → F, Function.Injective a := by
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq F N
  have hcard : Fintype.card S = N := by rw [Fintype.card_coe, hS]
  let e : Fin N ≃ S := (Fintype.equivFinOfCardEq hcard).symm
  exact ⟨fun i => (e i).1, fun i j hij => e.injective (Subtype.ext hij)⟩

/-- 1D Lagrange basis polynomials over a field `F`. -/
private def lagPoly {F : Type} [Field F] {k : ℕ} (a : Fin (k + 1) → F) (i : Fin (k + 1)) : Polynomial F :=
  ∏ j ∈ Finset.univ.erase i, Polynomial.C ((a i - a j)⁻¹) * (Polynomial.X - Polynomial.C (a j))

private lemma lagPoly_natDegree_le {F : Type} [Field F] {k : ℕ} (a : Fin (k + 1) → F) (i : Fin (k + 1)) :
    (lagPoly a i).natDegree ≤ k := by
  dsimp only [lagPoly]
  calc (∏ j ∈ Finset.univ.erase i, Polynomial.C ((a i - a j)⁻¹) * (Polynomial.X - Polynomial.C (a j))).natDegree
      ≤ ∑ j ∈ Finset.univ.erase i, (Polynomial.C ((a i - a j)⁻¹) * (Polynomial.X - Polynomial.C (a j))).natDegree :=
        Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _j ∈ Finset.univ.erase i, 1 := by
        refine Finset.sum_le_sum fun j _ => ?_
        calc _ ≤ (Polynomial.C ((a i - a j)⁻¹)).natDegree + (Polynomial.X - Polynomial.C (a j)).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 0 + 1 := add_le_add (by simp) (by simp)
          _ = 1 := zero_add 1
    _ = k := by simp

private lemma lagPoly_eval {F : Type} [Field F] {k : ℕ} {a : Fin (k + 1) → F}
    (ha : Function.Injective a) (i j : Fin (k + 1)) :
    (lagPoly a i).eval (a j) = if j = i then 1 else 0 := by
  dsimp only [lagPoly]
  rw [Polynomial.eval_prod]
  by_cases hji : j = i
  · subst hji; rw [if_pos rfl]
    refine Finset.prod_eq_one fun r hr => ?_
    have hne : a j - a r ≠ 0 := sub_ne_zero.mpr fun heq => (Finset.mem_erase.mp hr).1 (ha heq.symm)
    simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
      inv_mul_cancel₀ hne]
  · rw [if_neg hji]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) ?_
    simp

/-- 1D Lagrange interpolation over a field extension `F →+* K`. -/
private lemma lagrange_interp_1d {F K : Type} [Field F] [Field K] (ι : F →+* K)
    {k : ℕ} {a : Fin (k + 1) → F} (ha : Function.Injective a)
    {f : Polynomial K} (hf : f.natDegree ≤ k) (z : K) :
    f.eval z = ∑ i : Fin (k + 1), f.eval (ι (a i)) * ((lagPoly a i).map ι).eval z := by
  let g : Polynomial K := ∑ i : Fin (k + 1), Polynomial.C (f.eval (ι (a i))) * (lagPoly a i).map ι
  have hfg : f = g := by
    by_contra hne
    have hsub_ne : f - g ≠ 0 := sub_ne_zero.mpr hne
    have hdeg_g : g.natDegree ≤ k := by
      refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun i _ => ?_)
      calc (Polynomial.C (f.eval (ι (a i))) * (lagPoly a i).map ι).natDegree
          ≤ (Polynomial.C (f.eval (ι (a i)))).natDegree + ((lagPoly a i).map ι).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 0 + (lagPoly a i).natDegree := add_le_add (by simp) Polynomial.natDegree_map_le
        _ ≤ k := by rw [zero_add]; exact lagPoly_natDegree_le a i
    have hdeg_sub : (f - g).natDegree ≤ k := le_trans (Polynomial.natDegree_sub_le f g) (max_le hf hdeg_g)
    have hroots : ∀ j : Fin (k + 1), ι (a j) ∈ (f - g).roots := fun j => by
      rw [Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def, Polynomial.eval_sub]
      have hg_ev : g.eval (ι (a j)) = f.eval (ι (a j)) := by
        dsimp only [g]
        rw [Polynomial.eval_finsetSum]
        rw [Finset.sum_eq_single j]
        · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map_apply,
            lagPoly_eval ha j j, if_pos rfl, map_one, mul_one]
        · intro i _ hij
          rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map_apply,
            lagPoly_eval ha i j, if_neg (Ne.symm hij), map_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hg_ev, sub_self]
    have hcard_le : (Finset.univ.image (fun j : Fin (k + 1) => ι (a j))).card ≤ (f - g).roots.card := by
      have hsub : (Finset.univ.image (fun j : Fin (k + 1) => ι (a j))).val ⊆ (f - g).roots := by
        intro x hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hx)
        exact hroots j
      exact Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub)
    have hcard_img : (Finset.univ.image (fun j : Fin (k + 1) => ι (a j))).card = k + 1 := by
      rw [Finset.card_image_of_injective _ (fun j₁ j₂ h => ha (ι.injective h)),
        Finset.card_univ, Fintype.card_fin]
    have hcard_roots := Polynomial.card_roots' (f - g)
    omega
  conv_lhs => rw [hfg]
  simp [g, Polynomial.eval_finsetSum]

/-- Predicate: `G : (Fin M → K) → K` is a polynomial of degree `≤ k` in each coordinate separately. -/
private def CoordPolyDegLe {K : Type} [CommRing K] (k : ℕ) : ∀ {M : ℕ}, ((Fin M → K) → K) → Prop
  | 0, _ => True
  | M + 1, G =>
    (∀ (x : Fin M → K), ∃ p : Polynomial K, p.natDegree ≤ k ∧
      ∀ t : K, G (Fin.snoc (α := fun _ => K) x t) = p.eval t) ∧
    (∀ t : K, CoordPolyDegLe k (fun x : Fin M → K => G (Fin.snoc (α := fun _ => K) x t)))

private lemma coordPolyDegLe_mono {K : Type} [CommRing K] {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    ∀ {M : ℕ} {G : (Fin M → K) → K}, CoordPolyDegLe k₁ G → CoordPolyDegLe k₂ G
  | 0, _, _ => trivial
  | _ + 1, _, ⟨h1, h2⟩ =>
    ⟨fun x => let ⟨p, hp, hev⟩ := h1 x; ⟨p, le_trans hp hk, hev⟩,
     fun t => coordPolyDegLe_mono hk (h2 t)⟩

private lemma coordPolyDegLe_const {K : Type} [CommRing K] (c : K) :
    ∀ {M : ℕ}, CoordPolyDegLe 0 (fun _ : Fin M → K => c)
  | 0 => trivial
  | _ + 1 => ⟨fun _ => ⟨Polynomial.C c, by simp, fun _ => by simp⟩, fun _ => coordPolyDegLe_const c⟩

private lemma coordPolyDegLe_coord {K : Type} [CommRing K] :
    ∀ {M : ℕ} (r : Fin M), CoordPolyDegLe 1 (fun z : Fin M → K => z r)
  | 0, r => Fin.elim0 r
  | M + 1, r => by
    refine Fin.lastCases ?_ ?_ r
    · refine ⟨fun _ => ⟨Polynomial.X, Polynomial.natDegree_X_le, fun t => by simp [Fin.snoc_last]⟩, fun t => ?_⟩
      have heq : (fun x : Fin M → K => Fin.snoc (α := fun _ => K) x t (Fin.last M)) = fun _ => t :=
        funext fun x => Fin.snoc_last (α := fun _ => K) t x
      rw [heq]
      exact coordPolyDegLe_mono (Nat.zero_le 1) (coordPolyDegLe_const t (M := M))
    · intro r'
      refine ⟨fun x => ⟨Polynomial.C (x r'), by simp, fun t => by simp [Fin.snoc_castSucc]⟩, fun t => ?_⟩
      have heq : (fun x : Fin M → K => Fin.snoc (α := fun _ => K) x t r'.castSucc) = fun x => x r' :=
        funext fun x => Fin.snoc_castSucc (α := fun _ => K) t x r'
      rw [heq]
      exact coordPolyDegLe_coord r'

private lemma coordPolyDegLe_add {K : Type} [CommRing K] {k₁ k₂ : ℕ} :
    ∀ {M : ℕ} {G₁ G₂ : (Fin M → K) → K},
      CoordPolyDegLe k₁ G₁ → CoordPolyDegLe k₂ G₂ →
      CoordPolyDegLe (max k₁ k₂) (fun z => G₁ z + G₂ z)
  | 0, _, _, _, _ => trivial
  | _ + 1, _, _, ⟨h1a, h1b⟩, ⟨h2a, h2b⟩ =>
    ⟨fun x => by
      obtain ⟨p₁, hp₁, hev₁⟩ := h1a x
      obtain ⟨p₂, hp₂, hev₂⟩ := h2a x
      exact ⟨p₁ + p₂, le_trans (Polynomial.natDegree_add_le p₁ p₂) (max_le_max hp₁ hp₂),
        fun t => by dsimp only; rw [hev₁ t, hev₂ t, Polynomial.eval_add]⟩,
     fun t => coordPolyDegLe_add (h1b t) (h2b t)⟩

private lemma coordPolyDegLe_mul {K : Type} [CommRing K] {k₁ k₂ : ℕ} :
    ∀ {M : ℕ} {G₁ G₂ : (Fin M → K) → K},
      CoordPolyDegLe k₁ G₁ → CoordPolyDegLe k₂ G₂ →
      CoordPolyDegLe (k₁ + k₂) (fun z => G₁ z * G₂ z)
  | 0, _, _, _, _ => trivial
  | _ + 1, _, _, ⟨h1a, h1b⟩, ⟨h2a, h2b⟩ =>
    ⟨fun x => by
      obtain ⟨p₁, hp₁, hev₁⟩ := h1a x
      obtain ⟨p₂, hp₂, hev₂⟩ := h2a x
      exact ⟨p₁ * p₂, le_trans Polynomial.natDegree_mul_le (add_le_add hp₁ hp₂),
        fun t => by dsimp only; rw [hev₁ t, hev₂ t, Polynomial.eval_mul]⟩,
     fun t => coordPolyDegLe_mul (h1b t) (h2b t)⟩

private lemma coordPolyDegLe_sum {K : Type} [CommRing K] {ι : Type} (s : Finset ι) (k : ℕ)
    {M : ℕ} (f : ι → ((Fin M → K) → K)) (hf : ∀ i ∈ s, CoordPolyDegLe k (f i)) :
    CoordPolyDegLe k (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using coordPolyDegLe_mono (Nat.zero_le k) (coordPolyDegLe_const (0 : K) (M := M))
  | insert a s ha ih =>
    have heq : (fun z => ∑ i ∈ insert a s, f i z) = fun z => f a z + ∑ i ∈ s, f i z :=
      funext fun z => Finset.sum_insert ha
    rw [heq]
    have h1 := coordPolyDegLe_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa only [max_self] using h1

private lemma coordPolyDegLe_prod_deg1 {K : Type} [CommRing K] {ι : Type} (s : Finset ι)
    {M : ℕ} (f : ι → ((Fin M → K) → K)) (hf : ∀ i ∈ s, CoordPolyDegLe 1 (f i)) :
    CoordPolyDegLe s.card (fun z => ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coordPolyDegLe_const (1 : K) (M := M)
  | insert a s ha ih =>
    have heq : (fun z => ∏ i ∈ insert a s, f i z) = fun z => f a z * ∏ i ∈ s, f i z :=
      funext fun z => Finset.prod_insert ha
    rw [heq, Finset.card_insert_of_notMem ha, add_comm]
    exact coordPolyDegLe_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma coordPolyDegLe_prod_injOn {K : Type} [CommRing K] {ι : Type} :
    ∀ {L : ℕ} (T : Finset ι) (f : ι → Fin L), Set.InjOn f (T : Set ι) →
      CoordPolyDegLe 1 (fun z : Fin L → K => ∏ j ∈ T, z (f j))
  | 0, _, _, _ => trivial
  | L + 1, T, f, hf => by
    classical
    constructor
    · intro x
      by_cases hex : ∃ j ∈ T, f j = Fin.last L
      · obtain ⟨j₀, hj₀T, hj₀⟩ := hex
        let rest : K := ∏ j ∈ T.erase j₀, Fin.snoc (α := fun _ => K) x 0 (f j)
        refine ⟨Polynomial.C rest * Polynomial.X,
          le_trans Polynomial.natDegree_mul_le
            (by rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_X_le), fun t => ?_⟩
        dsimp only
        rw [← Finset.mul_prod_erase T _ hj₀T, hj₀, Fin.snoc_last, mul_comm,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        congr 1; refine Finset.prod_congr rfl fun j hj => ?_
        have hne_last : f j ≠ Fin.last L := fun heq =>
          (Finset.mem_erase.mp hj).1 (hf (Finset.mem_of_mem_erase hj) hj₀T (heq.trans hj₀.symm))
        obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr hne_last
        rw [← hi, Fin.snoc_castSucc, Fin.snoc_castSucc]
      · push Not at hex
        refine ⟨Polynomial.C (∏ j ∈ T, Fin.snoc (α := fun _ => K) x 0 (f j)),
          by rw [Polynomial.natDegree_C]; exact Nat.zero_le 1, fun t => ?_⟩
        rw [Polynomial.eval_C]
        refine Finset.prod_congr rfl fun j hj => ?_
        obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr (hex j hj)
        rw [← hi, Fin.snoc_castSucc, Fin.snoc_castSucc]
    · intro t
      by_cases hL : L = 0
      · subst hL; trivial
      · have hL_pos : 0 < L := Nat.pos_of_ne_zero hL
        let T' : Finset ι := T.filter (fun j => f j ≠ Fin.last L)
        let T_last : Finset ι := T.filter (fun j => f j = Fin.last L)
        let g : ι → Fin L := fun j =>
          if h : f j ≠ Fin.last L then (Fin.exists_castSucc_eq.mpr h).choose else ⟨0, hL_pos⟩
        have hg_spec : ∀ j ∈ T', (g j).castSucc = f j := fun j hj => by
          have hne : f j ≠ Fin.last L := (Finset.mem_filter.mp hj).2
          dsimp only [g]; rw [dif_pos hne]
          exact (Fin.exists_castSucc_eq.mpr hne).choose_spec
        have hg_inj : Set.InjOn g (T' : Set ι) := by
          intro j₁ hj₁ j₂ hj₂ heq
          apply hf (Finset.mem_filter.mp hj₁).1 (Finset.mem_filter.mp hj₂).1
          rw [← hg_spec j₁ hj₁, ← hg_spec j₂ hj₂, heq]
        have hfun : (fun x : Fin L → K => ∏ j ∈ T, Fin.snoc (α := fun _ => K) x t (f j)) =
            fun x => (∏ _j ∈ T_last, t) * ∏ j ∈ T', x (g j) := by
          funext x
          rw [← Finset.prod_filter_mul_prod_filter_not T (fun j => f j = Fin.last L)]
          congr 1
          · refine Finset.prod_congr rfl fun j hj => ?_
            rw [(Finset.mem_filter.mp hj).2, Fin.snoc_last]
          · refine Finset.prod_congr rfl fun j hj => ?_
            rw [← hg_spec j hj, Fin.snoc_castSucc]
        rw [hfun]
        simpa only [zero_add] using coordPolyDegLe_mul
          (coordPolyDegLe_const (∏ _j ∈ T_last, t) (M := L))
          (coordPolyDegLe_prod_injOn T' g hg_inj)

/-- Tensor-product Lagrange grid weights over `F →+* K`. -/
private def gridWeight {F K : Type} [Field F] [Field K] (ι : F →+* K)
    {k M : ℕ} (a : Fin (k + 1) → F) (z : Fin M → K) (α : Fin M → Fin (k + 1)) : K :=
  ∏ r : Fin M, ((lagPoly a (α r)).map ι).eval (z r)

/-- Multivariate grid Lagrange interpolation over `F →+* K`. -/
private lemma grid_lagrange_eval {F K : Type} [Field F] [Field K] (ι : F →+* K)
    {k : ℕ} {a : Fin (k + 1) → F} (ha : Function.Injective a) :
    ∀ {M : ℕ} {G : (Fin M → K) → K}, CoordPolyDegLe k G →
      ∀ z : Fin M → K,
        G z = ∑ α : Fin M → Fin (k + 1), gridWeight ι a z α * G (fun r => ι (a (α r)))
  | 0, G, _, z => by
    have huniq : (Finset.univ : Finset (Fin 0 → Fin (k + 1))) = {fun r => Fin.elim0 r} := by
      ext f; simp [funext_iff]
    rw [huniq, Finset.sum_singleton]
    have hz : z = fun r => ι (a (Fin.elim0 r)) := funext fun r => Fin.elim0 r
    simp [gridWeight, ← hz]
  | M + 1, G, ⟨h1, h2⟩, z => by
    let z' : Fin M → K := fun r => z r.castSucc
    have hz_snoc : z = Fin.snoc (α := fun _ => K) z' (z (Fin.last M)) := by
      funext r; refine Fin.lastCases ?_ ?_ r
      · exact (Fin.snoc_last (α := fun _ => K) (z (Fin.last M)) z').symm
      · intro i; exact (Fin.snoc_castSucc (α := fun _ => K) (z (Fin.last M)) z' i).symm
    obtain ⟨p, hp, hev⟩ := h1 z'
    have hstep1 : G z = ∑ i : Fin (k + 1),
        G (Fin.snoc (α := fun _ => K) z' (ι (a i))) *
        ((lagPoly a i).map ι).eval (z (Fin.last M)) := by
      conv_lhs => rw [hz_snoc]
      rw [hev (z (Fin.last M)), lagrange_interp_1d ι ha hp (z (Fin.last M))]
      refine Finset.sum_congr rfl fun i _ => by rw [hev (ι (a i))]
    rw [hstep1]
    have hstep2 : ∀ i : Fin (k + 1),
        G (Fin.snoc (α := fun _ => K) z' (ι (a i))) =
        ∑ α' : Fin M → Fin (k + 1),
          gridWeight ι a z' α' *
            G (Fin.snoc (α := fun _ => K) (fun r => ι (a (α' r))) (ι (a i))) := fun i =>
      grid_lagrange_eval ι ha (h2 (ι (a i))) z'
    simp_rw [hstep2, Finset.sum_mul]
    rw [← Fintype.sum_prod_type']
    let eIdx : (Fin (k + 1) × (Fin M → Fin (k + 1))) ≃ (Fin (M + 1) → Fin (k + 1)) :=
      { toFun := fun p => Fin.snoc (α := fun _ => Fin (k + 1)) p.2 p.1
        invFun := fun α => (α (Fin.last M), fun r => α r.castSucc)
        left_inv := fun ⟨i, α'⟩ => Prod.ext
          (Fin.snoc_last (α := fun _ => Fin (k + 1)) i α')
          (funext fun r => Fin.snoc_castSucc (α := fun _ => Fin (k + 1)) i α' r)
        right_inv := fun α => funext fun r => Fin.lastCases
          (Fin.snoc_last (α := fun _ => Fin (k + 1)) (α (Fin.last M)) (fun r => α r.castSucc))
          (fun i => Fin.snoc_castSucc (α := fun _ => Fin (k + 1)) (α (Fin.last M)) (fun r => α r.castSucc) i) r }
    rw [← Equiv.sum_comp eIdx]
    refine Finset.sum_congr rfl fun ⟨i, α'⟩ _ => ?_
    dsimp only [eIdx, Equiv.coe_fn_mk, gridWeight]
    rw [Fin.prod_univ_castSucc, Fin.snoc_last]
    have hprod : ∏ r : Fin M, ((lagPoly a (Fin.snoc (α := fun _ => Fin (k + 1)) α' i r.castSucc)).map ι).eval (z r.castSucc) =
        ∏ r : Fin M, ((lagPoly a (α' r)).map ι).eval (z' r) :=
      Finset.prod_congr rfl fun r _ => by rw [Fin.snoc_castSucc]
    have harg : (fun r : Fin (M + 1) => ι (a (Fin.snoc (α := fun _ => Fin (k + 1)) α' i r))) =
        Fin.snoc (α := fun _ => K) (fun r => ι (a (α' r))) (ι (a i)) := by
      funext r; refine Fin.lastCases ?_ ?_ r
      · simp [Fin.snoc_last]
      · intro r'; simp [Fin.snoc_castSucc]
    rw [hprod, harg]; ring

end GridLagrange

section BetaPMain

variable {F U_idx K : Type} [Field F] [Infinite F] [Field K] {d : ℕ} {hd : 1 < d}
variable (ctx : ValuedPriceCtx F U_idx K d hd)

/-- Valued-price `β_p` defined via `O`-closures (definitionally identical to theorem statement). -/
private def betaP {m : ℕ} (dims : Fin (d + m) → ℕ)
    (c : (∀ s : Fin (d + m), Fin (dims s)) → K) : ℝ :=
  sSup { r : ℝ | ∃ (n_pow : ℕ) (_ : 0 < n_pow)
    (ξ : ∀ j : Fin m, Fin (dims (Fin.natAdd d j) ^ n_pow) → K),
    (∀ j i, ξ j i ∈ (valRingO ctx)) ∧
    (∃ idx_d, closeCoord (kronPowCoord c n_pow) ξ idx_d ≠ 0) ∧
    r = ctx.p (fun i => dims (Fin.castAdd m i) ^ n_pow)
          (closeCoord (kronPowCoord c n_pow) ξ) / (n_pow : ℝ) }

/-- Valued-price `β_p^F` defined via `F`-valued closures alone. -/
private def betaPF {m : ℕ} (dims : Fin (d + m) → ℕ)
    (c : (∀ s : Fin (d + m), Fin (dims s)) → K) : ℝ :=
  sSup { r : ℝ | ∃ (n_pow : ℕ) (_ : 0 < n_pow)
    (ξ₀ : ∀ j : Fin m, Fin (dims (Fin.natAdd d j) ^ n_pow) → F),
    let ξ := fun j i => ctx.ι (ξ₀ j i)
    (∃ idx_d, closeCoord (kronPowCoord c n_pow) ξ idx_d ≠ 0) ∧
    r = ctx.p (fun i => dims (Fin.castAdd m i) ^ n_pow)
          (closeCoord (kronPowCoord c n_pow) ξ) / (n_pow : ℝ) }

omit [Infinite F] in
/-- Indicator `F`-closure at a single nonzero entry `idx₀`: shows `-(q : ℝ)` is achieved in `betaPF`. -/
private lemma exists_F_closure_lower {m : ℕ} {dims : Fin (d + m) → ℕ}
    {c : (∀ s : Fin (d + m), Fin (dims s)) → K}
    {idx₀ : ∀ s : Fin (d + m), Fin (dims s)} {q : ℚ} (hq : ctx.ν (c idx₀) = ↑q) :
    ∃ (ξ₀ : ∀ j : Fin m, Fin (dims (Fin.natAdd d j) ^ 1) → F),
      let ξ := fun j i => ctx.ι (ξ₀ j i)
      (∃ idx_d, closeCoord (kronPowCoord c 1) ξ idx_d ≠ 0) ∧
      -(q : ℝ) ≤ ctx.p (fun i => dims (Fin.castAdd m i) ^ 1) (closeCoord (kronPowCoord c 1) ξ) / (1 : ℕ) := by
  have hc0_ne : c idx₀ ≠ 0 := fun h0 => WithTop.top_ne_coe (by rw [← hq, h0, ctx.ν_zero])
  let ξ₀ : ∀ j : Fin m, Fin (dims (Fin.natAdd d j) ^ 1) → F :=
    fun j i => if i.1 = (idx₀ (Fin.natAdd d j)).1 then 1 else 0
  let ξ := fun j i => ctx.ι (ξ₀ j i)
  let idx_d₀ : ∀ i : Fin d, Fin (dims (Fin.castAdd m i) ^ 1) :=
    fun i => Fin.cast (pow_one _).symm (idx₀ (Fin.castAdd m i))
  let idx_m₀ : ∀ j : Fin m, Fin (dims (Fin.natAdd d j) ^ 1) :=
    fun j => Fin.cast (pow_one _).symm (idx₀ (Fin.natAdd d j))
  have hval_at : closeCoord (kronPowCoord c 1) ξ idx_d₀ = c idx₀ := by
    dsimp only [closeCoord]
    rw [Finset.sum_eq_single idx_m₀]
    · have hprod1 : ∏ j : Fin m, ξ j (idx_m₀ j) = 1 :=
        Finset.prod_eq_one fun j _ => by simp [ξ, ξ₀, idx_m₀]
      rw [hprod1, mul_one]
      change kronCoord (kronPowCoord c 0) c _ = c idx₀
      dsimp only [kronCoord]
      have h0 : kronPowCoord c 0 (fun s => (finProdFinEquiv.symm
          (Fin.addCases (motive := fun s => Fin (dims s ^ 1)) idx_d₀ idx_m₀ s)).1) = 1 := rfl
      rw [h0, one_mul]
      have hpair : ∀ (a : ℕ) (x : Fin a),
          (finProdFinEquiv.symm (Fin.cast (pow_one a).symm x)).2 = x := by
        intro a x
        have h1 : finProdFinEquiv.symm (Fin.cast (pow_one a).symm x) = ((⟨0, Nat.zero_lt_one⟩ : Fin 1), x) :=
          finProdFinEquiv.symm_apply_eq.mpr (Fin.ext (by simp [finProdFinEquiv]; rfl))
        exact congrArg Prod.snd h1
      congr 1; funext s
      refine Fin.addCases (motive := fun s =>
          (finProdFinEquiv.symm (Fin.addCases (motive := fun s => Fin (dims s ^ 1)) idx_d₀ idx_m₀ s)).2 = idx₀ s)
        ?_ ?_ s
      · intro i
        rw [Fin.addCases_left]
        exact hpair (dims (Fin.castAdd m i)) (idx₀ (Fin.castAdd m i))
      · intro j
        rw [Fin.addCases_right]
        exact hpair (dims (Fin.natAdd d j)) (idx₀ (Fin.natAdd d j))
    · intro idx_m _ hne
      have hex : ∃ j, idx_m j ≠ idx_m₀ j := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨j, hj⟩ := hex
      have hval_ne : (idx_m j).1 ≠ (idx₀ (Fin.natAdd d j)).1 := fun heq =>
        hj (Fin.ext (by simp [idx_m₀, heq]))
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [ξ, ξ₀, hval_ne]), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨ξ₀, ⟨idx_d₀, by rw [hval_at]; exact hc0_ne⟩, ?_⟩
  rw [Nat.cast_one, div_one]
  -- Project `closeCoord (kronPowCoord c 1) ξ` to the `1 × ... × 1` tensor `fun _ => c idx₀`!
  have hres : CoordRestrictOver (valRingO ctx) (fun _ : ∀ _ : Fin d, Fin 1 => c idx₀)
      (closeCoord (kronPowCoord c 1) ξ) := by
    refine ⟨fun i _ a => if a = idx_d₀ i then 1 else 0,
      fun _ _ _ => by dsimp only; split_ifs; exact (valRingO_one ctx); exact (valRingO_zero ctx),
      fun _ => ?_⟩
    rw [Finset.sum_eq_single idx_d₀]
    · simp [hval_at]
    · intro idx_d _ hne
      have hex : ∃ i, idx_d i ≠ idx_d₀ i := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨i, hi⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmono := ctx.p_mono ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, hc0_ne⟩ hres
  have hscalar : ctx.p (fun _ => 1) (fun _ : ∀ _ : Fin d, Fin 1 => c idx₀) = -(q : ℝ) := by
    have heq : (fun _ : ∀ _ : Fin d, Fin 1 => c idx₀) =
        fun idx => c idx₀ * diagCoord (K) d 1 idx := by
      funext idx; simp only [diagCoord]; rw [if_pos (fun s t => Subsingleton.elim _ _), mul_one]
    rw [heq, ctx.p_smul hq ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, by simp [diagCoord]⟩,
      ctx.p_diag 1 Nat.zero_lt_one]
    simp
  linarith

omit [Infinite F] in
/-- Uniform `O`-closure upper bound when all entries of `c` lie in `(valRingO ctx)`. -/
private lemma closeCoord_pK_div_le_of_O {m : ℕ} {dims : Fin (d + m) → ℕ}
    {c : (∀ s : Fin (d + m), Fin (dims s)) → K}
    (hcO : ∀ idx, c idx ∈ (valRingO ctx))
    {n_pow : ℕ} (hn : 0 < n_pow)
    (ξ : ∀ j : Fin m, Fin (dims (Fin.natAdd d j) ^ n_pow) → K)
    (hξO : ∀ j i, ξ j i ∈ (valRingO ctx))
    (hne : ∃ idx_d, closeCoord (kronPowCoord c n_pow) ξ idx_d ≠ 0) :
    ctx.p (fun i => dims (Fin.castAdd m i) ^ n_pow) (closeCoord (kronPowCoord c n_pow) ξ) / (n_pow : ℝ) ≤
      ctx.D * ∑ i : Fin d, Real.log (dims (Fin.castAdd m i) : ℝ) := by
  have hclO : ∀ idx_d, closeCoord (kronPowCoord c n_pow) ξ idx_d ∈ (valRingO ctx) := fun idx_d => by
    refine (valRingO_sum ctx) Finset.univ _ fun idx_m _ => (valRingO_mul ctx) ?_ ((valRingO_prod ctx) Finset.univ _ fun j _ => hξO j _)
    rw [kronPowCoord_eq_prod]
    exact (valRingO_prod ctx) Finset.univ _ fun q _ => hcO _
  have hle := pK_le_sum_log_of_O ctx hne hclO
  have hn_pos : (0 : ℝ) < n_pow := Nat.cast_pos.mpr hn
  have hsum_log : ∑ i : Fin d, Real.log ((dims (Fin.castAdd m i) ^ n_pow : ℕ) : ℝ) =
      (n_pow : ℝ) * ∑ i : Fin d, Real.log (dims (Fin.castAdd m i) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [Nat.cast_pow, Real.log_pow]
  rw [hsum_log] at hle
  rw [div_le_iff₀ hn_pos]; linarith

omit [Infinite F] in
/-- `BddAbove` for the set defining `betaP` on any nonzero `(d + m)`-site tensor `c`. -/
private lemma betaPSet_bddAbove {m : ℕ} {dims : Fin (d + m) → ℕ}
    {c : (∀ s : Fin (d + m), Fin (dims s)) → K}
    (hc : ∃ idx, c idx ≠ 0) :
    BddAbove { r : ℝ | ∃ (n_pow : ℕ) (_ : 0 < n_pow)
      (ξ : ∀ j : Fin m, Fin (dims (Fin.natAdd d j) ^ n_pow) → K),
      (∀ j i, ξ j i ∈ (valRingO ctx)) ∧
      (∃ idx_d, closeCoord (kronPowCoord c n_pow) ξ idx_d ≠ 0) ∧
      r = ctx.p (fun i => dims (Fin.castAdd m i) ^ n_pow)
            (closeCoord (kronPowCoord c n_pow) ξ) / (n_pow : ℝ) } := by
  classical
  -- Find a lower bound `q_min : ℚ` on `ctx.ν (c idx)` over all nonzero entries.
  let S_nz := Finset.univ.filter (fun idx : ∀ s : Fin (d + m), Fin (dims s) => c idx ≠ 0)
  have hS_ne : S_nz.Nonempty := by
    obtain ⟨idx, hidx⟩ := hc; exact ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx⟩⟩
  let q_of (idx : ∀ s : Fin (d + m), Fin (dims s)) : ℚ :=
    if h : c idx ≠ 0 then Classical.choose ((valK_eq_coe_of_ne_zero ctx) h) else 0
  let q_min : ℚ := S_nz.inf' hS_ne q_of
  let c' : (∀ s : Fin (d + m), Fin (dims s)) → K := fun idx => ctx.tPow (-q_min) * c idx
  have hc'O : ∀ idx, c' idx ∈ (valRingO ctx) := fun idx => by
    by_cases h0 : c idx = 0
    · simp [c', h0, (valRingO_zero ctx)]
    · have hmem : idx ∈ S_nz := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
      have hq_idx : ctx.ν (c idx) = ↑(q_of idx) := by
        dsimp only [q_of]; rw [dif_pos h0]; exact Classical.choose_spec ((valK_eq_coe_of_ne_zero ctx) h0)
      have hle : q_min ≤ q_of idx := Finset.inf'_le q_of hmem
      change (0 : WithTop ℚ) ≤ ctx.ν (ctx.tPow (-q_min) * c idx)
      rw [ctx.ν_mul, ctx.ν_tPow, hq_idx, ← WithTop.coe_add]
      exact WithTop.coe_le_coe.mpr (by linarith)
  refine ⟨ctx.D * (∑ i : Fin d, Real.log (dims (Fin.castAdd m i) : ℝ)) - (q_min : ℝ), ?_⟩
  rintro _ ⟨n_pow, hn, ξ, hξO, hne, rfl⟩
  have hn_pos : (0 : ℝ) < n_pow := Nat.cast_pos.mpr hn
  have hscale_cl : closeCoord (kronPowCoord c' n_pow) ξ =
      fun idx_d => ctx.tPow (-((n_pow : ℚ) * q_min)) * closeCoord (kronPowCoord c n_pow) ξ idx_d := by
    have hpow_c' : ∀ k : ℕ, kronPowCoord c' k = fun idx => ctx.tPow (-((k : ℚ) * q_min)) * kronPowCoord c k idx := by
      intro k; induction k with
      | zero =>
        funext idx; simp only [kronPowCoord_zero, Nat.cast_zero, zero_mul, neg_zero, mul_one]
        exact ctx.tPow_zero.symm
      | succ k ihk =>
        funext idx
        change kronCoord (kronPowCoord c' k) c' idx =
          ctx.tPow (-(((k + 1 : ℕ) : ℚ) * q_min)) * kronCoord (kronPowCoord c k) c idx
        simp only [kronCoord, ihk, c']
        have hmul_t : ctx.tPow (-((k : ℚ) * q_min)) * ctx.tPow (-q_min) =
            ctx.tPow (-(((k + 1 : ℕ) : ℚ) * q_min)) := by
          rw [ctx.tPow_mul]; congr 1; push_cast; ring
        rw [← hmul_t]; ring
    funext idx_d; dsimp only [closeCoord]
    rw [hpow_c' n_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx_m _ => by ring
  have hval_t : ctx.ν (ctx.tPow (-((n_pow : ℚ) * q_min))) = ↑(-((n_pow : ℚ) * q_min)) :=
    ctx.ν_tPow _
  have ht_ne : ctx.tPow (-((n_pow : ℚ) * q_min)) ≠ 0 :=
    fun h0 => WithTop.top_ne_coe (by rw [← hval_t, h0, ctx.ν_zero])
  have hne' : ∃ idx_d, closeCoord (kronPowCoord c' n_pow) ξ idx_d ≠ 0 := by
    obtain ⟨idx_d, hidx⟩ := hne
    exact ⟨idx_d, by rw [hscale_cl]; exact mul_ne_zero ht_ne hidx⟩
  have hbd := closeCoord_pK_div_le_of_O ctx hc'O hn ξ hξO hne'
  rw [hscale_cl, ctx.p_smul hval_t hne] at hbd
  rw [Rat.cast_neg, Rat.cast_mul, Rat.cast_natCast] at hbd
  have hdiv_eq : (ctx.p (fun i => dims (Fin.castAdd m i) ^ n_pow)
        (closeCoord (kronPowCoord c n_pow) ξ) - -((n_pow : ℝ) * (q_min : ℝ))) / (n_pow : ℝ) =
      ctx.p (fun i => dims (Fin.castAdd m i) ^ n_pow)
        (closeCoord (kronPowCoord c n_pow) ξ) / (n_pow : ℝ) + (q_min : ℝ) := by
    have hn_ne : (n_pow : ℝ) ≠ 0 := ne_of_gt hn_pos
    field_simp [hn_ne]; ring
  linarith

omit [Infinite F] in
private lemma betaPFSet_bddAbove {m : ℕ} {dims : Fin (d + m) → ℕ}
    {c : (∀ s : Fin (d + m), Fin (dims s)) → K} (hc : ∃ idx, c idx ≠ 0) :
    BddAbove { r : ℝ | ∃ (n_pow : ℕ) (_ : 0 < n_pow)
      (ξ₀ : ∀ j : Fin m, Fin (dims (Fin.natAdd d j) ^ n_pow) → F),
      let ξ := fun j i => ctx.ι (ξ₀ j i)
      (∃ idx_d, closeCoord (kronPowCoord c n_pow) ξ idx_d ≠ 0) ∧
      r = ctx.p (fun i => dims (Fin.castAdd m i) ^ n_pow)
            (closeCoord (kronPowCoord c n_pow) ξ) / (n_pow : ℝ) } := by
  obtain ⟨B, hB⟩ := betaPSet_bddAbove ctx hc
  refine ⟨B, ?_⟩
  rintro r ⟨n_pow, hn, ξ₀, hne, rfl⟩
  exact hB ⟨n_pow, hn, fun j i => ctx.ι (ξ₀ j i),
    fun j i => (valRingO_ι ctx) (ξ₀ j i), hne, rfl⟩

omit [Infinite F] in
/-- Every `O`-closure achieves `≤ betaP`. -/
private lemma le_betaP_of_O_closure {m : ℕ} {dims : Fin (d + m) → ℕ}
    {c : (∀ s : Fin (d + m), Fin (dims s)) → K} (hc : ∃ idx, c idx ≠ 0)
    {n_pow : ℕ} (hn : 0 < n_pow)
    (ξ : ∀ j : Fin m, Fin (dims (Fin.natAdd d j) ^ n_pow) → K)
    (hξO : ∀ j i, ξ j i ∈ (valRingO ctx))
    (hne : ∃ idx_d, closeCoord (kronPowCoord c n_pow) ξ idx_d ≠ 0) :
    ctx.p (fun i => dims (Fin.castAdd m i) ^ n_pow) (closeCoord (kronPowCoord c n_pow) ξ) / (n_pow : ℝ) ≤
      betaP ctx dims c :=
  le_csSup (betaPSet_bddAbove ctx hc) ⟨n_pow, hn, ξ, hξO, hne, rfl⟩

omit [Infinite F] in
private lemma le_betaPF_of_F_closure {m : ℕ} {dims : Fin (d + m) → ℕ}
    {c : (∀ s : Fin (d + m), Fin (dims s)) → K} (hc : ∃ idx, c idx ≠ 0)
    {n_pow : ℕ} (hn : 0 < n_pow)
    (ξ₀ : ∀ j : Fin m, Fin (dims (Fin.natAdd d j) ^ n_pow) → F)
    (hne : ∃ idx_d, closeCoord (kronPowCoord c n_pow)
      (fun j i => ctx.ι (ξ₀ j i)) idx_d ≠ 0) :
    ctx.p (fun i => dims (Fin.castAdd m i) ^ n_pow)
        (closeCoord (kronPowCoord c n_pow) (fun j i => ctx.ι (ξ₀ j i))) /
      (n_pow : ℝ) ≤ betaPF ctx dims c :=
  le_csSup (betaPFSet_bddAbove ctx hc) ⟨n_pow, hn, ξ₀, hne, rfl⟩

/-- **`F`-closure reduction:** for any nonzero `(d + m)`-site tensor `c`, `betaP dims c = betaPF dims c`. -/
private lemma betaP_eq_betaPF {m : ℕ} {dims : Fin (d + m) → ℕ}
    {c : (∀ s : Fin (d + m), Fin (dims s)) → K} (hc : ∃ idx, c idx ≠ 0) :
    betaP ctx dims c = betaPF ctx dims c := by
  have ⟨idx₀, hidx₀⟩ := hc
  obtain ⟨q₀, hq₀⟩ := (valK_eq_coe_of_ne_zero ctx) hidx₀
  obtain ⟨ξ₀_init, hne_init, _⟩ := exists_F_closure_lower ctx hq₀
  have hF_ne : { r : ℝ | ∃ (n_pow : ℕ) (_ : 0 < n_pow)
      (ξ₀ : ∀ j : Fin m, Fin (dims (Fin.natAdd d j) ^ n_pow) → F),
      let ξ := fun j i => ctx.ι (ξ₀ j i)
      (∃ idx_d, closeCoord (kronPowCoord c n_pow) ξ idx_d ≠ 0) ∧
      r = ctx.p (fun i => dims (Fin.castAdd m i) ^ n_pow)
            (closeCoord (kronPowCoord c n_pow) ξ) / (n_pow : ℝ) }.Nonempty :=
    ⟨_, 1, Nat.zero_lt_one, ξ₀_init, hne_init, rfl⟩
  have hO_ne : { r : ℝ | ∃ (n_pow : ℕ) (_ : 0 < n_pow)
      (ξ : ∀ j : Fin m, Fin (dims (Fin.natAdd d j) ^ n_pow) → K),
      (∀ j i, ξ j i ∈ (valRingO ctx)) ∧
      (∃ idx_d, closeCoord (kronPowCoord c n_pow) ξ idx_d ≠ 0) ∧
      r = ctx.p (fun i => dims (Fin.castAdd m i) ^ n_pow)
            (closeCoord (kronPowCoord c n_pow) ξ) / (n_pow : ℝ) }.Nonempty :=
    ⟨_, 1, Nat.zero_lt_one, fun j i => ctx.ι (ξ₀_init j i),
      fun j i => (valRingO_ι ctx) _, hne_init, rfl⟩
  apply le_antisymm
  · refine csSup_le hO_ne ?_
    rintro _ ⟨n_pow, hn, ξ, hξO, hne, rfl⟩
    -- Flatten closure coordinates into `Fin M`.
    let Dom := Σ j : Fin m, Fin (dims (Fin.natAdd d j) ^ n_pow)
    let M := Fintype.card Dom
    let eFlat : Fin M ≃ Dom := (Fintype.equivFin Dom).symm
    let unflat (z : Fin M → K) :
        ∀ j : Fin m, Fin (dims (Fin.natAdd d j) ^ n_pow) → K :=
      fun j i => z (eFlat.symm ⟨j, i⟩)
    let z_ξ : Fin M → K := fun r => ξ (eFlat r).1 (eFlat r).2
    have hunflat_ξ : unflat z_ξ = ξ := by
      funext j i; dsimp only [unflat, z_ξ]; rw [Equiv.apply_symm_apply]
    have hz_ξO : ∀ r : Fin M, z_ξ r ∈ (valRingO ctx) := fun r => hξO (eFlat r).1 (eFlat r).2
    -- `z ↦ closeCoord (kronPowCoord c n_pow) (unflat z) idx_d` has `CoordPolyDegLe 1`!
    have hdeg1 : ∀ idx_d, CoordPolyDegLe 1
        (fun z : Fin M → K => closeCoord (kronPowCoord c n_pow) (unflat z) idx_d) := by
      intro idx_d
      refine coordPolyDegLe_sum Finset.univ 1 _ fun idx_m _ => ?_
      have hconst := coordPolyDegLe_const (kronPowCoord c n_pow
        (Fin.addCases (motive := fun s => Fin (dims s ^ n_pow)) idx_d idx_m)) (M := M)
      have hprod1 : CoordPolyDegLe 1 (fun z : Fin M → K => ∏ j : Fin m, unflat z j (idx_m j)) :=
        coordPolyDegLe_prod_injOn Finset.univ (fun j : Fin m => eFlat.symm ⟨j, idx_m j⟩)
          (fun j₁ _ j₂ _ heq => congrArg Sigma.fst (eFlat.symm.injective heq))
      have hmul := coordPolyDegLe_mul hconst hprod1
      simpa only [zero_add] using hmul
    -- For ANY `k ≥ 1`, bound `pK (closeCoord (kronPowCoord c n_pow) ξ) / n_pow ≤ betaPF + D * M * log(k+1) / (k * n_pow)`!
    have hlog_zero : Tendsto (fun k : ℕ =>
        ctx.D * (M : ℝ) * Real.log (k + 1 : ℝ) / ((k : ℝ) * (n_pow : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h2 : Tendsto (fun k : ℕ => Real.log (k + 1 : ℝ) / (k + 1 : ℝ)) atTop (𝓝 0) :=
        h1.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hrat : Tendsto (fun k : ℕ => ((k + 1 : ℝ) / (k : ℝ))) atTop (𝓝 1) := by
        have := (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
        rw [add_zero] at this
        exact this.congr' (eventually_atTop.mpr ⟨1, fun k hk => by
          have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
          field_simp [hk0]⟩)
      have h3 := (h2.mul hrat).const_mul (ctx.D * (M : ℝ) / (n_pow : ℝ))
      rw [zero_mul, mul_zero] at h3
      exact h3.congr' (eventually_atTop.mpr ⟨1, fun k hk => by
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        have hn0 : (n_pow : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
        dsimp only; field_simp [hk0, hk1, hn0]⟩)
    have htR : Tendsto (fun k : ℕ => betaPF ctx dims c +
        ctx.D * (M : ℝ) * Real.log (k + 1 : ℝ) / ((k : ℝ) * (n_pow : ℝ))) atTop (𝓝 (betaPF ctx dims c)) := by
      simpa using (tendsto_const_nhds (x := betaPF ctx dims c)).add hlog_zero
    refine ge_of_tendsto htR (eventually_atTop.mpr ⟨1, fun k hk => ?_⟩)
    obtain ⟨a, ha⟩ := exists_injective_fin F (k + 1)
    let Y (z : Fin M → K) := closeCoord (kronPowCoord c n_pow) (unflat z)
    have hY_ξ : Y z_ξ = closeCoord (kronPowCoord c n_pow) ξ := by dsimp only [Y]; rw [hunflat_ξ]
    have hpow_deg : ∀ idx_k, CoordPolyDegLe k (fun z => kronPowCoord (Y z) k idx_k) := by
      intro idx_k
      have heq : (fun z => kronPowCoord (Y z) k idx_k) =
          fun z => ∏ q : Fin k, Y z (fun i => unrollEquiv (dims (Fin.castAdd m i) ^ n_pow) k (idx_k i) q) :=
        funext fun z => kronPowCoord_eq_prod (Y z) k idx_k
      rw [heq]
      have h1 := coordPolyDegLe_prod_deg1 (Finset.univ : Finset (Fin k))
        (fun q z => Y z (fun i => unrollEquiv (dims (Fin.castAdd m i) ^ n_pow) k (idx_k i) q))
        (fun q _ => hdeg1 _)
      simpa only [Finset.card_univ, Fintype.card_fin] using h1
    let ι : F →+* K := ctx.ι
    have hgrid_eq : kronPowCoord (Y z_ξ) k =
        fun idx_k => ∑ α : Fin M → Fin (k + 1),
          gridWeight ι a z_ξ α * kronPowCoord (Y (fun r => ι (a (α r)))) k idx_k := by
      funext idx_k
      exact grid_lagrange_eval ι ha (hpow_deg idx_k) z_ξ
    have hgwO : ∀ α : Fin M → Fin (k + 1), gridWeight ι a z_ξ α ∈ (valRingO ctx) := fun α => by
      refine (valRingO_prod ctx) Finset.univ _ fun r _ => ?_
      rw [Polynomial.eval_eq_sum_range]
      refine (valRingO_sum ctx) _ _ fun t _ => (valRingO_mul ctx) ?_ ((valRingO_pow ctx) (hz_ξO r) t)
      rw [Polynomial.coeff_map]
      exact (valRingO_ι ctx) _
    have hterm_bd : ∀ α : Fin M → Fin (k + 1),
        (∃ idx_k, gridWeight ι a z_ξ α * kronPowCoord (Y (fun r => ι (a (α r)))) k idx_k ≠ 0) →
        ctx.p _ (fun idx_k => gridWeight ι a z_ξ α * kronPowCoord (Y (fun r => ι (a (α r)))) k idx_k) ≤
          ((n_pow * k : ℕ) : ℝ) * betaPF ctx dims c := by
      intro α hα_ne
      obtain ⟨idx_k, hidx_k⟩ := hα_ne
      have hgw_ne : gridWeight ι a z_ξ α ≠ 0 := left_ne_zero_of_mul hidx_k
      have hY_ne : ∃ idx_k, kronPowCoord (Y (fun r => ι (a (α r)))) k idx_k ≠ 0 :=
        ⟨idx_k, right_ne_zero_of_mul hidx_k⟩
      obtain ⟨q_w, hq_w⟩ := (valK_eq_coe_of_ne_zero ctx) hgw_ne
      have hq_nn : (0 : ℝ) ≤ (q_w : ℝ) := by
        have h0 : (0 : WithTop ℚ) ≤ ↑q_w := hq_w ▸ hgwO α
        exact_mod_cast WithTop.coe_le_coe.mp h0
      rw [ctx.p_smul hq_w hY_ne]
      let ξ₀_α : ∀ j : Fin m, Fin (dims (Fin.natAdd d j) ^ n_pow) → F :=
        fun j i => a (α (eFlat.symm ⟨j, i⟩))
      let ξ_k0 : ∀ j : Fin m, Fin (dims (Fin.natAdd d j) ^ (n_pow * k)) → F :=
        fun j b => ∏ q : Fin k, ξ₀_α j (unrollEquiv (dims (Fin.natAdd d j) ^ n_pow) k
          ((mulPowEquiv (dims (Fin.natAdd d j)) n_pow k).symm b) q)
      have heq_cl : EquivCoord (kronPowCoord (Y (fun r => ι (a (α r)))) k)
          (closeCoord (kronPowCoord c (n_pow * k)) (fun j b => ι (ξ_k0 j b))) := by
        have hbase := kronPowCoord_closeCoord c n_pow k (fun j i => ι (ξ₀_α j i))
        have hmap_prod : (fun j b => ∏ q : Fin k, ι (ξ₀_α j (unrollEquiv (dims (Fin.natAdd d j) ^ n_pow) k
            ((mulPowEquiv (dims (Fin.natAdd d j)) n_pow k).symm b) q))) =
            (fun j b => ι (ξ_k0 j b)) := by
          funext j b; dsimp only [ξ_k0]; exact (map_prod ι _ _).symm
        rw [hmap_prod] at hbase
        exact hbase
      have hcl_ne : ∃ idx_d, closeCoord (kronPowCoord c (n_pow * k)) (fun j b => ι (ξ_k0 j b)) idx_d ≠ 0 := by
        obtain ⟨e, he⟩ := heq_cl
        obtain ⟨i₀, hi₀⟩ := hY_ne
        exact ⟨fun s => e s (i₀ s), by rwa [← he]⟩
      rw [pK_equiv ctx heq_cl hY_ne]
      have hnk_pos : 0 < n_pow * k := Nat.mul_pos hn hk
      have hbd_F := le_betaPF_of_F_closure ctx hc hnk_pos ξ_k0 hcl_ne
      have hnk_r : (0 : ℝ) < ((n_pow * k : ℕ) : ℝ) := Nat.cast_pos.mpr hnk_pos
      have hle_mul := (div_le_iff₀ hnk_r).mp hbd_F
      linarith
    have hpow_ne : ∃ idx_k, kronPowCoord (Y z_ξ) k idx_k ≠ 0 :=
      kronPowCoord_ne_zero (by rw [hY_ξ]; exact hne) k
    have hsum_bd := pK_sum_le ctx Finset.univ
      (fun (α : Fin M → Fin (k + 1)) idx_k => gridWeight ι a z_ξ α * kronPowCoord (Y (fun r => ι (a (α r)))) k idx_k)
      (by obtain ⟨idx_k, hidx⟩ := hpow_ne; exact ⟨idx_k, by rw [← congrFun hgrid_eq idx_k]; exact hidx⟩)
      (fun α _ hα => hterm_bd α hα)
    rw [← hgrid_eq, pK_kronPow ctx (by rw [hY_ξ]; exact hne) k, hY_ξ] at hsum_bd
    have hcard : ((Finset.univ : Finset (Fin M → Fin (k + 1))).card : ℝ) = ((k + 1 : ℝ)) ^ M := by
      rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Fintype.card_fin]
      push_cast; rfl
    rw [hcard, Real.log_pow] at hsum_bd
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hn_pos : (0 : ℝ) < n_pow := Nat.cast_pos.mpr hn
    have hkn_pos : (0 : ℝ) < (k : ℝ) * (n_pow : ℝ) := mul_pos hk_pos hn_pos
    have hdiv := div_le_div_of_nonneg_right hsum_bd (le_of_lt hkn_pos)
    have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
    have hn_ne : (n_pow : ℝ) ≠ 0 := ne_of_gt hn_pos
    have hL : (k : ℝ) * ctx.p (fun i => dims (Fin.castAdd m i) ^ n_pow)
        (closeCoord (kronPowCoord c n_pow) ξ) / ((k : ℝ) * (n_pow : ℝ)) =
        ctx.p (fun i => dims (Fin.castAdd m i) ^ n_pow)
          (closeCoord (kronPowCoord c n_pow) ξ) / (n_pow : ℝ) := by
      field_simp [hk_ne, hn_ne]
    have hR : (((n_pow * k : ℕ) : ℝ) * betaPF ctx dims c + ctx.D * ((M : ℝ) * Real.log ((k : ℝ) + 1))) /
        ((k : ℝ) * (n_pow : ℝ)) =
        betaPF ctx dims c + ctx.D * (M : ℝ) * Real.log (k + 1 : ℝ) / ((k : ℝ) * (n_pow : ℝ)) := by
      push_cast; field_simp [hk_ne, hn_ne]
    linarith
  · refine csSup_le hF_ne ?_
    rintro _ ⟨n_pow, hn, ξ₀, hne, rfl⟩
    exact le_betaP_of_O_closure ctx hc hn (fun j i => ctx.ι (ξ₀ j i))
      (fun j i => (valRingO_ι ctx) (ξ₀ j i)) hne

omit [Infinite F] in
/-- Entry lower bound for `betaP`: `ctx.ν (c idx) = ↑q → -(q : ℝ) ≤ betaP dims c`. -/
private lemma betaP_ge_neg_valK {m : ℕ} {dims : Fin (d + m) → ℕ}
    {c : (∀ s : Fin (d + m), Fin (dims s)) → K}
    {idx : ∀ s : Fin (d + m), Fin (dims s)} {q : ℚ} (hq : ctx.ν (c idx) = ↑q) :
    -(q : ℝ) ≤ betaP ctx dims c := by
  have hc : ∃ i, c i ≠ 0 := ⟨idx, fun h0 => WithTop.top_ne_coe (by rw [← hq, h0, ctx.ν_zero])⟩
  obtain ⟨ξ₀, hne, hle⟩ := exists_F_closure_lower ctx hq
  exact le_trans hle (le_betaP_of_O_closure ctx hc Nat.zero_lt_one
    (fun j i => ctx.ι (ξ₀ j i)) (fun j i => (valRingO_ι ctx) _) hne)

omit [Infinite F] in
/-- `O`-upper bound for `betaP`: if all entries of `c` lie in `(valRingO ctx)`,
`betaP dims c ≤ D * ∑ i : Fin d, log (dims (castAdd m i))`. -/
private lemma betaP_le_sum_log_of_O {m : ℕ} {dims : Fin (d + m) → ℕ}
    {c : (∀ s : Fin (d + m), Fin (dims s)) → K}
    (hc : ∃ idx, c idx ≠ 0) (hcO : ∀ idx, c idx ∈ (valRingO ctx)) :
    betaP ctx dims c ≤ ctx.D * ∑ i : Fin d, Real.log (dims (Fin.castAdd m i) : ℝ) := by
  obtain ⟨idx₀, hidx₀⟩ := hc
  obtain ⟨q₀, hq₀⟩ := (valK_eq_coe_of_ne_zero ctx) hidx₀
  obtain ⟨ξ₀_init, hne_init, _⟩ := exists_F_closure_lower ctx hq₀
  have hO_ne : { r : ℝ | ∃ (n_pow : ℕ) (_ : 0 < n_pow)
      (ξ : ∀ j : Fin m, Fin (dims (Fin.natAdd d j) ^ n_pow) → K),
      (∀ j i, ξ j i ∈ (valRingO ctx)) ∧
      (∃ idx_d, closeCoord (kronPowCoord c n_pow) ξ idx_d ≠ 0) ∧
      r = ctx.p (fun i => dims (Fin.castAdd m i) ^ n_pow)
            (closeCoord (kronPowCoord c n_pow) ξ) / (n_pow : ℝ) }.Nonempty :=
    ⟨_, 1, Nat.zero_lt_one, fun j i => ctx.ι (ξ₀_init j i),
      fun j i => (valRingO_ι ctx) _, hne_init, rfl⟩
  refine csSup_le hO_ne ?_
  rintro _ ⟨n_pow, hn, ξ, hξO, hne, rfl⟩
  exact closeCoord_pK_div_le_of_O ctx hcO hn ξ hξO hne

end BetaPMain

end BetaPAndFClosure


section StarInequalityBase

section PolyOAndFresh

private lemma exists_fresh_vars {U_idx : Type} [Infinite U_idx] (S_var : Finset U_idx) (N : ℕ) :
    ∃ u : Fin N → U_idx, Function.Injective u ∧ ∀ i, u i ∉ S_var := by
  classical
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq U_idx (S_var.card + N)
  have hle : N ≤ (S \ S_var).card := by
    have h1 := Finset.le_card_sdiff S_var S
    omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hle
  have hcard : Fintype.card T = N := by rw [Fintype.card_coe, hTcard]
  let e : Fin N ≃ T := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i => (e i).1, fun i j hij => e.injective (Subtype.ext hij), fun i => ?_⟩
  exact (Finset.mem_sdiff.mp (hTsub (e i).2)).2

variable {F U_idx K : Type} [Field F] [Field K] {d : ℕ} {hd : 1 < d}
variable (ctx : ValuedPriceCtx F U_idx K d hd)


/-- Fresh-variable transcendence: evaluating a nonzero polynomial fixed on `S_var` at
`c₀ + b₀ * ctx.varU u` (`u ∉ S_var`, `b₀ ≠ 0`, `c₀, b₀` fixed on `S_var`) is nonzero. -/
private lemma fresh_var_poly_ne_zero [Infinite U_idx] {deg : ℕ}
    {a : Fin (deg + 1) → K} {c₀ b₀ : K}
    {S_var : Finset U_idx} {u : U_idx} (hu : u ∉ S_var)
    (ha : ∃ ℓ, a ℓ ≠ 0) (hb₀ : b₀ ≠ 0)
    (hfix_a : ∀ ℓ (π : Equiv.Perm U_idx), (∀ v ∈ S_var, π v = v) → ctx.σ_K π (a ℓ) = a ℓ)
    (hfix_c₀ : ∀ π : Equiv.Perm U_idx, (∀ v ∈ S_var, π v = v) → ctx.σ_K π c₀ = c₀)
    (hfix_b₀ : ∀ π : Equiv.Perm U_idx, (∀ v ∈ S_var, π v = v) → ctx.σ_K π b₀ = b₀) :
    (∑ ℓ : Fin (deg + 1), (c₀ + b₀ * ctx.varU u) ^ ℓ.1 * a ℓ) ≠ 0 := by
  intro hzero
  let P : Polynomial (K) :=
    ∑ ℓ : Fin (deg + 1), Polynomial.C (a ℓ) * Polynomial.X ^ ℓ.1
  have hP_coeff : ∀ ℓ : Fin (deg + 1), P.coeff ℓ.1 = a ℓ := fun ℓ => by
    dsimp only [P]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single ℓ]
    · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    · intro r _ hr
      rw [Polynomial.coeff_C_mul_X_pow, if_neg (fun heq => hr (Fin.ext heq.symm))]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hP_ne : P ≠ 0 := by
    obtain ⟨ℓ₀, hℓ₀⟩ := ha
    intro h0; apply hℓ₀; rw [← hP_coeff ℓ₀, h0, Polynomial.coeff_zero]
  have hP_deg : P.natDegree ≤ deg := by
    refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun ℓ _ => ?_)
    exact le_trans (Polynomial.natDegree_C_mul_X_pow_le (a ℓ) ℓ.1) (Nat.le_of_lt_succ ℓ.2)
  have hP_eval : ∀ x : K, P.eval x = ∑ ℓ : Fin (deg + 1), x ^ ℓ.1 * a ℓ := fun x => by
    dsimp only [P]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun ℓ _ => by
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  obtain ⟨w, hw_inj, hw_fresh⟩ := exists_fresh_vars S_var (deg + 1)
  have hroots : ∀ i : Fin (deg + 1), c₀ + b₀ * ctx.varU (w i) ∈ P.roots := fun i => by
    rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def, hP_eval]
    let π : Equiv.Perm U_idx := Equiv.swap u (w i)
    have hπ_fix : ∀ v ∈ S_var, π v = v := fun v hv =>
      Equiv.swap_apply_of_ne_of_ne (fun h => hu (h ▸ hv)) (fun h => hw_fresh i (h ▸ hv))
    have hmap := congrArg (ctx.σ_K π) hzero
    rw [map_zero, map_sum] at hmap
    have hsum_eq : ∑ ℓ : Fin (deg + 1), ctx.σ_K π ((c₀ + b₀ * ctx.varU u) ^ ℓ.1 * a ℓ) =
        ∑ ℓ : Fin (deg + 1), (c₀ + b₀ * ctx.varU (w i)) ^ ℓ.1 * a ℓ := by
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [map_mul, map_pow, map_add, map_mul, hfix_c₀ π hπ_fix, hfix_b₀ π hπ_fix,
        hfix_a ℓ π hπ_fix, ctx.σ_varU]
      have hsw : π u = w i := Equiv.swap_apply_left u (w i)
      rw [hsw]
    rw [hsum_eq] at hmap
    exact hmap
  have hpt_inj : Function.Injective (fun i : Fin (deg + 1) => c₀ + b₀ * ctx.varU (w i)) := by
    intro i j hij
    have h1 : b₀ * ctx.varU (w i) = b₀ * ctx.varU (w j) := add_left_cancel hij
    have h2 : ctx.varU (w i) = ctx.varU (w j) := mul_left_cancel₀ hb₀ h1
    by_contra hne
    have hw_ne : w i ≠ w j := fun heq => hne (hw_inj heq)
    exact (ne_zero_of_valK_eq_zero ctx) (ctx.ν_varU_sub hw_ne) (sub_eq_zero.mpr h2)
  have hcard_le : (Finset.univ.image (fun i : Fin (deg + 1) => c₀ + b₀ * ctx.varU (w i))).card ≤ P.roots.card := by
    have hsub : (Finset.univ.image (fun i : Fin (deg + 1) => c₀ + b₀ * ctx.varU (w i))).val ⊆ P.roots := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hx)
      exact hroots i
    exact Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub)
  have hcard_img : (Finset.univ.image (fun i : Fin (deg + 1) => c₀ + b₀ * ctx.varU (w i))).card = deg + 1 := by
    rw [Finset.card_image_of_injective _ hpt_inj, Finset.card_univ, Fintype.card_fin]
  have hcard_roots := Polynomial.card_roots' P
  omega

/-- Over an infinite field `F`, any nonzero polynomial over `K` has a non-root in `F`. -/
private lemma exists_F_eval_ne_zero [Infinite F] {f : Polynomial (K)} (hf : f ≠ 0) :
    ∃ a : F, f.eval (ctx.ι a) ≠ 0 := by
  let ι := ctx.ι
  obtain ⟨a, ha⟩ := exists_injective_fin F (f.natDegree + 1)
  by_contra hall
  push Not at hall
  have hroots : ∀ i : Fin (f.natDegree + 1), ι (a i) ∈ f.roots := fun i =>
    (Polynomial.mem_roots hf).mpr (hall (a i))
  have hcard_le : (Finset.univ.image (fun i : Fin (f.natDegree + 1) => ι (a i))).card ≤ f.roots.card := by
    have hsub : (Finset.univ.image (fun i : Fin (f.natDegree + 1) => ι (a i))).val ⊆ f.roots := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hx)
      exact hroots i
    exact Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub)
  have hcard_img : (Finset.univ.image (fun i : Fin (f.natDegree + 1) => ι (a i))).card = f.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ (fun i j h => ha (ι.injective h)),
      Finset.card_univ, Fintype.card_fin]
  have hcard_roots := Polynomial.card_roots' f
  omega

/-- Predicate: all coefficients of a polynomial over `K` lie in `(valRingO ctx)`. -/
private def polyInO (p : Polynomial (K)) : Prop :=
  ∀ k : ℕ, p.coeff k ∈ (valRingO ctx)

private lemma polyInO_zero : (polyInO ctx) (0 : Polynomial (K)) := fun _ => by
  simpa using (valRingO_zero ctx)

private lemma polyInO_one : (polyInO ctx) (1 : Polynomial (K)) := fun k => by
  rw [Polynomial.coeff_one]
  split_ifs
  · exact (valRingO_one ctx)
  · exact (valRingO_zero ctx)

private lemma polyInO_C {a : K} (ha : a ∈ (valRingO ctx)) : (polyInO ctx) (Polynomial.C a) := fun k => by
  rw [Polynomial.coeff_C]
  split_ifs
  · exact ha
  · exact (valRingO_zero ctx)

private lemma polyInO_X : (polyInO ctx) (Polynomial.X : Polynomial (K)) := fun k => by
  rw [Polynomial.coeff_X]
  split_ifs
  · exact (valRingO_one ctx)
  · exact (valRingO_zero ctx)

private lemma polyInO_add {p q : Polynomial (K)} (hp : (polyInO ctx) p) (hq : (polyInO ctx) q) :
    (polyInO ctx) (p + q) := fun k => by
  rw [Polynomial.coeff_add]; exact (valRingO_add ctx) (hp k) (hq k)

private lemma polyInO_neg {p : Polynomial (K)} (hp : (polyInO ctx) p) :
    (polyInO ctx) (-p) := fun k => by
  rw [Polynomial.coeff_neg]; exact (valRingO_neg ctx) (hp k)

private lemma polyInO_sub {p q : Polynomial (K)} (hp : (polyInO ctx) p) (hq : (polyInO ctx) q) :
    (polyInO ctx) (p - q) := fun k => by
  rw [Polynomial.coeff_sub]; exact (valRingO_sub ctx) (hp k) (hq k)

private lemma polyInO_mul {p q : Polynomial (K)} (hp : (polyInO ctx) p) (hq : (polyInO ctx) q) :
    (polyInO ctx) (p * q) := fun k => by
  rw [Polynomial.coeff_mul]
  exact (valRingO_sum ctx) _ _ fun x _ => (valRingO_mul ctx) (hp x.1) (hq x.2)

private lemma polyInO_pow {p : Polynomial (K)} (hp : (polyInO ctx) p) :
    ∀ n : ℕ, (polyInO ctx) (p ^ n)
  | 0 => by simpa using (polyInO_one ctx) 
  | n + 1 => by rw [pow_succ]; exact (polyInO_mul ctx) (polyInO_pow hp n) hp

private lemma polyInO_sum {ι : Type} (s : Finset ι) (f : ι → Polynomial (K))
    (hf : ∀ i ∈ s, (polyInO ctx) (f i)) : (polyInO ctx) (∑ i ∈ s, f i) := fun k => by
  rw [Polynomial.finsetSum_coeff]
  exact (valRingO_sum ctx) s _ fun i hi => hf i hi k

private lemma polyInO_prod {ι : Type} (s : Finset ι) (f : ι → Polynomial (K))
    (hf : ∀ i ∈ s, (polyInO ctx) (f i)) : (polyInO ctx) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (polyInO_one ctx) 
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (polyInO_mul ctx) (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma polyInO_eval {p : Polynomial (K)} (hp : (polyInO ctx) p)
    {x : K} (hx : x ∈ (valRingO ctx)) : p.eval x ∈ (valRingO ctx) := by
  rw [Polynomial.eval_eq_sum_range]
  exact (valRingO_sum ctx) _ _ fun k _ => (valRingO_mul ctx) (hp k) ((valRingO_pow ctx) hx k)

private lemma polyInO_comp {p q : Polynomial (K)} (hp : (polyInO ctx) p) (hq : (polyInO ctx) q) :
    (polyInO ctx) (p.comp q) := by
  have heq : p.comp q = ∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.C (p.coeff i) * q ^ i := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p]
    rw [Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
  rw [heq]
  exact (polyInO_sum ctx) _ _ fun i _ => (polyInO_mul ctx) ((polyInO_C ctx) (hp i)) ((polyInO_pow ctx) hq i)

private lemma comp_C_mul_X_coeff {K : Type} [CommRing K] (g : Polynomial K) (b₀ : K) (ℓ : ℕ) :
    (g.comp (Polynomial.C b₀ * Polynomial.X)).coeff ℓ = b₀ ^ ℓ * g.coeff ℓ := by
  have heq : g.comp (Polynomial.C b₀ * Polynomial.X) =
      ∑ i ∈ Finset.range (g.natDegree + 1), Polynomial.C (b₀ ^ i * g.coeff i) * Polynomial.X ^ i := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow g]
    rw [Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← map_mul, mul_comm (g.coeff i)]
  rw [heq, Polynomial.finsetSum_coeff]
  by_cases hlt : ℓ < g.natDegree + 1
  · rw [Finset.sum_eq_single ℓ]
    · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    · intro i _ hi; rw [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hi)]
    · intro h; exact absurd (Finset.mem_range.mpr hlt) h
  · have hzero : g.coeff ℓ = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hzero, mul_zero]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_lt : i < g.natDegree + 1 := Finset.mem_range.mp hi
    rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]

/-- Truncation of a polynomial to degree `< n`. -/
private def truncPoly {K : Type} [CommRing K] (n : ℕ) (p : Polynomial K) : Polynomial K :=
  ∑ r ∈ Finset.range n, Polynomial.C (p.coeff r) * Polynomial.X ^ r

private lemma truncPoly_coeff {K : Type} [CommRing K] (n : ℕ) (p : Polynomial K) (r : ℕ) :
    (truncPoly n p).coeff r = if r < n then p.coeff r else 0 := by
  dsimp only [truncPoly]
  rw [Polynomial.finsetSum_coeff]
  split_ifs with hlt
  · rw [Finset.sum_eq_single r]
    · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    · intro i _ hi; rw [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hi)]
    · intro h; exact absurd (Finset.mem_range.mpr hlt) h
  · refine Finset.sum_eq_zero fun i hi => ?_
    have hi_lt : i < n := Finset.mem_range.mp hi
    rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]

private lemma polyInO_truncPoly {n : ℕ} {p : Polynomial (K)} (hp : (polyInO ctx) p) :
    (polyInO ctx) (truncPoly n p) := fun r => by
  rw [truncPoly_coeff]
  split_ifs
  · exact hp r
  · exact (valRingO_zero ctx)

private lemma truncPoly_natDegree_le {K : Type} [CommRing K] {n : ℕ} (hn : 0 < n) (p : Polynomial K) :
    (truncPoly n p).natDegree ≤ n - 1 := by
  refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun r hr => ?_)
  have hr_lt : r < n := Finset.mem_range.mp hr
  exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (by omega)

private lemma X_pow_dvd_sub_truncPoly {K : Type} [CommRing K] (n : ℕ) (p : Polynomial K) :
    Polynomial.X ^ n ∣ p - truncPoly n p := by
  rw [Polynomial.X_pow_dvd_iff]
  intro r hr
  rw [Polynomial.coeff_sub, truncPoly_coeff, if_pos hr, sub_self]

/-- 1D Lagrange polynomial equality over `K`. -/
private lemma lagrange_poly_eq {N : ℕ} {θ : Fin (N + 1) → K}
    (hθ : Function.Injective θ) {f : Polynomial (K)} (hf : f.natDegree ≤ N) :
    f = ∑ i : Fin (N + 1), Polynomial.C (f.eval (θ i)) * lagPoly θ i := by
  let g : Polynomial (K) :=
    ∑ i : Fin (N + 1), Polynomial.C (f.eval (θ i)) * lagPoly θ i
  by_contra hne
  have hsub_ne : f - g ≠ 0 := sub_ne_zero.mpr hne
  have hdeg_g : g.natDegree ≤ N := by
    refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun i _ => ?_)
    calc (Polynomial.C (f.eval (θ i)) * lagPoly θ i).natDegree
        ≤ (Polynomial.C (f.eval (θ i))).natDegree + (lagPoly θ i).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + N := add_le_add (by simp) (lagPoly_natDegree_le θ i)
      _ = N := zero_add N
  have hdeg_sub : (f - g).natDegree ≤ N :=
    le_trans (Polynomial.natDegree_sub_le f g) (max_le hf hdeg_g)
  have hroots : ∀ j : Fin (N + 1), θ j ∈ (f - g).roots := fun j => by
    rw [Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def, Polynomial.eval_sub]
    have hg_ev : g.eval (θ j) = f.eval (θ j) := by
      dsimp only [g]
      rw [Polynomial.eval_finsetSum, Finset.sum_eq_single j]
      · rw [Polynomial.eval_mul, Polynomial.eval_C, lagPoly_eval hθ j j, if_pos rfl, mul_one]
      · intro i _ hij
        rw [Polynomial.eval_mul, Polynomial.eval_C, lagPoly_eval hθ i j, if_neg (Ne.symm hij), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hg_ev, sub_self]
  have hcard_le : (Finset.univ.image θ).card ≤ (f - g).roots.card := by
    have hsub : (Finset.univ.image θ).val ⊆ (f - g).roots := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hx)
      exact hroots j
    exact Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub)
  have hcard_img : (Finset.univ.image θ).card = N + 1 := by
    rw [Finset.card_image_of_injective _ hθ, Finset.card_univ, Fintype.card_fin]
  have hcard_roots := Polynomial.card_roots' (f - g)
  omega

private lemma lagPoly_polyInO {N : ℕ} {θ : Fin (N + 1) → K}
    (hθO : ∀ i, θ i ∈ (valRingO ctx)) (hθsep : ∀ i j, i ≠ j → ctx.ν (θ i - θ j) = 0) (i : Fin (N + 1)) :
    polyInO ctx (lagPoly θ i) := by
  dsimp only [lagPoly]
  refine (polyInO_prod ctx) _ _ fun j hj => ?_
  have hij : i ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
  exact (polyInO_mul ctx) ((polyInO_C ctx) ((valRingO_inv_of_val_eq_zero ctx) (hθsep i j hij)))
    ((polyInO_sub ctx) (polyInO_X ctx) ((polyInO_C ctx) (hθO j)))

/-- Explicit characteristic-free Hermite interpolation over `(valRingO ctx)`. -/
private lemma hermite_O_interp {k : ℕ} {c : Fin k → K}
    (hcO : ∀ j, c j ∈ (valRingO ctx))
    (hcSep : ∀ i j, i ≠ j → ctx.ν (c i - c j) = 0)
    (m : Fin k → ℕ) :
    let M := ∑ j : Fin k, m j
    ∃ H_poly : (j : Fin k) → Fin (m j) → Polynomial (K),
      (∀ j ℓ, (polyInO ctx) (H_poly j ℓ)) ∧
      ∀ f : Polynomial (K),
        (∀ r : ℕ, M ≤ r → f.coeff r = 0) →
        f = ∑ j : Fin k, ∑ ℓ : Fin (m j),
              Polynomial.C ((f.comp (Polynomial.X + Polynomial.C (c j))).coeff ℓ.1) * H_poly j ℓ := by
  intro M
  let G : Fin k → Polynomial (K) := fun j =>
    ∏ i ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (c i)) ^ (m i)
  let g : Fin k → Polynomial (K) := fun j =>
    (G j).comp (Polynomial.X + Polynomial.C (c j))
  let u₀ : Fin k → K := fun j => (g j).coeff 0
  let h : Fin k → Polynomial (K) := fun j =>
    -Polynomial.C (u₀ j)⁻¹ * (g j - Polynomial.C (u₀ j))
  let S : Fin k → Polynomial (K) := fun j =>
    Polynomial.C (u₀ j)⁻¹ * ∑ t ∈ Finset.range (m j), (h j) ^ t
  let A : (j : Fin k) → Fin (m j) → Polynomial (K) := fun j ℓ =>
    truncPoly (m j) (Polynomial.X ^ ℓ.1 * S j)
  let H_poly : (j : Fin k) → Fin (m j) → Polynomial (K) := fun j ℓ =>
    G j * (A j ℓ).comp (Polynomial.X - Polynomial.C (c j))
  have hGO : ∀ j, (polyInO ctx) (G j) := fun j =>
    (polyInO_prod ctx) _ _ fun i _ => (polyInO_pow ctx) ((polyInO_sub ctx) (polyInO_X ctx) ((polyInO_C ctx) (hcO i))) (m i)
  have hgO : ∀ j, (polyInO ctx) (g j) := fun j =>
    (polyInO_comp ctx) (hGO j) ((polyInO_add ctx) (polyInO_X ctx) ((polyInO_C ctx) (hcO j)))
  have hu₀_val : ∀ j, ctx.ν (u₀ j) = 0 := fun j => by
    have hev : u₀ j = ∏ i ∈ Finset.univ.erase j, (c j - c i) ^ (m i) := by
      change (g j).coeff 0 = _
      rw [Polynomial.coeff_zero_eq_eval_zero]
      dsimp only [g, G]
      rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add,
        Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun i _ => by
        rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [hev]
    refine (valK_prod_zero ctx) _ _ fun i hi => ?_
    have hji : j ≠ i := Ne.symm (Finset.mem_erase.mp hi).1
    have hpow := (valK_pow ctx) (hcSep j i hji) (m i)
    simpa using hpow
  have hu₀_ne : ∀ j, u₀ j ≠ 0 := fun j => (ne_zero_of_valK_eq_zero ctx) (hu₀_val j)
  have hu₀_invO : ∀ j, (u₀ j)⁻¹ ∈ (valRingO ctx) := fun j =>
    (valRingO_inv_of_val_eq_zero ctx) (hu₀_val j)
  have hhO : ∀ j, (polyInO ctx) (h j) := fun j =>
    (polyInO_mul ctx) ((polyInO_neg ctx) ((polyInO_C ctx) (hu₀_invO j)))
      ((polyInO_sub ctx) (hgO j) ((polyInO_C ctx) (hgO j 0)))
  have hSO : ∀ j, (polyInO ctx) (S j) := fun j =>
    (polyInO_mul ctx) ((polyInO_C ctx) (hu₀_invO j)) ((polyInO_sum ctx) _ _ fun t _ => (polyInO_pow ctx) (hhO j) t)
  have hHO : ∀ j ℓ, (polyInO ctx) (H_poly j ℓ) := fun j ℓ =>
    (polyInO_mul ctx) (hGO j)
      ((polyInO_comp ctx) ((polyInO_truncPoly ctx) ((polyInO_mul ctx) ((polyInO_pow ctx) (polyInO_X ctx) ℓ.1) (hSO j)))
        ((polyInO_sub ctx) (polyInO_X ctx) ((polyInO_C ctx) (hcO j))))
  -- Degree vanishing of `H_poly j ℓ` at `r ≥ M`.
  have hG_deg : ∀ j, (G j).natDegree = ∑ i ∈ Finset.univ.erase j, m i := fun j => by
    dsimp only [G]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => (Polynomial.monic_X_sub_C (c i)).pow (m i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(Polynomial.monic_X_sub_C (c i)).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hH_coeff_zero : ∀ j ℓ r, M ≤ r → (H_poly j ℓ).coeff r = 0 := fun j ℓ r hr => by
    have hmj_pos : 0 < m j := Nat.zero_lt_of_lt ℓ.2
    have hA_deg : (A j ℓ).natDegree ≤ m j - 1 := truncPoly_natDegree_le hmj_pos _
    have hAcomp_deg : ((A j ℓ).comp (Polynomial.X - Polynomial.C (c j))).natDegree ≤ m j - 1 := by
      calc ((A j ℓ).comp (Polynomial.X - Polynomial.C (c j))).natDegree
          ≤ (A j ℓ).natDegree * (Polynomial.X - Polynomial.C (c j)).natDegree := Polynomial.natDegree_comp_le
        _ ≤ (m j - 1) * 1 := by rw [Polynomial.natDegree_X_sub_C]; exact Nat.mul_le_mul_right 1 hA_deg
        _ = m j - 1 := mul_one _
    have hH_deg : (H_poly j ℓ).natDegree < M := by
      have hsum_eq : m j + ∑ i ∈ Finset.univ.erase j, m i = M :=
        Finset.add_sum_erase Finset.univ m (Finset.mem_univ j)
      have h1 : (H_poly j ℓ).natDegree ≤ (G j).natDegree +
          ((A j ℓ).comp (Polynomial.X - Polynomial.C (c j))).natDegree := Polynomial.natDegree_mul_le
      rw [hG_deg j] at h1
      omega
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hH_deg hr)
  -- `X ^ m j ∣ g j * S j - 1`.
  have hX_dvd_h : ∀ j, Polynomial.X ∣ h j := fun j => by
    have h1 : Polynomial.X ^ 1 ∣ h j := Polynomial.X_pow_dvd_iff.mpr fun r hr => by
      have hr0 : r = 0 := by omega
      subst hr0
      rw [Polynomial.coeff_zero_eq_eval_zero]
      dsimp only [h]
      rw [Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_sub, Polynomial.eval_C,
        Polynomial.eval_C, ← Polynomial.coeff_zero_eq_eval_zero]
      simp [u₀]
    simpa using h1
  have hgS_dvd : ∀ j, Polynomial.X ^ (m j) ∣ g j * S j - 1 := fun j => by
    have h1h : Polynomial.C (u₀ j)⁻¹ * g j = 1 - h j := by
      dsimp only [h]
      have hcancel : Polynomial.C (u₀ j)⁻¹ * Polynomial.C (u₀ j) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ (hu₀_ne j), map_one]
      calc Polynomial.C (u₀ j)⁻¹ * g j
          = 1 + Polynomial.C (u₀ j)⁻¹ * (g j - Polynomial.C (u₀ j)) := by
              rw [mul_sub, hcancel]; ring
        _ = 1 - (-Polynomial.C (u₀ j)⁻¹ * (g j - Polynomial.C (u₀ j))) := by ring
    have hgeom : ∀ (p : Polynomial (K)) (n : ℕ),
        (1 - p) * ∑ t ∈ Finset.range n, p ^ t = 1 - p ^ n := fun p n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
    have hprod : g j * S j - 1 = -(h j) ^ (m j) := by
      have hgs : g j * S j = (Polynomial.C (u₀ j)⁻¹ * g j) * ∑ t ∈ Finset.range (m j), (h j) ^ t := by
        dsimp only [S]; ring
      rw [hgs, h1h, hgeom]; ring
    rw [hprod]
    exact dvd_neg.mpr (pow_dvd_pow_of_dvd (hX_dvd_h j) (m j))
  -- Key shift congruences for `H_poly j ℓ` at every center `c i`.
  have hcomp_cancel_add : ∀ a : K,
      (Polynomial.X - Polynomial.C a).comp (Polynomial.X + Polynomial.C a) = Polynomial.X := fun a => by
    rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]; ring
  have hcomp_cancel_sub : ∀ a : K,
      (Polynomial.X + Polynomial.C a).comp (Polynomial.X - Polynomial.C a) = Polynomial.X := fun a => by
    rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]; ring
  have hH_off : ∀ i j (ℓ : Fin (m j)), j ≠ i →
      Polynomial.X ^ (m i) ∣ (H_poly j ℓ).comp (Polynomial.X + Polynomial.C (c i)) := fun i j ℓ hji => by
    have hdvdG : (Polynomial.X - Polynomial.C (c i)) ^ (m i) ∣ G j :=
      Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨Ne.symm hji, Finset.mem_univ i⟩)
    obtain ⟨Q, hQ⟩ := dvd_mul_of_dvd_left hdvdG ((A j ℓ).comp (Polynomial.X - Polynomial.C (c j)))
    refine ⟨Q.comp (Polynomial.X + Polynomial.C (c i)), ?_⟩
    change (G j * (A j ℓ).comp (Polynomial.X - Polynomial.C (c j))).comp _ = _
    rw [hQ, Polynomial.mul_comp, Polynomial.pow_comp, hcomp_cancel_add]
  have hH_diag : ∀ j (ℓ : Fin (m j)),
      Polynomial.X ^ (m j) ∣ (H_poly j ℓ).comp (Polynomial.X + Polynomial.C (c j)) - Polynomial.X ^ ℓ.1 := fun j ℓ => by
    have heq : (H_poly j ℓ).comp (Polynomial.X + Polynomial.C (c j)) = g j * A j ℓ := by
      dsimp only [H_poly, g]
      rw [Polynomial.mul_comp, Polynomial.comp_assoc, hcomp_cancel_add, Polynomial.comp_X]
    rw [heq]
    have hsplit : g j * A j ℓ - Polynomial.X ^ ℓ.1 =
        -(g j * (Polynomial.X ^ ℓ.1 * S j - A j ℓ)) + Polynomial.X ^ ℓ.1 * (g j * S j - 1) := by ring
    rw [hsplit]
    exact dvd_add
      (dvd_neg.mpr (dvd_mul_of_dvd_right (X_pow_dvd_sub_truncPoly (m j) _) (g j)))
      (dvd_mul_of_dvd_right (hgS_dvd j) _)
  refine ⟨H_poly, hHO, fun f hf => ?_⟩
  let D : Polynomial (K) :=
    f - ∑ j : Fin k, ∑ ℓ : Fin (m j),
      Polynomial.C ((f.comp (Polynomial.X + Polynomial.C (c j))).coeff ℓ.1) * H_poly j ℓ
  suffices hD0 : D = 0 from sub_eq_zero.mp hD0
  have hD_zero_ge : ∀ r : ℕ, M ≤ r → D.coeff r = 0 := fun r hr => by
    dsimp only [D]
    rw [Polynomial.coeff_sub, hf r hr, zero_sub, neg_eq_zero, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun ℓ _ => ?_
    rw [Polynomial.coeff_C_mul, hH_coeff_zero j ℓ r hr, mul_zero]
  have hD_dvd_i : ∀ i : Fin k, (Polynomial.X - Polynomial.C (c i)) ^ (m i) ∣ D := fun i => by
    have hX_dvd : Polynomial.X ^ (m i) ∣ D.comp (Polynomial.X + Polynomial.C (c i)) := by
      let fi := f.comp (Polynomial.X + Polynomial.C (c i))
      have hdecomp : D.comp (Polynomial.X + Polynomial.C (c i)) =
          (fi - truncPoly (m i) fi)
          - (∑ ℓ : Fin (m i), Polynomial.C (fi.coeff ℓ.1) *
              ((H_poly i ℓ).comp (Polynomial.X + Polynomial.C (c i)) - Polynomial.X ^ ℓ.1))
          - (∑ j ∈ Finset.univ.erase i, ∑ ℓ : Fin (m j),
              Polynomial.C ((f.comp (Polynomial.X + Polynomial.C (c j))).coeff ℓ.1) *
                (H_poly j ℓ).comp (Polynomial.X + Polynomial.C (c i))) := by
        dsimp only [D, fi]
        rw [Polynomial.sub_comp, Polynomial.sum_comp]
        have hsplit_sum := (Finset.add_sum_erase Finset.univ
          (fun j : Fin k => (∑ ℓ : Fin (m j),
            Polynomial.C ((f.comp (Polynomial.X + Polynomial.C (c j))).coeff ℓ.1) * H_poly j ℓ).comp
              (Polynomial.X + Polynomial.C (c i))) (Finset.mem_univ i)).symm
        rw [hsplit_sum]
        have htrunc : truncPoly (m i) (f.comp (Polynomial.X + Polynomial.C (c i))) =
            ∑ ℓ : Fin (m i), Polynomial.C ((f.comp (Polynomial.X + Polynomial.C (c i))).coeff ℓ.1) *
              Polynomial.X ^ ℓ.1 :=
          (Fin.sum_univ_eq_sum_range
            (fun r => Polynomial.C ((f.comp (Polynomial.X + Polynomial.C (c i))).coeff r) * Polynomial.X ^ r)
            (m i)).symm
        have hdiag_rw : (∑ ℓ : Fin (m i),
              Polynomial.C ((f.comp (Polynomial.X + Polynomial.C (c i))).coeff ℓ.1) * H_poly i ℓ).comp
              (Polynomial.X + Polynomial.C (c i)) -
            truncPoly (m i) (f.comp (Polynomial.X + Polynomial.C (c i))) =
            ∑ ℓ : Fin (m i), Polynomial.C ((f.comp (Polynomial.X + Polynomial.C (c i))).coeff ℓ.1) *
              ((H_poly i ℓ).comp (Polynomial.X + Polynomial.C (c i)) - Polynomial.X ^ ℓ.1) := by
          rw [htrunc, Polynomial.sum_comp, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          rw [Polynomial.mul_comp, Polynomial.C_comp, mul_sub]
        have hoff_rw : ∑ j ∈ Finset.univ.erase i,
            (∑ ℓ : Fin (m j), Polynomial.C ((f.comp (Polynomial.X + Polynomial.C (c j))).coeff ℓ.1) * H_poly j ℓ).comp
              (Polynomial.X + Polynomial.C (c i)) =
            ∑ j ∈ Finset.univ.erase i, ∑ ℓ : Fin (m j),
              Polynomial.C ((f.comp (Polynomial.X + Polynomial.C (c j))).coeff ℓ.1) *
                (H_poly j ℓ).comp (Polynomial.X + Polynomial.C (c i)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Polynomial.sum_comp]
          refine Finset.sum_congr rfl fun ℓ _ => by rw [Polynomial.mul_comp, Polynomial.C_comp]
        rw [← hdiag_rw, ← hoff_rw]; ring
      rw [hdecomp]
      refine dvd_sub (dvd_sub (X_pow_dvd_sub_truncPoly (m i) fi) ?_) ?_
      · exact Finset.dvd_sum fun ℓ _ => dvd_mul_of_dvd_right (hH_diag i ℓ) _
      · exact Finset.dvd_sum fun j hj => Finset.dvd_sum fun ℓ _ =>
          dvd_mul_of_dvd_right (hH_off i j ℓ (Finset.mem_erase.mp hj).1) _
    obtain ⟨Q, hQ⟩ := hX_dvd
    refine ⟨Q.comp (Polynomial.X - Polynomial.C (c i)), ?_⟩
    have hcQ := congrArg (fun p : Polynomial (K) => p.comp (Polynomial.X - Polynomial.C (c i))) hQ
    rw [Polynomial.comp_assoc, hcomp_cancel_sub, Polynomial.comp_X, Polynomial.mul_comp,
      Polynomial.pow_comp, Polynomial.X_comp] at hcQ
    exact hcQ
  -- Pairwise coprimality of `(X - C (c i)) ^ m i`.
  have hcop : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).Pairwise
      (Function.onFun IsCoprime (fun i => (Polynomial.X - Polynomial.C (c i)) ^ (m i))) := by
    intro i _ j _ hij
    have hne : c j - c i ≠ 0 := (ne_zero_of_valK_eq_zero ctx) (hcSep j i (Ne.symm hij))
    have hlin : IsCoprime (Polynomial.X - Polynomial.C (c i)) (Polynomial.X - Polynomial.C (c j)) := by
      refine ⟨Polynomial.C (c j - c i)⁻¹, -Polynomial.C (c j - c i)⁻¹, ?_⟩
      have h1 : Polynomial.C (c j - c i)⁻¹ * (Polynomial.X - Polynomial.C (c i)) +
          -Polynomial.C (c j - c i)⁻¹ * (Polynomial.X - Polynomial.C (c j)) =
          Polynomial.C (c j - c i)⁻¹ * Polynomial.C (c j - c i) := by
        rw [map_sub]; ring
      rw [h1, ← map_mul, inv_mul_cancel₀ hne, map_one]
    exact hlin.pow
  have hW_dvd : (∏ i : Fin k, (Polynomial.X - Polynomial.C (c i)) ^ (m i)) ∣ D :=
    Finset.prod_dvd_of_coprime hcop (fun i _ => hD_dvd_i i)
  have hW_deg : (∏ i : Fin k, (Polynomial.X - Polynomial.C (c i)) ^ (m i)).natDegree = M := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => (Polynomial.monic_X_sub_C (c i)).pow (m i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(Polynomial.monic_X_sub_C (c i)).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  by_contra hD_ne
  have hle : M ≤ D.natDegree := by
    rw [← hW_deg]; exact Polynomial.natDegree_le_of_dvd hW_dvd hD_ne
  have hlead := hD_zero_ge D.natDegree hle
  exact Polynomial.leadingCoeff_ne_zero.mpr hD_ne hlead

end PolyOAndFresh


section StarM0

variable {F U_idx K : Type} [Field F] [Infinite F] [Infinite U_idx] [Field K] {d : ℕ} {hd : 1 < d}
variable (ctx : ValuedPriceCtx F U_idx K d hd)

omit [Infinite F] [Infinite U_idx] in
private lemma pK_smul_le_of_O {n : Fin d → ℕ} {a : K} (haO : a ∈ (valRingO ctx))
    {c : (∀ s, Fin (n s)) → K}
    (hac : ∃ idx, a * c idx ≠ 0) :
    ctx.p n (fun idx => a * c idx) ≤ ctx.p n c := by
  obtain ⟨idx, hidx⟩ := hac
  obtain ⟨q, hq⟩ := (valK_eq_coe_of_ne_zero ctx) (left_ne_zero_of_mul hidx)
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := by
    have h0 : (0 : WithTop ℚ) ≤ ↑q := hq ▸ haO
    exact_mod_cast WithTop.coe_le_coe.mp h0
  rw [ctx.p_smul hq ⟨idx, right_ne_zero_of_mul hidx⟩]
  linarith

private lemma tendsto_log_mul_div_zero {C : ℝ} (hC : 0 < C) :
    Tendsto (fun n : ℕ => Real.log (C * (n : ℝ)) / (n : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => Real.log C / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (Real.log C)
  have h2 : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact hlog.comp tendsto_natCast_atTop_atTop
  have hsum := h1.add h2
  rw [add_zero] at hsum
  exact hsum.congr' (eventually_atTop.mpr ⟨1, fun n hn => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    dsimp only
    rw [Real.log_mul (ne_of_gt hC) (ne_of_gt hn_pos), add_div]⟩)

omit [Infinite F] [Infinite U_idx] in
/-- Lagrange `O`-evaluation bound on any `d`-site polynomial tensor `Q_poly` of degree `≤ N`. -/
private lemma lagrange_O_eval_bound {n : Fin d → ℕ} {N : ℕ}
    (Q_poly : (∀ s : Fin d, Fin (n s)) → Polynomial (K))
    (hQ_deg : ∀ idx, (Q_poly idx).natDegree ≤ N)
    {θ : Fin (N + 1) → K}
    (hθO : ∀ i, θ i ∈ (valRingO ctx))
    (hθsep : ∀ i j, i ≠ j → ctx.ν (θ i - θ j) = 0)
    {c : K} (hcO : c ∈ (valRingO ctx))
    (hc_ne : ∃ idx, (Q_poly idx).eval c ≠ 0)
    {B : ℝ} (hB : ∀ i : Fin (N + 1), (∃ idx, (Q_poly idx).eval (θ i) ≠ 0) →
      ctx.p n (fun idx => (Q_poly idx).eval (θ i)) ≤ B) :
    ctx.p n (fun idx => (Q_poly idx).eval c) ≤ B + ctx.D * Real.log (N + 1 : ℝ) := by
  have hθinj : Function.Injective θ := fun i j hij => by
    by_contra hne
    exact (ne_zero_of_valK_eq_zero ctx) (hθsep i j hne) (sub_eq_zero.mpr hij)
  have heq : (fun idx => (Q_poly idx).eval c) =
      fun idx => ∑ i : Fin (N + 1), (lagPoly θ i).eval c * (Q_poly idx).eval (θ i) := by
    funext idx
    have hpoly := lagrange_poly_eq hθinj (hQ_deg idx)
    conv_lhs => rw [hpoly]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => by rw [Polynomial.eval_mul, Polynomial.eval_C, mul_comm]
  rw [heq]
  have hsum_bd := pK_sum_le ctx Finset.univ
    (fun i idx => (lagPoly θ i).eval c * (Q_poly idx).eval (θ i))
    (by obtain ⟨idx, hidx⟩ := hc_ne; exact ⟨idx, by rwa [← congrFun heq idx]⟩)
    (fun i _ hi_ne => by
      have hwO : (lagPoly θ i).eval c ∈ (valRingO ctx) := (polyInO_eval ctx) ((lagPoly_polyInO ctx) hθO hθsep i) hcO
      obtain ⟨idx, hidx⟩ := hi_ne
      exact le_trans (pK_smul_le_of_O ctx hwO ⟨idx, hidx⟩) (hB i ⟨idx, right_ne_zero_of_mul hidx⟩))
  simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hsum_bd

omit [Infinite F] [Infinite U_idx] in
/-- Lagrange `O`-coefficient bound on any `d`-site polynomial tensor `Q_poly` of degree `≤ N`. -/
private lemma lagrange_O_coeff_bound {n : Fin d → ℕ} {N : ℕ}
    (Q_poly : (∀ s : Fin d, Fin (n s)) → Polynomial (K))
    (hQ_deg : ∀ idx, (Q_poly idx).natDegree ≤ N)
    {θ : Fin (N + 1) → K}
    (hθO : ∀ i, θ i ∈ (valRingO ctx))
    (hθsep : ∀ i j, i ≠ j → ctx.ν (θ i - θ j) = 0)
    (ℓ : ℕ) (hℓ_ne : ∃ idx, (Q_poly idx).coeff ℓ ≠ 0)
    {B : ℝ} (hB : ∀ i : Fin (N + 1), (∃ idx, (Q_poly idx).eval (θ i) ≠ 0) →
      ctx.p n (fun idx => (Q_poly idx).eval (θ i)) ≤ B) :
    ctx.p n (fun idx => (Q_poly idx).coeff ℓ) ≤ B + ctx.D * Real.log (N + 1 : ℝ) := by
  have hθinj : Function.Injective θ := fun i j hij => by
    by_contra hne
    exact (ne_zero_of_valK_eq_zero ctx) (hθsep i j hne) (sub_eq_zero.mpr hij)
  have heq : (fun idx => (Q_poly idx).coeff ℓ) =
      fun idx => ∑ i : Fin (N + 1), (lagPoly θ i).coeff ℓ * (Q_poly idx).eval (θ i) := by
    funext idx
    have hpoly := lagrange_poly_eq hθinj (hQ_deg idx)
    conv_lhs => rw [hpoly]
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ => by rw [Polynomial.coeff_C_mul, mul_comm]
  rw [heq]
  have hsum_bd := pK_sum_le ctx Finset.univ
    (fun i idx => (lagPoly θ i).coeff ℓ * (Q_poly idx).eval (θ i))
    (by obtain ⟨idx, hidx⟩ := hℓ_ne; exact ⟨idx, by rwa [← congrFun heq idx]⟩)
    (fun i _ hi_ne => by
      have hwO : (lagPoly θ i).coeff ℓ ∈ (valRingO ctx) := (lagPoly_polyInO ctx) hθO hθsep i ℓ
      obtain ⟨idx, hidx⟩ := hi_ne
      exact le_trans (pK_smul_le_of_O ctx hwO ⟨idx, hidx⟩) (hB i ⟨idx, right_ne_zero_of_mul hidx⟩))
  simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hsum_bd

omit [Infinite F] [Infinite U_idx] in
/-- Asymptotic `O`-Lagrange bound on a polynomial coordinate tensor `P_poly` of degree `≤ deg`. -/
private lemma polyTensor_kron_lagrange_le {n : Fin d → ℕ} {deg : ℕ}
    (P_poly : (∀ s : Fin d, Fin (n s)) → Polynomial (K))
    (hP_deg : ∀ idx, (P_poly idx).natDegree ≤ deg)
    {c : K} (hcO : c ∈ (valRingO ctx))
    (hc_ne : ∃ idx, (P_poly idx).eval c ≠ 0) {B : ℝ}
    (hpts : ∀ N : ℕ, ∃ θ : Fin (N + 1) → K,
      (∀ i, θ i ∈ (valRingO ctx)) ∧
      (∀ i j, i ≠ j → ctx.ν (θ i - θ j) = 0) ∧
      (∀ i, (∃ idx, (P_poly idx).eval (θ i) ≠ 0) →
        ctx.p n (fun idx => (P_poly idx).eval (θ i)) ≤ B)) :
    ctx.p n (fun idx => (P_poly idx).eval c) ≤ B := by
  have hlim : Tendsto (fun m : ℕ =>
      B + ctx.D * Real.log (((deg + 1 : ℕ) : ℝ) * (m : ℝ)) / (m : ℝ))
      atTop (𝓝 B) := by
    have h0 := (tendsto_log_mul_div_zero (C := ((deg + 1 : ℕ) : ℝ)) (by positivity)).const_mul ctx.D
    rw [mul_zero] at h0
    have h1 := (tendsto_const_nhds (x := B)).add h0
    rw [add_zero] at h1
    exact h1.congr fun m => by ring
  refine ge_of_tendsto hlim (eventually_atTop.mpr ⟨1, fun m hm => ?_⟩)
  let Q_poly := kronPowCoord P_poly m
  have hQ_deg : ∀ idx, (Q_poly idx).natDegree ≤ m * deg := fun idx => by
    dsimp only [Q_poly]; rw [kronPowCoord_eq_prod]
    calc (∏ q : Fin m, P_poly _).natDegree
        ≤ ∑ q : Fin m, (P_poly _).natDegree := Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _q : Fin m, deg := Finset.sum_le_sum fun _ _ => hP_deg _
      _ = m * deg := by simp
  have hQ_ev : ∀ x, (fun idx => (Q_poly idx).eval x) =
      kronPowCoord (fun idx => (P_poly idx).eval x) m := fun x => by
    have hm_ev := map_kronPowCoord (Polynomial.evalRingHom x) P_poly m
    funext idx; exact congrFun hm_ev idx
  obtain ⟨θ, hθO, hθsep, hθB⟩ := hpts (m * deg)
  have hbd := lagrange_O_eval_bound ctx Q_poly hQ_deg hθO hθsep hcO
    (by obtain ⟨idx, hidx⟩ := kronPowCoord_ne_zero hc_ne m; exact ⟨idx, by rwa [congrFun (hQ_ev c) idx]⟩)
    (B := (m : ℝ) * B)
    (fun i hi => by
      rw [hQ_ev (θ i)]
      have hi_ne : ∃ idx, (P_poly idx).eval (θ i) ≠ 0 := by
        by_contra h0; push Not at h0
        obtain ⟨idx, hidx⟩ := hi
        rw [congrFun (hQ_ev (θ i)) idx] at hidx
        apply hidx; rw [kronPowCoord_eq_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hm⟩ : Fin m)) (h0 _)
      rw [pK_kronPow ctx hi_ne m]
      exact mul_le_mul_of_nonneg_left (hθB i hi_ne) (Nat.cast_nonneg m))
  rw [hQ_ev, pK_kronPow ctx hc_ne m] at hbd
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1_r : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hlog_le : Real.log ((m * deg : ℕ) + 1 : ℝ) ≤ Real.log (((deg + 1 : ℕ) : ℝ) * (m : ℝ)) := by
    apply Real.log_le_log (by positivity); push_cast; nlinarith only [hm1_r]
  have hdiv := div_le_div_of_nonneg_right hbd (le_of_lt hm_pos)
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hL : (m : ℝ) * ctx.p n (fun idx => (P_poly idx).eval c) / (m : ℝ) =
      ctx.p n (fun idx => (P_poly idx).eval c) := by field_simp [hm_ne]
  have hR : ((m : ℝ) * B + ctx.D * Real.log ((m * deg : ℕ) + 1 : ℝ)) / (m : ℝ) ≤
      B + ctx.D * Real.log (((deg + 1 : ℕ) : ℝ) * (m : ℝ)) / (m : ℝ) := by
    have hsplit : ((m : ℝ) * B + ctx.D * Real.log ((m * deg : ℕ) + 1 : ℝ)) / (m : ℝ) =
        B + ctx.D * Real.log ((m * deg : ℕ) + 1 : ℝ) / (m : ℝ) := by field_simp [hm_ne]
    rw [hsplit]
    have := mul_le_mul_of_nonneg_left hlog_le (le_of_lt ctx.hD)
    linarith [div_le_div_of_nonneg_right this (le_of_lt hm_pos)]
  linarith

/-- Basic properties of a `d`-site polynomial family (`m = 0`): constancy on fresh variables,
nonvanishing, `O`-maximum principle, `F`-supremum formula, and outer bounds. -/
private lemma star_m0_basics {n : Fin d → ℕ} {deg : ℕ}
    (T : Fin (deg + 1) → ((∀ s : Fin d, Fin (n s)) → K))
    (S_var : Finset U_idx)
    (hT_ne : ∃ ℓ : Fin (deg + 1), ∃ idx, T ℓ idx ≠ 0)
    (hT_fix : ∀ ℓ idx (π : Equiv.Perm U_idx), (∀ v ∈ S_var, π v = v) → ctx.σ_K π (T ℓ idx) = T ℓ idx) :
    let Teval (c : K) : (∀ s : Fin d, Fin (n s)) → K :=
      fun idx => ∑ ℓ : Fin (deg + 1), c ^ ℓ.1 * T ℓ idx
    (∀ u₁ u₂ : U_idx, u₁ ∉ S_var → u₂ ∉ S_var → ctx.p n (Teval (ctx.varU u₁)) = ctx.p n (Teval (ctx.varU u₂))) ∧
    (∀ (c₀ b₀ : K) (u : U_idx), u ∉ S_var → b₀ ≠ 0 →
      (∀ π : Equiv.Perm U_idx, (∀ v ∈ S_var, π v = v) → ctx.σ_K π c₀ = c₀) →
      (∀ π : Equiv.Perm U_idx, (∀ v ∈ S_var, π v = v) → ctx.σ_K π b₀ = b₀) →
      ∃ idx, Teval (c₀ + b₀ * ctx.varU u) idx ≠ 0) ∧
    (∀ (u : U_idx) (c : K), u ∉ S_var → c ∈ (valRingO ctx) →
      (∃ idx, Teval c idx ≠ 0) → ctx.p n (Teval c) ≤ ctx.p n (Teval (ctx.varU u))) ∧
    (∀ u : U_idx, u ∉ S_var →
      ctx.p n (Teval (ctx.varU u)) =
        sSup { r : ℝ | ∃ a : F, (∃ idx, Teval (ctx.ι a) idx ≠ 0) ∧
          r = ctx.p n (Teval (ctx.ι a)) }) ∧
    (∀ (u : U_idx) (r_inf : ℚ), u ∉ S_var → 0 < r_inf →
      ctx.p n (Teval (ctx.varU u)) ≤ ctx.p n (Teval (ctx.tPow (-r_inf) * ctx.varU u)) ∧
      ctx.p n (Teval (ctx.tPow (-r_inf) * ctx.varU u)) ≤ ctx.p n (Teval (ctx.varU u)) + (deg : ℝ) * (r_inf : ℝ)) := by
  intro Teval
  let T_poly : (∀ s : Fin d, Fin (n s)) → Polynomial (K) :=
    fun idx => ∑ ℓ : Fin (deg + 1), Polynomial.C (T ℓ idx) * Polynomial.X ^ ℓ.1
  have hTpoly_deg : ∀ idx, (T_poly idx).natDegree ≤ deg := fun idx =>
    le_trans (Polynomial.natDegree_sum_le _ _)
      (Finset.sup_le fun ℓ _ => le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (Nat.le_of_lt_succ ℓ.2))
  have hTpoly_ev : ∀ c, (fun idx => (T_poly idx).eval c) = Teval c := fun c => by
    funext idx; dsimp only [T_poly, Teval]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun ℓ _ => by
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  have hconst : ∀ u₁ u₂ : U_idx, u₁ ∉ S_var → u₂ ∉ S_var →
      ctx.p n (Teval (ctx.varU u₁)) = ctx.p n (Teval (ctx.varU u₂)) := by
    intro u₁ u₂ hu₁ hu₂
    let π : Equiv.Perm U_idx := Equiv.swap u₁ u₂
    have hπ : ∀ v ∈ S_var, π v = v := fun v hv =>
      Equiv.swap_apply_of_ne_of_ne (fun h => hu₁ (h ▸ hv)) (fun h => hu₂ (h ▸ hv))
    have hmap : (fun idx => ctx.σ_K π (Teval (ctx.varU u₁) idx)) = Teval (ctx.varU u₂) := by
      funext idx; dsimp only [Teval]; rw [map_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [map_mul, map_pow, ctx.σ_varU, Equiv.swap_apply_left, hT_fix ℓ idx π hπ]
    rw [← hmap, ctx.p_σ]
  have hnonvan : ∀ (c₀ b₀ : K) (u : U_idx), u ∉ S_var → b₀ ≠ 0 →
      (∀ π : Equiv.Perm U_idx, (∀ v ∈ S_var, π v = v) → ctx.σ_K π c₀ = c₀) →
      (∀ π : Equiv.Perm U_idx, (∀ v ∈ S_var, π v = v) → ctx.σ_K π b₀ = b₀) →
      ∃ idx, Teval (c₀ + b₀ * ctx.varU u) idx ≠ 0 := by
    intro c₀ b₀ u hu hb₀ hfc hfb
    obtain ⟨ℓ₀, idx₀, hidx₀⟩ := hT_ne
    exact ⟨idx₀, (fresh_var_poly_ne_zero ctx) hu ⟨ℓ₀, hidx₀⟩ hb₀
      (fun ℓ π hπ => hT_fix ℓ idx₀ π hπ) hfc hfb⟩
  have hOmax : ∀ (u : U_idx) (c : K), u ∉ S_var → c ∈ (valRingO ctx) →
      (∃ idx, Teval c idx ≠ 0) → ctx.p n (Teval c) ≤ ctx.p n (Teval (ctx.varU u)) := by
    intro u c hu hcO hc_ne
    rw [← hTpoly_ev c]
    refine polyTensor_kron_lagrange_le ctx T_poly hTpoly_deg hcO
      (by obtain ⟨idx, hidx⟩ := hc_ne; exact ⟨idx, by rwa [congrFun (hTpoly_ev c) idx]⟩) fun N => ?_
    obtain ⟨w, hw_inj, hw_fresh⟩ := exists_fresh_vars S_var (N + 1)
    exact ⟨fun i => ctx.varU (w i), fun i => (valRingO_varU ctx) (w i),
      fun i j hij => ctx.ν_varU_sub (fun heq => hij (hw_inj heq)),
      fun i _ => by rw [hTpoly_ev, hconst (w i) u (hw_fresh i) hu]⟩
  have hFsup : ∀ u : U_idx, u ∉ S_var →
      ctx.p n (Teval (ctx.varU u)) =
        sSup { r : ℝ | ∃ a : F, (∃ idx, Teval (ctx.ι a) idx ≠ 0) ∧
          r = ctx.p n (Teval (ctx.ι a)) } := by
    intro u hu
    let SF := { r : ℝ | ∃ a : F, (∃ idx, Teval (ctx.ι a) idx ≠ 0) ∧
      r = ctx.p n (Teval (ctx.ι a)) }
    have hSF_ne : SF.Nonempty := by
      obtain ⟨ℓ₀, idx₀, hidx₀⟩ := hT_ne
      have hpoly_ne : T_poly idx₀ ≠ 0 := by
        intro h0
        have hc0 : (T_poly idx₀).coeff ℓ₀.1 = T ℓ₀ idx₀ := by
          dsimp only [T_poly]; rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single ℓ₀]
          · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
          · intro r _ hr; rw [Polynomial.coeff_C_mul_X_pow, if_neg (fun h => hr (Fin.ext h.symm))]
          · intro h; exact absurd (Finset.mem_univ _) h
        apply hidx₀; rw [← hc0, h0, Polynomial.coeff_zero]
      obtain ⟨a, ha⟩ := (exists_F_eval_ne_zero ctx) hpoly_ne
      exact ⟨_, a, ⟨idx₀, by rwa [← congrFun (hTpoly_ev _) idx₀]⟩, rfl⟩
    have hSF_bdd : BddAbove SF := ⟨ctx.p n (Teval (ctx.varU u)),
      fun _ ⟨a, ha_ne, hr⟩ => hr ▸ hOmax u _ hu ((valRingO_ι ctx) a) ha_ne⟩
    apply le_antisymm
    · have hu_ne : ∃ idx, Teval (ctx.varU u) idx ≠ 0 := by
        have := hnonvan 0 1 u hu one_ne_zero (fun _ _ => map_zero _) (fun _ _ => map_one _)
        simpa using this
      rw [← hTpoly_ev (ctx.varU u)]
      refine polyTensor_kron_lagrange_le ctx T_poly hTpoly_deg ((valRingO_varU ctx) u)
        (by obtain ⟨idx, hidx⟩ := hu_ne; exact ⟨idx, by rwa [congrFun (hTpoly_ev (ctx.varU u)) idx]⟩) fun N => ?_
      obtain ⟨a, ha_inj⟩ := exists_injective_fin F (N + 1)
      exact ⟨fun i => ctx.ι (a i),
        fun i => (valRingO_ι ctx) (a i),
        fun i j hij => (valK_ι_sub ctx) (fun heq => hij (ha_inj heq)),
        fun i hi => by
          rw [hTpoly_ev]
          obtain ⟨idx, hidx⟩ := hi
          rw [congrFun (hTpoly_ev _) idx] at hidx
          exact le_csSup hSF_bdd ⟨a i, ⟨idx, hidx⟩, rfl⟩⟩
    · exact csSup_le hSF_ne (fun _ ⟨a, ha_ne, hr⟩ => hr ▸ hOmax u _ hu ((valRingO_ι ctx) a) ha_ne)
  have houter : ∀ (u : U_idx) (r_inf : ℚ), u ∉ S_var → 0 < r_inf →
      ctx.p n (Teval (ctx.varU u)) ≤ ctx.p n (Teval (ctx.tPow (-r_inf) * ctx.varU u)) ∧
      ctx.p n (Teval (ctx.tPow (-r_inf) * ctx.varU u)) ≤ ctx.p n (Teval (ctx.varU u)) + (deg : ℝ) * (r_inf : ℝ) := by
    intro u r_inf hu hr_inf
    have hu_ne : ∃ idx, Teval (ctx.varU u) idx ≠ 0 := by
      have := hnonvan 0 1 u hu one_ne_zero (fun _ _ => map_zero _) (fun _ _ => map_one _)
      simpa using this
    have hinf_ne : ∃ idx, Teval (ctx.tPow (-r_inf) * ctx.varU u) idx ≠ 0 := by
      have := hnonvan 0 (ctx.tPow (-r_inf)) u hu ((tPow_ne_zero ctx) _) (fun _ _ => map_zero _)
        (fun π _ => ctx.σ_tPow π _)
      simpa using this
    constructor
    · let T_res_poly : (∀ s : Fin d, Fin (n s)) → Polynomial (K) :=
        fun idx => (T_poly idx).comp (Polynomial.C (ctx.tPow (-r_inf)) * Polynomial.X)
      have hres_deg : ∀ idx, (T_res_poly idx).natDegree ≤ deg := fun idx =>
        le_trans Polynomial.natDegree_comp_le (by
          calc (T_poly idx).natDegree * (Polynomial.C (ctx.tPow (-r_inf)) * Polynomial.X).natDegree
              ≤ deg * 1 := Nat.mul_le_mul (hTpoly_deg idx)
                  (le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_X_le))
            _ = deg := mul_one deg)
      have hres_ev : ∀ v, (fun idx => (T_res_poly idx).eval v) = Teval (ctx.tPow (-r_inf) * v) := fun v => by
        funext idx; dsimp only [T_res_poly]
        rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          congrFun (hTpoly_ev _) idx]
      have hres_const : ∀ w : U_idx, w ∉ S_var →
          ctx.p n (Teval (ctx.tPow (-r_inf) * ctx.varU w)) = ctx.p n (Teval (ctx.tPow (-r_inf) * ctx.varU u)) := by
        intro w hw
        let π : Equiv.Perm U_idx := Equiv.swap w u
        have hπ : ∀ v ∈ S_var, π v = v := fun v hv =>
          Equiv.swap_apply_of_ne_of_ne (fun h => hw (h ▸ hv)) (fun h => hu (h ▸ hv))
        have hmap : (fun idx => ctx.σ_K π (Teval (ctx.tPow (-r_inf) * ctx.varU w) idx)) =
            Teval (ctx.tPow (-r_inf) * ctx.varU u) := by
          funext idx; dsimp only [Teval]; rw [map_sum]
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          rw [map_mul, map_pow, map_mul, ctx.σ_tPow, ctx.σ_varU, Equiv.swap_apply_left,
            hT_fix ℓ idx π hπ]
        rw [← hmap, ctx.p_σ]
      let v₀ : K := ctx.tPow r_inf * ctx.varU u
      have hv₀O : v₀ ∈ (valRingO ctx) := (valRingO_mul ctx) ((valRingO_tPow ctx) (le_of_lt hr_inf)) ((valRingO_varU ctx) u)
      have hv₀_eq : ctx.tPow (-r_inf) * v₀ = ctx.varU u := by
        dsimp only [v₀]; rw [← mul_assoc, ctx.tPow_mul, neg_add_cancel, ctx.tPow_zero, one_mul]
      conv_lhs => rw [← hv₀_eq, ← hres_ev v₀]
      refine polyTensor_kron_lagrange_le ctx T_res_poly hres_deg hv₀O
        (by obtain ⟨idx, hidx⟩ := hu_ne; exact ⟨idx, by rwa [congrFun (hres_ev v₀) idx, hv₀_eq]⟩) fun N => ?_
      obtain ⟨w, hw_inj, hw_fresh⟩ := exists_fresh_vars S_var (N + 1)
      exact ⟨fun i => ctx.varU (w i), fun i => (valRingO_varU ctx) (w i),
        fun i j hij => ctx.ν_varU_sub (fun heq => hij (hw_inj heq)),
        fun i _ => by rw [hres_ev, hres_const (w i) (hw_fresh i)]⟩
    · let T_rev_poly : (∀ s : Fin d, Fin (n s)) → Polynomial (K) :=
        fun idx => ∑ ℓ : Fin (deg + 1), Polynomial.C (T (Fin.rev ℓ) idx) * Polynomial.X ^ ℓ.1
      have hrev_deg : ∀ idx, (T_rev_poly idx).natDegree ≤ deg := fun idx =>
        le_trans (Polynomial.natDegree_sum_le _ _)
          (Finset.sup_le fun ℓ _ => le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (Nat.le_of_lt_succ ℓ.2))
      have hrev_formula : ∀ (v : K), v ≠ 0 →
          (fun idx => (T_rev_poly idx).eval v) = fun idx => v ^ deg * Teval (v⁻¹) idx := by
        intro v hv; funext idx; dsimp only [T_rev_poly, Teval]
        rw [Polynomial.eval_finsetSum, Finset.mul_sum, ← Equiv.sum_comp (Fin.revPerm (n := deg + 1))]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        change T (Fin.rev (Fin.rev ℓ)) idx * v ^ (Fin.rev ℓ).1 = v ^ deg * ((v⁻¹) ^ ℓ.1 * T ℓ idx)
        rw [Fin.rev_rev]
        have hval_rev : (Fin.rev ℓ).1 = deg - ℓ.1 := by rw [Fin.val_rev]; omega
        rw [hval_rev]
        have hpow : v ^ deg * (v⁻¹) ^ ℓ.1 = v ^ (deg - ℓ.1) := by
          conv_lhs => arg 1; arg 2; rw [← Nat.sub_add_cancel (Nat.le_of_lt_succ ℓ.2)]
          rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hv, one_pow, mul_one]
        calc T ℓ idx * v ^ (deg - ℓ.1) = v ^ (deg - ℓ.1) * T ℓ idx := mul_comm _ _
          _ = v ^ deg * (v⁻¹) ^ ℓ.1 * T ℓ idx := by rw [hpow]
          _ = v ^ deg * ((v⁻¹) ^ ℓ.1 * T ℓ idx) := by ring
      have hrev_const : ∀ w : U_idx, w ∉ S_var →
          (∃ idx, (T_rev_poly idx).eval (ctx.varU w) ≠ 0) →
          ctx.p n (fun idx => (T_rev_poly idx).eval (ctx.varU w)) ≤ ctx.p n (Teval (ctx.varU u)) := by
        intro w _ hrev_ne
        have hvw_ne : (ctx.varU w) ≠ 0 := (ne_zero_of_valK_eq_zero ctx) (ctx.ν_varU w)
        have hvw_inv_O : (ctx.varU w)⁻¹ ∈ (valRingO ctx) :=
          (valRingO_inv_of_val_eq_zero ctx) (ctx.ν_varU w)
        have hpow_val : ctx.ν ((ctx.varU w) ^ deg) = ↑(0 : ℚ) := by
          simpa using (valK_pow ctx) (ctx.ν_varU w) deg
        have hTev_inv_ne : ∃ idx, Teval (ctx.varU w)⁻¹ idx ≠ 0 := by
          obtain ⟨idx, hidx⟩ := hrev_ne
          rw [congrFun (hrev_formula (ctx.varU w) hvw_ne) idx] at hidx
          exact ⟨idx, right_ne_zero_of_mul hidx⟩
        rw [hrev_formula (ctx.varU w) hvw_ne, ctx.p_smul hpow_val hTev_inv_ne]
        simp only [Rat.cast_zero, sub_zero]
        exact hOmax u _ hu hvw_inv_O hTev_inv_ne
      let v₂ : K := ctx.tPow r_inf * (ctx.varU u)⁻¹
      have hv₂O : v₂ ∈ (valRingO ctx) :=
        (valRingO_mul ctx) ((valRingO_tPow ctx) (le_of_lt hr_inf)) ((valRingO_inv_of_val_eq_zero ctx) (ctx.ν_varU u))
      have hv₂_val : ctx.ν v₂ = ↑r_inf := by
        dsimp only [v₂]; rw [ctx.ν_mul, ctx.ν_tPow, (valK_inv ctx) (ctx.ν_varU u)]; simp
      have hv₂_ne : v₂ ≠ 0 := fun h0 => WithTop.top_ne_coe (by rw [← hv₂_val, h0, ctx.ν_zero])
      have hv₂_inv : v₂⁻¹ = ctx.tPow (-r_inf) * ctx.varU u := by
        dsimp only [v₂]; rw [mul_inv, inv_inv, (tPow_inv ctx), mul_comm]
      have hv₂_pow_val : ctx.ν (v₂ ^ deg) = ↑((deg : ℚ) * r_inf) := (valK_pow ctx) hv₂_val deg
      have hrev_v₂_ne : ∃ idx, (T_rev_poly idx).eval v₂ ≠ 0 := by
        obtain ⟨idx, hidx⟩ := hinf_ne
        exact ⟨idx, by rw [congrFun (hrev_formula v₂ hv₂_ne) idx, hv₂_inv]; exact mul_ne_zero (pow_ne_zero deg hv₂_ne) hidx⟩
      have hrev_le : ctx.p n (fun idx => (T_rev_poly idx).eval v₂) ≤ ctx.p n (Teval (ctx.varU u)) := by
        refine polyTensor_kron_lagrange_le ctx T_rev_poly hrev_deg hv₂O hrev_v₂_ne fun N => ?_
        obtain ⟨w, hw_inj, hw_fresh⟩ := exists_fresh_vars S_var (N + 1)
        exact ⟨fun i => ctx.varU (w i), fun i => (valRingO_varU ctx) (w i),
          fun i j hij => ctx.ν_varU_sub (fun heq => hij (hw_inj heq)),
          fun i hi => hrev_const (w i) (hw_fresh i) hi⟩
      rw [hrev_formula v₂ hv₂_ne, hv₂_inv, ctx.p_smul hv₂_pow_val hinf_ne, Rat.cast_mul, Rat.cast_natCast] at hrev_le
      linarith
  exact ⟨hconst, hnonvan, hOmax, hFsup, houter⟩

/-- Shifted and infinity coefficient bounds on `Q_poly = kronPowCoord T_poly m`. -/
private lemma star_m0_coeff_bounds {n : Fin d → ℕ} {deg : ℕ}
    (T : Fin (deg + 1) → ((∀ s : Fin d, Fin (n s)) → K))
    (S_var : Finset U_idx)
    (hT_ne : ∃ ℓ : Fin (deg + 1), ∃ idx, T ℓ idx ≠ 0)
    (hT_fix : ∀ ℓ idx (π : Equiv.Perm U_idx), (∀ v ∈ S_var, π v = v) → ctx.σ_K π (T ℓ idx) = T ℓ idx)
    (m : ℕ) :
    let Teval (c : K) : (∀ s : Fin d, Fin (n s)) → K :=
      fun idx => ∑ ℓ : Fin (deg + 1), c ^ ℓ.1 * T ℓ idx
    let T_poly : (∀ s : Fin d, Fin (n s)) → Polynomial (K) :=
      fun idx => ∑ ℓ : Fin (deg + 1), Polynomial.C (T ℓ idx) * Polynomial.X ^ ℓ.1
    let Q_poly := kronPowCoord T_poly m
    (∀ (c₀ : K) (r₀ : ℚ) (u : U_idx) (ℓ : ℕ),
      u ∉ S_var →
      (∀ π : Equiv.Perm U_idx, (∀ v ∈ S_var, π v = v) → ctx.σ_K π c₀ = c₀) →
      (∃ idx, ((Q_poly idx).comp (Polynomial.X + Polynomial.C c₀)).coeff ℓ ≠ 0) →
      ctx.p (fun s => n s ^ m) (fun idx => ((Q_poly idx).comp (Polynomial.X + Polynomial.C c₀)).coeff ℓ) ≤
        (m : ℝ) * ctx.p n (Teval (c₀ + ctx.tPow r₀ * ctx.varU u)) + (r₀ : ℝ) * (ℓ : ℝ) +
          ctx.D * Real.log ((m * deg : ℕ) + 1 : ℝ)) ∧
    (∀ (r_inf : ℚ) (u : U_idx) (q : ℕ),
      u ∉ S_var →
      (∃ idx, (Q_poly idx).coeff q ≠ 0) →
      ctx.p (fun s => n s ^ m) (fun idx => (Q_poly idx).coeff q) ≤
        (m : ℝ) * ctx.p n (Teval (ctx.tPow (-r_inf) * ctx.varU u)) - (r_inf : ℝ) * (q : ℝ) +
          ctx.D * Real.log ((m * deg : ℕ) + 1 : ℝ)) := by
  intro Teval T_poly Q_poly
  have hTpoly_deg : ∀ idx, (T_poly idx).natDegree ≤ deg := fun idx =>
    le_trans (Polynomial.natDegree_sum_le _ _)
      (Finset.sup_le fun ℓ _ => le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (Nat.le_of_lt_succ ℓ.2))
  have hTpoly_ev : ∀ c idx, (T_poly idx).eval c = Teval c idx := fun c idx => by
    dsimp only [T_poly, Teval]; rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun ℓ _ => by
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  have hQ_deg : ∀ idx, (Q_poly idx).natDegree ≤ m * deg := fun idx => by
    dsimp only [Q_poly]; rw [kronPowCoord_eq_prod]
    calc (∏ q : Fin m, T_poly _).natDegree
        ≤ ∑ q : Fin m, (T_poly _).natDegree := Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _q : Fin m, deg := Finset.sum_le_sum fun _ _ => hTpoly_deg _
      _ = m * deg := by simp
  have hQ_ev : ∀ x, (fun idx => (Q_poly idx).eval x) = kronPowCoord (Teval x) m := fun x => by
    have hm_ev := map_kronPowCoord (Polynomial.evalRingHom x) T_poly m
    funext idx
    have h1 := congrFun hm_ev idx
    dsimp only [Q_poly, Polynomial.coe_evalRingHom] at h1 ⊢
    rw [h1]; congr 1; funext i; exact hTpoly_ev x i
  have hnonvan := (star_m0_basics ctx T S_var hT_ne hT_fix).2.1
  dsimp only at hnonvan
  have hshift_const : ∀ (c₀ : K) (r₀ : ℚ) (u w : U_idx), u ∉ S_var → w ∉ S_var →
      (∀ π : Equiv.Perm U_idx, (∀ v ∈ S_var, π v = v) → ctx.σ_K π c₀ = c₀) →
      ctx.p n (Teval (c₀ + ctx.tPow r₀ * ctx.varU w)) = ctx.p n (Teval (c₀ + ctx.tPow r₀ * ctx.varU u)) := by
    intro c₀ r₀ u w hu hw hfc
    let π : Equiv.Perm U_idx := Equiv.swap w u
    have hπ : ∀ v ∈ S_var, π v = v := fun v hv =>
      Equiv.swap_apply_of_ne_of_ne (fun h => hw (h ▸ hv)) (fun h => hu (h ▸ hv))
    have hmap : (fun idx => ctx.σ_K π (Teval (c₀ + ctx.tPow r₀ * ctx.varU w) idx)) =
        Teval (c₀ + ctx.tPow r₀ * ctx.varU u) := by
      funext idx; dsimp only [Teval]; rw [map_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [map_mul, map_pow, map_add, map_mul, hfc π hπ, ctx.σ_tPow, ctx.σ_varU,
        Equiv.swap_apply_left, hT_fix ℓ idx π hπ]
    rw [← hmap, ctx.p_σ]
  constructor
  · intro c₀ r₀ u ℓ hu hfc hℓ_ne
    let S_poly := fun idx => (Q_poly idx).comp (Polynomial.C c₀ + Polynomial.C (ctx.tPow r₀) * Polynomial.X)
    have hS_deg : ∀ idx, (S_poly idx).natDegree ≤ m * deg := fun idx => by
      dsimp only [S_poly]
      have hlin : (Polynomial.C c₀ + Polynomial.C (ctx.tPow r₀) * Polynomial.X).natDegree ≤ 1 := by
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
        exact le_trans Polynomial.natDegree_mul_le
          (by rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_X_le)
      calc _ ≤ (Q_poly idx).natDegree * (Polynomial.C c₀ + Polynomial.C (ctx.tPow r₀) * Polynomial.X).natDegree :=
            Polynomial.natDegree_comp_le
        _ ≤ (m * deg) * 1 := Nat.mul_le_mul (hQ_deg idx) hlin
        _ = m * deg := mul_one _
    have hS_ev : ∀ v, (fun idx => (S_poly idx).eval v) = kronPowCoord (Teval (c₀ + ctx.tPow r₀ * v)) m := fun v => by
      funext idx; dsimp only [S_poly]
      rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_C, Polynomial.eval_X, congrFun (hQ_ev (c₀ + ctx.tPow r₀ * v)) idx]
    have hS_coeff : (fun idx => (S_poly idx).coeff ℓ) =
        fun idx => ctx.tPow ((ℓ : ℚ) * r₀) * ((Q_poly idx).comp (Polynomial.X + Polynomial.C c₀)).coeff ℓ := by
      funext idx; dsimp only [S_poly]
      have hcomp : Polynomial.C c₀ + Polynomial.C (ctx.tPow r₀) * Polynomial.X =
          (Polynomial.X + Polynomial.C c₀).comp (Polynomial.C (ctx.tPow r₀) * Polynomial.X) := by
        rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, add_comm]
      rw [hcomp, ← Polynomial.comp_assoc, comp_C_mul_X_coeff, (tPow_pow ctx)]
    obtain ⟨w, hw_inj, hw_fresh⟩ := exists_fresh_vars S_var (m * deg + 1)
    have hS_ne : ∃ idx, (S_poly idx).coeff ℓ ≠ 0 := by
      obtain ⟨idx, hidx⟩ := hℓ_ne
      exact ⟨idx, by rw [congrFun hS_coeff idx]; exact mul_ne_zero ((tPow_ne_zero ctx) _) hidx⟩
    have hbd := lagrange_O_coeff_bound ctx S_poly hS_deg
      (θ := fun i => ctx.varU (w i)) (fun i => (valRingO_varU ctx) (w i))
      (fun i j hij => ctx.ν_varU_sub (fun heq => hij (hw_inj heq)))
      ℓ hS_ne (B := (m : ℝ) * ctx.p n (Teval (c₀ + ctx.tPow r₀ * ctx.varU u)))
      (fun i _ => by
        rw [hS_ev (ctx.varU (w i))]
        have hwi_ne : ∃ idx, Teval (c₀ + ctx.tPow r₀ * ctx.varU (w i)) idx ≠ 0 :=
          hnonvan c₀ (ctx.tPow r₀) (w i) (hw_fresh i) ((tPow_ne_zero ctx) _) hfc (fun π _ => ctx.σ_tPow π _)
        rw [pK_kronPow ctx hwi_ne m, hshift_const c₀ r₀ u (w i) hu (hw_fresh i) hfc])
    rw [hS_coeff, ctx.p_smul (ctx.ν_tPow ((ℓ : ℚ) * r₀)) hℓ_ne, Rat.cast_mul, Rat.cast_natCast] at hbd
    linarith
  · intro r_inf u q hu hq_ne
    let S_poly := fun idx => (Q_poly idx).comp (Polynomial.C (ctx.tPow (-r_inf)) * Polynomial.X)
    have hS_deg : ∀ idx, (S_poly idx).natDegree ≤ m * deg := fun idx => by
      dsimp only [S_poly]
      have hlin : (Polynomial.C (ctx.tPow (-r_inf)) * Polynomial.X).natDegree ≤ 1 :=
        le_trans Polynomial.natDegree_mul_le
          (by rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_X_le)
      calc _ ≤ (Q_poly idx).natDegree * (Polynomial.C (ctx.tPow (-r_inf)) * Polynomial.X).natDegree :=
            Polynomial.natDegree_comp_le
        _ ≤ (m * deg) * 1 := Nat.mul_le_mul (hQ_deg idx) hlin
        _ = m * deg := mul_one _
    have hS_ev : ∀ v, (fun idx => (S_poly idx).eval v) = kronPowCoord (Teval (ctx.tPow (-r_inf) * v)) m := fun v => by
      funext idx; dsimp only [S_poly]
      rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        congrFun (hQ_ev (ctx.tPow (-r_inf) * v)) idx]
    have hS_coeff : (fun idx => (S_poly idx).coeff q) =
        fun idx => ctx.tPow ((q : ℚ) * (-r_inf)) * (Q_poly idx).coeff q := by
      funext idx; dsimp only [S_poly]; rw [comp_C_mul_X_coeff, (tPow_pow ctx)]
    obtain ⟨w, hw_inj, hw_fresh⟩ := exists_fresh_vars S_var (m * deg + 1)
    have hS_ne : ∃ idx, (S_poly idx).coeff q ≠ 0 := by
      obtain ⟨idx, hidx⟩ := hq_ne
      exact ⟨idx, by rw [congrFun hS_coeff idx]; exact mul_ne_zero ((tPow_ne_zero ctx) _) hidx⟩
    have hbd := lagrange_O_coeff_bound ctx S_poly hS_deg
      (θ := fun i => ctx.varU (w i)) (fun i => (valRingO_varU ctx) (w i))
      (fun i j hij => ctx.ν_varU_sub (fun heq => hij (hw_inj heq)))
      q hS_ne (B := (m : ℝ) * ctx.p n (Teval (ctx.tPow (-r_inf) * ctx.varU u)))
      (fun i _ => by
        rw [hS_ev (ctx.varU (w i))]
        have hwi_ne : ∃ idx, Teval (ctx.tPow (-r_inf) * ctx.varU (w i)) idx ≠ 0 := by
          have := hnonvan 0 (ctx.tPow (-r_inf)) (w i) (hw_fresh i) ((tPow_ne_zero ctx) _)
            (fun _ _ => map_zero _) (fun π _ => ctx.σ_tPow π _)
          simpa using this
        have hce := hshift_const 0 (-r_inf) u (w i) hu (hw_fresh i) (fun _ _ => map_zero _)
        simp only [zero_add] at hce
        rw [pK_kronPow ctx hwi_ne m, hce])
    rw [hS_coeff, ctx.p_smul (ctx.ν_tPow ((q : ℚ) * (-r_inf))) hq_ne,
      Rat.cast_mul, Rat.cast_natCast, Rat.cast_neg] at hbd
    linarith

/-- Algebraic Hermite evaluation decomposition for `f.eval x` with degree `≤ N` and cutoff `M_cut ≤ ∑ mj`. -/
private lemma hermite_eval_decomp {K : Type} [Field K]
    {k N M_cut : ℕ} {c : Fin k → K}
    {mj : Fin k → ℕ} {H_poly : (j : Fin k) → Fin (mj j) → Polynomial (K)}
    (hMcut_le : M_cut ≤ ∑ j : Fin k, mj j)
    (hHerm : ∀ f : Polynomial (K), (∀ r : ℕ, (∑ j : Fin k, mj j) ≤ r → f.coeff r = 0) →
      f = ∑ j : Fin k, ∑ ℓ : Fin (mj j),
        Polynomial.C ((f.comp (Polynomial.X + Polynomial.C (c j))).coeff ℓ.1) * H_poly j ℓ)
    (f : Polynomial (K)) (hf_deg : f.natDegree ≤ N) (x : K) :
    f.eval x =
      (∑ j : Fin k, ∑ ℓ : Fin (mj j),
        (H_poly j ℓ).eval x * (f.comp (Polynomial.X + Polynomial.C (c j))).coeff ℓ.1) +
      (∑ q : Fin (N + 1),
        (if M_cut ≤ q.1 then
          x ^ q.1 - ∑ j : Fin k, ∑ ℓ : Fin (mj j),
            (H_poly j ℓ).eval x * ((Polynomial.X + Polynomial.C (c j)) ^ q.1).coeff ℓ.1
        else 0) * f.coeff q.1) := by
  let R := truncPoly M_cut f
  let Tail : Polynomial (K) :=
    ∑ q : Fin (N + 1), if M_cut ≤ q.1 then Polynomial.C (f.coeff q.1) * Polynomial.X ^ q.1 else 0
  have hf_eq : f = R + Tail := by
    ext r
    rw [Polynomial.coeff_add, truncPoly_coeff, Polynomial.finsetSum_coeff]
    by_cases hr_lt : r < M_cut
    · rw [if_pos hr_lt]
      have hT0 : ∑ q : Fin (N + 1),
          (if M_cut ≤ q.1 then Polynomial.C (f.coeff q.1) * Polynomial.X ^ q.1 else 0).coeff r = 0 := by
        refine Finset.sum_eq_zero fun q _ => ?_
        split_ifs with hq
        · rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
        · simp
      rw [hT0, add_zero]
    · rw [if_neg hr_lt, zero_add]
      by_cases hr_le : r ≤ N
      · let rFin : Fin (N + 1) := ⟨r, Nat.lt_succ_of_le hr_le⟩
        rw [Finset.sum_eq_single rFin]
        · rw [if_pos (by dsimp [rFin]; omega), Polynomial.coeff_C_mul_X_pow, if_pos rfl]
        · intro q _ hq
          split_ifs
          · rw [Polynomial.coeff_C_mul_X_pow, if_neg (fun heq => hq (Fin.ext heq.symm))]
          · simp
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hf0 : f.coeff r = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf_deg (by omega))
        rw [hf0]
        symm; refine Finset.sum_eq_zero fun q _ => ?_
        split_ifs
        · rw [Polynomial.coeff_C_mul_X_pow, if_neg (by have := q.2; omega)]
        · simp
  have hR_herm := hHerm R (fun r hr => by rw [truncPoly_coeff, if_neg (by omega)])
  have hR_comp_coeff : ∀ (j : Fin k) (ℓ : Fin (mj j)),
      (R.comp (Polynomial.X + Polynomial.C (c j))).coeff ℓ.1 =
        (f.comp (Polynomial.X + Polynomial.C (c j))).coeff ℓ.1 -
        ∑ q : Fin (N + 1), if M_cut ≤ q.1 then
          f.coeff q.1 * ((Polynomial.X + Polynomial.C (c j)) ^ q.1).coeff ℓ.1 else 0 := fun j ℓ => by
    have hRT : R = f - Tail := eq_sub_of_add_eq hf_eq.symm
    rw [hRT, Polynomial.sub_comp, Polynomial.coeff_sub]
    congr 1
    dsimp only [Tail]
    rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs
    · rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        Polynomial.coeff_C_mul]
    · simp
  have hTail_ev : Tail.eval x =
      ∑ q : Fin (N + 1), if M_cut ≤ q.1 then x ^ q.1 * f.coeff q.1 else 0 := by
    dsimp only [Tail]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs
    · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
    · exact Polynomial.eval_zero
  have hf_ev : f.eval x = R.eval x + Tail.eval x := by
    conv_lhs => rw [hf_eq]; rw [Polynomial.eval_add]
  rw [hf_ev, hTail_ev]
  conv_lhs => arg 1; rw [hR_herm]
  rw [Polynomial.eval_finsetSum]
  simp_rw [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, hR_comp_coeff]
  simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  have hswap : (∑ j : Fin k, ∑ ℓ : Fin (mj j), ∑ q : Fin (N + 1),
      (if M_cut ≤ q.1 then f.coeff q.1 * ((Polynomial.X + Polynomial.C (c j)) ^ q.1).coeff ℓ.1 else 0) *
        (H_poly j ℓ).eval x) =
      ∑ q : Fin (N + 1), if M_cut ≤ q.1 then
        (∑ j : Fin k, ∑ ℓ : Fin (mj j),
          (H_poly j ℓ).eval x * ((Polynomial.X + Polynomial.C (c j)) ^ q.1).coeff ℓ.1) *
          f.coeff q.1
      else 0 := by
    trans (∑ q : Fin (N + 1), ∑ j : Fin k, ∑ ℓ : Fin (mj j),
      (if M_cut ≤ q.1 then f.coeff q.1 * ((Polynomial.X + Polynomial.C (c j)) ^ q.1).coeff ℓ.1 else 0) *
        (H_poly j ℓ).eval x)
    · trans (∑ j : Fin k, ∑ q : Fin (N + 1), ∑ ℓ : Fin (mj j),
        (if M_cut ≤ q.1 then f.coeff q.1 * ((Polynomial.X + Polynomial.C (c j)) ^ q.1).coeff ℓ.1 else 0) *
          (H_poly j ℓ).eval x)
      · refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
      · exact Finset.sum_comm
    · refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs with hq
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ℓ _ => by ring
      · simp
  rw [hswap]
  have hterm1 : (∑ j : Fin k, ∑ ℓ : Fin (mj j),
      (f.comp (Polynomial.X + Polynomial.C (c j))).coeff ℓ.1 * (H_poly j ℓ).eval x) =
      ∑ j : Fin k, ∑ ℓ : Fin (mj j),
        (H_poly j ℓ).eval x * (f.comp (Polynomial.X + Polynomial.C (c j))).coeff ℓ.1 :=
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ℓ _ => mul_comm _ _
  have hterm2 : (∑ q : Fin (N + 1), if M_cut ≤ q.1 then x ^ q.1 * f.coeff q.1 else 0) -
      (∑ q : Fin (N + 1), if M_cut ≤ q.1 then
        (∑ j : Fin k, ∑ ℓ : Fin (mj j),
          (H_poly j ℓ).eval x * ((Polynomial.X + Polynomial.C (c j)) ^ q.1).coeff ℓ.1) *
          f.coeff q.1 else 0) =
      ∑ q : Fin (N + 1),
        (if M_cut ≤ q.1 then
          x ^ q.1 - ∑ j : Fin k, ∑ ℓ : Fin (mj j),
            (H_poly j ℓ).eval x * ((Polynomial.X + Polynomial.C (c j)) ^ q.1).coeff ℓ.1
        else 0) * f.coeff q.1 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> ring
  rw [hterm1, ← hterm2]; ring

/-- The `m = 0` star inequality for `pK`. -/
private lemma star_ineq_m0 {n : Fin d → ℕ} {deg : ℕ}
    (T : Fin (deg + 1) → ((∀ s : Fin d, Fin (n s)) → K))
    (S_var : Finset U_idx)
    (hT_ne : ∃ ℓ : Fin (deg + 1), ∃ idx, T ℓ idx ≠ 0)
    (hT_fix : ∀ ℓ idx (π : Equiv.Perm U_idx), (∀ v ∈ S_var, π v = v) → ctx.σ_K π (T ℓ idx) = T ℓ idx)
    (k : ℕ) (c : Fin k → K) (r : Fin k → ℚ) (r_inf : ℚ) (u : U_idx)
    (hu : u ∉ S_var)
    (hcO : ∀ j : Fin k, c j ∈ (valRingO ctx))
    (hcFix : ∀ j : Fin k, ∀ π : Equiv.Perm U_idx, (∀ v ∈ S_var, π v = v) → ctx.σ_K π (c j) = c j)
    (hcSep : ∀ i j : Fin k, i ≠ j → ctx.ν (c i - c j) = 0)
    (hr : ∀ j : Fin k, 0 < r j)
    (hr_inf : 0 < r_inf) :
    let Teval (x : K) : (∀ s : Fin d, Fin (n s)) → K :=
      fun idx => ∑ ℓ : Fin (deg + 1), x ^ ℓ.1 * T ℓ idx
    ∑ j : Fin k, (ctx.p n (Teval (ctx.varU u)) - ctx.p n (Teval (c j + ctx.tPow (r j) * ctx.varU u))) / (r j : ℝ) ≤
      (ctx.p n (Teval (ctx.tPow (-r_inf) * ctx.varU u)) - ctx.p n (Teval (ctx.varU u))) / (r_inf : ℝ) := by
  intro Teval
  have hbas := star_m0_basics ctx T S_var hT_ne hT_fix
  let P_star : ℝ := ctx.p n (Teval (ctx.varU u))
  let P_j : Fin k → ℝ := fun j => ctx.p n (Teval (c j + ctx.tPow (r j) * ctx.varU u))
  let P_inf : ℝ := ctx.p n (Teval (ctx.tPow (-r_inf) * ctx.varU u))
  have hr_inf_pos : (0 : ℝ) < (r_inf : ℝ) := Rat.cast_pos.mpr hr_inf
  have hr_pos : ∀ j : Fin k, (0 : ℝ) < (r j : ℝ) := fun j => Rat.cast_pos.mpr (hr j)
  have houter := hbas.2.2.2.2 u r_inf hu hr_inf
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact div_nonneg (by linarith [houter.1]) (le_of_lt hr_inf_pos)
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
  have hk_r_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have : Nonempty (Fin k) := ⟨⟨0, hk_pos⟩⟩
  by_contra hgt
  push Not at hgt
  let gap : ℝ := (∑ j : Fin k, (P_star - P_j j) / (r j : ℝ)) - (P_inf - P_star) / (r_inf : ℝ)
  have hgap_pos : 0 < gap := sub_pos.mpr hgt
  let b : ℝ := (P_inf - P_star) / (r_inf : ℝ) + gap / 4
  have hb_pos : 0 < b := by
    have h1 : 0 ≤ (P_inf - P_star) / (r_inf : ℝ) := div_nonneg (by linarith [houter.1]) (le_of_lt hr_inf_pos)
    dsimp only [b]; linarith
  let a : Fin k → ℝ := fun j => (P_star - P_j j) / (r j : ℝ) - gap / (4 * (k : ℝ))
  let c_gap : ℝ := min ((r_inf : ℝ) * gap / 4)
    (Finset.univ.inf' Finset.univ_nonempty (fun j : Fin k => (r j : ℝ) * gap / (4 * (k : ℝ))))
  have hc_gap_pos : 0 < c_gap := by
    refine lt_min (by positivity) ?_
    rw [Finset.lt_inf'_iff]
    intro j _; have := hr_pos j; positivity
  have hc_gap_inf : c_gap ≤ (r_inf : ℝ) * gap / 4 := min_le_left _ _
  have hc_gap_j : ∀ j : Fin k, c_gap ≤ (r j : ℝ) * gap / (4 * (k : ℝ)) := fun j =>
    le_trans (min_le_right _ _) (Finset.inf'_le _ (Finset.mem_univ j))
  let C_card : ℝ := (∑ j : Fin k, max 0 (a j)) + (deg : ℝ) + 2
  have hC_pos : 0 < C_card := by
    have hsum_nn : 0 ≤ ∑ j : Fin k, max 0 (a j) := Finset.sum_nonneg fun j _ => le_max_left 0 (a j)
    positivity
  have hlim : Tendsto (fun m : ℕ =>
      (P_star - c_gap) + 2 * ctx.D * Real.log (C_card * (m : ℝ)) / (m : ℝ))
      atTop (𝓝 (P_star - c_gap)) := by
    have h0 := (tendsto_log_mul_div_zero hC_pos).const_mul (2 * ctx.D)
    rw [mul_zero] at h0
    have h1 := (tendsto_const_nhds (x := P_star - c_gap)).add h0
    rw [add_zero] at h1
    exact h1.congr fun m => by ring
  let n₀ : ℕ := max 1 (Nat.ceil (((k : ℝ) + 1) / (gap / 2)))
  have hcontra : P_star ≤ P_star - c_gap := by
    refine ge_of_tendsto hlim (eventually_atTop.mpr ⟨n₀, fun m hm => ?_⟩)
    have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hm_ge_ceil : ((k : ℝ) + 1) / (gap / 2) ≤ (m : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (le_max_right _ _) hm))
    have hmgap : (k : ℝ) + 1 ≤ (m : ℝ) * (gap / 2) := (div_le_iff₀ (by linarith)).mp hm_ge_ceil
    let N : ℕ := m * deg
    let M_cut : ℕ := Nat.ceil ((m : ℝ) * b)
    let mj : Fin k → ℕ := fun j => Nat.floor ((m : ℝ) * max 0 (a j))
    let M_tot : ℕ := ∑ j : Fin k, mj j
    have hMcut_le : M_cut ≤ M_tot := by
      have hcut_lt : (M_cut : ℝ) < (m : ℝ) * b + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg (le_of_lt hm_pos) (le_of_lt hb_pos))
      have hsum_a : ∑ j : Fin k, a j = (∑ j : Fin k, (P_star - P_j j) / (r j : ℝ)) - gap / 4 := by
        dsimp only [a]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_r_pos
        field_simp [hk_ne]
      have htot_ge : (m : ℝ) * (b + gap / 2) - (k : ℝ) ≤ (M_tot : ℝ) := by
        have h1 : ∀ j : Fin k, (m : ℝ) * a j - 1 ≤ (mj j : ℝ) := fun j => by
          have hfl := le_of_lt (Nat.sub_one_lt_floor ((m : ℝ) * max 0 (a j)))
          have hmax : (m : ℝ) * a j ≤ (m : ℝ) * max 0 (a j) :=
            mul_le_mul_of_nonneg_left (le_max_right 0 (a j)) (le_of_lt hm_pos)
          linarith
        have h2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h1 j
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one, ← Nat.cast_sum] at h2
        rw [hsum_a] at h2
        have hbg : (∑ j : Fin k, (P_star - P_j j) / (r j : ℝ)) - gap / 4 = b + gap / 2 := by
          dsimp only [b, gap]; ring
        rw [hbg] at h2
        exact h2
      have hlt_r : (M_cut : ℝ) < (M_tot : ℝ) := by linarith
      exact Nat.cast_le.mp (le_of_lt hlt_r)
    obtain ⟨H_poly, hHO, hHerm⟩ := (hermite_O_interp ctx) hcO hcSep mj
    let T_poly : (∀ s : Fin d, Fin (n s)) → Polynomial (K) :=
      fun idx => ∑ ℓ : Fin (deg + 1), Polynomial.C (T ℓ idx) * Polynomial.X ^ ℓ.1
    let Q_poly := kronPowCoord T_poly m
    have hTpoly_deg : ∀ idx, (T_poly idx).natDegree ≤ deg := fun idx =>
      le_trans (Polynomial.natDegree_sum_le _ _)
        (Finset.sup_le fun ℓ _ => le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (Nat.le_of_lt_succ ℓ.2))
    have hTpoly_ev : ∀ x idx, (T_poly idx).eval x = Teval x idx := fun x idx => by
      dsimp only [T_poly, Teval]; rw [Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun ℓ _ => by
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
    have hQ_deg : ∀ idx, (Q_poly idx).natDegree ≤ N := fun idx => by
      dsimp only [Q_poly, N]; rw [kronPowCoord_eq_prod]
      calc (∏ q : Fin m, T_poly _).natDegree
          ≤ ∑ q : Fin m, (T_poly _).natDegree := Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ _q : Fin m, deg := Finset.sum_le_sum fun _ _ => hTpoly_deg _
        _ = m * deg := by simp
    have hQ_ev : ∀ x, (fun idx => (Q_poly idx).eval x) = kronPowCoord (Teval x) m := fun x => by
      have hm_ev := map_kronPowCoord (Polynomial.evalRingHom x) T_poly m
      funext idx
      have h1 := congrFun hm_ev idx
      dsimp only [Q_poly, Polynomial.coe_evalRingHom] at h1 ⊢
      rw [h1]; congr 1; funext i; exact hTpoly_ev x i
    let w_herm : (Σ j : Fin k, Fin (mj j)) → K :=
      fun p => (H_poly p.1 p.2).eval (ctx.varU u)
    let w_tail : Fin (N + 1) → K := fun q =>
      if M_cut ≤ q.1 then
        (ctx.varU u) ^ q.1 -
          ∑ j : Fin k, ∑ ℓ : Fin (mj j),
            (H_poly j ℓ).eval (ctx.varU u) * ((Polynomial.X + Polynomial.C (c j)) ^ q.1).coeff ℓ.1
      else 0
    have hw_herm_O : ∀ p, w_herm p ∈ (valRingO ctx) := fun p =>
      (polyInO_eval ctx) (hHO p.1 p.2) ((valRingO_varU ctx) u)
    have hw_tail_O : ∀ q, w_tail q ∈ (valRingO ctx) := fun q => by
      dsimp only [w_tail]
      split_ifs
      · refine (valRingO_sub ctx) ((valRingO_pow ctx) ((valRingO_varU ctx) u) q.1)
          ((valRingO_sum ctx) _ _ fun j _ => (valRingO_sum ctx) _ _ fun ℓ _ => (valRingO_mul ctx)
            ((polyInO_eval ctx) (hHO j ℓ) ((valRingO_varU ctx) u)) ?_)
        exact (polyInO_pow ctx) ((polyInO_add ctx) (polyInO_X ctx) ((polyInO_C ctx) (hcO j))) q.1 ℓ.1
      · exact (valRingO_zero ctx)
    let term : ((Σ j : Fin k, Fin (mj j)) ⊕ Fin (N + 1)) →
        ((∀ s : Fin d, Fin (n s ^ m)) → K) :=
      fun tag idx => match tag with
        | Sum.inl p => w_herm p * ((Q_poly idx).comp (Polynomial.X + Polynomial.C (c p.1))).coeff p.2.1
        | Sum.inr q => w_tail q * (Q_poly idx).coeff q.1
    have hdecomp : kronPowCoord (Teval (ctx.varU u)) m = fun idx => ∑ tag, term tag idx := by
      funext idx
      rw [← congrFun (hQ_ev (ctx.varU u)) idx, Fintype.sum_sum_type, Fintype.sum_sigma]
      exact hermite_eval_decomp hMcut_le hHerm (Q_poly idx) (hQ_deg idx) (ctx.varU u)
    have hcoeff_bds := star_m0_coeff_bounds ctx T S_var hT_ne hT_fix m
    let B_term : ℝ := (m : ℝ) * (P_star - c_gap) + ctx.D * Real.log ((N : ℝ) + 1)
    have hterm_bd : ∀ tag, (∃ idx, term tag idx ≠ 0) →
        ctx.p (fun s => n s ^ m) (term tag) ≤ B_term := by
      rintro (⟨j, ℓ⟩ | q) hne
      · obtain ⟨idx, hidx⟩ := hne
        dsimp only [term] at hidx ⊢
        have h1 := pK_smul_le_of_O ctx (hw_herm_O ⟨j, ℓ⟩)
          (c := fun idx => ((Q_poly idx).comp (Polynomial.X + Polynomial.C (c j))).coeff ℓ.1) ⟨idx, hidx⟩
        have h2 := hcoeff_bds.1 (c j) (r j) u ℓ.1 hu (hcFix j) ⟨idx, right_ne_zero_of_mul hidx⟩
        have hmj_pos : 0 < mj j := Nat.zero_lt_of_lt ℓ.2
        have haj_pos : 0 < a j := by
          by_contra hle; push Not at hle
          have hmax0 : max 0 (a j) = 0 := max_eq_left hle
          have hmj0 : mj j = 0 := by dsimp only [mj]; rw [hmax0, mul_zero]; exact Nat.floor_zero
          omega
        have hℓ_le : (ℓ.1 : ℝ) ≤ (m : ℝ) * a j := by
          have h1' : (ℓ.1 : ℝ) ≤ (mj j : ℝ) := Nat.cast_le.mpr (le_of_lt ℓ.2)
          have h2' : (mj j : ℝ) ≤ (m : ℝ) * max 0 (a j) :=
            Nat.floor_le (mul_nonneg (le_of_lt hm_pos) (le_max_left 0 (a j)))
          rw [max_eq_right (le_of_lt haj_pos)] at h2'
          linarith
        have hlin : (m : ℝ) * P_j j + (r j : ℝ) * (ℓ.1 : ℝ) ≤ (m : ℝ) * (P_star - c_gap) := by
          have hmul := mul_le_mul_of_nonneg_left hℓ_le (le_of_lt (hr_pos j))
          have hcalc : (m : ℝ) * P_j j + (r j : ℝ) * ((m : ℝ) * a j) =
              (m : ℝ) * P_star - (m : ℝ) * ((r j : ℝ) * gap / (4 * (k : ℝ))) := by
            dsimp only [a]
            have hrne : (r j : ℝ) ≠ 0 := ne_of_gt (hr_pos j)
            field_simp [hrne]; ring
          have hcg := mul_le_mul_of_nonneg_left (hc_gap_j j) (le_of_lt hm_pos)
          linarith
        have hNcast : ((m * deg : ℕ) + 1 : ℝ) = (N : ℝ) + 1 := rfl
        rw [hNcast] at h2
        dsimp only [B_term, P_j] at hlin ⊢
        linarith
      · obtain ⟨idx, hidx⟩ := hne
        dsimp only [term] at hidx ⊢
        have hq_ge : M_cut ≤ q.1 := by
          by_contra hlt
          dsimp only [w_tail] at hidx
          rw [if_neg hlt, zero_mul] at hidx
          exact hidx rfl
        have h1 := pK_smul_le_of_O ctx (hw_tail_O q) (c := fun idx => (Q_poly idx).coeff q.1) ⟨idx, hidx⟩
        have h2 := hcoeff_bds.2 r_inf u q.1 hu ⟨idx, right_ne_zero_of_mul hidx⟩
        have hq_ge_mb : (m : ℝ) * b ≤ (q.1 : ℝ) :=
          le_trans (Nat.le_ceil ((m : ℝ) * b)) (Nat.cast_le.mpr hq_ge)
        have hlin : (m : ℝ) * P_inf - (r_inf : ℝ) * (q.1 : ℝ) ≤ (m : ℝ) * (P_star - c_gap) := by
          have hmul := mul_le_mul_of_nonneg_left hq_ge_mb (le_of_lt hr_inf_pos)
          have hcalc : (m : ℝ) * P_inf - (r_inf : ℝ) * ((m : ℝ) * b) =
              (m : ℝ) * P_star - (m : ℝ) * ((r_inf : ℝ) * gap / 4) := by
            dsimp only [b]
            have hrne : (r_inf : ℝ) ≠ 0 := ne_of_gt hr_inf_pos
            field_simp [hrne]; ring
          have hcg := mul_le_mul_of_nonneg_left hc_gap_inf (le_of_lt hm_pos)
          linarith
        have hNcast : ((m * deg : ℕ) + 1 : ℝ) = (N : ℝ) + 1 := rfl
        rw [hNcast] at h2
        dsimp only [B_term, P_inf] at hlin ⊢
        linarith
    have hu_ne : ∃ idx, Teval (ctx.varU u) idx ≠ 0 := by
      have := hbas.2.1 0 1 u hu one_ne_zero (fun _ _ => map_zero _) (fun _ _ => map_one _)
      simpa using this
    have hpow_ne : ∃ idx, kronPowCoord (Teval (ctx.varU u)) m idx ≠ 0 :=
      kronPowCoord_ne_zero hu_ne m
    have hsum_bd := pK_sum_le ctx Finset.univ term
      (by obtain ⟨idx, hidx⟩ := hpow_ne; exact ⟨idx, by rw [← congrFun hdecomp idx]; exact hidx⟩)
      (fun tag _ htag => hterm_bd tag htag)
    rw [← hdecomp, pK_kronPow ctx hu_ne m] at hsum_bd
    have hcard_le : ((Finset.univ : Finset ((Σ j : Fin k, Fin (mj j)) ⊕ Fin (N + 1))).card : ℝ) ≤
        C_card * (m : ℝ) := by
      have hcard_eq : (Finset.univ : Finset ((Σ j : Fin k, Fin (mj j)) ⊕ Fin (N + 1))).card =
          M_tot + (N + 1) := by
        rw [Finset.card_univ, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
        simp [M_tot]
      rw [hcard_eq]
      have hMtot_le : (M_tot : ℝ) ≤ (m : ℝ) * ∑ j : Fin k, max 0 (a j) := by
        dsimp only [M_tot]
        rw [Nat.cast_sum, Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ =>
          Nat.floor_le (mul_nonneg (le_of_lt hm_pos) (le_max_left 0 (a j)))
      push_cast; dsimp only [N, C_card]
      push_cast
      have hm1_r : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
      nlinarith only [hMtot_le, hm1_r]
    have hcard_pos : (0 : ℝ) < ((Finset.univ : Finset ((Σ j : Fin k, Fin (mj j)) ⊕ Fin (N + 1))).card : ℝ) := by
      rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin]; positivity
    have hlog1 : Real.log ((N : ℝ) + 1) ≤ Real.log (C_card * (m : ℝ)) := by
      apply Real.log_le_log (by positivity)
      dsimp only [N, C_card]; push_cast
      have hsum_nn : 0 ≤ ∑ j : Fin k, max 0 (a j) := Finset.sum_nonneg fun j _ => le_max_left 0 (a j)
      have hm1_r : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
      nlinarith only [hsum_nn, hm1_r]
    have hlog2 : Real.log ((Finset.univ : Finset ((Σ j : Fin k, Fin (mj j)) ⊕ Fin (N + 1))).card : ℝ) ≤
        Real.log (C_card * (m : ℝ)) :=
      Real.log_le_log hcard_pos hcard_le
    have htot_bd : (m : ℝ) * P_star ≤
        (m : ℝ) * (P_star - c_gap) + 2 * ctx.D * Real.log (C_card * (m : ℝ)) := by
      dsimp only [B_term, P_star] at hsum_bd ⊢
      have hscale_nn : 0 ≤ ctx.D := le_of_lt ctx.hD
      nlinarith only [hsum_bd, hlog1, hlog2, hscale_nn]
    have hdiv := div_le_div_of_nonneg_right htot_bd (le_of_lt hm_pos)
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
    have hL : (m : ℝ) * P_star / (m : ℝ) = P_star := by field_simp [hm_ne]
    have hR : ((m : ℝ) * (P_star - c_gap) + 2 * ctx.D * Real.log (C_card * (m : ℝ))) / (m : ℝ) =
        (P_star - c_gap) + 2 * ctx.D * Real.log (C_card * (m : ℝ)) / (m : ℝ) := by
      field_simp [hm_ne]
    linarith
  linarith

end StarM0

end StarInequalityBase


/-! ## Section 7: General-`m` star inequality via `F`-closures and final assembly -/

section StarInequalityGeneral

variable {F U_idx K : Type} [Field F] [Infinite F] [Infinite U_idx] [Field K] {d : ℕ} {hd : 1 < d}
variable (ctx : ValuedPriceCtx F U_idx K d hd)

omit [Infinite F] [Infinite U_idx] in
private lemma betaPFSet_nonempty {m : ℕ} {dims : Fin (d + m) → ℕ}
    {c : (∀ s : Fin (d + m), Fin (dims s)) → K}
    (hc : ∃ idx, c idx ≠ 0) :
    { r : ℝ | ∃ (n_pow : ℕ) (_ : 0 < n_pow)
      (ξ₀ : ∀ j : Fin m, Fin (dims (Fin.natAdd d j) ^ n_pow) → F),
      let ξ := fun j i => ctx.ι (ξ₀ j i)
      (∃ idx_d, closeCoord (kronPowCoord c n_pow) ξ idx_d ≠ 0) ∧
      r = ctx.p (fun i => dims (Fin.castAdd m i) ^ n_pow)
            (closeCoord (kronPowCoord c n_pow) ξ) / (n_pow : ℝ) }.Nonempty := by
  obtain ⟨idx₀, hidx₀⟩ := hc
  obtain ⟨q₀, hq₀⟩ := (valK_eq_coe_of_ne_zero ctx) hidx₀
  obtain ⟨ξ₀, hne, _⟩ := exists_F_closure_lower ctx hq₀
  exact ⟨_, 1, Nat.zero_lt_one, ξ₀, hne, rfl⟩

omit [Infinite F] [Infinite U_idx] in
private lemma betaP_sigmaK (π : Equiv.Perm U_idx) {m : ℕ} {dims : Fin (d + m) → ℕ}
    (c : (∀ s : Fin (d + m), Fin (dims s)) → K) :
    betaP ctx dims (fun idx => ctx.σ_K π (c idx)) = betaP ctx dims c := by
  dsimp only [betaP]
  congr 1; ext r
  constructor
  · rintro ⟨n_pow, hn, ξ, hξO, hne, rfl⟩
    let ξ' : ∀ j : Fin m, Fin (dims (Fin.natAdd d j) ^ n_pow) → K :=
      fun j i => ctx.σ_K π⁻¹ (ξ j i)
    have hξ'O : ∀ j i, ξ' j i ∈ (valRingO ctx) := fun j i => (valRingO_σ ctx) π⁻¹ (hξO j i)
    have hcl_eq : closeCoord (kronPowCoord (fun idx => ctx.σ_K π (c idx)) n_pow) ξ =
        fun idx_d => ctx.σ_K π (closeCoord (kronPowCoord c n_pow) ξ' idx_d) := by
      have hmap_kp : kronPowCoord (fun idx => ctx.σ_K π (c idx)) n_pow =
          fun idx => ctx.σ_K π (kronPowCoord c n_pow idx) :=
        (map_kronPowCoord (ctx.σ_K π).toRingHom c n_pow).symm
      funext idx_d; dsimp only [closeCoord]
      rw [map_sum]
      refine Finset.sum_congr rfl fun idx_m _ => ?_
      rw [map_mul, map_prod, hmap_kp]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only [ξ']; rw [← ctx.σ_mul, mul_inv_cancel, ctx.σ_one]; rfl
    have hne' : ∃ idx_d, closeCoord (kronPowCoord c n_pow) ξ' idx_d ≠ 0 := by
      obtain ⟨idx_d, hidx⟩ := hne
      rw [congrFun hcl_eq idx_d] at hidx
      exact ⟨idx_d, fun h0 => hidx (by rw [h0, map_zero])⟩
    refine ⟨n_pow, hn, ξ', hξ'O, hne', ?_⟩
    rw [hcl_eq, ctx.p_σ]
  · rintro ⟨n_pow, hn, ξ', hξ'O, hne', rfl⟩
    let ξ : ∀ j : Fin m, Fin (dims (Fin.natAdd d j) ^ n_pow) → K :=
      fun j i => ctx.σ_K π (ξ' j i)
    have hξO : ∀ j i, ξ j i ∈ (valRingO ctx) := fun j i => (valRingO_σ ctx) π (hξ'O j i)
    have hcl_eq : closeCoord (kronPowCoord (fun idx => ctx.σ_K π (c idx)) n_pow) ξ =
        fun idx_d => ctx.σ_K π (closeCoord (kronPowCoord c n_pow) ξ' idx_d) := by
      have hmap_kp : kronPowCoord (fun idx => ctx.σ_K π (c idx)) n_pow =
          fun idx => ctx.σ_K π (kronPowCoord c n_pow idx) :=
        (map_kronPowCoord (ctx.σ_K π).toRingHom c n_pow).symm
      funext idx_d; dsimp only [closeCoord]
      rw [map_sum]
      refine Finset.sum_congr rfl fun idx_m _ => ?_
      rw [map_mul, map_prod, hmap_kp]
    have hne : ∃ idx_d, closeCoord (kronPowCoord (fun idx => ctx.σ_K π (c idx)) n_pow) ξ idx_d ≠ 0 := by
      obtain ⟨idx_d, hidx⟩ := hne'
      exact ⟨idx_d, by rw [congrFun hcl_eq idx_d]; exact (map_ne_zero_iff (ctx.σ_K π) (ctx.σ_K π).injective).mpr hidx⟩
    refine ⟨n_pow, hn, ξ, hξO, hne, ?_⟩
    rw [hcl_eq, ctx.p_σ]

omit [Infinite F] [Infinite U_idx] in
/-- Closing a Kronecker power of a `(d + m)`-site polynomial family with an `F`-closure produces
a `d`-site polynomial family of degree `≤ n_pow * deg` supported on `S_var`. -/
private lemma closed_poly_family {m : ℕ} {dims : Fin (d + m) → ℕ} {deg : ℕ}
    (T : Fin (deg + 1) → ((∀ s : Fin (d + m), Fin (dims s)) → K))
    (S_var : Finset U_idx)
    (hT_fix : ∀ ℓ idx (π : Equiv.Perm U_idx), (∀ v ∈ S_var, π v = v) → ctx.σ_K π (T ℓ idx) = T ℓ idx)
    (n_pow : ℕ)
    (ξ₀ : ∀ j : Fin m, Fin (dims (Fin.natAdd d j) ^ n_pow) → F) :
    let Teval (c : K) : (∀ s : Fin (d + m), Fin (dims s)) → K :=
      fun idx => ∑ ℓ : Fin (deg + 1), c ^ ℓ.1 * T ℓ idx
    ∃ T_cl : Fin (n_pow * deg + 1) → ((∀ i : Fin d, Fin (dims (Fin.castAdd m i) ^ n_pow)) → K),
      (∀ c : K,
        (fun idx_d => ∑ r : Fin (n_pow * deg + 1), c ^ r.1 * T_cl r idx_d) =
          closeCoord (kronPowCoord (Teval c) n_pow) (fun j i => ctx.ι (ξ₀ j i))) ∧
      (∀ r idx_d (π : Equiv.Perm U_idx), (∀ v ∈ S_var, π v = v) → ctx.σ_K π (T_cl r idx_d) = T_cl r idx_d) := by
  intro Teval
  let T_poly : (∀ s : Fin (d + m), Fin (dims s)) → Polynomial (K) :=
    fun idx => ∑ ℓ : Fin (deg + 1), Polynomial.C (T ℓ idx) * Polynomial.X ^ ℓ.1
  have hTpoly_deg : ∀ idx, (T_poly idx).natDegree ≤ deg := fun idx =>
    le_trans (Polynomial.natDegree_sum_le _ _)
      (Finset.sup_le fun ℓ _ => le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (Nat.le_of_lt_succ ℓ.2))
  have hTpoly_ev : ∀ c idx, (T_poly idx).eval c = Teval c idx := fun c idx => by
    dsimp only [T_poly, Teval]; rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun ℓ _ => by
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  let Cl_poly : (∀ i : Fin d, Fin (dims (Fin.castAdd m i) ^ n_pow)) → Polynomial (K) :=
    closeCoord (kronPowCoord T_poly n_pow) (fun j i => Polynomial.C (ctx.ι (ξ₀ j i)))
  have hCl_deg : ∀ idx_d, (Cl_poly idx_d).natDegree ≤ n_pow * deg := fun idx_d => by
    dsimp only [Cl_poly, closeCoord]
    refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun idx_m _ => ?_)
    have hpow_deg : (kronPowCoord T_poly n_pow
        (Fin.addCases (motive := fun s => Fin (dims s ^ n_pow)) idx_d idx_m)).natDegree ≤ n_pow * deg := by
      rw [kronPowCoord_eq_prod]
      calc _ ≤ ∑ q : Fin n_pow, (T_poly _).natDegree := Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ _q : Fin n_pow, deg := Finset.sum_le_sum fun _ _ => hTpoly_deg _
        _ = n_pow * deg := by simp
    have hprod_deg : (∏ j : Fin m, Polynomial.C (ctx.ι (ξ₀ j (idx_m j)))).natDegree ≤ 0 :=
      le_trans (Polynomial.natDegree_prod_le _ _) (by simp)
    exact le_trans Polynomial.natDegree_mul_le (by omega)
  have hCl_ev : ∀ c idx_d, (Cl_poly idx_d).eval c =
      closeCoord (kronPowCoord (Teval c) n_pow) (fun j i => ctx.ι (ξ₀ j i)) idx_d := by
    intro c idx_d
    dsimp only [Cl_poly, closeCoord]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun idx_m _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_prod]
    congr 1
    · have hpow := congrFun (map_kronPowCoord (Polynomial.evalRingHom c) T_poly n_pow)
        (Fin.addCases (motive := fun s => Fin (dims s ^ n_pow)) idx_d idx_m)
      dsimp only [Polynomial.coe_evalRingHom] at hpow
      rw [hpow]
      congr 1; funext idx; exact hTpoly_ev c idx
    · refine Finset.prod_congr rfl fun j _ => Polynomial.eval_C
  let T_cl : Fin (n_pow * deg + 1) → ((∀ i : Fin d, Fin (dims (Fin.castAdd m i) ^ n_pow)) → K) :=
    fun r idx_d => (Cl_poly idx_d).coeff r.1
  refine ⟨T_cl, fun c => ?_, fun r idx_d π hπ => ?_⟩
  · funext idx_d
    rw [← hCl_ev c idx_d, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hCl_deg idx_d)),
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ => by dsimp only [T_cl]; ring
  · have hmapT : ∀ idx, Polynomial.map (ctx.σ_K π : K →+* K) (T_poly idx) =
        T_poly idx := fun idx => by
      dsimp only [T_poly]; rw [Polynomial.map_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        RingEquiv.coe_toRingHom, hT_fix ℓ idx π hπ]
    have hmapCl : Polynomial.map (ctx.σ_K π : K →+* K) (Cl_poly idx_d) =
        Cl_poly idx_d := by
      dsimp only [Cl_poly, closeCoord]; rw [Polynomial.map_sum]
      refine Finset.sum_congr rfl fun idx_m _ => ?_
      rw [Polynomial.map_mul, Polynomial.map_prod]
      congr 1
      · have hpow := congrFun
          (map_kronPowCoord (Polynomial.mapRingHom (ctx.σ_K π : K →+* K)) T_poly n_pow)
          (Fin.addCases (motive := fun s => Fin (dims s ^ n_pow)) idx_d idx_m)
        dsimp only [Polynomial.coe_mapRingHom] at hpow
        rw [hpow]
        congr 1; funext idx; exact hmapT idx
      · refine Finset.prod_congr rfl fun j _ => ?_
        rw [Polynomial.map_C, RingEquiv.coe_toRingHom, ctx.σ_ι]
    have hcoeff := congrArg (fun p : Polynomial (K) => p.coeff r.1) hmapCl
    rw [Polynomial.coeff_map, RingEquiv.coe_toRingHom] at hcoeff
    exact hcoeff

omit [Infinite F] [Infinite U_idx] in
private lemma ne_zero_of_closeCoord_kronPow_ne_zero {m : ℕ} {dims : Fin (d + m) → ℕ}
    {c : (∀ s : Fin (d + m), Fin (dims s)) → K}
    {n_pow : ℕ} (hn : 0 < n_pow)
    {ξ : ∀ j : Fin m, Fin (dims (Fin.natAdd d j) ^ n_pow) → K}
    (hcl : ∃ idx_d, closeCoord (kronPowCoord c n_pow) ξ idx_d ≠ 0) :
    ∃ idx, c idx ≠ 0 := by
  by_contra h0; push Not at h0
  obtain ⟨idx_d, hidx_d⟩ := hcl
  apply hidx_d; dsimp only [closeCoord]
  refine Finset.sum_eq_zero fun idx_m _ => ?_
  rw [kronPowCoord_eq_prod, Finset.prod_eq_zero (Finset.mem_univ (⟨0, hn⟩ : Fin n_pow)) (h0 _), zero_mul]

/-- General-`m` generic-value, `O`-maximum, `F`-supremum, and outer bounds. -/
private lemma star_general_basics {m : ℕ} (dims : Fin (d + m) → ℕ) (deg : ℕ)
    (T : Fin (deg + 1) → ((∀ s : Fin (d + m), Fin (dims s)) → K))
    (S_var : Finset U_idx)
    (hT_ne : ∃ ℓ : Fin (deg + 1), ∃ idx, T ℓ idx ≠ 0)
    (hT_fix : ∀ ℓ idx (π : Equiv.Perm U_idx), (∀ v ∈ S_var, π v = v) → ctx.σ_K π (T ℓ idx) = T ℓ idx) :
    let Teval (c : K) : (∀ s : Fin (d + m), Fin (dims s)) → K :=
      fun idx => ∑ ℓ : Fin (deg + 1), c ^ ℓ.1 * T ℓ idx
    let P (c : K) : ℝ := betaP ctx dims (Teval c)
    (∀ u₁ u₂ : U_idx, u₁ ∉ S_var → u₂ ∉ S_var → P (ctx.varU u₁) = P (ctx.varU u₂)) ∧
    (∀ u : U_idx, u ∉ S_var →
      (∃ idx, Teval (ctx.varU u) idx ≠ 0) ∧
      (∀ c : K, c ∈ (valRingO ctx) → (∃ idx, Teval c idx ≠ 0) → P c ≤ P (ctx.varU u)) ∧
      P (ctx.varU u) =
        sSup { r : ℝ | ∃ a : F,
          (∃ idx, Teval (ctx.ι a) idx ≠ 0) ∧
          r = P (ctx.ι a) }) ∧
    (∀ (u : U_idx) (r_inf : ℚ), u ∉ S_var → 0 < r_inf →
      (∃ idx, Teval (ctx.tPow (-r_inf) * ctx.varU u) idx ≠ 0) ∧
      P (ctx.varU u) ≤ P (ctx.tPow (-r_inf) * ctx.varU u) ∧
      P (ctx.tPow (-r_inf) * ctx.varU u) ≤ P (ctx.varU u) + (deg : ℝ) * (r_inf : ℝ)) := by
  intro Teval P
  have hnonvan_gen : ∀ (c₀ b₀ : K) (u : U_idx), u ∉ S_var → b₀ ≠ 0 →
      (∀ π : Equiv.Perm U_idx, (∀ v ∈ S_var, π v = v) → ctx.σ_K π c₀ = c₀) →
      (∀ π : Equiv.Perm U_idx, (∀ v ∈ S_var, π v = v) → ctx.σ_K π b₀ = b₀) →
      ∃ idx, Teval (c₀ + b₀ * ctx.varU u) idx ≠ 0 := by
    intro c₀ b₀ u hu hb₀ hfc hfb
    obtain ⟨ℓ₀, idx₀, hidx₀⟩ := hT_ne
    exact ⟨idx₀, (fresh_var_poly_ne_zero ctx) hu ⟨ℓ₀, hidx₀⟩ hb₀
      (fun ℓ π hπ => hT_fix ℓ idx₀ π hπ) hfc hfb⟩
  have hconst_gen : ∀ u₁ u₂ : U_idx, u₁ ∉ S_var → u₂ ∉ S_var → P (ctx.varU u₁) = P (ctx.varU u₂) := by
    intro u₁ u₂ hu₁ hu₂
    let π : Equiv.Perm U_idx := Equiv.swap u₁ u₂
    have hπ : ∀ v ∈ S_var, π v = v := fun v hv =>
      Equiv.swap_apply_of_ne_of_ne (fun h => hu₁ (h ▸ hv)) (fun h => hu₂ (h ▸ hv))
    have hmap : (fun idx => ctx.σ_K π (Teval (ctx.varU u₁) idx)) = Teval (ctx.varU u₂) := by
      funext idx; dsimp only [Teval]; rw [map_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [map_mul, map_pow, ctx.σ_varU, Equiv.swap_apply_left, hT_fix ℓ idx π hπ]
    dsimp only [P]
    rw [← hmap, betaP_sigmaK ctx]
  have hOmax_gen : ∀ (u : U_idx) (c : K), u ∉ S_var → c ∈ (valRingO ctx) →
      (∃ idx, Teval c idx ≠ 0) → P c ≤ P (ctx.varU u) := by
    intro u c hu hcO hc_ne
    have hu_ne : ∃ idx, Teval (ctx.varU u) idx ≠ 0 := by
      have := hnonvan_gen 0 1 u hu one_ne_zero (fun _ _ => map_zero _) (fun _ _ => map_one _)
      simpa using this
    dsimp only [P]
    rw [betaP_eq_betaPF ctx hc_ne, betaP_eq_betaPF ctx hu_ne]
    refine csSup_le (betaPFSet_nonempty ctx hc_ne) ?_
    rintro _ ⟨n_pow, hn, ξ₀, hcl_ne, rfl⟩
    obtain ⟨T_cl, hcl_ev, hcl_fix⟩ := (closed_poly_family ctx) T S_var hT_fix n_pow ξ₀
    have hTcl_ne : ∃ r idx_d, T_cl r idx_d ≠ 0 := by
      by_contra h0; push Not at h0
      obtain ⟨idx_d, hidx⟩ := hcl_ne
      rw [← congrFun (hcl_ev c) idx_d] at hidx
      exact hidx (Finset.sum_eq_zero fun r _ => by rw [h0 r idx_d, mul_zero])
    have hbas := star_m0_basics ctx T_cl S_var hTcl_ne hcl_fix
    dsimp only at hbas
    have hle := hbas.2.2.1 u c hu hcO
      (by obtain ⟨idx_d, hidx⟩ := hcl_ne; exact ⟨idx_d, by rwa [congrFun (hcl_ev c) idx_d]⟩)
    rw [hcl_ev c, hcl_ev (ctx.varU u)] at hle
    have hu_cl_ne : ∃ idx_d, closeCoord (kronPowCoord (Teval (ctx.varU u)) n_pow)
        (fun j i => ctx.ι (ξ₀ j i)) idx_d ≠ 0 := by
      have h1 := hbas.2.1 0 1 u hu one_ne_zero (fun _ _ => map_zero _) (fun _ _ => map_one _)
      simp only [one_mul, zero_add] at h1
      obtain ⟨idx_d, hidx⟩ := h1
      exact ⟨idx_d, by rwa [← congrFun (hcl_ev (ctx.varU u)) idx_d]⟩
    have hn_pos : (0 : ℝ) < (n_pow : ℝ) := Nat.cast_pos.mpr hn
    exact le_trans (div_le_div_of_nonneg_right hle (le_of_lt hn_pos))
      (le_betaPF_of_F_closure ctx hu_ne hn ξ₀ hu_cl_ne)
  have hFsup_gen : ∀ u : U_idx, u ∉ S_var →
      P (ctx.varU u) =
        sSup { r : ℝ | ∃ a : F,
          (∃ idx, Teval (ctx.ι a) idx ≠ 0) ∧
          r = P (ctx.ι a) } := by
    intro u hu
    have hu_ne : ∃ idx, Teval (ctx.varU u) idx ≠ 0 := by
      have := hnonvan_gen 0 1 u hu one_ne_zero (fun _ _ => map_zero _) (fun _ _ => map_one _)
      simpa using this
    let SF := { r : ℝ | ∃ a : F,
      (∃ idx, Teval (ctx.ι a) idx ≠ 0) ∧
      r = P (ctx.ι a) }
    have hSF_ne : SF.Nonempty := by
      obtain ⟨ℓ₀, idx₀, hidx₀⟩ := hT_ne
      let p₀ : Polynomial (K) :=
        ∑ ℓ : Fin (deg + 1), Polynomial.C (T ℓ idx₀) * Polynomial.X ^ ℓ.1
      have hp₀_ne : p₀ ≠ 0 := by
        intro h0
        have hc0 : p₀.coeff ℓ₀.1 = T ℓ₀ idx₀ := by
          dsimp only [p₀]; rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single ℓ₀]
          · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
          · intro r _ hr; rw [Polynomial.coeff_C_mul_X_pow, if_neg (fun h => hr (Fin.ext h.symm))]
          · intro h; exact absurd (Finset.mem_univ _) h
        apply hidx₀; rw [← hc0, h0, Polynomial.coeff_zero]
      obtain ⟨a, ha⟩ := (exists_F_eval_ne_zero ctx) hp₀_ne
      have hev : p₀.eval (ctx.ι a) = Teval (ctx.ι a) idx₀ := by
        dsimp only [p₀, Teval]; rw [Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun ℓ _ => by
          rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
      exact ⟨_, a, ⟨idx₀, by rwa [← hev]⟩, rfl⟩
    have hSF_bdd : BddAbove SF := ⟨P (ctx.varU u),
      fun _ ⟨a, ha_ne, hr⟩ => hr ▸ hOmax_gen u _ hu ((valRingO_ι ctx) a) ha_ne⟩
    apply le_antisymm
    · dsimp only [P]
      rw [betaP_eq_betaPF ctx hu_ne]
      refine csSup_le (betaPFSet_nonempty ctx hu_ne) ?_
      rintro _ ⟨n_pow, hn, ξ₀, hcl_ne, rfl⟩
      obtain ⟨T_cl, hcl_ev, hcl_fix⟩ := (closed_poly_family ctx) T S_var hT_fix n_pow ξ₀
      have hTcl_ne : ∃ r idx_d, T_cl r idx_d ≠ 0 := by
        by_contra h0; push Not at h0
        obtain ⟨idx_d, hidx⟩ := hcl_ne
        rw [← congrFun (hcl_ev (ctx.varU u)) idx_d] at hidx
        exact hidx (Finset.sum_eq_zero fun r _ => by rw [h0 r idx_d, mul_zero])
      have hbas := star_m0_basics ctx T_cl S_var hTcl_ne hcl_fix
      dsimp only at hbas
      have hFsup_cl := hbas.2.2.2.1 u hu
      rw [hcl_ev (ctx.varU u)] at hFsup_cl
      have hcl_SF_ne : { r : ℝ | ∃ a : F,
          (∃ idx, (∑ ℓ : Fin (n_pow * deg + 1), ctx.ι a ^ ℓ.1 * T_cl ℓ idx) ≠ 0) ∧
          r = ctx.p (fun i => dims (Fin.castAdd m i) ^ n_pow)
                (fun idx => ∑ ℓ : Fin (n_pow * deg + 1), ctx.ι a ^ ℓ.1 * T_cl ℓ idx) }.Nonempty := by
        obtain ⟨r₀, idx₀, hidx₀⟩ := hTcl_ne
        let q₀ : Polynomial (K) :=
          ∑ r : Fin (n_pow * deg + 1), Polynomial.C (T_cl r idx₀) * Polynomial.X ^ r.1
        have hq₀_ne : q₀ ≠ 0 := by
          intro h0
          have hc0 : q₀.coeff r₀.1 = T_cl r₀ idx₀ := by
            dsimp only [q₀]; rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single r₀]
            · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
            · intro r _ hr; rw [Polynomial.coeff_C_mul_X_pow, if_neg (fun h => hr (Fin.ext h.symm))]
            · intro h; exact absurd (Finset.mem_univ _) h
          apply hidx₀; rw [← hc0, h0, Polynomial.coeff_zero]
        obtain ⟨a, ha⟩ := (exists_F_eval_ne_zero ctx) hq₀_ne
        have hev : q₀.eval (ctx.ι a) =
            ∑ ℓ : Fin (n_pow * deg + 1), ctx.ι a ^ ℓ.1 * T_cl ℓ idx₀ := by
          dsimp only [q₀]; rw [Polynomial.eval_finsetSum]
          refine Finset.sum_congr rfl fun ℓ _ => by
            rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
        exact ⟨_, a, ⟨idx₀, by rwa [← hev]⟩, rfl⟩
      have hn_pos : (0 : ℝ) < (n_pow : ℝ) := Nat.cast_pos.mpr hn
      rw [hFsup_cl, div_le_iff₀ hn_pos]
      refine csSup_le hcl_SF_ne ?_
      rintro _ ⟨a, ha_cl_ne, rfl⟩
      rw [hcl_ev (ctx.ι a)]
      have ha_cl_ne' : ∃ idx_d, closeCoord (kronPowCoord (Teval (ctx.ι a)) n_pow)
          (fun j i => ctx.ι (ξ₀ j i)) idx_d ≠ 0 := by
        obtain ⟨idx_d, hidx⟩ := ha_cl_ne
        exact ⟨idx_d, by rwa [← congrFun (hcl_ev (ctx.ι a)) idx_d]⟩
      have ha_T_ne : ∃ idx, Teval (ctx.ι a) idx ≠ 0 :=
        ne_zero_of_closeCoord_kronPow_ne_zero hn ha_cl_ne'
      have hle_P : ctx.p (fun i => dims (Fin.castAdd m i) ^ n_pow)
            (closeCoord (kronPowCoord (Teval (ctx.ι a)) n_pow)
              (fun j i => ctx.ι (ξ₀ j i))) / (n_pow : ℝ) ≤
          P (ctx.ι a) := by
        dsimp only [P]; rw [betaP_eq_betaPF ctx ha_T_ne]
        exact le_betaPF_of_F_closure ctx ha_T_ne hn ξ₀ ha_cl_ne'
      have hle_sup : P (ctx.ι a) ≤ sSup SF :=
        le_csSup hSF_bdd ⟨a, ha_T_ne, rfl⟩
      exact (div_le_iff₀ hn_pos).mp (le_trans hle_P hle_sup)
    · exact csSup_le hSF_ne (fun _ ⟨a, ha_ne, hr⟩ => hr ▸ hOmax_gen u _ hu ((valRingO_ι ctx) a) ha_ne)
  have houter_gen : ∀ (u : U_idx) (r_inf : ℚ), u ∉ S_var → 0 < r_inf →
      (∃ idx, Teval (ctx.tPow (-r_inf) * ctx.varU u) idx ≠ 0) ∧
      P (ctx.varU u) ≤ P (ctx.tPow (-r_inf) * ctx.varU u) ∧
      P (ctx.tPow (-r_inf) * ctx.varU u) ≤ P (ctx.varU u) + (deg : ℝ) * (r_inf : ℝ) := by
    intro u r_inf hu hr_inf
    have hu_ne : ∃ idx, Teval (ctx.varU u) idx ≠ 0 := by
      have := hnonvan_gen 0 1 u hu one_ne_zero (fun _ _ => map_zero _) (fun _ _ => map_one _)
      simpa using this
    have hinf_ne : ∃ idx, Teval (ctx.tPow (-r_inf) * ctx.varU u) idx ≠ 0 := by
      have := hnonvan_gen 0 (ctx.tPow (-r_inf)) u hu ((tPow_ne_zero ctx) _) (fun _ _ => map_zero _)
        (fun π _ => ctx.σ_tPow π _)
      simpa using this
    refine ⟨hinf_ne, ?_, ?_⟩
    · dsimp only [P]
      rw [betaP_eq_betaPF ctx hu_ne, betaP_eq_betaPF ctx hinf_ne]
      refine csSup_le (betaPFSet_nonempty ctx hu_ne) ?_
      rintro _ ⟨n_pow, hn, ξ₀, hcl_ne, rfl⟩
      obtain ⟨T_cl, hcl_ev, hcl_fix⟩ := (closed_poly_family ctx) T S_var hT_fix n_pow ξ₀
      have hTcl_ne : ∃ r idx_d, T_cl r idx_d ≠ 0 := by
        by_contra h0; push Not at h0
        obtain ⟨idx_d, hidx⟩ := hcl_ne
        rw [← congrFun (hcl_ev (ctx.varU u)) idx_d] at hidx
        exact hidx (Finset.sum_eq_zero fun r _ => by rw [h0 r idx_d, mul_zero])
      have hbas := star_m0_basics ctx T_cl S_var hTcl_ne hcl_fix
      dsimp only at hbas
      have hle := (hbas.2.2.2.2 u r_inf hu hr_inf).1
      rw [hcl_ev (ctx.varU u), hcl_ev (ctx.tPow (-r_inf) * ctx.varU u)] at hle
      have hinf_cl_ne : ∃ idx_d, closeCoord (kronPowCoord (Teval (ctx.tPow (-r_inf) * ctx.varU u)) n_pow)
          (fun j i => ctx.ι (ξ₀ j i)) idx_d ≠ 0 := by
        have h1 := hbas.2.1 0 (ctx.tPow (-r_inf)) u hu ((tPow_ne_zero ctx) _) (fun _ _ => map_zero _)
          (fun π _ => ctx.σ_tPow π _)
        simp only [zero_add] at h1
        obtain ⟨idx_d, hidx⟩ := h1
        exact ⟨idx_d, by rwa [← congrFun (hcl_ev (ctx.tPow (-r_inf) * ctx.varU u)) idx_d]⟩
      have hn_pos : (0 : ℝ) < (n_pow : ℝ) := Nat.cast_pos.mpr hn
      exact le_trans (div_le_div_of_nonneg_right hle (le_of_lt hn_pos))
        (le_betaPF_of_F_closure ctx hinf_ne hn ξ₀ hinf_cl_ne)
    · dsimp only [P]
      rw [betaP_eq_betaPF ctx hu_ne, betaP_eq_betaPF ctx hinf_ne]
      refine csSup_le (betaPFSet_nonempty ctx hinf_ne) ?_
      rintro _ ⟨n_pow, hn, ξ₀, hcl_ne, rfl⟩
      obtain ⟨T_cl, hcl_ev, hcl_fix⟩ := (closed_poly_family ctx) T S_var hT_fix n_pow ξ₀
      have hTcl_ne : ∃ r idx_d, T_cl r idx_d ≠ 0 := by
        by_contra h0; push Not at h0
        obtain ⟨idx_d, hidx⟩ := hcl_ne
        rw [← congrFun (hcl_ev (ctx.tPow (-r_inf) * ctx.varU u)) idx_d] at hidx
        exact hidx (Finset.sum_eq_zero fun r _ => by rw [h0 r idx_d, mul_zero])
      have hbas := star_m0_basics ctx T_cl S_var hTcl_ne hcl_fix
      dsimp only at hbas
      have hle := (hbas.2.2.2.2 u r_inf hu hr_inf).2
      rw [hcl_ev (ctx.varU u), hcl_ev (ctx.tPow (-r_inf) * ctx.varU u)] at hle
      have hu_cl_ne : ∃ idx_d, closeCoord (kronPowCoord (Teval (ctx.varU u)) n_pow)
          (fun j i => ctx.ι (ξ₀ j i)) idx_d ≠ 0 := by
        have h1 := hbas.2.1 0 1 u hu one_ne_zero (fun _ _ => map_zero _) (fun _ _ => map_one _)
        simp only [one_mul, zero_add] at h1
        obtain ⟨idx_d, hidx⟩ := h1
        exact ⟨idx_d, by rwa [← congrFun (hcl_ev (ctx.varU u)) idx_d]⟩
      have hn_pos : (0 : ℝ) < (n_pow : ℝ) := Nat.cast_pos.mpr hn
      have hn_ne : (n_pow : ℝ) ≠ 0 := ne_of_gt hn_pos
      have hdiv := div_le_div_of_nonneg_right hle (le_of_lt hn_pos)
      have hR : (ctx.p (fun i => dims (Fin.castAdd m i) ^ n_pow)
            (closeCoord (kronPowCoord (Teval (ctx.varU u)) n_pow)
              (fun j i => ctx.ι (ξ₀ j i))) +
          ((n_pow * deg : ℕ) : ℝ) * (r_inf : ℝ)) / (n_pow : ℝ) =
          ctx.p (fun i => dims (Fin.castAdd m i) ^ n_pow)
            (closeCoord (kronPowCoord (Teval (ctx.varU u)) n_pow)
              (fun j i => ctx.ι (ξ₀ j i))) / (n_pow : ℝ) +
          (deg : ℝ) * (r_inf : ℝ) := by
        push_cast; field_simp [hn_ne]
      rw [hR] at hdiv
      linarith [le_betaPF_of_F_closure ctx hu_ne hn ξ₀ hu_cl_ne]
  refine ⟨hconst_gen, fun u hu => ⟨?_, fun c => hOmax_gen u c hu, hFsup_gen u hu⟩, houter_gen⟩
  have := hnonvan_gen 0 1 u hu one_ne_zero (fun _ _ => map_zero _) (fun _ _ => map_one _)
  simpa using this

/-- **General-`m` star inequality and generic-value formulas** (item (6) of `laurent_lift_and_star`). -/
private lemma star_ineq_general {m : ℕ} (dims : Fin (d + m) → ℕ) (deg : ℕ)
    (T : Fin (deg + 1) → ((∀ s : Fin (d + m), Fin (dims s)) → K))
    (S_var : Finset U_idx)
    (hT_ne : ∃ ℓ : Fin (deg + 1), ∃ idx, T ℓ idx ≠ 0)
    (hT_fix : ∀ ℓ idx (π : Equiv.Perm U_idx), (∀ v ∈ S_var, π v = v) → ctx.σ_K π (T ℓ idx) = T ℓ idx) :
    let Teval (c : K) : (∀ s : Fin (d + m), Fin (dims s)) → K :=
      fun idx => ∑ ℓ : Fin (deg + 1), c ^ ℓ.1 * T ℓ idx
    let P (c : K) : ℝ := betaP ctx dims (Teval c)
    (∀ u₁ u₂ : U_idx, u₁ ∉ S_var → u₂ ∉ S_var → P (ctx.varU u₁) = P (ctx.varU u₂)) ∧
    (∀ u : U_idx, u ∉ S_var →
      (∃ idx, Teval (ctx.varU u) idx ≠ 0) ∧
      (∀ c : K, c ∈ (valRingO ctx) → (∃ idx, Teval c idx ≠ 0) → P c ≤ P (ctx.varU u)) ∧
      P (ctx.varU u) =
        sSup { r : ℝ | ∃ a : F,
          (∃ idx, Teval (ctx.ι a) idx ≠ 0) ∧
          r = P (ctx.ι a) }) ∧
    (∀ (u : U_idx) (r_inf : ℚ), u ∉ S_var → 0 < r_inf →
      (∃ idx, Teval (ctx.tPow (-r_inf) * ctx.varU u) idx ≠ 0) ∧
      P (ctx.varU u) ≤ P (ctx.tPow (-r_inf) * ctx.varU u) ∧
      P (ctx.tPow (-r_inf) * ctx.varU u) ≤ P (ctx.varU u) + (deg : ℝ) * (r_inf : ℝ)) ∧
    (∀ (k : ℕ) (c : Fin k → K) (r : Fin k → ℚ) (r_inf : ℚ) (u : U_idx),
      u ∉ S_var →
      (∀ j : Fin k, c j ∈ (valRingO ctx)) →
      (∀ j : Fin k, ∀ π : Equiv.Perm U_idx, (∀ v ∈ S_var, π v = v) → ctx.σ_K π (c j) = c j) →
      (∀ i j : Fin k, i ≠ j → ctx.ν (c i - c j) = 0) →
      (∀ j : Fin k, 0 < r j) →
      0 < r_inf →
      (∀ j : Fin k, ∃ idx, Teval (c j + ctx.tPow (r j) * ctx.varU u) idx ≠ 0) ∧
      ∑ j : Fin k, (P (ctx.varU u) - P (c j + ctx.tPow (r j) * ctx.varU u)) / (r j : ℝ) ≤
        (P (ctx.tPow (-r_inf) * ctx.varU u) - P (ctx.varU u)) / (r_inf : ℝ) ∧
      (P (ctx.tPow (-r_inf) * ctx.varU u) - P (ctx.varU u)) / (r_inf : ℝ) ≤ (deg : ℝ)) := by
  intro Teval P
  have hgen := star_general_basics ctx dims deg T S_var hT_ne hT_fix
  refine ⟨hgen.1, hgen.2.1, hgen.2.2, ?_⟩
  · intro k c r r_inf u hu hcO hcFix hcSep hr hr_inf
    have hu_ne : ∃ idx, Teval (ctx.varU u) idx ≠ 0 := (hgen.2.1 u hu).1
    have hj_ne : ∀ j : Fin k, ∃ idx, Teval (c j + ctx.tPow (r j) * ctx.varU u) idx ≠ 0 := fun j => by
      obtain ⟨ℓ₀, idx₀, hidx₀⟩ := hT_ne
      exact ⟨idx₀, (fresh_var_poly_ne_zero ctx) hu ⟨ℓ₀, hidx₀⟩ ((tPow_ne_zero ctx) _)
        (fun ℓ π hπ => hT_fix ℓ idx₀ π hπ) (hcFix j) (fun π _ => ctx.σ_tPow π _)⟩
    have houter_u := hgen.2.2 u r_inf hu hr_inf
    have hinf_ne : ∃ idx, Teval (ctx.tPow (-r_inf) * ctx.varU u) idx ≠ 0 := houter_u.1
    have hr_inf_pos : (0 : ℝ) < (r_inf : ℝ) := Rat.cast_pos.mpr hr_inf
    have hr_pos : ∀ j : Fin k, (0 : ℝ) < (r j : ℝ) := fun j => Rat.cast_pos.mpr (hr j)
    refine ⟨hj_ne, ?_, ?_⟩
    · by_contra hgt
      push Not at hgt
      let diff : ℝ :=
        (∑ j : Fin k, (P (ctx.varU u) - P (c j + ctx.tPow (r j) * ctx.varU u)) / (r j : ℝ)) -
          (P (ctx.tPow (-r_inf) * ctx.varU u) - P (ctx.varU u)) / (r_inf : ℝ)
      have hdiff_pos : 0 < diff := sub_pos.mpr hgt
      let W : ℝ := 1 / (r_inf : ℝ) + ∑ j : Fin k, 1 / (r j : ℝ)
      have hW_pos : 0 < W := by
        have hsum_nn : 0 ≤ ∑ j : Fin k, 1 / (r j : ℝ) :=
          Finset.sum_nonneg fun j _ => div_nonneg zero_le_one (le_of_lt (hr_pos j))
        have h1 : 0 < 1 / (r_inf : ℝ) := div_pos zero_lt_one hr_inf_pos
        dsimp only [W]; linarith
      let ε : ℝ := diff / (2 * W)
      have hε_pos : 0 < ε := by positivity
      have hP_eq : P (ctx.varU u) = betaPF ctx dims (Teval (ctx.varU u)) := betaP_eq_betaPF ctx hu_ne
      have hlt_sup : P (ctx.varU u) - ε < betaPF ctx dims (Teval (ctx.varU u)) := by linarith only [hP_eq, hε_pos]
      obtain ⟨_, ⟨n_pow, hn, ξ₀, hcl_ne, rfl⟩, happrox⟩ :=
        exists_lt_of_lt_csSup (betaPFSet_nonempty ctx hu_ne) hlt_sup
      obtain ⟨T_cl, hcl_ev, hcl_fix⟩ := (closed_poly_family ctx) T S_var hT_fix n_pow ξ₀
      have hTcl_ne : ∃ r₀ idx_d, T_cl r₀ idx_d ≠ 0 := by
        by_contra h0; push Not at h0
        obtain ⟨idx_d, hidx⟩ := hcl_ne
        rw [← congrFun (hcl_ev (ctx.varU u)) idx_d] at hidx
        exact hidx (Finset.sum_eq_zero fun r₀ _ => by rw [h0 r₀ idx_d, mul_zero])
      have hbas_cl := star_m0_basics ctx T_cl S_var hTcl_ne hcl_fix
      dsimp only at hbas_cl
      have hstar_cl := star_ineq_m0 ctx T_cl S_var hTcl_ne hcl_fix k c r r_inf u hu hcO hcFix hcSep hr hr_inf
      dsimp only at hstar_cl
      have hn_pos : (0 : ℝ) < (n_pow : ℝ) := Nat.cast_pos.mpr hn
      let P_star' := ctx.p (fun i => dims (Fin.castAdd m i) ^ n_pow)
        (closeCoord (kronPowCoord (Teval (ctx.varU u)) n_pow)
          (fun j i => ctx.ι (ξ₀ j i))) / (n_pow : ℝ)
      let P_j' : Fin k → ℝ := fun j => ctx.p (fun i => dims (Fin.castAdd m i) ^ n_pow)
        (closeCoord (kronPowCoord (Teval (c j + ctx.tPow (r j) * ctx.varU u)) n_pow)
          (fun j' i => ctx.ι (ξ₀ j' i))) / (n_pow : ℝ)
      let P_inf' := ctx.p (fun i => dims (Fin.castAdd m i) ^ n_pow)
        (closeCoord (kronPowCoord (Teval (ctx.tPow (-r_inf) * ctx.varU u)) n_pow)
          (fun j i => ctx.ι (ξ₀ j i))) / (n_pow : ℝ)
      have happrox' : P (ctx.varU u) - ε < P_star' := happrox
      have hstar_div : ∑ j : Fin k, (P_star' - P_j' j) / (r j : ℝ) ≤ (P_inf' - P_star') / (r_inf : ℝ) := by
        have hdiv := div_le_div_of_nonneg_right hstar_cl (le_of_lt hn_pos)
        have hsum_div : (∑ j : Fin k,
            (ctx.p _ (fun idx => ∑ ℓ : Fin (n_pow * deg + 1), (ctx.varU u) ^ ℓ.1 * T_cl ℓ idx) -
             ctx.p _ (fun idx => ∑ ℓ : Fin (n_pow * deg + 1), (c j + ctx.tPow (r j) * ctx.varU u) ^ ℓ.1 * T_cl ℓ idx)) /
              (r j : ℝ)) / (n_pow : ℝ) =
            ∑ j : Fin k, ((ctx.p _ (fun idx => ∑ ℓ : Fin (n_pow * deg + 1), (ctx.varU u) ^ ℓ.1 * T_cl ℓ idx) -
             ctx.p _ (fun idx => ∑ ℓ : Fin (n_pow * deg + 1), (c j + ctx.tPow (r j) * ctx.varU u) ^ ℓ.1 * T_cl ℓ idx)) /
              (r j : ℝ)) / (n_pow : ℝ) := by
          rw [div_eq_mul_inv, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => (div_eq_mul_inv _ _).symm
        rw [hsum_div] at hdiv
        have hL : ∑ j : Fin k, ((ctx.p _ (fun idx => ∑ ℓ : Fin (n_pow * deg + 1), (ctx.varU u) ^ ℓ.1 * T_cl ℓ idx) -
            ctx.p _ (fun idx => ∑ ℓ : Fin (n_pow * deg + 1), (c j + ctx.tPow (r j) * ctx.varU u) ^ ℓ.1 * T_cl ℓ idx)) /
              (r j : ℝ)) / (n_pow : ℝ) = ∑ j : Fin k, (P_star' - P_j' j) / (r j : ℝ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hcl_ev (ctx.varU u), hcl_ev (c j + ctx.tPow (r j) * ctx.varU u)]
          dsimp only [P_star', P_j', Teval]
          have hrne : (r j : ℝ) ≠ 0 := ne_of_gt (hr_pos j)
          have hnne : (n_pow : ℝ) ≠ 0 := ne_of_gt hn_pos
          field_simp [hrne, hnne]
        have hR : ((ctx.p _ (fun idx => ∑ ℓ : Fin (n_pow * deg + 1), (ctx.tPow (-r_inf) * ctx.varU u) ^ ℓ.1 * T_cl ℓ idx) -
            ctx.p _ (fun idx => ∑ ℓ : Fin (n_pow * deg + 1), (ctx.varU u) ^ ℓ.1 * T_cl ℓ idx)) /
              (r_inf : ℝ)) / (n_pow : ℝ) = (P_inf' - P_star') / (r_inf : ℝ) := by
          rw [hcl_ev (ctx.varU u), hcl_ev (ctx.tPow (-r_inf) * ctx.varU u)]
          dsimp only [P_star', P_inf', Teval]
          have hrne : (r_inf : ℝ) ≠ 0 := ne_of_gt hr_inf_pos
          have hnne : (n_pow : ℝ) ≠ 0 := ne_of_gt hn_pos
          field_simp [hrne, hnne]
        linarith only [hdiv, hL, hR]
      have hPj_le : ∀ j : Fin k, P_j' j ≤ P (c j + ctx.tPow (r j) * ctx.varU u) := fun j => by
        dsimp only [P, P_j']
        rw [betaP_eq_betaPF ctx (hj_ne j)]
        have hj_cl_ne : ∃ idx_d, closeCoord (kronPowCoord (Teval (c j + ctx.tPow (r j) * ctx.varU u)) n_pow)
            (fun j' i => ctx.ι (ξ₀ j' i)) idx_d ≠ 0 := by
          obtain ⟨idx_d, hidx⟩ := hbas_cl.2.1 (c j) (ctx.tPow (r j)) u hu ((tPow_ne_zero ctx) _) (hcFix j)
            (fun π _ => ctx.σ_tPow π _)
          exact ⟨idx_d, by rwa [← congrFun (hcl_ev (c j + ctx.tPow (r j) * ctx.varU u)) idx_d]⟩
        exact le_betaPF_of_F_closure ctx (hj_ne j) hn ξ₀ hj_cl_ne
      have hPinf_le : P_inf' ≤ P (ctx.tPow (-r_inf) * ctx.varU u) := by
        dsimp only [P, P_inf']
        rw [betaP_eq_betaPF ctx hinf_ne]
        have hinf_cl_ne : ∃ idx_d, closeCoord (kronPowCoord (Teval (ctx.tPow (-r_inf) * ctx.varU u)) n_pow)
            (fun j i => ctx.ι (ξ₀ j i)) idx_d ≠ 0 := by
          have h1 := hbas_cl.2.1 0 (ctx.tPow (-r_inf)) u hu ((tPow_ne_zero ctx) _) (fun _ _ => map_zero _)
            (fun π _ => ctx.σ_tPow π _)
          simp only [zero_add] at h1
          obtain ⟨idx_d, hidx⟩ := h1
          exact ⟨idx_d, by rwa [← congrFun (hcl_ev (ctx.tPow (-r_inf) * ctx.varU u)) idx_d]⟩
        exact le_betaPF_of_F_closure ctx hinf_ne hn ξ₀ hinf_cl_ne
      have hL_le : ∑ j : Fin k, (P (ctx.varU u) - ε - P (c j + ctx.tPow (r j) * ctx.varU u)) / (r j : ℝ) ≤
          ∑ j : Fin k, (P_star' - P_j' j) / (r j : ℝ) := by
        refine Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right ?_ (le_of_lt (hr_pos j))
        linarith only [happrox', hPj_le j]
      have hR_le : (P_inf' - P_star') / (r_inf : ℝ) ≤
          (P (ctx.tPow (-r_inf) * ctx.varU u) - (P (ctx.varU u) - ε)) / (r_inf : ℝ) :=
        div_le_div_of_nonneg_right (by linarith only [happrox', hPinf_le]) (le_of_lt hr_inf_pos)
      have hL_split : ∑ j : Fin k, (P (ctx.varU u) - ε - P (c j + ctx.tPow (r j) * ctx.varU u)) / (r j : ℝ) =
          (∑ j : Fin k, (P (ctx.varU u) - P (c j + ctx.tPow (r j) * ctx.varU u)) / (r j : ℝ)) -
            ε * ∑ j : Fin k, 1 / (r j : ℝ) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hR_split : (P (ctx.tPow (-r_inf) * ctx.varU u) - (P (ctx.varU u) - ε)) / (r_inf : ℝ) =
          (P (ctx.tPow (-r_inf) * ctx.varU u) - P (ctx.varU u)) / (r_inf : ℝ) + ε * (1 / (r_inf : ℝ)) := by
        ring
      have hεW : ε * W = diff / 2 := by
        dsimp only [ε]; have hW_ne : W ≠ 0 := ne_of_gt hW_pos; field_simp [hW_ne]
      have hcomb : diff ≤ ε * W := by
        dsimp only [diff, W]; linarith only [hL_le, hstar_div, hR_le, hL_split, hR_split]
      linarith only [hcomb, hεW, hdiff_pos]
    · rw [div_le_iff₀ hr_inf_pos]
      linarith only [houter_u.2.2]

end StarInequalityGeneral


end SimpleOmega94.ValuedPriceStar

section FinalSolution

open SimpleOmega94 SimpleOmega94.ValuedPriceStar

theorem solution :
    ∀ (F : Type) [Field F] [Infinite F]
      (U_idx : Type) [Infinite U_idx]
      (K : Type) [Field K]
      (ι : F →+* K)
      (tPow : ℚ → K)
      (varU : U_idx → K)
      {d : ℕ} (_ : 1 < d)
      (D : ℝ) (_ : 0 < D)
      (ν : K → WithTop ℚ)
      (σ_K : Equiv.Perm U_idx → (K ≃+* K))
      (p : ∀ (n : Fin d → ℕ), ((∀ s : Fin d, Fin (n s)) → K) → ℝ),
      let kronCoord {A : Type} [CommSemiring A] {k : ℕ} {n₁ n₂ : Fin k → ℕ}
          (c₁ : (∀ s, Fin (n₁ s)) → A) (c₂ : (∀ s, Fin (n₂ s)) → A) :
          (∀ s, Fin (n₁ s * n₂ s)) → A :=
        fun idx =>
          c₁ (fun s => (finProdFinEquiv.symm (idx s)).1) *
          c₂ (fun s => (finProdFinEquiv.symm (idx s)).2)
      let kronPowCoord {A : Type} [CommSemiring A] {k : ℕ} {dims : Fin k → ℕ}
          (c : (∀ s, Fin (dims s)) → A) : ∀ m : ℕ, (∀ s, Fin (dims s ^ m)) → A :=
        Nat.rec (motive := fun m => (∀ s, Fin (dims s ^ m)) → A)
          (fun _ => 1) (fun _ ih => kronCoord ih c)
      let addCoord {n₁ n₂ : Fin d → ℕ}
          (c₁ : (∀ s, Fin (n₁ s)) → K) (c₂ : (∀ s, Fin (n₂ s)) → K) :
          (∀ s, Fin (n₁ s + n₂ s)) → K :=
        fun idx =>
          if h1 : ∀ s, (idx s).1 < n₁ s then
            c₁ (fun s => ⟨(idx s).1, h1 s⟩)
          else if h2 : ∀ s, n₁ s ≤ (idx s).1 then
            c₂ (fun s => ⟨(idx s).1 - n₁ s, by have := (idx s).2; have := h2 s; omega⟩)
          else 0
      let diagCoord (q : ℕ) : (∀ _ : Fin d, Fin q) → K :=
        fun idx => if ∀ s t : Fin d, idx s = idx t then 1 else 0
      let closeCoord {m : ℕ} {dims : Fin (d + m) → ℕ}
          (c : (∀ s : Fin (d + m), Fin (dims s)) → K)
          (ξ : ∀ r : Fin m, Fin (dims (Fin.natAdd d r)) → K) :
          (∀ i : Fin d, Fin (dims (Fin.castAdd m i))) → K :=
        fun idx_d =>
          ∑ idx_m : (∀ r : Fin m, Fin (dims (Fin.natAdd d r))),
            c (Fin.addCases (motive := fun s => Fin (dims s)) idx_d idx_m) *
            ∏ r : Fin m, ξ r (idx_m r)
      let O : Set K := { x : K | (0 : WithTop ℚ) ≤ ν x }
      let betaP {m : ℕ} (dims : Fin (d + m) → ℕ)
          (c : (∀ s : Fin (d + m), Fin (dims s)) → K) : ℝ :=
        sSup { r : ℝ | ∃ (n_pow : ℕ) (_ : 0 < n_pow)
          (ξ : ∀ j : Fin m, Fin (dims (Fin.natAdd d j) ^ n_pow) → K),
          (∀ j i, ξ j i ∈ O) ∧
          (∃ idx_d, closeCoord (kronPowCoord c n_pow) ξ idx_d ≠ 0) ∧
          r = p (fun i => dims (Fin.castAdd m i) ^ n_pow)
                (closeCoord (kronPowCoord c n_pow) ξ) / (n_pow : ℝ) }
      let betaPF {m : ℕ} (dims : Fin (d + m) → ℕ)
          (c : (∀ s : Fin (d + m), Fin (dims s)) → K) : ℝ :=
        sSup { r : ℝ | ∃ (n_pow : ℕ) (_ : 0 < n_pow)
          (ξ₀ : ∀ j : Fin m, Fin (dims (Fin.natAdd d j) ^ n_pow) → F),
          let ξ := fun j i => ι (ξ₀ j i)
          (∃ idx_d, closeCoord (kronPowCoord c n_pow) ξ idx_d ≠ 0) ∧
          r = p (fun i => dims (Fin.castAdd m i) ^ n_pow)
                (closeCoord (kronPowCoord c n_pow) ξ) / (n_pow : ℝ) }
      (ν 0 = ⊤ ∧
        (∀ x : K, ν x = ⊤ ↔ x = 0) ∧
        (∀ x y : K, ν (x * y) = ν x + ν y) ∧
        (∀ x y : K, min (ν x) (ν y) ≤ ν (x + y)) ∧
        (∀ x : K, ν (-x) = ν x) ∧
        (∀ q : ℚ, ν (tPow q) = ↑q) ∧
        (tPow 0 = 1) ∧
        (∀ q₁ q₂ : ℚ, tPow q₁ * tPow q₂ = tPow (q₁ + q₂)) ∧
        (∀ a : F, a ≠ 0 → ν (ι a) = 0) ∧
        (∀ u : U_idx, ν (varU u) = 0) ∧
        (∀ u₁ u₂ : U_idx, u₁ ≠ u₂ → ν (varU u₁ - varU u₂) = 0)) →
      ((∀ π : Equiv.Perm U_idx, ∀ a : F, σ_K π (ι a) = ι a) ∧
        (∀ π : Equiv.Perm U_idx, ∀ q : ℚ, σ_K π (tPow q) = tPow q) ∧
        (∀ π : Equiv.Perm U_idx, ∀ u : U_idx, σ_K π (varU u) = varU (π u)) ∧
        (∀ π : Equiv.Perm U_idx, ∀ x : K, ν (σ_K π x) = ν x) ∧
        (σ_K 1 = RingEquiv.refl K) ∧
        (∀ π₁ π₂ : Equiv.Perm U_idx, ∀ x : K, σ_K (π₁ * π₂) x = σ_K π₁ (σ_K π₂ x)) ∧
        (∀ π : Equiv.Perm U_idx, ∀ (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → K),
          p n (fun idx => σ_K π (c idx)) = p n c)) →
      ((∀ (n₁ n₂ : Fin d → ℕ) (c₁ : (∀ s, Fin (n₁ s)) → K) (c₂ : (∀ s, Fin (n₂ s)) → K),
          (∃ idx, c₁ idx ≠ 0) →
          (∃ M : ∀ s : Fin d, Fin (n₁ s) → Fin (n₂ s) → K,
            (∀ s i j, M s i j ∈ O) ∧
            ∀ idx₁, c₁ idx₁ = ∑ idx₂, c₂ idx₂ * ∏ s, M s (idx₁ s) (idx₂ s)) →
          p n₁ c₁ ≤ p n₂ c₂) ∧
        (∀ (n₁ n₂ : Fin d → ℕ) (c₁ : (∀ s, Fin (n₁ s)) → K) (c₂ : (∀ s, Fin (n₂ s)) → K),
          (∃ idx, c₁ idx ≠ 0) → (∃ idx, c₂ idx ≠ 0) →
          p (fun s => n₁ s * n₂ s) (kronCoord c₁ c₂) = p n₁ c₁ + p n₂ c₂) ∧
        (∀ (n₁ n₂ : Fin d → ℕ) (c₁ : (∀ s, Fin (n₁ s)) → K) (c₂ : (∀ s, Fin (n₂ s)) → K),
          (∃ idx, c₁ idx ≠ 0) → (∃ idx, c₂ idx ≠ 0) →
          p (fun s => n₁ s + n₂ s) (addCoord c₁ c₂) =
            D * Real.log (Real.exp (p n₁ c₁ / D) + Real.exp (p n₂ c₂ / D))) ∧
        (∀ q : ℕ, 0 < q → p (fun _ => q) (diagCoord q) = D * Real.log (q : ℝ)) ∧
        (∀ (a : K) (q : ℚ), ν a = ↑q →
          ∀ (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → K), (∃ idx, c idx ≠ 0) →
          p n (fun idx => a * c idx) = p n c - (q : ℝ))) →
      (∀ (m : ℕ) (dims : Fin (d + m) → ℕ) (c : (∀ s : Fin (d + m), Fin (dims s)) → K),
        (∃ idx, c idx ≠ 0) →
        betaP dims c = betaPF dims c ∧
        (∀ (n_pow : ℕ), 0 < n_pow →
          ∀ (ξ : ∀ j : Fin m, Fin (dims (Fin.natAdd d j) ^ n_pow) → K),
          (∀ j i, ξ j i ∈ O) →
          (∃ idx_d, closeCoord (kronPowCoord c n_pow) ξ idx_d ≠ 0) →
          p (fun i => dims (Fin.castAdd m i) ^ n_pow)
            (closeCoord (kronPowCoord c n_pow) ξ) / (n_pow : ℝ) ≤ betaP dims c) ∧
        (∀ idx (q : ℚ), ν (c idx) = ↑q → -(q : ℝ) ≤ betaP dims c) ∧
        ((∀ idx, c idx ∈ O) →
          betaP dims c ≤ D * ∑ i : Fin d, Real.log (dims (Fin.castAdd m i) : ℝ))) ∧
      (∀ (m : ℕ) (dims : Fin (d + m) → ℕ) (deg : ℕ)
          (T : Fin (deg + 1) → ((∀ s : Fin (d + m), Fin (dims s)) → K))
          (S_var : Finset U_idx),
        (∃ ℓ : Fin (deg + 1), ∃ idx, T ℓ idx ≠ 0) →
        (∀ ℓ idx (π : Equiv.Perm U_idx), (∀ v ∈ S_var, π v = v) → σ_K π (T ℓ idx) = T ℓ idx) →
        let Teval (c : K) : (∀ s : Fin (d + m), Fin (dims s)) → K :=
          fun idx => ∑ ℓ : Fin (deg + 1), c ^ ℓ.1 * T ℓ idx
        let P (c : K) : ℝ := betaP dims (Teval c)
        (∀ u₁ u₂ : U_idx, u₁ ∉ S_var → u₂ ∉ S_var → P (varU u₁) = P (varU u₂)) ∧
        (∀ u : U_idx, u ∉ S_var →
          (∃ idx, Teval (varU u) idx ≠ 0) ∧
          (∀ c : K, c ∈ O → (∃ idx, Teval c idx ≠ 0) → P c ≤ P (varU u)) ∧
          P (varU u) =
            sSup { r : ℝ | ∃ a : F,
              (∃ idx, Teval (ι a) idx ≠ 0) ∧
              r = P (ι a) }) ∧
        (∀ (u : U_idx) (r_inf : ℚ), u ∉ S_var → 0 < r_inf →
          (∃ idx, Teval (tPow (-r_inf) * varU u) idx ≠ 0) ∧
          P (varU u) ≤ P (tPow (-r_inf) * varU u) ∧
          P (tPow (-r_inf) * varU u) ≤ P (varU u) + (deg : ℝ) * (r_inf : ℝ)) ∧
        (∀ (k : ℕ) (c : Fin k → K) (r : Fin k → ℚ) (r_inf : ℚ) (u : U_idx),
          u ∉ S_var →
          (∀ j : Fin k, c j ∈ O) →
          (∀ j : Fin k, ∀ π : Equiv.Perm U_idx, (∀ v ∈ S_var, π v = v) → σ_K π (c j) = c j) →
          (∀ i j : Fin k, i ≠ j → ν (c i - c j) = 0) →
          (∀ j : Fin k, 0 < r j) →
          0 < r_inf →
          (∀ j : Fin k, ∃ idx, Teval (c j + tPow (r j) * varU u) idx ≠ 0) ∧
          ∑ j : Fin k, (P (varU u) - P (c j + tPow (r j) * varU u)) / (r j : ℝ) ≤
            (P (tPow (-r_inf) * varU u) - P (varU u)) / (r_inf : ℝ) ∧
          (P (tPow (-r_inf) * varU u) - P (varU u)) / (r_inf : ℝ) ≤ (deg : ℝ))) := by
  intro F _ _ U_idx _ K _ ι tPow varU d hd D hD ν σ_K p _ _ _ _ _ _ _ _ hν hσ hp
  let ctx : ValuedPriceCtx F U_idx K d hd :=
    { ι := ι, tPow := tPow, varU := varU, D := D, hD := hD, ν := ν, σ_K := σ_K, p := p,
      ν_zero := hν.1, ν_eq_top_iff := hν.2.1, ν_mul := hν.2.2.1, ν_add := hν.2.2.2.1,
      ν_neg := hν.2.2.2.2.1, ν_tPow := hν.2.2.2.2.2.1, tPow_zero := hν.2.2.2.2.2.2.1,
      tPow_mul := hν.2.2.2.2.2.2.2.1, ν_ι := hν.2.2.2.2.2.2.2.2.1,
      ν_varU := hν.2.2.2.2.2.2.2.2.2.1, ν_varU_sub := fun h => hν.2.2.2.2.2.2.2.2.2.2 _ _ h,
      σ_ι := hσ.1, σ_tPow := hσ.2.1, σ_varU := hσ.2.2.1, ν_σ := hσ.2.2.2.1,
      σ_one := hσ.2.2.2.2.1, σ_mul := hσ.2.2.2.2.2.1, p_σ := hσ.2.2.2.2.2.2,
      p_mono := fun hc hres => hp.1 _ _ _ _ hc hres,
      p_kron := fun hc₁ hc₂ => hp.2.1 _ _ _ _ hc₁ hc₂,
      p_add := fun hc₁ hc₂ => hp.2.2.1 _ _ _ _ hc₁ hc₂,
      p_diag := hp.2.2.2.1,
      p_smul := fun {a q} hq {n c} hc => hp.2.2.2.2 a q hq n c hc }
  refine ⟨fun m dims c hc =>
      ⟨betaP_eq_betaPF ctx hc,
       fun n_pow hn ξ hξO hne => le_betaP_of_O_closure ctx hc hn ξ hξO hne,
       fun idx q hq => betaP_ge_neg_valK ctx hq,
       fun hcO => betaP_le_sum_log_of_O ctx hc hcO⟩,
    fun m dims deg T S_var hT_ne hT_fix =>
      star_ineq_general ctx dims deg T S_var hT_ne hT_fix⟩

end FinalSolution
