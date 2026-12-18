-- Prove2me | solution 1 for NestedCollisionTS.claim_9_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:11:31.985645+00:00
-- url     : https://prove2.me/submissions/1bfbe3e9-c1b9-42ed-8b80-e978034133d8

import Mathlib
import Definitions.hex_72.hex_d2.Def_NestedCollisionTS_Basic
import Definitions.hex_70.hex_c3.Def_NestedCollisionTS_Models
import Definitions.hex_cf.hex_84.Def_NestedCollisionTS_Compressed
import Definitions.hex_a9.hex_9a.Def_NestedCollisionTS_Advice
import Definitions.hex_64.hex_57.Def_NestedCollisionTS_Capacity

set_option autoImplicit false

open NestedCollisionTS

namespace C95

open Matrix

/-! ### Permutation matrices -/

lemma permMat_apply {ι : Type} [DecidableEq ι] (σ : ι ≃ ι) (i j : ι) :
    permMat σ i j = if i = σ j then 1 else 0 := rfl

lemma permMat_mul_conj {ι : Type} [Fintype ι] [DecidableEq ι] (σ : ι ≃ ι) :
    permMat σ * (permMat σ)ᴴ = 1 := by
  ext i j
  simp only [mul_apply, conjTranspose_apply, permMat_apply, one_apply]
  by_cases h : i = j
  · subst h
    rw [Finset.sum_eq_single (σ.symm i)]
    · simp
    · intro b _ hb
      have : i ≠ σ b := fun h' => hb (by rw [h']; simp)
      simp [this]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : i = σ k
    · have h2 : j ≠ σ k := fun h2 => h (h1.trans h2.symm)
      simp [h1, h2]
    · simp [h1]

lemma conj_mul_permMat {ι : Type} [Fintype ι] [DecidableEq ι] (σ : ι ≃ ι) :
    (permMat σ)ᴴ * permMat σ = 1 := by
  ext i j
  simp only [mul_apply, conjTranspose_apply, permMat_apply, one_apply]
  by_cases h : i = j
  · subst h
    rw [Finset.sum_eq_single (σ i)]
    · simp
    · intro b _ hb
      have : b ≠ σ i := hb
      simp [this]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : k = σ i
    · have h2 : k ≠ σ j := fun h2 => h (σ.injective (h1.symm.trans h2))
      rw [if_pos h1, if_neg h2]; simp
    · rw [if_neg h1]; simp

/-! ### Block structure on the full system -/

variable {Wk Dr : Type} [Fintype Wk] [DecidableEq Wk] [Fintype Dr] [DecidableEq Dr] {M l n : ℕ}

/-- `X` is block diagonal in `(D, S, B)` with block `Y D` on `Wk × R`. -/
def IsBlk (X : Matrix (Sys8 Wk Dr M l) (Sys8 Wk Dr M l) ℂ)
    (Y : Dr → Matrix (Wk × OutReg M l 1) (Wk × OutReg M l 1) ℂ) : Prop :=
  ∀ u v, X u v = if u.2.2 = v.2.2 then Y u.2.2.1 (u.1, u.2.1) (v.1, v.2.1) else 0

lemma IsBlk_one : IsBlk (1 : Matrix (Sys8 Wk Dr M l) (Sys8 Wk Dr M l) ℂ) (fun _ => 1) := by
  intro u v
  obtain ⟨w, R, rest⟩ := u
  obtain ⟨w', R', rest'⟩ := v
  simp only [one_apply, Prod.mk.injEq]
  by_cases h : rest = rest'
  · subst h; simp
  · simp [h]

lemma IsBlk_mul {X X' : Matrix (Sys8 Wk Dr M l) (Sys8 Wk Dr M l) ℂ}
    {Y Y' : Dr → Matrix (Wk × OutReg M l 1) (Wk × OutReg M l 1) ℂ}
    (h : IsBlk X Y) (h' : IsBlk X' Y') : IsBlk (X * X') (fun D => Y D * Y' D) := by
  intro u v
  rw [mul_apply]
  have e : ∀ t, X u t * X' t v =
      (if u.2.2 = t.2.2 then Y u.2.2.1 (u.1, u.2.1) (t.1, t.2.1) else 0) *
        (if t.2.2 = v.2.2 then Y' t.2.2.1 (t.1, t.2.1) (v.1, v.2.1) else 0) := fun t => by
    rw [h u t, h' t v]
  rw [Finset.sum_congr rfl (fun t _ => e t)]
  rw [← (Equiv.prodAssoc Wk (OutReg M l 1) (Dr × (Tup M l × Fin (2 ^ 1)))).sum_comp,
    Fintype.sum_prod_type]
  simp only [Equiv.prodAssoc_apply]
  by_cases huv : u.2.2 = v.2.2
  · rw [if_pos huv, mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single u.2.2]
    · simp [huv]
    · intro b _ hb
      have : u.2.2 ≠ b := fun e => hb e.symm
      simp [this]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  · rw [if_neg huv]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun rest _ => ?_
    by_cases h1 : u.2.2 = rest
    · have h2 : rest ≠ v.2.2 := fun e => huv (h1.trans e)
      simp [h2]
    · simp [h1]

lemma IsBlk_ext {X X' : Matrix (Sys8 Wk Dr M l) (Sys8 Wk Dr M l) ℂ}
    {Y : Dr → Matrix (Wk × OutReg M l 1) (Wk × OutReg M l 1) ℂ}
    (h : IsBlk X Y) (h' : IsBlk X' Y) : X = X' := by
  ext u v; rw [h, h']

lemma IsBlk_conjTranspose {X : Matrix (Sys8 Wk Dr M l) (Sys8 Wk Dr M l) ℂ}
    {Y : Dr → Matrix (Wk × OutReg M l 1) (Wk × OutReg M l 1) ℂ} (h : IsBlk X Y) :
    IsBlk Xᴴ (fun D => (Y D)ᴴ) := by
  intro u v
  rw [conjTranspose_apply, h]
  by_cases huv : v.2.2 = u.2.2
  · rw [if_pos huv, if_pos huv.symm]
    simp only [conjTranspose_apply]
    rw [huv]
  · rw [if_neg huv, if_neg (fun e => huv e.symm)]; simp

/-! ### The blocks of the steps -/

/-- The block of a step of `𝒜'` for the oracle `H`, acting on `Wk × R`. -/
noncomputable def blk (H : DStd M n) : AStep Wk M l n →
    Matrix (Wk × OutReg M l 1) (Wk × OutReg M l 1) ℂ
  | .unitary U _ => Matrix.kronecker U 1
  | .qH p => Matrix.kronecker (p.phO H) 1
  | .out p => permMat (writeEquiv p)

/-- The product of the blocks. -/
noncomputable def Wm (H : DStd M n) (steps : List (AStep Wk M l n)) :
    Matrix (Wk × OutReg M l 1) (Wk × OutReg M l 1) ℂ :=
  steps.foldl (fun acc s => blk H s * acc) 1

lemma matStd_blk (s : AStep Wk M l n) :
    IsBlk (Dr := DStd M n) s.matStd (fun H => blk H s) := by
  intro u v
  obtain ⟨w, R, D, x, b⟩ := u
  obtain ⟨w', R', D', x', b'⟩ := v
  cases s with
  | unitary U hU =>
    simp only [AStep.matStd, blk, of_apply, kronecker_apply, one_apply, Prod.mk.injEq]
    by_cases h1 : R = R' <;> by_cases h2 : (D = D' ∧ x = x' ∧ b = b') <;> simp_all
  | qH p =>
    simp only [AStep.matStd, blk, diagonal_apply, kronecker_apply, one_apply, Prod.mk.injEq,
      Port.phO]
    by_cases h1 : w = w'
    · subst h1
      by_cases h2 : R = R'
      · subst h2
        by_cases h3 : (D = D' ∧ x = x' ∧ b = b')
        · obtain ⟨rfl, rfl, rfl⟩ := h3
          simp only [and_self, if_true, Matrix.kronecker, kroneckerMap_apply, diagonal_apply_eq,
            one_apply_eq, mul_one]
          generalize p.e w = e
          cases e <;> rfl
        · simp [h3]
      · simp [h2]
    · simp [h1]
  | out p =>
    simp only [AStep.matStd, blk, permMat_apply, outEquivSys, Equiv.trans_apply,
      Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq,
      Equiv.prodAssoc_apply, Prod.mk.injEq]
    by_cases h3 : (D = D' ∧ x = x' ∧ b = b')
    · obtain ⟨rfl, rfl, rfl⟩ := h3
      simp only [and_self, and_true, if_true]
      by_cases h4 : (w, R) = writeEquiv p (w', R')
      · rw [if_pos h4]
        rw [← h4]; simp
      · rw [if_neg h4]
        rw [if_neg]
        intro hc
        apply h4
        rw [Prod.ext_iff]
        exact ⟨hc.1, hc.2⟩
    · rw [if_neg h3, if_neg]
      intro hc
      exact h3 ⟨hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩

lemma op_blk {Q : Type} [Fintype Q] [DecidableEq Q] (B : AdvAlg Q M l n) :
    IsBlk B.op (fun H => Wm H B.steps) := by
  unfold AdvAlg.op Wm
  have key : ∀ (steps : List (AStep (Q × B.A) M l n))
      (X : Matrix (Sys8 (Q × B.A) (DStd M n) M l) (Sys8 (Q × B.A) (DStd M n) M l) ℂ)
      (Y : DStd M n → Matrix ((Q × B.A) × OutReg M l 1) ((Q × B.A) × OutReg M l 1) ℂ),
      IsBlk X Y → IsBlk (steps.foldl (fun acc s => s.matStd * acc) X)
        (fun H => steps.foldl (fun acc s => blk H s * acc) (Y H)) := by
    intro steps
    induction steps with
    | nil => intro X Y h; exact h
    | cons s rest ih =>
      intro X Y h
      exact ih _ _ (IsBlk_mul (matStd_blk s) h)
  exact key B.steps 1 (fun _ => 1) IsBlk_one


/-! ### `runWrite` of the `HaO` version and unitarity -/

lemma write_toQStep (H : DStd M n) (s : AStep Wk M l n)
    (σ : Matrix (Wk × OutReg M l 1) (Wk × OutReg M l 1) ℂ) :
    (AStep.toQStep s).write H σ = blk H s * σ * (blk H s)ᴴ := by
  cases s with
  | unitary U hU =>
    simp only [AStep.toQStep, QStep.write, Channel.applyLeft, unitaryChannel, blk]
    simp
  | qH p => rfl
  | out p => rfl

lemma runWrite_eq (H : DStd M n) (steps : List (AStep Wk M l n))
    (ρ : Matrix (Wk × OutReg M l 1) (Wk × OutReg M l 1) ℂ) :
    runWrite H (steps.map AStep.toQStep) ρ = Wm H steps * ρ * (Wm H steps)ᴴ := by
  unfold runWrite Wm
  have key : ∀ (steps : List (AStep Wk M l n)) (X : Matrix (Wk × OutReg M l 1) (Wk × OutReg M l 1) ℂ),
      (steps.map AStep.toQStep).foldl (fun σ s => s.write H σ) (X * ρ * Xᴴ) =
        steps.foldl (fun acc s => blk H s * acc) X * ρ *
          (steps.foldl (fun acc s => blk H s * acc) X)ᴴ := by
    intro steps
    induction steps with
    | nil => intro X; rfl
    | cons s rest ih =>
      intro X
      simp only [List.map_cons, List.foldl_cons]
      rw [write_toQStep, ← ih (blk H s * X)]
      congr 1
      rw [conjTranspose_mul]
      simp only [Matrix.mul_assoc]
  have := key steps 1
  simpa using this

lemma blk_unitary (H : DStd M n) (s : AStep Wk M l n) : blk H s * (blk H s)ᴴ = 1 := by
  cases s with
  | unitary U hU =>
    simp only [blk, Matrix.kronecker]
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, mul_one]
    have hU' : U * Uᴴ = 1 := by
      have := Matrix.mem_unitaryGroup_iff.mp hU
      simpa [Matrix.star_eq_conjTranspose] using this
    rw [hU', one_kronecker_one]
  | qH p =>
    simp only [blk, Matrix.kronecker]
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, mul_one]
    have : p.phO H * (p.phO H)ᴴ = 1 := by
      unfold Port.phO
      rw [diagonal_conjTranspose, diagonal_mul_diagonal]
      rw [← diagonal_one]
      congr 1
      funext w
      simp only [Pi.star_apply]
      generalize p.e w = e
      cases e with
      | inl t =>
        simp only [sgn]
        rw [star_pow, star_neg, star_one, ← mul_pow]
        simp
      | inr _ => simp
    rw [this, one_kronecker_one]
  | out p =>
    simp only [blk]
    exact permMat_mul_conj _

lemma Wm_unitary (H : DStd M n) (steps : List (AStep Wk M l n)) :
    Wm H steps * (Wm H steps)ᴴ = 1 := by
  unfold Wm
  have key : ∀ (steps : List (AStep Wk M l n)) (X : Matrix (Wk × OutReg M l 1) (Wk × OutReg M l 1) ℂ),
      X * Xᴴ = 1 → steps.foldl (fun acc s => blk H s * acc) X *
        (steps.foldl (fun acc s => blk H s * acc) X)ᴴ = 1 := by
    intro steps
    induction steps with
    | nil => intro X h; exact h
    | cons s rest ih =>
      intro X h
      apply ih
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc X, h, Matrix.one_mul,
        blk_unitary]
  exact key steps 1 (by simp)

lemma op_unitary {Q : Type} [Fintype Q] [DecidableEq Q] (B : AdvAlg Q M l n) :
    B.op * (B.op)ᴴ = 1 := by
  have h := IsBlk_mul (op_blk B) (IsBlk_conjTranspose (op_blk B))
  simp_rw [Wm_unitary] at h
  exact IsBlk_ext h IsBlk_one


/-! ### Flipping one entry of `R` -/

lemma bxor_comm3 : ∀ a b c : Fin (2 ^ 1), bxor (bxor a b) c = bxor (bxor a c) b := by decide

lemma bxor_one_one : ∀ a : Fin (2 ^ 1), bxor (bxor a 1) 1 = a := by decide

/-- Flip entry `x` of `R`. -/
def flipR (x : Tup M l) (R : OutReg M l 1) : OutReg M l 1 := Function.update R x (bxor (R x) 1)

lemma flipR_flipR (x : Tup M l) (R : OutReg M l 1) : flipR x (flipR x R) = R := by
  unfold flipR
  funext t
  by_cases ht : t = x
  · subst ht; simp [bxor_one_one]
  · simp [Function.update_of_ne ht]

/-- The flip as an involution of `Wk × R`. -/
def flipEq (x : Tup M l) : Wk × OutReg M l 1 ≃ Wk × OutReg M l 1 where
  toFun z := (z.1, flipR x z.2)
  invFun z := (z.1, flipR x z.2)
  left_inv z := by simp [flipR_flipR]
  right_inv z := by simp [flipR_flipR]

lemma mul_permMat_apply {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (σ : ι ≃ ι)
    (a b : ι) : (X * permMat σ) a b = X a (σ b) := by
  rw [mul_apply, Finset.sum_eq_single (σ b)]
  · simp [permMat_apply]
  · intro c _ hc; simp [permMat_apply, hc]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma permMat_mul_apply {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (σ : ι ≃ ι)
    (a b : ι) : (permMat σ * X) a b = X (σ.symm a) b := by
  rw [mul_apply, Finset.sum_eq_single (σ.symm a)]
  · simp [permMat_apply]
  · intro c _ hc
    have : a ≠ σ c := fun h => hc (by rw [h]; simp)
    simp [permMat_apply, this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma conjPerm_mul_apply {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (σ : ι ≃ ι)
    (a b : ι) : ((permMat σ)ᴴ * X) a b = X (σ a) b := by
  rw [mul_apply, Finset.sum_eq_single (σ a)]
  · simp [permMat_apply]
  · intro c _ hc
    have : c ≠ σ a := hc
    simp [permMat_apply, this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma writeEquiv_flip (p : Port Wk (Tup M l) (Fin (2 ^ 1))) (x : Tup M l)
    (z : Wk × OutReg M l 1) :
    writeEquiv p (flipEq x z) = flipEq x (writeEquiv p z) := by
  obtain ⟨w, R⟩ := z
  simp only [flipEq, Equiv.coe_fn_mk, writeEquiv]
  rcases h : p.e w with t | t
  · simp only [h]
    refine Prod.ext rfl ?_
    funext s
    simp only [flipR]
    by_cases hs : s = x <;> by_cases ht : s = t.1
    · subst hs; subst ht
      simp [bxor_comm3]
    · subst hs
      have ht' : t.1 ≠ s := fun e => ht e.symm
      simp [Function.update_of_ne ht, Function.update_apply, ht']
    · subst ht
      have hx : x ≠ t.1 := fun e => hs e.symm
      simp [Function.update_of_ne hs, Function.update_apply, hx]
    · simp [Function.update_of_ne hs, Function.update_of_ne ht]
  · simp only [h]

lemma blk_flip (H : DStd M n) (s : AStep Wk M l n) (x : Tup M l) :
    blk H s * permMat (flipEq (Wk := Wk) x) = permMat (flipEq x) * blk H s := by
  ext a b
  rw [mul_permMat_apply, permMat_mul_apply]
  have hs : (flipEq (Wk := Wk) x).symm = flipEq x := rfl
  rw [hs]
  obtain ⟨w, R⟩ := a
  obtain ⟨w', R'⟩ := b
  cases s with
  | unitary U hU =>
    simp only [blk, Matrix.kronecker, kroneckerMap_apply, flipEq, Equiv.coe_fn_mk, one_apply]
    congr 1
    by_cases h : R = flipR x R'
    · rw [if_pos h, if_pos (by rw [h, flipR_flipR])]
    · rw [if_neg h, if_neg (fun h' => h (by rw [← h', flipR_flipR]))]
  | qH p =>
    simp only [blk, Matrix.kronecker, kroneckerMap_apply, flipEq, Equiv.coe_fn_mk, one_apply]
    congr 1
    by_cases h : R = flipR x R'
    · rw [if_pos h, if_pos (by rw [h, flipR_flipR])]
    · rw [if_neg h, if_neg (fun h' => h (by rw [← h', flipR_flipR]))]
  | out p =>
    simp only [blk, permMat_apply]
    have e1 : ((w, R) = writeEquiv p (flipEq x (w', R'))) ↔
        (flipEq x (w, R) = writeEquiv p (w', R')) := by
      rw [writeEquiv_flip]
      constructor
      · intro h; rw [h]; exact (flipEq x).left_inv _
      · intro h; rw [← h]; exact ((flipEq x).left_inv _).symm
    by_cases h : (w, R) = writeEquiv p (flipEq x (w', R'))
    · rw [if_pos h, if_pos (e1.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (e1.mpr h'))]

lemma Wm_flip (H : DStd M n) (steps : List (AStep Wk M l n)) (x : Tup M l) :
    Wm H steps * permMat (flipEq (Wk := Wk) x) = permMat (flipEq x) * Wm H steps := by
  unfold Wm
  have key : ∀ (steps : List (AStep Wk M l n)) (X : Matrix (Wk × OutReg M l 1) (Wk × OutReg M l 1) ℂ),
      X * permMat (flipEq x) = permMat (flipEq x) * X →
      steps.foldl (fun acc s => blk H s * acc) X * permMat (flipEq x) =
        permMat (flipEq x) * steps.foldl (fun acc s => blk H s * acc) X := by
    intro steps
    induction steps with
    | nil => intro X h; exact h
    | cons s rest ih =>
      intro X h
      apply ih
      rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, blk_flip, Matrix.mul_assoc]
  exact key steps 1 (by simp)

lemma Wm_flip_apply (H : DStd M n) (steps : List (AStep Wk M l n)) (x : Tup M l)
    (a b : Wk × OutReg M l 1) :
    Wm H steps a (flipEq x b) = Wm H steps (flipEq x a) b := by
  have h := congrFun (congrFun (Wm_flip H steps x) a) b
  rw [mul_permMat_apply, permMat_mul_apply] at h
  exact h


/-! ### `Gen` -/

section GenSec

variable [NeZero M]

/-- The real entries of `Gen`. -/
noncomputable def gmR (x y : Tup M l) : ℝ :=
  if (Fintype.card (Tup M l) : ℝ) = 1 then (if x = y then 1 else 0)
  else ((if x = y then 1 else 0 : ℝ) -
    ((if x = tup0 then 1 else 0) - (Real.sqrt (Fintype.card (Tup M l) : ℝ))⁻¹) *
      ((if y = tup0 then 1 else 0) - (Real.sqrt (Fintype.card (Tup M l) : ℝ))⁻¹) /
        (1 - (Real.sqrt (Fintype.card (Tup M l) : ℝ))⁻¹))

lemma genMat_eq (x y : Tup M l) : (genMat : Matrix (Tup M l) (Tup M l) ℂ) x y = (gmR x y : ℂ) := by
  unfold genMat gmR
  simp only [of_apply]
  split_ifs <;> push_cast <;> ring

lemma gmR_symm (x y : Tup M l) : gmR x y = gmR y x := by
  unfold gmR
  have e : (if x = y then (1 : ℝ) else 0) = (if y = x then 1 else 0) := by
    by_cases h : x = y
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h)]
  rw [e, mul_comm ((if x = tup0 then (1 : ℝ) else 0) - _)]

lemma card_tup_pos : (0 : ℝ) < Fintype.card (Tup M l) := by
  have : 0 < Fintype.card (Tup M l) := Fintype.card_pos
  exact_mod_cast this

lemma gmR_col (x : Tup M l) :
    gmR x tup0 = (Real.sqrt (Fintype.card (Tup M l) : ℝ))⁻¹ := by
  unfold gmR
  have hm := card_tup_pos (M := M) (l := l)
  by_cases h1 : (Fintype.card (Tup M l) : ℝ) = 1
  · rw [if_pos h1, h1, Real.sqrt_one, inv_one]
    have : x = tup0 := by
      have hc : Fintype.card (Tup M l) = 1 := by exact_mod_cast h1
      exact Fintype.card_le_one_iff.mp hc.le x tup0
    simp [this]
  · rw [if_neg h1]
    set s : ℝ := (Real.sqrt (Fintype.card (Tup M l) : ℝ))⁻¹ with hsdef
    have hs : s ≠ 1 := by
      intro h
      apply h1
      have h' : Real.sqrt (Fintype.card (Tup M l) : ℝ) = 1 := by
        have := inv_eq_one.mp h; exact this
      have := Real.sq_sqrt hm.le
      rw [h'] at this
      linarith
    have hs' : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
    have e1 : ∀ a : ℝ, a * (1 - s) / (1 - s) = a := fun a => by field_simp
    simp only [if_true]
    rw [e1]
    ring

lemma gmR_sq (x z : Tup M l) :
    ∑ y, gmR x y * gmR y z = if x = z then 1 else 0 := by
  have hm := card_tup_pos (M := M) (l := l)
  set m : ℝ := (Fintype.card (Tup M l) : ℝ) with hmdef
  set s : ℝ := (Real.sqrt m)⁻¹ with hsdef
  by_cases h1 : m = 1
  · unfold gmR
    simp only [← hmdef, if_pos h1]
    rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hss : s * s * m = 1 := by
      rw [hsdef, ← mul_inv, Real.mul_self_sqrt hm.le, inv_mul_cancel₀ hm.ne']
    have hs1 : s ≠ 1 := by
      intro h
      apply h1
      rw [h] at hss
      linarith
    have hs' : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
    set v : Tup M l → ℝ := fun y => (if y = tup0 then 1 else 0) - s with hvdef
    have hg : ∀ a b, gmR a b = (if a = b then 1 else 0) - v a * v b / (1 - s) := by
      intro a b
      unfold gmR
      rw [← hmdef, if_neg h1]
    simp_rw [hg]
    have hv2 : ∑ y, v y * v y = 2 * (1 - s) := by
      simp only [hvdef]
      have e : ∀ y : Tup M l, ((if y = tup0 then (1 : ℝ) else 0) - s) * ((if y = tup0 then 1 else 0) - s)
          = (if y = tup0 then 1 - 2 * s else 0) + s * s := by
        intro y; split_ifs <;> ring
      simp_rw [e]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ tup0, if_pos (Finset.mem_univ _),
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hmdef]
      linarith
    have expand : ∀ y, ((if x = y then (1 : ℝ) else 0) - v x * v y / (1 - s)) *
        ((if y = z then 1 else 0) - v y * v z / (1 - s)) =
        (if x = y then 1 else 0) * (if y = z then 1 else 0)
          - (if x = y then 1 else 0) * (v y * v z / (1 - s))
          - (if y = z then 1 else 0) * (v x * v y / (1 - s))
          + v x * v z / (1 - s) ^ 2 * (v y * v y) := by
      intro y; field_simp; ring
    simp_rw [expand]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hv2]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    have : v x * v z / (1 - s) ^ 2 * (2 * (1 - s)) = 2 * (v x * v z / (1 - s)) := by
      field_simp
    rw [this]
    by_cases hxz : x = z
    · subst hxz; simp; ring
    · simp [hxz]; ring

end GenSec


/-! ### `Gen` on the full system -/

section GenSys

variable [NeZero M]

lemma sum_agreeS (i : Sys8 Wk Dr M l) (f : Sys8 Wk Dr M l → ℂ) :
    ∑ j, (if i.1 = j.1 ∧ i.2.1 = j.2.1 ∧ i.2.2.1 = j.2.2.1 ∧ i.2.2.2.2 = j.2.2.2.2 then f j else 0) =
      ∑ x, f (i.1, i.2.1, i.2.2.1, x, i.2.2.2.2) := by
  obtain ⟨w0, R0, D0, x0, b0⟩ := i
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single w0 (fun w _ hw => Finset.sum_eq_zero fun R _ => Finset.sum_eq_zero
    fun D _ => Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun b _ =>
      if_neg (fun h => hw h.1.symm)) (by simp)]
  rw [Finset.sum_eq_single R0 (fun R _ hR => Finset.sum_eq_zero fun D _ => Finset.sum_eq_zero
    fun x _ => Finset.sum_eq_zero fun b _ => if_neg (fun h => hR h.2.1.symm)) (by simp)]
  rw [Finset.sum_eq_single D0 (fun D _ hD => Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero
    fun b _ => if_neg (fun h => hD h.2.2.1.symm)) (by simp)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single b0 (fun b _ hb => if_neg (fun h => hb h.2.2.2.symm)) (by simp)]
  simp

lemma genSys_apply (i j : Sys8 Wk Dr M l) :
    (genSys : Matrix (Sys8 Wk Dr M l) (Sys8 Wk Dr M l) ℂ) i j =
      if i.1 = j.1 ∧ i.2.1 = j.2.1 ∧ i.2.2.1 = j.2.2.1 ∧ i.2.2.2.2 = j.2.2.2.2 then
        (gmR i.2.2.2.1 j.2.2.2.1 : ℂ) else 0 := by
  unfold genSys
  simp only [of_apply, genMat_eq]

lemma genSys_unitary :
    (genSys : Matrix (Sys8 Wk Dr M l) (Sys8 Wk Dr M l) ℂ) * genSysᴴ = 1 := by
  ext i k
  rw [mul_apply]
  simp only [conjTranspose_apply, genSys_apply]
  have e : ∀ j : Sys8 Wk Dr M l,
      (if i.1 = j.1 ∧ i.2.1 = j.2.1 ∧ i.2.2.1 = j.2.2.1 ∧ i.2.2.2.2 = j.2.2.2.2 then
        (gmR i.2.2.2.1 j.2.2.2.1 : ℂ) else 0) *
      star (if k.1 = j.1 ∧ k.2.1 = j.2.1 ∧ k.2.2.1 = j.2.2.1 ∧ k.2.2.2.2 = j.2.2.2.2 then
        (gmR k.2.2.2.1 j.2.2.2.1 : ℂ) else 0) =
      if i.1 = j.1 ∧ i.2.1 = j.2.1 ∧ i.2.2.1 = j.2.2.1 ∧ i.2.2.2.2 = j.2.2.2.2 then
        (gmR i.2.2.2.1 j.2.2.2.1 : ℂ) *
          (if k.1 = j.1 ∧ k.2.1 = j.2.1 ∧ k.2.2.1 = j.2.2.1 ∧ k.2.2.2.2 = j.2.2.2.2 then
            (gmR k.2.2.2.1 j.2.2.2.1 : ℂ) else 0) else 0 := by
    intro j
    split_ifs <;> simp [Complex.conj_ofReal]
  simp_rw [e]
  rw [sum_agreeS i]
  obtain ⟨w0, R0, D0, x0, b0⟩ := i
  obtain ⟨w1, R1, D1, x1, b1⟩ := k
  simp only
  by_cases hc : w1 = w0 ∧ R1 = R0 ∧ D1 = D0 ∧ b1 = b0
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
    simp only [and_self, if_true]
    have := gmR_sq (M := M) (l := l) x0 x1
    have e2 : ∑ x : Tup M l, (gmR x0 x : ℂ) * (gmR x1 x : ℂ) = ((∑ x, gmR x0 x * gmR x x1 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [gmR_symm x1 x]
    rw [e2, this, one_apply]
    by_cases hx : x0 = x1
    · subst hx; simp
    · simp [hx]
  · rw [Finset.sum_eq_zero, one_apply, if_neg]
    · intro h
      apply hc
      simp only [Prod.mk.injEq] at h
      exact ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.2.symm⟩
    · intro x _
      rw [if_neg, mul_zero]
      exact hc

lemma genSys_col (v a : Sys8 Wk Dr M l) (ha : a.2.2.2.1 = tup0) :
    (genSys : Matrix (Sys8 Wk Dr M l) (Sys8 Wk Dr M l) ℂ) v a =
      if v.1 = a.1 ∧ v.2.1 = a.2.1 ∧ v.2.2.1 = a.2.2.1 ∧ v.2.2.2.2 = a.2.2.2.2 then
        (((Real.sqrt (Fintype.card (Tup M l) : ℝ))⁻¹ : ℝ) : ℂ) else 0 := by
  rw [genSys_apply, ha, gmR_col]

end GenSys


/-! ### The operator `V = Store† 𝒜' Store Gen` -/

section VSec

variable {Q : Type} [Fintype Q] [DecidableEq Q] [NeZero M] (B : AdvAlg Q M l n)

/-- `V = Store† 𝒜' Store Gen`, so that `Π_FlipTest = V† Π₅ V`. -/
noncomputable def Vm : Matrix (Sys8 (Q × B.A) (DStd M n) M l) (Sys8 (Q × B.A) (DStd M n) M l) ℂ :=
  (storeMat)ᴴ * B.op * storeMat * genSys

lemma piFT_eq (yH : DStd M n → Fin (2 ^ n)) : piFT B yH = (Vm B)ᴴ * piStep5 yH * Vm B := by
  unfold piFT Vm
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

lemma Vm_unitary : Vm B * (Vm B)ᴴ = 1 := by
  unfold Vm
  have hG : ∀ X : Matrix (Sys8 (Q × B.A) (DStd M n) M l) (Sys8 (Q × B.A) (DStd M n) M l) ℂ,
      genSys * (genSysᴴ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, genSys_unitary, Matrix.one_mul]
  have hS : ∀ X : Matrix (Sys8 (Q × B.A) (DStd M n) M l) (Sys8 (Q × B.A) (DStd M n) M l) ℂ,
      storeMat * ((storeMat)ᴴ * X) = X := fun X => by
    rw [← Matrix.mul_assoc]; unfold storeMat; rw [permMat_mul_conj, Matrix.one_mul]
  have hA : ∀ X : Matrix (Sys8 (Q × B.A) (DStd M n) M l) (Sys8 (Q × B.A) (DStd M n) M l) ℂ,
      B.op * ((B.op)ᴴ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, op_unitary, Matrix.one_mul]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hG, hS, hA]
  unfold storeMat
  exact conj_mul_permMat _

lemma trace_red (yH : DStd M n → Fin (2 ^ n))
    (ρ : Matrix (Sys8 (Q × B.A) (DStd M n) M l) (Sys8 (Q × B.A) (DStd M n) M l) ℂ) :
    trace (piFT B yH * ρ * (piFT B yH)ᴴ) =
      trace (piStep5 yH * (Vm B * ρ * (Vm B)ᴴ) * (piStep5 yH)ᴴ) := by
  rw [piFT_eq]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [trace_mul_comm]
  simp only [Matrix.mul_assoc]
  rw [Vm_unitary, Matrix.mul_one]

lemma storeEquiv_apply (z : Sys8 (Q × B.A) (DStd M n) M l) :
    (storeEquiv : Sys8 (Q × B.A) (DStd M n) M l ≃ _) z =
      (z.1, (z.2.1, (z.2.2.1, (z.2.2.2.1, bxor z.2.2.2.2 (z.2.1 z.2.2.2.1))))) := rfl

lemma storeEquiv_symm_apply (z : Sys8 (Q × B.A) (DStd M n) M l) :
    (storeEquiv : Sys8 (Q × B.A) (DStd M n) M l ≃ _).symm z =
      (z.1, (z.2.1, (z.2.2.1, (z.2.2.2.1, bxor z.2.2.2.2 (z.2.1 z.2.2.2.1))))) := rfl

/-- The entries of `V` on inputs with `S = 0`. -/
lemma Vm_apply (z a : Sys8 (Q × B.A) (DStd M n) M l) (haS : a.2.2.2.1 = tup0) :
    Vm B z a = (((Real.sqrt (Fintype.card (Tup M l) : ℝ))⁻¹ : ℝ) : ℂ) *
      (if z.2.2.1 = a.2.2.1 ∧ bxor (bxor z.2.2.2.2 (z.2.1 z.2.2.2.1)) (a.2.1 z.2.2.2.1) = a.2.2.2.2
        then Wm z.2.2.1 B.steps (z.1, z.2.1) (a.1, a.2.1) else 0) := by
  unfold Vm
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  unfold storeMat
  rw [conjPerm_mul_apply, mul_apply]
  set u := (storeEquiv : Sys8 (Q × B.A) (DStd M n) M l ≃ _) z with hu
  set SG : Matrix (Sys8 (Q × B.A) (DStd M n) M l) (Sys8 (Q × B.A) (DStd M n) M l) ℂ :=
    permMat storeEquiv * genSys with hSG
  have hterm : ∀ u2 : Sys8 (Q × B.A) (DStd M n) M l,
      B.op u u2 * SG u2 a =
        if u2 = (a.1, (a.2.1, u.2.2)) then B.op u u2 * SG u2 a else 0 := by
    intro u2
    by_cases h : u2 = (a.1, (a.2.1, u.2.2))
    · rw [if_pos h]
    · rw [if_neg h, hSG, permMat_mul_apply, storeEquiv_symm_apply, genSys_col _ _ haS,
        op_blk B u u2]
      by_cases h1 : u.2.2 = u2.2.2
      · rw [if_pos h1]
        rw [if_neg, mul_zero]
        rintro ⟨e1, e2, -, -⟩
        apply h
        obtain ⟨w2, R2, rest2⟩ := u2
        simp only at e1 e2 h1 ⊢
        rw [e1, e2, h1]
      · rw [if_neg h1, zero_mul]
  rw [Finset.sum_congr rfl (fun u2 _ => hterm u2), Finset.sum_ite_eq' Finset.univ,
    if_pos (Finset.mem_univ _)]
  rw [hSG, permMat_mul_apply, storeEquiv_symm_apply, genSys_col _ _ haS, op_blk B u]
  simp only [hu, storeEquiv_apply]
  by_cases hc : z.2.2.1 = a.2.2.1 ∧ bxor (bxor z.2.2.2.2 (z.2.1 z.2.2.2.1)) (a.2.1 z.2.2.2.1) =
      a.2.2.2.2
  · rw [if_pos hc]
    simp only [true_and, if_true]
    rw [if_pos ⟨hc.1, hc.2⟩]
    ring
  · rw [if_neg hc]
    simp only [true_and, if_true]
    rw [if_neg (fun h' => hc ⟨h'.1, h'.2⟩), mul_zero, mul_zero]

end VSec


/-! ### Kernel forms -/

/-- `∑_{q,q'} ρ_{q q'} φ_q conj(φ_{q'})`. -/
noncomputable def Kf {Q : Type} [Fintype Q] (ρ : Matrix Q Q ℂ) (φ : Q → ℂ) : ℂ :=
  ∑ q, ∑ q', ρ q q' * φ q * star (φ q')

lemma Kf_smul {Q : Type} [Fintype Q] (ρ : Matrix Q Q ℂ) (φ : Q → ℂ) (κ : ℂ) :
    Kf ρ (fun q => κ * φ q) = κ * star κ * Kf ρ φ := by
  unfold Kf
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_
  rw [star_mul']
  ring

/-- Rearranging a quadruple sum into kernel form. -/
lemma quad_sum {Q K : Type} [Fintype Q] [Fintype K] (ρ : Q → Q → ℂ) (X : Q → K → ℂ)
    (h h' : K → ℂ) :
    ∑ q', ∑ R', (∑ q, ∑ R, X q R * (ρ q q' * (h R * h' R'))) * star (X q' R') =
      ∑ q, ∑ q', ρ q q' * (∑ R, X q R * h R) * (∑ R', h' R' * star (X q' R')) := by
  have lhs : ∀ q' R', (∑ q, ∑ R, X q R * (ρ q q' * (h R * h' R'))) * star (X q' R') =
      ∑ q, ∑ R, ρ q q' * (X q R * h R) * (h' R' * star (X q' R')) := by
    intro q' R'
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun R _ => ?_
    ring
  have rhs : ∀ q q', ρ q q' * (∑ R, X q R * h R) * (∑ R', h' R' * star (X q' R')) =
      ∑ R, ∑ R', ρ q q' * (X q R * h R) * (h' R' * star (X q' R')) := by
    intro q q'
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun R' _ => ?_
    ring
  simp_rw [lhs, rhs]
  calc ∑ q', ∑ R', ∑ q, ∑ R, ρ q q' * (X q R * h R) * (h' R' * star (X q' R'))
      = ∑ q', ∑ q, ∑ R', ∑ R, ρ q q' * (X q R * h R) * (h' R' * star (X q' R')) :=
        Finset.sum_congr rfl fun q' _ => Finset.sum_comm
    _ = ∑ q, ∑ q', ∑ R', ∑ R, ρ q q' * (X q R * h R) * (h' R' * star (X q' R')) :=
        Finset.sum_comm
    _ = ∑ q, ∑ q', ∑ R, ∑ R', ρ q q' * (X q R * h R) * (h' R' * star (X q' R')) :=
        Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => Finset.sum_comm


lemma Kf_eq_quad {Q K : Type} [Fintype Q] [Fintype K] (ρ : Matrix Q Q ℂ) (X : Q → K → ℂ)
    (h : K → ℂ) :
    ∑ q', ∑ R', (∑ q, ∑ R, X q R * (ρ q q' * (h R * star (h R')))) * star (X q' R') =
      Kf ρ (fun q => ∑ R, X q R * h R) := by
  rw [quad_sum (fun q q' => ρ q q') X h (fun R' => star (h R'))]
  unfold Kf
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_
  congr 1
  rw [star_sum]
  refine Finset.sum_congr rfl fun R' _ => ?_
  rw [star_mul']
  ring

/-- Diagonal entries of `W (ρ ⊗ |a0⟩⟨a0| ⊗ |h⟩⟨h|) W†`. -/
lemma lhs_entry {Q A K : Type} [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A]
    [Fintype K] [DecidableEq K] (W : Matrix ((Q × A) × K) ((Q × A) × K) ℂ) (ρ : Matrix Q Q ℂ)
    (a0 : A) (h : K → ℂ) (z : (Q × A) × K) :
    (W * Matrix.kronecker (Matrix.kronecker ρ (proj (ket a0))) (proj h) * Wᴴ) z z =
      Kf ρ (fun q => ∑ R, W z ((q, a0), R) * h R) := by
  rw [← Kf_eq_quad]
  rw [mul_apply]
  simp only [mul_apply, conjTranspose_apply, Matrix.kronecker, kroneckerMap_apply, proj,
    of_apply, ket]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q' _ => ?_
  rw [Finset.sum_eq_single a0]
  · refine Finset.sum_congr rfl fun R' _ => ?_
    congr 1
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_eq_single a0]
    · refine Finset.sum_congr rfl fun R _ => ?_
      simp
    · intro b _ hb
      refine Finset.sum_eq_zero fun R _ => ?_
      simp [hb]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  · intro b _ hb
    refine Finset.sum_eq_zero fun R' _ => ?_
    rw [Finset.sum_eq_zero, zero_mul]
    intro a _
    simp [hb]
  · intro h0; exact absurd (Finset.mem_univ _) h0


/-! ### The right-hand side in kernel form -/

section RHS

variable {Q : Type} [Fintype Q] [DecidableEq Q] [NeZero M] (B : AdvAlg Q M l n)
  (adv : DStd M n → OutReg M l 1 → Matrix Q Q ℂ)

lemma sum_supp {A : Type} [Fintype A] [DecidableEq A]
    (F : Sys8 (Q × A) (DStd M n) M l → ℂ) (a0 : A) (D : DStd M n)
    (hF : ∀ a : Sys8 (Q × A) (DStd M n) M l,
      ¬(a.1.2 = a0 ∧ a.2.2.1 = D ∧ a.2.2.2.1 = tup0 ∧ a.2.2.2.2 = 0) → F a = 0) :
    ∑ a, F a = ∑ q, ∑ R, F ((q, a0), (R, (D, (tup0, 0)))) := by
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_eq_single a0]
  · refine Finset.sum_congr rfl fun R _ => ?_
    rw [Finset.sum_eq_single D]
    · rw [Finset.sum_eq_single tup0]
      · rw [Finset.sum_eq_single 0]
        · intro b _ hb; exact hF _ (fun h => hb h.2.2.2)
        · simp
      · intro x _ hx; exact Finset.sum_eq_zero fun b _ => hF _ (fun h => hx h.2.2.1)
      · simp
    · intro D' _ hD
      exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun b _ => hF _ (fun h => hD h.2.1)
    · simp
  · intro A' _ hA
    exact Finset.sum_eq_zero fun R _ => Finset.sum_eq_zero fun D' _ => Finset.sum_eq_zero
      fun x _ => Finset.sum_eq_zero fun b _ => hF _ (fun h => hA h.1)
  · simp

/-- The `r`-th term of the mixed advice state. -/
noncomputable def rhoR (r : OutReg M l 1) :
    Matrix (Sys8 (Q × B.A) (DStd M n) M l) (Sys8 (Q × B.A) (DStd M n) M l) ℂ :=
  Matrix.of fun i j =>
    if i.1.2 = B.a0 ∧ j.1.2 = B.a0 ∧ i.2.2.1 = j.2.2.1 ∧ i.2.2.2.1 = tup0 ∧
        j.2.2.2.1 = tup0 ∧ i.2.2.2.2.val = 0 ∧ j.2.2.2.2.val = 0 then
      adv i.2.2.1 r i.1.1 j.1.1 * hadAmp r i.2.1 * star (hadAmp r j.2.1)
    else 0

lemma mixedAdvice_eq :
    mixedAdvice B adv = ((((Fintype.card (DStd M n) : ℝ) * Fintype.card (OutReg M l 1))⁻¹ : ℝ) : ℂ) •
      ∑ r, rhoR B adv r := by
  ext i j
  rw [Matrix.smul_apply, Matrix.sum_apply]
  simp only [mixedAdvice, rhoR, of_apply, smul_eq_mul]
  split_ifs with h
  · rw [Finset.mul_sum]
  · simp

/-- The amplitudes entering the right-hand side. -/
noncomputable def Xf (z : Sys8 (Q × B.A) (DStd M n) M l) (q : Q) (R : OutReg M l 1) : ℂ :=
  if bxor (bxor z.2.2.2.2 (z.2.1 z.2.2.2.1)) (R z.2.2.2.1) = 0 then
    Wm z.2.2.1 B.steps (z.1, z.2.1) ((q, B.a0), R) else 0

lemma Vm_apply' (z : Sys8 (Q × B.A) (DStd M n) M l) (q : Q) (R : OutReg M l 1) :
    Vm B z ((q, B.a0), (R, (z.2.2.1, (tup0, 0)))) =
      (((Real.sqrt (Fintype.card (Tup M l) : ℝ))⁻¹ : ℝ) : ℂ) * Xf B z q R := by
  rw [Vm_apply B z _ rfl]
  unfold Xf
  simp only [true_and]

lemma rhs_r (r : OutReg M l 1) (z : Sys8 (Q × B.A) (DStd M n) M l) :
    (Vm B * rhoR B adv r * (Vm B)ᴴ) z z =
      ((((Real.sqrt (Fintype.card (Tup M l) : ℝ))⁻¹) ^ 2 : ℝ) : ℂ) *
        Kf (adv z.2.2.1 r) (fun q => ∑ R, Xf B z q R * hadAmp r R) := by
  rw [← Kf_eq_quad]
  set s : ℂ := (((Real.sqrt (Fintype.card (Tup M l) : ℝ))⁻¹ : ℝ) : ℂ) with hs
  have hs2 : ((((Real.sqrt (Fintype.card (Tup M l) : ℝ))⁻¹) ^ 2 : ℝ) : ℂ) = s * star s := by
    rw [hs, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
  rw [hs2]
  rw [mul_apply]
  simp only [mul_apply, conjTranspose_apply]
  -- collapse the outer sum
  rw [sum_supp (fun b : Sys8 (Q × B.A) (DStd M n) M l =>
    (∑ a, Vm B z a * rhoR B adv r a b) * star (Vm B z b)) B.a0 z.2.2.1]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun R' _ => ?_
    rw [sum_supp (fun a : Sys8 (Q × B.A) (DStd M n) M l =>
      Vm B z a * rhoR B adv r a ((q', B.a0), (R', (z.2.2.1, (tup0, 0))))) B.a0 z.2.2.1]
    · have key : ∀ q R, Vm B z ((q, B.a0), (R, (z.2.2.1, (tup0, 0)))) *
          rhoR B adv r ((q, B.a0), (R, (z.2.2.1, (tup0, 0)))) ((q', B.a0), (R', (z.2.2.1, (tup0, 0))))
          = s * (Xf B z q R * (adv z.2.2.1 r q q' * (hadAmp r R * star (hadAmp r R')))) := by
        intro q R
        rw [Vm_apply']
        simp only [rhoR, of_apply, true_and, Fin.val_zero, and_self, if_true]
        ring
      have key2 : star (Vm B z ((q', B.a0), (R', (z.2.2.1, (tup0, 0))))) =
          star s * star (Xf B z q' R') := by
        rw [Vm_apply', star_mul']
      simp only [key, key2]
      simp only [← Finset.mul_sum]
      ring
    · intro a ha
      simp only [rhoR, of_apply]
      rw [if_neg, mul_zero]
      rintro ⟨h1, -, h3, h4, -, h6, -⟩
      exact ha ⟨h1, h3, h4, Fin.ext h6⟩
  · intro b hb
    by_cases hsupp : b.1.2 = B.a0 ∧ b.2.2.2.1 = tup0 ∧ b.2.2.2.2 = 0
    · have hD : b.2.2.1 ≠ z.2.2.1 := fun h => hb ⟨hsupp.1, h, hsupp.2.1, hsupp.2.2⟩
      rw [Vm_apply B z b hsupp.2.1, if_neg (fun h => hD h.1.symm)]
      simp
    · rw [Finset.sum_eq_zero, zero_mul]
      intro a _
      simp only [rhoR, of_apply]
      rw [if_neg, mul_zero]
      rintro ⟨-, h2, -, -, h5, -, h7⟩
      exact hsupp ⟨h2, h5, Fin.ext h7⟩

end RHS


/-! ### Hadamard amplitudes and the flip argument -/

lemma cond1 : ∀ R0 Rx : Fin (2 ^ 1), R0.val ≠ 0 → (bxor (bxor 1 R0) Rx = 0 ↔ Rx.val = 0) := by
  decide

lemma cond0 : ∀ R0 Rx : Fin (2 ^ 1), R0.val = 0 → (bxor (bxor 1 R0) Rx = 0 ↔ Rx.val ≠ 0) := by
  decide

lemma flip_val : ∀ a : Fin (2 ^ 1), ((bxor a 1).val = 0 ↔ a.val ≠ 0) := by decide

lemma val_one_of_ne : ∀ a : Fin (2 ^ 1), a.val ≠ 0 → a.val = 1 := by decide

/-- `∏_{j ≠ x} 2^{-1/2} (-1)^{g_j R_j}`. -/
noncomputable def gmx (g : OutReg M l 1) (x : Tup M l) (R : OutReg M l 1) : ℂ :=
  ∏ j ∈ Finset.univ.erase x, ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-1 : ℂ) ^ ((g j).val * (R j).val))

lemma ghatMinus_eq (g : OutReg M l 1) (x : Tup M l) (R : OutReg M l 1) :
    ghatMinus g x R = if (R x).val = 0 then gmx g x R else 0 := rfl

lemma gmx_flip (g : OutReg M l 1) (x : Tup M l) (R : OutReg M l 1) :
    gmx g x (flipR x R) = gmx g x R := by
  unfold gmx
  refine Finset.prod_congr rfl fun j hj => ?_
  have hjx : j ≠ x := Finset.ne_of_mem_erase hj
  unfold flipR
  rw [Function.update_of_ne hjx]

lemma hadAmp_eq (r : OutReg M l 1) (x : Tup M l) (R : OutReg M l 1) :
    hadAmp r R = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-1 : ℂ) ^ ((r x).val * (R x).val) * gmx r x R := by
  unfold hadAmp gmx
  have hcard : (Fintype.card (OutReg M l 1) : ℝ) = 2 ^ Fintype.card (Tup M l) := by
    rw [Fintype.card_fun, Fintype.card_fin]; push_cast; ring
  have hsq : Real.sqrt (Fintype.card (OutReg M l 1) : ℝ) = Real.sqrt 2 ^ Fintype.card (Tup M l) := by
    rw [hcard, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
      Real.mul_self_sqrt (by norm_num)]
  rw [hsq, ← inv_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem
    (Finset.mem_univ _), Finset.card_univ, ← Finset.prod_pow_eq_pow_sum]
  rw [← Finset.mul_prod_erase Finset.univ (fun t => (-1 : ℂ) ^ ((r t).val * (R t).val))
    (Finset.mem_univ x)]
  have hm : 1 ≤ Fintype.card (Tup M l) := Fintype.card_pos_iff.mpr ⟨x⟩
  have e : ((Real.sqrt 2)⁻¹ : ℝ) ^ Fintype.card (Tup M l) =
      (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹) ^ (Fintype.card (Tup M l) - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [e]
  push_cast
  ring

lemma c_sq : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * star ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = 1 / 2 := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (by norm_num)]
  push_cast; ring

lemma sign_sq (k : ℕ) : (-1 : ℂ) ^ k * star ((-1 : ℂ) ^ k) = 1 := by
  rw [star_pow, star_neg, star_one, ← mul_pow]; simp


section Flip

variable {Q : Type} [Fintype Q] [DecidableEq Q] [NeZero M] (B : AdvAlg Q M l n)
  (adv : DStd M n → OutReg M l 1 → Matrix Q Q ℂ)

/-- `flipR x` as an equivalence of `R`. -/
def flipREq (x : Tup M l) : OutReg M l 1 ≃ OutReg M l 1 where
  toFun := flipR x
  invFun := flipR x
  left_inv R := flipR_flipR x R
  right_inv R := flipR_flipR x R

/-- The amplitude of the `FlipTest` run. -/
noncomputable def beta (H : DStd M n) (r : OutReg M l 1) (x : Tup M l)
    (z' : (Q × B.A) × OutReg M l 1) (q : Q) : ℂ :=
  ∑ R, Wm H B.steps z' ((q, B.a0), R) * ghatMinus r x R

lemma Xf_zz (H : DStd M n) (x : Tup M l) (z' : (Q × B.A) × OutReg M l 1) (q : Q)
    (R : OutReg M l 1) :
    Xf B ((z'.1, (z'.2, (H, (x, 1)))) : Sys8 (Q × B.A) (DStd M n) M l) q R =
      if bxor (bxor 1 (z'.2 x)) (R x) = 0 then Wm H B.steps z' ((q, B.a0), R) else 0 := rfl

lemma phi_pos (H : DStd M n) (r : OutReg M l 1) (x : Tup M l) (z' : (Q × B.A) × OutReg M l 1)
    (hz : (z'.2 x).val ≠ 0) (q : Q) :
    ∑ R, Xf B ((z'.1, (z'.2, (H, (x, 1)))) : Sys8 (Q × B.A) (DStd M n) M l) q R * hadAmp r R =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * beta B H r x z' q := by
  unfold beta
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [Xf_zz, hadAmp_eq r x R, ghatMinus_eq]
  by_cases hR : (R x).val = 0
  · rw [if_pos ((cond1 _ _ hz).mpr hR), if_pos hR, hR]
    simp only [mul_zero, pow_zero, mul_one]
    ring
  · rw [if_neg (fun h => hR ((cond1 _ _ hz).mp h)), if_neg hR]
    ring

lemma phi_neg (H : DStd M n) (r : OutReg M l 1) (x : Tup M l) (z' : (Q × B.A) × OutReg M l 1)
    (hz : (z'.2 x).val = 0) (q : Q) :
    ∑ R, Xf B ((z'.1, (z'.2, (H, (x, 1)))) : Sys8 (Q × B.A) (DStd M n) M l) q R * hadAmp r R =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-1 : ℂ) ^ (r x).val) * beta B H r x (flipEq x z') q := by
  unfold beta
  rw [← (flipREq (M := M) (l := l) x).sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun R _ => ?_
  have hfx : (flipREq (M := M) (l := l) x R) x = bxor (R x) 1 := by
    show flipR x R x = _
    unfold flipR; rw [Function.update_self]
  rw [Xf_zz, hadAmp_eq r x _, ghatMinus_eq, hfx]
  by_cases hR : (R x).val = 0
  · have hc : bxor (bxor 1 (z'.2 x)) (bxor (R x) 1) = 0 := by
      rw [cond0 _ _ hz]
      intro h; exact ((flip_val (R x)).mp h) hR
    rw [if_pos hc, if_pos hR]
    have hv : (bxor (R x) 1).val = 1 := val_one_of_ne _ (fun h => ((flip_val (R x)).mp h) hR)
    rw [hv, mul_one]
    have hW : Wm H B.steps z' ((q, B.a0), flipREq x R) =
        Wm H B.steps (flipEq x z') ((q, B.a0), R) := Wm_flip_apply H B.steps x z' ((q, B.a0), R)
    rw [hW]
    have hg : gmx r x (flipREq x R) = gmx r x R := gmx_flip r x R
    rw [hg]
    ring
  · have hc : ¬ bxor (bxor 1 (z'.2 x)) (bxor (R x) 1) = 0 := by
      rw [cond0 _ _ hz, not_not]
      exact (flip_val (R x)).mpr hR
    rw [if_neg hc, if_neg hR]
    ring

lemma flip_sum (H : DStd M n) (r : OutReg M l 1) (x : Tup M l) :
    ∑ z' : (Q × B.A) × OutReg M l 1, Kf (adv H r) (fun q => ∑ R,
        Xf B ((z'.1, (z'.2, (H, (x, 1)))) : Sys8 (Q × B.A) (DStd M n) M l) q R * hadAmp r R) =
      ∑ z' : (Q × B.A) × OutReg M l 1,
        if (z'.2 x).val ≠ 0 then Kf (adv H r) (beta B H r x z') else 0 := by
  have hpt : ∀ z' : (Q × B.A) × OutReg M l 1,
      Kf (adv H r) (fun q => ∑ R,
        Xf B ((z'.1, (z'.2, (H, (x, 1)))) : Sys8 (Q × B.A) (DStd M n) M l) q R * hadAmp r R) =
      (1 / 2 : ℂ) * ((if (z'.2 x).val ≠ 0 then Kf (adv H r) (beta B H r x z') else 0) +
        (if (z'.2 x).val ≠ 0 then 0 else Kf (adv H r) (beta B H r x (flipEq x z')))) := by
    intro z'
    by_cases hz : (z'.2 x).val ≠ 0
    · rw [if_pos hz, if_pos hz, add_zero]
      have : (fun q => ∑ R, Xf B ((z'.1, (z'.2, (H, (x, 1)))) : Sys8 (Q × B.A) (DStd M n) M l)
          q R * hadAmp r R) = fun q => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * beta B H r x z' q := by
        funext q; exact phi_pos B H r x z' hz q
      rw [this, Kf_smul, c_sq]
    · rw [if_neg hz, if_neg hz, zero_add]
      have hz' : (z'.2 x).val = 0 := not_not.mp hz
      have : (fun q => ∑ R, Xf B ((z'.1, (z'.2, (H, (x, 1)))) : Sys8 (Q × B.A) (DStd M n) M l)
          q R * hadAmp r R) = fun q => ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-1 : ℂ) ^ (r x).val) *
            beta B H r x (flipEq x z') q := by
        funext q; exact phi_neg B H r x z' hz' q
      rw [this, Kf_smul, star_mul']
      have e : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-1 : ℂ) ^ (r x).val *
          (star ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * star ((-1 : ℂ) ^ (r x).val)) =
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * star ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ))) *
            ((-1 : ℂ) ^ (r x).val * star ((-1 : ℂ) ^ (r x).val)) := by ring
      rw [e, c_sq, sign_sq, mul_one]
  simp_rw [hpt]
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have hre : ∑ z' : (Q × B.A) × OutReg M l 1,
      (if (z'.2 x).val ≠ 0 then (0 : ℂ) else Kf (adv H r) (beta B H r x (flipEq x z'))) =
      ∑ z' : (Q × B.A) × OutReg M l 1,
      (if (z'.2 x).val ≠ 0 then Kf (adv H r) (beta B H r x z') else 0) := by
    rw [← (flipEq (Wk := Q × B.A) x).sum_comp]
    refine Finset.sum_congr rfl fun z' _ => ?_
    have hf : ((flipEq (Wk := Q × B.A) x z').2 x) = bxor (z'.2 x) 1 := by
      show flipR x z'.2 x = _
      unfold flipR; rw [Function.update_self]
    have hff : flipEq (Wk := Q × B.A) x (flipEq x z') = z' := (flipEq x).left_inv z'
    rw [hf, hff]
    by_cases hz : (z'.2 x).val ≠ 0
    · rw [if_pos hz, if_neg (fun h => h ((flip_val _).mpr hz))]
    · rw [if_neg hz, if_pos (fun h => hz ((flip_val _).mp h))]
  rw [hre]
  ring

end Flip


/-! ### Assembly helpers -/

section Asm

variable {Q : Type} [Fintype Q] [DecidableEq Q] [NeZero M] (B : AdvAlg Q M l n)
  (adv : DStd M n → OutReg M l 1 → Matrix Q Q ℂ)

lemma trace_diag {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) (Y : Matrix ι ι ℂ) :
    trace (diagonal d * Y * (diagonal d)ᴴ) = ∑ z, d z * Y z z * star (d z) := by
  unfold trace
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [diagonal_conjTranspose, Matrix.diag_apply, mul_diagonal, diagonal_mul]
  rfl

lemma trace_P5 (yH : DStd M n → Fin (2 ^ n))
    (Y : Matrix (Sys8 (Q × B.A) (DStd M n) M l) (Sys8 (Q × B.A) (DStd M n) M l) ℂ) :
    trace (piStep5 yH * Y * (piStep5 yH)ᴴ) =
      ∑ z, if z.2.2.2.2.val = 1 ∧ InYH yH z.2.2.1 z.2.2.2.1 then Y z z else 0 := by
  unfold trace
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Matrix.diag_apply, mul_apply, Finset.sum_eq_single z]
  · rw [mul_apply, Finset.sum_eq_single z]
    · unfold piStep5 InYH
      simp only [conjTranspose_apply, diagonal_apply_eq]
      split_ifs <;> simp_all
    · intro b _ hb
      unfold piStep5
      simp [diagonal_apply, Ne.symm hb]
    · simp
  · intro b _ hb
    unfold piStep5
    simp [conjTranspose_apply, diagonal_apply, hb, Ne.symm hb]
  · simp

lemma Y_entry (z : Sys8 (Q × B.A) (DStd M n) M l) :
    (Vm B * mixedAdvice B adv * (Vm B)ᴴ) z z =
      ((((Fintype.card (DStd M n) : ℝ) * Fintype.card (OutReg M l 1))⁻¹ : ℝ) : ℂ) *
        ∑ r, ((((Real.sqrt (Fintype.card (Tup M l) : ℝ))⁻¹) ^ 2 : ℝ) : ℂ) *
          Kf (adv z.2.2.1 r) (fun q => ∑ R, Xf B z q R * hadAmp r R) := by
  rw [mixedAdvice_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  exact rhs_r B adv r z

/-- Reindex the sum over the full system, keeping `B = 1`. -/
lemma sum_sys_B1 (F : Sys8 (Q × B.A) (DStd M n) M l → ℂ)
    (hF : ∀ z : Sys8 (Q × B.A) (DStd M n) M l, z.2.2.2.2.val ≠ 1 → F z = 0) :
    ∑ z, F z = ∑ H : DStd M n, ∑ x : Tup M l, ∑ z' : (Q × B.A) × OutReg M l 1,
      F (z'.1, (z'.2, (H, (x, 1)))) := by
  let e : Sys8 (Q × B.A) (DStd M n) M l ≃
      DStd M n × (Tup M l × (Fin (2 ^ 1) × ((Q × B.A) × OutReg M l 1))) :=
    { toFun := fun z => (z.2.2.1, (z.2.2.2.1, (z.2.2.2.2, (z.1, z.2.1))))
      invFun := fun p => (p.2.2.2.1, (p.2.2.2.2, (p.1, (p.2.1, p.2.2.1))))
      left_inv := fun z => rfl
      right_inv := fun p => rfl }
  rw [← Equiv.sum_comp e.symm F, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (1 : Fin (2 ^ 1))]
  · rfl
  · intro b _ hb
    refine Finset.sum_eq_zero fun z' _ => hF _ ?_
    intro h
    exact hb (Fin.ext (show b.val = (1 : Fin (2 ^ 1)).val from h))
  · intro h; exact absurd (Finset.mem_univ _) h

end Asm

end C95

open Matrix in
theorem solution {Q : Type} [Fintype Q] [DecidableEq Q] {M l n : ℕ} [NeZero M]
    (B : AdvAlg Q M l n) (yH : DStd M n → Fin (2 ^ n))
    (adv : DStd M n → OutReg M l 1 → Matrix Q Q ℂ) (hadv : ∀ H r, IsDensity (adv H r)) :
    avgFlipTest yH (B.steps.map AStep.toQStep)
        (fun H g => Matrix.kronecker (adv H g) (proj (ket B.a0))) =
      pFlipMixed B yH (mixedAdvice B adv) := by
  set c : ℝ := ((Fintype.card (DStd M n) : ℝ) * Fintype.card (OutReg M l 1))⁻¹ with hc
  set m : ℝ := (Fintype.card (Tup M l) : ℝ) with hm
  have hm0 : 0 < m := C95.card_tup_pos
  have hL : avgFlipTest yH (B.steps.map AStep.toQStep)
      (fun H g => Matrix.kronecker (adv H g) (proj (ket B.a0))) =
      ∑ H, ∑ g, ∑ x, (if InYH yH H x then c * m⁻¹ *
        (∑ z' : (Q × B.A) × OutReg M l 1,
          if (z'.2 x).val ≠ 0 then (C95.Kf (adv H g) (C95.beta B H g x z')).re else 0) else 0) := by
    unfold avgFlipTest avg
    rw [Fintype.card_prod, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    unfold flipTest
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : InYH yH H x
    · rw [if_pos hx, if_pos hx]
      unfold probIn
      rw [C95.runWrite_eq, Finset.sum_filter]
      have e : ∀ z' : (Q × B.A) × OutReg M l 1,
          (C95.Wm H B.steps * Matrix.kronecker (Matrix.kronecker (adv H g) (proj (ket B.a0)))
            (proj (ghatMinus g x)) * (C95.Wm H B.steps)ᴴ) z' z' =
            C95.Kf (adv H g) (C95.beta B H g x z') := fun z' =>
        C95.lhs_entry (C95.Wm H B.steps) (adv H g) B.a0 (ghatMinus g x) z'
      simp_rw [e]
      rw [hc, hm, Nat.cast_mul]
    · rw [if_neg hx, if_neg hx, mul_zero]
  have hR : pFlipMixed B yH (mixedAdvice B adv) =
      ∑ H, ∑ x, (if InYH yH H x then c * ((Real.sqrt m)⁻¹) ^ 2 *
        ∑ r, (∑ z' : (Q × B.A) × OutReg M l 1,
          if (z'.2 x).val ≠ 0 then (C95.Kf (adv H r) (C95.beta B H r x z')).re else 0) else 0) := by
    unfold pFlipMixed
    rw [C95.trace_red, C95.trace_P5]
    rw [C95.sum_sys_B1 B _ (fun z hz => if_neg (fun h => hz h.1))]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : InYH yH H x
    · rw [if_pos hx]
      have e1 : ∀ z' : (Q × B.A) × OutReg M l 1,
          (if ((1 : Fin (2 ^ 1)).val = 1 ∧ InYH yH H x) then
            (C95.Vm B * mixedAdvice B adv * (C95.Vm B)ᴴ) (z'.1, (z'.2, (H, (x, 1))))
              (z'.1, (z'.2, (H, (x, 1)))) else 0) =
          (c : ℂ) * ∑ r, ((((Real.sqrt m)⁻¹) ^ 2 : ℝ) : ℂ) *
            C95.Kf (adv H r) (fun q => ∑ R,
              C95.Xf B ((z'.1, (z'.2, (H, (x, 1)))) : Sys8 (Q × B.A) (DStd M n) M l) q R *
                hadAmp r R) := by
        intro z'
        rw [if_pos ⟨rfl, hx⟩, C95.Y_entry]
      simp_rw [e1]
      rw [← Finset.mul_sum]
      simp_rw [← Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [C95.flip_sum B adv H _ x]
      rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun z' _ => ?_
      split_ifs <;> simp
    · rw [if_neg hx]
      simp [hx]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : InYH yH H x
  · simp only [if_pos hx]
    rw [← Finset.mul_sum]
    congr 1
    rw [inv_pow, Real.sq_sqrt hm0.le]
  · simp only [if_neg hx, Finset.sum_const_zero]
