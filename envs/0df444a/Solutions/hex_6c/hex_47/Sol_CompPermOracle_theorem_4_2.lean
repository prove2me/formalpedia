-- Prove2me | solution 1 for CompPermOracle.theorem_4_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:11:34.493983+00:00
-- url     : https://prove2.me/submissions/0f542653-df6a-48fc-a72b-88f120fb7694
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_8b.hex_8a.Thm_CompPermOracle_proposition_4_8
import Theorems.hex_41.hex_0c.Thm_CompPermOracle_lemma_4_9
import Theorems.hex_b7.hex_03.Thm_CompPermOracle_lemma_4_10
import Theorems.hex_2d.hex_85.Thm_CompPermOracle_lemma_4_5

open CompPermOracle

set_option autoImplicit false

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace W31P

lemma ket_apply {X : Type} [DecidableEq X] (x y : X) :
    (ket x : Hil X) y = if y = x then 1 else 0 := by
  unfold ket; rw [PiLp.single_apply]

lemma ketBra_apply {X Y : Type} [Fintype X] [Fintype Y] (u : Hil Y) (v w : Hil X) :
    ketBra u v w = inner ℂ v w • u := by
  unfold ketBra
  rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

lemma inner_ket_left {X : Type} [Fintype X] [DecidableEq X] (x : X) (w : Hil X) :
    inner ℂ (ket x) w = w x := by
  unfold ket; rw [EuclideanSpace.inner_single_left]; simp

lemma ketTensor_apply {A X : Type} (u : Hil A) (v : Hil X) (p : A × X) :
    ketTensor u v p = u p.1 * v p.2 := rfl

lemma sum_apply' {X : Type} {I : Type} (s : Finset I) (f : I → Hil X) (x : X) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]

lemma expand {X : Type} [Fintype X] [DecidableEq X] (v : Hil X) :
    v = ∑ x, v x • ket x := by
  ext y
  rw [sum_apply']
  simp only [PiLp.smul_apply, ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

lemma clm_apply_eq_sum {X Y : Type} [Fintype X] [DecidableEq X]
    (S : Hil X →L[ℂ] Hil Y) (v : Hil X) : S v = ∑ x, v x • S (ket x) := by
  conv_lhs => rw [expand v]
  rw [map_sum]
  simp only [map_smul]

lemma opTensor_apply {A B X Y : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    [DecidableEq A] [DecidableEq X] (S : Hil A →L[ℂ] Hil B) (T : Hil X →L[ℂ] Hil Y)
    (Φ : Hil (A × X)) (b : B) (y : Y) :
    opTensor S T Φ (b, y) = ∑ p : A × X, Φ p * (S (ket p.1) b * T (ket p.2) y) := by
  unfold opTensor
  rw [ContinuousLinearMap.sum_apply, sum_apply']
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [ketBra_apply, inner_ket_left, PiLp.smul_apply, ketTensor_apply, smul_eq_mul]

/-- Slice along the first register: `(sliceL Φ r) a = Φ (a, r)`. -/
noncomputable def sliceL {C R : Type} (Φ : Hil (C × R)) (r : R) : Hil C :=
  WithLp.toLp 2 fun a => Φ (a, r)

lemma opTensor_one_right_apply {A B X : Type} [Fintype A] [Fintype B] [Fintype X]
    [DecidableEq A] [DecidableEq X] (S : Hil A →L[ℂ] Hil B) (Φ : Hil (A × X)) (b : B) (y : X) :
    opTensor S (1 : Hil X →L[ℂ] Hil X) Φ (b, y) = S (sliceL Φ y) b := by
  rw [opTensor_apply, clm_apply_eq_sum S (sliceL Φ y), sum_apply', Fintype.sum_prod_type]
  simp only [ContinuousLinearMap.one_apply, ket_apply]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_eq_single y]
  · simp [sliceL]
  · intro x _ hx; simp [Ne.symm hx]
  · simp

lemma opTensor_one_left_apply {A X Y : Type} [Fintype A] [Fintype X] [Fintype Y]
    [DecidableEq A] [DecidableEq X] (T : Hil X →L[ℂ] Hil Y) (Φ : Hil (A × X)) (a : A) (y : Y) :
    opTensor (1 : Hil A →L[ℂ] Hil A) T Φ (a, y) = T (regSlice Φ a) y := by
  rw [opTensor_apply, clm_apply_eq_sum T (regSlice Φ a), sum_apply', Fintype.sum_prod_type]
  simp only [ContinuousLinearMap.one_apply, ket_apply]
  rw [Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl (fun x _ => ?_)
    simp [regSlice]
  · intro b _ hb
    refine Finset.sum_eq_zero (fun x _ => ?_)
    simp [hb, Ne.symm hb]
  · simp

lemma norm_sq_eq_sum {X : Type} [Fintype X] (v : Hil X) : ‖v‖ ^ 2 = ∑ x, ‖v x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]

lemma norm_sq_prod {C R : Type} [Fintype C] [Fintype R] (Φ : Hil (C × R)) :
    ‖Φ‖ ^ 2 = ∑ c, ‖regSlice Φ c‖ ^ 2 := by
  rw [norm_sq_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [norm_sq_eq_sum]
  rfl

lemma norm_sq_prod' {C R : Type} [Fintype C] [Fintype R] (Φ : Hil (C × R)) :
    ‖Φ‖ ^ 2 = ∑ r, ‖sliceL Φ r‖ ^ 2 := by
  rw [norm_sq_eq_sum, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [norm_sq_eq_sum]
  rfl

end W31P

namespace W31P

lemma sliceL_opTensor {A B X : Type} [Fintype A] [Fintype B] [Fintype X]
    [DecidableEq A] [DecidableEq X] (S : Hil A →L[ℂ] Hil B) (Φ : Hil (A × X)) (y : X) :
    sliceL (opTensor S (1 : Hil X →L[ℂ] Hil X) Φ) y = S (sliceL Φ y) := by
  ext b
  show opTensor S (1 : Hil X →L[ℂ] Hil X) Φ (b, y) = _
  rw [opTensor_one_right_apply]

lemma regSlice_opTensor {A X Y : Type} [Fintype A] [Fintype X] [Fintype Y]
    [DecidableEq A] [DecidableEq X] (T : Hil X →L[ℂ] Hil Y) (Φ : Hil (A × X)) (a : A) :
    regSlice (opTensor (1 : Hil A →L[ℂ] Hil A) T Φ) a = T (regSlice Φ a) := by
  ext y
  show opTensor (1 : Hil A →L[ℂ] Hil A) T Φ (a, y) = _
  rw [opTensor_one_left_apply]

lemma sqrt_eq_of_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) : a = b := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]

lemma norm_opTensor_one_right {A B X : Type} [Fintype A] [Fintype B] [Fintype X]
    [DecidableEq A] [DecidableEq X] (S : Hil A →L[ℂ] Hil B) (hS : ∀ v, ‖S v‖ = ‖v‖)
    (Φ : Hil (A × X)) : ‖opTensor S (1 : Hil X →L[ℂ] Hil X) Φ‖ = ‖Φ‖ := by
  apply sqrt_eq_of_sq (norm_nonneg _) (norm_nonneg _)
  rw [norm_sq_prod', norm_sq_prod' Φ]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [sliceL_opTensor, hS]

lemma norm_opTensor_one_left {A X Y : Type} [Fintype A] [Fintype X] [Fintype Y]
    [DecidableEq A] [DecidableEq X] (T : Hil X →L[ℂ] Hil Y) (hT : ∀ v, ‖T v‖ = ‖v‖)
    (Φ : Hil (A × X)) : ‖opTensor (1 : Hil A →L[ℂ] Hil A) T Φ‖ = ‖Φ‖ := by
  apply sqrt_eq_of_sq (norm_nonneg _) (norm_nonneg _)
  rw [norm_sq_prod, norm_sq_prod Φ]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [regSlice_opTensor, hT]

lemma controlled_apply {C A B : Type} [Fintype C] [Fintype A] [Fintype B]
    [DecidableEq C] [DecidableEq A] (op : C → Hil A →L[ℂ] Hil B) (Φ : Hil (C × A))
    (c : C) (b : B) : controlled op Φ (c, b) = op c (regSlice Φ c) b := by
  unfold controlled
  rw [ContinuousLinearMap.sum_apply, sum_apply']
  simp only [opTensor_apply, ketBra_apply, inner_ket_left, PiLp.smul_apply, ket_apply,
    smul_eq_mul]
  rw [clm_apply_eq_sum (op c) (regSlice Φ c), sum_apply']
  rw [Finset.sum_eq_single c]
  · rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single c]
    · refine Finset.sum_congr rfl (fun x _ => ?_)
      simp [regSlice]
    · intro a _ ha
      refine Finset.sum_eq_zero (fun x _ => ?_)
      simp [ha, Ne.symm ha]
    · simp
  · intro c' _ hc'
    refine Finset.sum_eq_zero (fun p _ => ?_)
    simp [Ne.symm hc']
  · simp

lemma regSlice_controlled {C A B : Type} [Fintype C] [Fintype A] [Fintype B]
    [DecidableEq C] [DecidableEq A] (op : C → Hil A →L[ℂ] Hil B) (Φ : Hil (C × A)) (c : C) :
    regSlice (controlled op Φ) c = op c (regSlice Φ c) := by
  ext b
  show controlled op Φ (c, b) = _
  rw [controlled_apply]

lemma norm_controlled {C A B : Type} [Fintype C] [Fintype A] [Fintype B]
    [DecidableEq C] [DecidableEq A] (op : C → Hil A →L[ℂ] Hil B)
    (hop : ∀ c v, ‖op c v‖ = ‖v‖) (Φ : Hil (C × A)) : ‖controlled op Φ‖ = ‖Φ‖ := by
  apply sqrt_eq_of_sq (norm_nonneg _) (norm_nonneg _)
  rw [norm_sq_prod, norm_sq_prod Φ]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [regSlice_controlled, hop]

lemma swapOp_apply {N : ℕ} (z : Fin N) (u : Hil (Ans N)) (b : Ans N) :
    swapOp z u b = u (Equiv.swap none (some z) b) := by
  unfold swapOp
  rw [ContinuousLinearMap.sum_apply, sum_apply']
  simp only [ketBra_apply, inner_ket_left, PiLp.smul_apply, ket_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_eq_single (Equiv.swap none (some z) b)]
  · simp
  · intro a _ ha
    have : b ≠ Equiv.swap none (some z) a := by
      intro h; apply ha; rw [h, Equiv.swap_apply_self]
    simp [this]
  · simp

lemma norm_swapOp {N : ℕ} (z : Fin N) (u : Hil (Ans N)) : ‖swapOp z u‖ = ‖u‖ := by
  apply sqrt_eq_of_sq (norm_nonneg _) (norm_nonneg _)
  rw [norm_sq_eq_sum, norm_sq_eq_sum u]
  simp only [swapOp_apply]
  exact Equiv.sum_comp (Equiv.swap none (some z)) (fun b => ‖u b‖ ^ 2)

end W31P

namespace W31P

variable {N : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- Regrouping `Acc × R` as (direction, workspace) × (input, answer, `R`). -/
def eStep (N : ℕ) (W R : Type) : (Bool × W) × (Fin N × (Ans N × R)) ≃ Acc N W × R where
  toFun q := ((q.1.1, q.2.1, q.2.2.1, q.1.2), q.2.2.2)
  invFun c := ((c.1.1, c.1.2.2.2), (c.1.2.1, (c.1.2.2.1, c.2)))
  left_inv q := rfl
  right_inv c := rfl

lemma norm_oracleStep {R : Type} [Fintype R]
    (O : Bool → Hil (Fin N × (Ans N × R)) →L[ℂ] Hil (Fin N × (Ans N × R)))
    (hO : ∀ d v, ‖O d v‖ = ‖v‖) (ψ : Hil (Acc N W × R)) : ‖oracleStep O ψ‖ = ‖ψ‖ := by
  apply sqrt_eq_of_sq (norm_nonneg _) (norm_nonneg _)
  rw [norm_sq_eq_sum, norm_sq_eq_sum ψ]
  rw [← Equiv.sum_comp (eStep N W R), ← Equiv.sum_comp (eStep N W R) (fun c => ‖ψ c‖ ^ 2)]
  rw [Fintype.sum_prod_type (fun q : (Bool × W) × (Fin N × (Ans N × R)) =>
      ‖oracleStep O ψ (eStep N W R q)‖ ^ 2),
    Fintype.sum_prod_type (fun q : (Bool × W) × (Fin N × (Ans N × R)) =>
      ‖ψ (eStep N W R q)‖ ^ 2)]
  refine Finset.sum_congr rfl ?_
  intro dw _
  have h := hO dw.1 (WithLp.toLp 2 fun p : Fin N × (Ans N × R) =>
    ψ ((dw.1, p.1, p.2.1, dw.2), p.2.2))
  have h2 := congrArg (fun t => t ^ 2) h
  simp only [norm_sq_eq_sum] at h2
  exact h2

/-- Regrouping `Acc` as (direction, workspace) × (input, answer). -/
def eReal (N : ℕ) (W : Type) : (Bool × W) × (Fin N × Ans N) ≃ Acc N W where
  toFun q := (q.1.1, q.2.1, q.2.2, q.1.2)
  invFun c := ((c.1, c.2.2.2), (c.2.1, c.2.2.1))
  left_inv q := rfl
  right_inv c := rfl

lemma norm_swapOracle (φ : Equiv.Perm (Fin N)) (v : Hil (Fin N × Ans N)) :
    ‖swapOracle φ v‖ = ‖v‖ :=
  norm_controlled _ (fun x u => norm_swapOp _ u) v

lemma norm_swapOracleInv (φ : Equiv.Perm (Fin N)) (v : Hil (Fin N × Ans N)) :
    ‖swapOracleInv φ v‖ = ‖v‖ :=
  norm_controlled _ (fun x u => norm_swapOp _ u) v

lemma norm_realStep (φ : Equiv.Perm (Fin N)) (ψ : Hil (Acc N W)) :
    ‖realStep φ ψ‖ = ‖ψ‖ := by
  apply sqrt_eq_of_sq (norm_nonneg _) (norm_nonneg _)
  rw [norm_sq_eq_sum, norm_sq_eq_sum ψ]
  rw [← Equiv.sum_comp (eReal N W), ← Equiv.sum_comp (eReal N W) (fun c => ‖ψ c‖ ^ 2)]
  rw [Fintype.sum_prod_type (fun q : (Bool × W) × (Fin N × Ans N) =>
      ‖realStep φ ψ (eReal N W q)‖ ^ 2),
    Fintype.sum_prod_type (fun q : (Bool × W) × (Fin N × Ans N) => ‖ψ (eReal N W q)‖ ^ 2)]
  refine Finset.sum_congr rfl ?_
  intro dw _
  set v : Hil (Fin N × Ans N) := WithLp.toLp 2 fun p : Fin N × Ans N => ψ (dw.1, p.1, p.2, dw.2)
  have h : ‖(if dw.1 then swapOracleInv φ else swapOracle φ) v‖ = ‖v‖ := by
    split_ifs
    · exact norm_swapOracleInv φ v
    · exact norm_swapOracle φ v
  have h2 := congrArg (fun t => t ^ 2) h
  simp only [norm_sq_eq_sum] at h2
  exact h2

omit [DecidableEq W] in
lemma norm_Uop (A : Alg N W) (j : ℕ) (v : Hil (Acc N W)) : ‖A.Uop j v‖ = ‖v‖ := by
  unfold Alg.Uop
  exact (A.U j).norm_map v

lemma norm_realState (A : Alg N W) (φ : Equiv.Perm (Fin N)) : ∀ j, ‖realState A φ j‖ = 1
  | 0 => A.norm_init
  | j + 1 => by
    show ‖A.Uop j (realStep φ (realState A φ j))‖ = 1
    rw [norm_Uop, norm_realStep, norm_realState A φ j]

lemma norm_oracleRun {R : Type} [Fintype R] [DecidableEq R] (A : Alg N W)
    (O : Bool → Hil (Fin N × (Ans N × R)) →L[ℂ] Hil (Fin N × (Ans N × R)))
    (hO : ∀ d v, ‖O d v‖ = ‖v‖) (ψ₀ : Hil (Acc N W × R)) :
    ∀ j, ‖oracleRun A O ψ₀ j‖ = ‖ψ₀‖
  | 0 => rfl
  | j + 1 => by
    show ‖opTensor (A.Uop j) (1 : Hil R →L[ℂ] Hil R) (oracleStep O (oracleRun A O ψ₀ j))‖ = _
    rw [norm_opTensor_one_right _ (norm_Uop A j), norm_oracleStep O hO,
      norm_oracleRun A O hO ψ₀ j]

lemma norm_ketTensor {C R : Type} [Fintype C] [Fintype R] (u : Hil C) (v : Hil R) :
    ‖ketTensor u v‖ = ‖u‖ * ‖v‖ := by
  apply sqrt_eq_of_sq (norm_nonneg _) (by positivity)
  rw [mul_pow, norm_sq_eq_sum, norm_sq_eq_sum u, norm_sq_eq_sum v, Fintype.sum_prod_type,
    Finset.sum_mul]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [ketTensor_apply, norm_mul, mul_pow]

lemma norm_ket {X : Type} [DecidableEq X] [Fintype X] (x : X) : ‖(ket x : Hil X)‖ = 1 := by
  unfold ket; rw [EuclideanSpace.norm_single]; simp

end W31P

namespace W31P

variable {N : ℕ}

lemma addPair_apply {f : PartialPerm N} {x y : Fin N} (hx : NotInDom f x) (hy : NotInIm f y)
    (u : Fin N) : addPair f x y u = if u = x then some y else f u := by
  unfold addPair
  rw [dif_pos ⟨hx, hy⟩]
  rfl

lemma addPair_self {f : PartialPerm N} {x y : Fin N} (hx : NotInDom f x) (hy : NotInIm f y) :
    addPair f x y x = some y := by
  rw [addPair_apply hx hy]; simp

lemma addPair_ne_of_notInDom {f g : PartialPerm N} {x y : Fin N} (hx : NotInDom f x)
    (hy : NotInIm f y) (hg : NotInDom g x) : addPair f x y ≠ g := by
  intro h
  have h1 := addPair_self hx hy
  rw [h] at h1
  unfold NotInDom at hg
  rw [hg] at h1
  exact absurd h1 (by simp)

lemma addPair_inj {f g : PartialPerm N} {x y y' : Fin N} (hf : NotInDom f x)
    (hy : NotInIm f y) (hg : NotInDom g x) (hy' : NotInIm g y')
    (h : addPair f x y = addPair g x y') : f = g ∧ y = y' := by
  have hfun : ∀ u, addPair f x y u = addPair g x y' u := fun u => by rw [h]
  constructor
  · ext1 u
    by_cases hu : u = x
    · subst hu
      unfold NotInDom at hf hg
      rw [hf, hg]
    · have := hfun u
      rw [addPair_apply hf hy, addPair_apply hg hy', if_neg hu, if_neg hu] at this
      exact this
  · have := hfun x
    rw [addPair_self hf hy, addPair_self hg hy'] at this
    exact Option.some_injective _ this

lemma freeIm_nonempty {f : PartialPerm N} {x : Fin N} (hx : NotInDom f x) :
    (freeIm f).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hall : ∀ y, (f.symm y).isSome := by
    intro y
    by_contra hy
    have : y ∈ freeIm f := by
      unfold freeIm
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      unfold NotInIm
      simpa using hy
    rw [hne] at this
    simp at this
  set g : Fin N → Fin N := fun y => (f.symm y).get (hall y) with hg
  have hgspec : ∀ y, f (g y) = some y := by
    intro y
    have : f.symm y = some (g y) := by simp [hg]
    exact (f.inv _ _).mp this
  have hinj : Function.Injective g := by
    intro y y' hyy
    have h1 := hgspec y
    rw [hyy, hgspec y'] at h1
    exact (Option.some_injective _ h1).symm
  obtain ⟨y, hy⟩ := Finite.surjective_of_injective hinj x
  have := hgspec y
  rw [hy] at this
  unfold NotInDom at hx
  rw [hx] at this
  exact absurd this (by simp)

lemma plusState_apply (x : Fin N) (h g : PartialPerm N) :
    plusState x h g = ((Real.sqrt ((freeIm h).card : ℝ))⁻¹ : ℂ) *
      ∑ y ∈ freeIm h, (if g = addPair h x y then 1 else 0) := by
  unfold plusState
  rw [PiLp.smul_apply, sum_apply', smul_eq_mul]
  simp only [ket_apply]

/-- `v_h = |h⟩ − |+_{x,h}⟩`. -/
noncomputable def vh (x : Fin N) (h : PartialPerm N) : Hil (PartialPerm N) :=
  ket h - plusState x h

lemma inner_ket_plus {x : Fin N} {h g : PartialPerm N} (hh : NotInDom h x)
    (hg : NotInDom g x) : inner ℂ (ket g) (plusState x h) = 0 := by
  rw [inner_ket_left, plusState_apply]
  rw [Finset.sum_eq_zero, mul_zero]
  intro y hy
  have hy' : NotInIm h y := by simpa [freeIm] using hy
  rw [if_neg (Ne.symm (addPair_ne_of_notInDom hh hy' hg))]

lemma inner_plus_plus {x : Fin N} {h g : PartialPerm N} (hh : NotInDom h x)
    (hg : NotInDom g x) : inner ℂ (plusState x g) (plusState x h) = if g = h then 1 else 0 := by
  have hket : ∀ a b : PartialPerm N, inner ℂ (ket a : Hil (PartialPerm N)) (ket b) =
      if a = b then 1 else 0 := by
    intro a b; rw [inner_ket_left, ket_apply]
  unfold plusState
  rw [inner_smul_left, inner_smul_right, sum_inner]
  simp_rw [inner_sum, hket]
  by_cases hgh : g = h
  · subst hgh
    rw [if_pos rfl]
    have hcard : (0 : ℝ) < ((freeIm g).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (freeIm_nonempty hg)
    have hsum : ∑ y ∈ freeIm g, ∑ y' ∈ freeIm g,
        (if addPair g x y = addPair g x y' then (1 : ℂ) else 0) = ((freeIm g).card : ℂ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_congr rfl (fun y hy => ?_)
      have hy' : NotInIm g y := by simpa [freeIm] using hy
      rw [Finset.sum_eq_single y]
      · simp
      · intro y' hy'' hne
        have hy''' : NotInIm g y' := by simpa [freeIm] using hy''
        rw [if_neg]
        intro heq
        exact hne (addPair_inj hg hy' hg hy''' heq).2.symm
      · intro hy0; exact absurd hy hy0
    rw [hsum]
    have hs : ((Real.sqrt ((freeIm g).card : ℝ) : ℂ)) ^ 2 = ((freeIm g).card : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hcard.le]; simp
    have hs0 : ((Real.sqrt ((freeIm g).card : ℝ) : ℂ)) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hcard).ne'
    rw [map_inv₀, Complex.conj_ofReal]
    field_simp
    rw [hs]
  · rw [if_neg hgh]
    rw [Finset.sum_eq_zero, mul_zero, mul_zero]
    intro y hy
    refine Finset.sum_eq_zero (fun y' hy' => ?_)
    have h1 : NotInIm g y := by simpa [freeIm] using hy
    have h2 : NotInIm h y' := by simpa [freeIm] using hy'
    rw [if_neg]
    intro heq
    exact hgh (addPair_inj hg h1 hh h2 heq).1

lemma inner_vh {x : Fin N} {g h : PartialPerm N} (hg : NotInDom g x) (hh : NotInDom h x) :
    inner ℂ (vh x g) (vh x h) = if g = h then 2 else 0 := by
  unfold vh
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_ket_left, ket_apply,
    inner_ket_plus hh hg, inner_plus_plus hh hg]
  have h3 : inner ℂ (plusState x g) (ket h : Hil (PartialPerm N)) = 0 := by
    rw [← inner_conj_symm, inner_ket_plus hg hh, map_zero]
  rw [h3]
  by_cases hgh : g = h
  · subst hgh; simp; norm_num
  · simp [hgh, Ne.symm hgh]

lemma compressU_apply (x : Fin N) (v : Hil (PartialPerm N)) :
    compressU x v = v - ∑ h ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h x),
      inner ℂ (vh x h) v • vh x h := by
  unfold compressU
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, ContinuousLinearMap.sum_apply]
  simp only [ketBra_apply]
  rfl

lemma inner_compressU (x : Fin N) (u w : Hil (PartialPerm N)) :
    inner ℂ (compressU x u) (compressU x w) = inner ℂ u w := by
  rw [compressU_apply, compressU_apply]
  simp only [inner_sub_left, inner_sub_right, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right]
  have hin : ∀ i ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h x),
      ∑ j ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h x),
        (starRingEnd ℂ) (inner ℂ (vh x j) u) * inner ℂ (vh x j) (vh x i) =
        2 * (starRingEnd ℂ) (inner ℂ (vh x i) u) := by
    intro i hi
    have hi' : NotInDom i x := by simpa using hi
    rw [Finset.sum_eq_single i]
    · rw [inner_vh hi' hi', if_pos rfl]; ring
    · intro j hj hji
      have hj' : NotInDom j x := by simpa using hj
      rw [inner_vh hj' hi', if_neg hji]; ring
    · intro hi0; exact absurd hi hi0
  have h3 : ∑ i ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h x),
      inner ℂ (vh x i) w * (inner ℂ u (vh x i) -
        ∑ j ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h x),
          (starRingEnd ℂ) (inner ℂ (vh x j) u) * inner ℂ (vh x j) (vh x i)) =
      ∑ i ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h x),
      inner ℂ (vh x i) w * ((starRingEnd ℂ) (inner ℂ (vh x i) u) -
        2 * (starRingEnd ℂ) (inner ℂ (vh x i) u)) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [hin i hi]
    congr 2
    exact (inner_conj_symm _ _).symm
  rw [h3]
  have e : ∀ i, inner ℂ (vh x i) w * ((starRingEnd ℂ) (inner ℂ (vh x i) u) -
      2 * (starRingEnd ℂ) (inner ℂ (vh x i) u)) =
      -((starRingEnd ℂ) (inner ℂ (vh x i) u) * inner ℂ (vh x i) w) := fun i => by ring
  simp only [e, Finset.sum_neg_distrib]
  ring

lemma norm_compressU (x : Fin N) (v : Hil (PartialPerm N)) : ‖compressU x v‖ = ‖v‖ := by
  apply sqrt_eq_of_sq (norm_nonneg _) (norm_nonneg _)
  have h := inner_compressU x v v
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h

lemma compressU_adjoint (x : Fin N) :
    ContinuousLinearMap.adjoint (compressU x) = compressU x := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro u w
  rw [compressU_apply, compressU_apply]
  simp only [inner_sub_left, inner_sub_right, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right]
  congr 1
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [inner_conj_symm]
  ring

end W31P

namespace W31P

lemma clm_ext_ket {X Y : Type} [Fintype X] [DecidableEq X] (L L' : Hil X →L[ℂ] Hil Y)
    (h : ∀ x, L (ket x) = L' (ket x)) : L = L' := by
  ext1 v
  rw [clm_apply_eq_sum L v, clm_apply_eq_sum L' v]
  simp only [h]

lemma opTensor_ketTensor {A B X Y : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    [DecidableEq A] [DecidableEq X] (S : Hil A →L[ℂ] Hil B) (T : Hil X →L[ℂ] Hil Y)
    (u : Hil A) (w : Hil X) : opTensor S T (ketTensor u w) = ketTensor (S u) (T w) := by
  ext ⟨b, y⟩
  rw [opTensor_apply, ketTensor_apply, clm_apply_eq_sum S u, clm_apply_eq_sum T w,
    sum_apply', sum_apply', Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun x _ => ?_))
  simp only [ketTensor_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma ket_pair {A X : Type} [DecidableEq A] [DecidableEq X] (a : A) (x : X) :
    (ket (a, x) : Hil (A × X)) = ketTensor (ket a) (ket x) := by
  ext ⟨b, y⟩
  rw [ketTensor_apply, ket_apply, ket_apply, ket_apply]
  by_cases hb : b = a <;> by_cases hy : y = x <;> simp [hb, hy]

lemma opTensor_comp {A B C X Y Z : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype X]
    [Fintype Y] [Fintype Z] [DecidableEq A] [DecidableEq B] [DecidableEq X] [DecidableEq Y]
    (S : Hil B →L[ℂ] Hil C) (T : Hil Y →L[ℂ] Hil Z) (S' : Hil A →L[ℂ] Hil B)
    (T' : Hil X →L[ℂ] Hil Y) :
    (opTensor S T).comp (opTensor S' T') = opTensor (S.comp S') (T.comp T') := by
  apply clm_ext_ket
  rintro ⟨a, x⟩
  rw [ContinuousLinearMap.comp_apply, ket_pair, opTensor_ketTensor, opTensor_ketTensor,
    opTensor_ketTensor]
  rfl

variable {N : ℕ}

lemma assertL_ket (x y : Fin N) (g f : PartialPerm N) :
    assertL x y (ket g) f = if f = g ∧ g x = some y then 1 else 0 := by
  unfold assertL
  rw [ContinuousLinearMap.sum_apply, sum_apply']
  simp only [ketBra_apply, inner_ket_left, PiLp.smul_apply, ket_apply, smul_eq_mul]
  by_cases hg : g x = some y
  · rw [Finset.sum_eq_single g]
    · by_cases hf : f = g <;> simp [hf, hg]
    · intro b _ hb; simp [Ne.symm hb, hb]
    · intro hg'; simp [hg] at hg'
  · rw [Finset.sum_eq_zero]
    · simp [hg]
    · intro b hb
      have hb' : b x = some y := by simpa using hb
      have : g ≠ b := fun h => hg (h ▸ hb')
      simp [this, Ne.symm this]

lemma assertLBot_ket (x : Fin N) (g f : PartialPerm N) :
    assertLBot x (ket g) f = if f = g ∧ NotInDom g x then 1 else 0 := by
  unfold assertLBot
  rw [ContinuousLinearMap.sum_apply, sum_apply']
  simp only [ketBra_apply, inner_ket_left, PiLp.smul_apply, ket_apply, smul_eq_mul]
  by_cases hg : NotInDom g x
  · rw [Finset.sum_eq_single g]
    · by_cases hf : f = g <;> simp [hf, hg]
    · intro b _ hb; simp [Ne.symm hb, hb]
    · intro hg'; simp [hg] at hg'
  · rw [Finset.sum_eq_zero]
    · simp [hg]
    · intro b hb
      have hb' : NotInDom b x := by simpa using hb
      have : g ≠ b := fun h => hg (h ▸ hb')
      simp [this, Ne.symm this]

/-- The middle operator `M_x = I ⊗ Q_{x,⊥} + ∑_y S_y ⊗ Q_{x,y}`. -/
noncomputable def midOp (x : Fin N) : Hil (Ans N × PartialPerm N) →L[ℂ] Hil (Ans N × PartialPerm N) :=
  opTensor (1 : Hil (Ans N) →L[ℂ] Hil (Ans N)) (assertLBot x) +
    ∑ y : Fin N, opTensor (swapOp y) (assertL x y)

/-- The answer permutation selected by the database entry at `x`. -/
def tau (x : Fin N) (f : PartialPerm N) : Equiv.Perm (Ans N) :=
  match f x with
  | none => Equiv.refl _
  | some y => Equiv.swap none (some y)

lemma assertL_apply (x y : Fin N) (w : Hil (PartialPerm N)) (f : PartialPerm N) :
    assertL x y w f = if f x = some y then w f else 0 := by
  rw [clm_apply_eq_sum (assertL x y) w, sum_apply']
  simp only [PiLp.smul_apply, assertL_ket, smul_eq_mul]
  rw [Finset.sum_eq_single f]
  · by_cases h : f x = some y <;> simp [h]
  · intro b _ hb; simp [Ne.symm hb]
  · simp

lemma assertLBot_apply (x : Fin N) (w : Hil (PartialPerm N)) (f : PartialPerm N) :
    assertLBot x w f = if NotInDom f x then w f else 0 := by
  rw [clm_apply_eq_sum (assertLBot x) w, sum_apply']
  simp only [PiLp.smul_apply, assertLBot_ket, smul_eq_mul]
  rw [Finset.sum_eq_single f]
  · by_cases h : NotInDom f x <;> simp [h]
  · intro b _ hb; simp [Ne.symm hb]
  · simp

lemma opTensor_swap_assert_apply (x y : Fin N) (v : Hil (Ans N × PartialPerm N)) (a : Ans N)
    (f : PartialPerm N) : opTensor (swapOp y) (assertL x y) v (a, f) =
      if f x = some y then v (Equiv.swap none (some y) a, f) else 0 := by
  have hfac : opTensor (swapOp y) (assertL x y) =
      (opTensor (swapOp y) (1 : Hil (PartialPerm N) →L[ℂ] Hil (PartialPerm N))).comp
        (opTensor (1 : Hil (Ans N) →L[ℂ] Hil (Ans N)) (assertL x y)) := by
    rw [opTensor_comp]; rfl
  rw [hfac, ContinuousLinearMap.comp_apply, opTensor_one_right_apply, swapOp_apply]
  show opTensor (1 : Hil (Ans N) →L[ℂ] Hil (Ans N)) (assertL x y) v
    (Equiv.swap none (some y) a, f) = _
  rw [opTensor_one_left_apply, assertL_apply]
  rfl

lemma midOp_apply (x : Fin N) (v : Hil (Ans N × PartialPerm N)) (a : Ans N) (f : PartialPerm N) :
    midOp x v (a, f) = v (tau x f a, f) := by
  unfold midOp
  rw [ContinuousLinearMap.add_apply, PiLp.add_apply, ContinuousLinearMap.sum_apply, sum_apply',
    opTensor_one_left_apply, assertLBot_apply]
  simp only [opTensor_swap_assert_apply]
  unfold tau
  cases hf : f x with
  | none =>
    have hnd : NotInDom f x := hf
    rw [if_pos hnd, Finset.sum_eq_zero (fun y _ => by simp)]
    simp [regSlice]
  | some y₀ =>
    have hnd : ¬ NotInDom f x := by unfold NotInDom; rw [hf]; simp
    rw [if_neg hnd, zero_add, Finset.sum_eq_single y₀]
    · simp
    · intro y _ hy; simp [Ne.symm hy]
    · simp

lemma norm_midOp (x : Fin N) (v : Hil (Ans N × PartialPerm N)) : ‖midOp x v‖ = ‖v‖ := by
  apply sqrt_eq_of_sq (norm_nonneg _) (norm_nonneg _)
  rw [norm_sq_prod', norm_sq_prod' v]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  rw [norm_sq_eq_sum, norm_sq_eq_sum]
  simp only [sliceL]
  show ∑ a, ‖midOp x v (a, f)‖ ^ 2 = ∑ a, ‖v (a, f)‖ ^ 2
  simp only [midOp_apply]
  exact Equiv.sum_comp (tau x f) (fun a => ‖v (a, f)‖ ^ 2)

lemma cpOAt_eq (x : Fin N) : cpOAt x =
    (opTensor (1 : Hil (Ans N) →L[ℂ] Hil (Ans N)) (compressU x)).comp
      ((midOp x).comp (opTensor (1 : Hil (Ans N) →L[ℂ] Hil (Ans N)) (compressU x))) := by
  unfold cpOAt midOp compMBot compM
  rw [compressU_adjoint]
  rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, ContinuousLinearMap.finsetSum_comp,
    ContinuousLinearMap.comp_finsetSum]
  rw [opTensor_comp, opTensor_comp]
  congr 1
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [opTensor_comp, opTensor_comp]
  rfl

lemma norm_cpOAt (x : Fin N) (v : Hil (Ans N × PartialPerm N)) : ‖cpOAt x v‖ = ‖v‖ := by
  rw [cpOAt_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    norm_opTensor_one_left _ (norm_compressU x), norm_midOp,
    norm_opTensor_one_left _ (norm_compressU x)]

end W31P

namespace W31P

variable {N : ℕ} {W : Type} [Fintype W] [DecidableEq W]

lemma flipL_apply (w : Hil (PartialPerm N)) (g : PartialPerm N) : flipL w g = w g.symm := by
  unfold flipL
  rw [ContinuousLinearMap.sum_apply, sum_apply']
  simp only [ketBra_apply, inner_ket_left, PiLp.smul_apply, ket_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_eq_single g.symm]
  · simp
  · intro b _ hb
    have : g ≠ b.symm := by intro h; apply hb; rw [h, PEquiv.symm_symm]
    simp [this]
  · simp

/-- `PEquiv.symm` as an involutive permutation of partial permutations. -/
def symmEquiv (N : ℕ) : PartialPerm N ≃ PartialPerm N where
  toFun f := f.symm
  invFun f := f.symm
  left_inv f := PEquiv.symm_symm f
  right_inv f := PEquiv.symm_symm f

lemma norm_flipL (w : Hil (PartialPerm N)) : ‖flipL w‖ = ‖w‖ := by
  apply sqrt_eq_of_sq (norm_nonneg _) (norm_nonneg _)
  rw [norm_sq_eq_sum, norm_sq_eq_sum w]
  simp only [flipL_apply]
  exact Equiv.sum_comp (symmEquiv N) (fun g => ‖w g‖ ^ 2)

lemma norm_cpOInvAt (y : Fin N) (v : Hil (Ans N × PartialPerm N)) : ‖cpOInvAt y v‖ = ‖v‖ := by
  unfold cpOInvAt
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    norm_opTensor_one_left _ norm_flipL, norm_cpOAt, norm_opTensor_one_left _ norm_flipL]

lemma norm_cpOCtl (v : Hil (Fin N × (Ans N × PartialPerm N))) : ‖cpOCtl v‖ = ‖v‖ :=
  norm_controlled _ (fun x u => norm_cpOAt x u) v

lemma norm_cpOInvCtl (v : Hil (Fin N × (Ans N × PartialPerm N))) : ‖cpOInvCtl v‖ = ‖v‖ :=
  norm_controlled _ (fun x u => norm_cpOInvAt x u) v

lemma norm_compressedState (A : Alg N W) (j : ℕ) : ‖compressedState A j‖ = 1 := by
  unfold compressedState
  rw [norm_oracleRun A _ (fun d v => by
    cases d
    · exact norm_cpOCtl v
    · exact norm_cpOInvCtl v)]
  rw [norm_ketTensor, A.norm_init, norm_ket, one_mul]

/-- Acceptance probability of a joint state (database ignored). -/
noncomputable def accP {R : Type} [Fintype R] (A : Alg N W) (Φ : Hil (Acc N W × R)) : ℝ :=
  ∑ c ∈ A.accept, ∑ r, ‖Φ (c, r)‖ ^ 2

/-- The restriction of a joint state to accepting basis states. -/
noncomputable def accVec {R : Type} [Fintype R] (A : Alg N W) (Φ : Hil (Acc N W × R)) :
    Hil (Acc N W × R) :=
  WithLp.toLp 2 fun i => if i.1 ∈ A.accept then Φ i else 0

lemma norm_accVec_sq {R : Type} [Fintype R] (A : Alg N W) (Φ : Hil (Acc N W × R)) :
    ‖accVec A Φ‖ ^ 2 = accP A Φ := by
  rw [norm_sq_eq_sum, Fintype.sum_prod_type]
  unfold accP
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c => c ∈ A.accept)]
  have h1 : Finset.univ.filter (fun c => c ∈ A.accept) = A.accept := by
    ext c; simp
  rw [h1]
  have h2 : ∑ c ∈ Finset.univ.filter (fun c => c ∉ A.accept), ∑ r, ‖accVec A Φ (c, r)‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero (fun c hc => Finset.sum_eq_zero (fun r _ => ?_))
    have hc' : c ∉ A.accept := by simpa using hc
    simp [accVec, hc']
  rw [h2, add_zero]
  refine Finset.sum_congr rfl (fun c hc => Finset.sum_congr rfl (fun r _ => ?_))
  simp [accVec, hc]

lemma accVec_sub {R : Type} [Fintype R] (A : Alg N W) (a b : Hil (Acc N W × R)) :
    accVec A a - accVec A b = accVec A (a - b) := by
  ext i
  simp only [accVec, PiLp.sub_apply]
  split_ifs <;> simp

lemma norm_accVec_le {R : Type} [Fintype R] (A : Alg N W) (a : Hil (Acc N W × R)) :
    ‖accVec A a‖ ≤ ‖a‖ := by
  have h : ‖accVec A a‖ ^ 2 ≤ ‖a‖ ^ 2 := by
    rw [norm_sq_eq_sum, norm_sq_eq_sum a]
    refine Finset.sum_le_sum (fun i _ => ?_)
    simp only [accVec]
    split_ifs
    · exact le_rfl
    · simp
  nlinarith [norm_nonneg (accVec A a), norm_nonneg a]

lemma accP_diff {R : Type} [Fintype R] (A : Alg N W) (a b : Hil (Acc N W × R)) :
    |accP A a - accP A b| ≤ ‖a - b‖ * (‖a‖ + ‖b‖) := by
  rw [← norm_accVec_sq, ← norm_accVec_sq]
  have h1 : |‖accVec A a‖ - ‖accVec A b‖| ≤ ‖a - b‖ := by
    calc |‖accVec A a‖ - ‖accVec A b‖| ≤ ‖accVec A a - accVec A b‖ := abs_norm_sub_norm_le _ _
      _ = ‖accVec A (a - b)‖ := by rw [accVec_sub]
      _ ≤ ‖a - b‖ := norm_accVec_le A _
  have h2 : ‖accVec A a‖ + ‖accVec A b‖ ≤ ‖a‖ + ‖b‖ :=
    add_le_add (norm_accVec_le A a) (norm_accVec_le A b)
  have hfac : ‖accVec A a‖ ^ 2 - ‖accVec A b‖ ^ 2 =
      (‖accVec A a‖ - ‖accVec A b‖) * (‖accVec A a‖ + ‖accVec A b‖) := by ring
  rw [hfac, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖accVec A a‖ + ‖accVec A b‖)]
  exact mul_le_mul h1 h2 (by positivity) (norm_nonneg _)

lemma accP_nonneg {R : Type} [Fintype R] (A : Alg N W) (a : Hil (Acc N W × R)) :
    0 ≤ accP A a := by
  rw [← norm_accVec_sq]; positivity

lemma accP_le {R : Type} [Fintype R] (A : Alg N W) (a : Hil (Acc N W × R)) :
    accP A a ≤ ‖a‖ ^ 2 := by
  rw [← norm_accVec_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_accVec_le A a) 2

end W31P

namespace W31P

variable {N : ℕ}

lemma norm_sq_sum_orth {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : Type}
    (s : Finset ι) (a : ι → E) (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → inner ℂ (a i) (a j) = 0) :
    ‖∑ i ∈ s, a i‖ ^ 2 = ∑ i ∈ s, ‖a i‖ ^ 2 := by
  have h1 : inner ℂ (∑ i ∈ s, a i) (∑ i ∈ s, a i) = ∑ i ∈ s, inner ℂ (a i) (a i) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [inner_sum, Finset.sum_eq_single i]
    · intro j hj hji; exact h i hi j hj (Ne.symm hji)
    · intro hi'; exact absurd hi hi'
  have h2 := congrArg Complex.re h1
  rw [inner_self_eq_norm_sq_to_K, Complex.re_sum] at h2
  simp only [inner_self_eq_norm_sq_to_K] at h2
  exact_mod_cast h2

lemma Hle_mono (r : ℕ) : Hle N r ≤ Hle N (r + 1) := by
  unfold Hle
  apply Submodule.span_mono
  rintro v ⟨f, hf, rfl⟩
  exact ⟨f, by omega, rfl⟩

lemma Hle_mono' {r s : ℕ} (h : r ≤ s) : Hle N r ≤ Hle N s := by
  induction s with
  | zero => have : r = 0 := by omega
            subst this; exact le_rfl
  | succ s ih =>
    rcases Nat.lt_or_ge r (s + 1) with h' | h'
    · exact le_trans (ih (by omega)) (Hle_mono s)
    · have : r = s + 1 := by omega
      subst this; exact le_rfl

lemma Hlevel_le_Hle (r : ℕ) : Hlevel N r ≤ Hle N r := by
  cases r with
  | zero => exact le_rfl
  | succ r => exact inf_le_left

/-- `Π_{≤ r+1} = Π_{≤ r} + Π_{r+1}`. -/
lemma ProjLe_succ (r : ℕ) : ProjLe N (r + 1) = ProjLe N r + ProjLevel N (r + 1) := by
  ext1 v
  rw [ContinuousLinearMap.add_apply]
  unfold ProjLe ProjLevel Hlevel
  have hK : (Hle N r).starProjection v ∈ Hle N (r + 1) :=
    Hle_mono r (Submodule.starProjection_apply_mem _ _)
  have key : (Hle N (r + 1) ⊓ (Hle N r)ᗮ).starProjection v =
      (Hle N (r + 1)).starProjection v - (Hle N r).starProjection v := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · refine ⟨Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ _) hK, ?_⟩
      show _ ∈ (Hle N r)ᗮ
      rw [Submodule.mem_orthogonal]
      intro k hk
      rw [inner_sub_right, ← Submodule.inner_starProjection_left_eq_right,
        ← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr (Hle_mono r hk),
        Submodule.starProjection_eq_self_iff.mpr hk, sub_self]
    · intro w hw
      rw [inner_eq_zero_symm]
      obtain ⟨hw1, hw2⟩ := hw
      have e1 : inner ℂ w (v - (Hle N (r + 1)).starProjection v) = 0 := by
        rw [inner_sub_right, ← Submodule.inner_starProjection_left_eq_right,
          Submodule.starProjection_eq_self_iff.mpr hw1, sub_self]
      have e2 : inner ℂ w ((Hle N r).starProjection v) = 0 :=
        (Submodule.mem_orthogonal' _ _).mp hw2 _ (Submodule.starProjection_apply_mem _ _)
      have : v - ((Hle N (r + 1)).starProjection v - (Hle N r).starProjection v) =
          (v - (Hle N (r + 1)).starProjection v) + (Hle N r).starProjection v := by abel
      rw [this, inner_add_right, e1, e2, add_zero]
  rw [key]
  abel

lemma ProjLe_eq_sum (t : ℕ) : ProjLe N t = ∑ s ∈ Finset.range (t + 1), ProjLevel N s := by
  induction t with
  | zero => simp [ProjLe, ProjLevel, Hlevel]
  | succ t ih => rw [ProjLe_succ, ih, Finset.sum_range_succ _ (t + 1)]

end W31P

namespace W31P

variable {N : ℕ}

/-- The restriction of a permutation to all points except `x₀`. -/
def dropOne (φ : Equiv.Perm (Fin N)) (x₀ : Fin N) : PartialPerm N where
  toFun x := if x = x₀ then none else some (φ x)
  invFun y := if y = φ x₀ then none else some (φ.symm y)
  inv := by
    intro x y
    by_cases hx : x = x₀
    · subst hx
      simp only [if_true, reduceCtorEq, iff_false]
      split_ifs with hy
      · simp
      · intro h
        apply hy
        have := Option.some_injective _ h
        rw [← this]; simp
    · simp only [hx, if_false, Option.some.injEq]
      split_ifs with hy
      · simp only [reduceCtorEq, false_iff]
        intro h
        apply hx
        exact φ.injective (h.trans hy)
      · constructor
        · intro h
          have h' := Option.some_injective _ h
          rw [← h']; simp
        · intro h; rw [← h]; simp

lemma dropOne_apply (φ : Equiv.Perm (Fin N)) (x₀ x : Fin N) :
    dropOne φ x₀ x = if x = x₀ then none else some (φ x) := rfl

lemma size_dropOne (φ : Equiv.Perm (Fin N)) (x₀ : Fin N) : size (dropOne φ x₀) = N - 1 := by
  unfold size
  have : (Finset.univ.filter fun x => ¬ NotInDom (dropOne φ x₀) x) = Finset.univ.erase x₀ := by
    ext x
    rw [Finset.mem_filter, Finset.mem_erase]
    unfold NotInDom
    rw [dropOne_apply]
    by_cases h : x = x₀ <;> simp [h]
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

lemma completion_dropOne (φ : Equiv.Perm (Fin N)) (x₀ : Fin N) :
    completion (dropOne φ x₀) = ket φ := by
  unfold completion
  have hset : (Finset.univ.filter fun ψ : Equiv.Perm (Fin N) =>
      ∀ x y, dropOne φ x₀ x = some y → ψ x = y) = {φ} := by
    ext ψ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      have hne : ∀ x, x ≠ x₀ → ψ x = φ x := by
        intro x hx; apply h x; rw [dropOne_apply, if_neg hx]
      ext1 x
      by_cases hx : x = x₀
      · subst hx
        obtain ⟨w, hw⟩ := φ.surjective (ψ x)
        by_cases hwx : w = x
        · rw [← hw, hwx]
        · have := hne w hwx
          rw [hw] at this
          exact absurd (ψ.injective this) hwx
      · exact hne x hx
    · rintro rfl x y hxy
      rw [dropOne_apply] at hxy
      split_ifs at hxy
      exact Option.some_injective _ hxy
  rw [hset, Finset.sum_singleton, size_dropOne]
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact Fin.elim0 x₀)
  have : N - (N - 1) = 1 := by omega
  rw [this]
  simp

lemma Hle_top (hN : 1 ≤ N) : Hle N (N - 1) = ⊤ := by
  rw [eq_top_iff]
  rintro v -
  rw [expand v]
  refine Submodule.sum_mem _ (fun φ _ => Submodule.smul_mem _ _ ?_)
  have x₀ : Fin N := ⟨0, by omega⟩
  rw [← completion_dropOne φ x₀]
  exact Submodule.subset_span ⟨dropOne φ x₀, by rw [size_dropOne], rfl⟩

lemma ProjLe_top (hN : 1 ≤ N) : ProjLe N (N - 1) = 1 := by
  ext1 v
  unfold ProjLe
  rw [ContinuousLinearMap.one_apply, Submodule.starProjection_eq_self_iff, Hle_top hN]
  trivial

lemma sum_ProjLevel (hN : 1 ≤ N) : ∑ s ∈ Finset.range N, ProjLevel N s = 1 := by
  have h := ProjLe_eq_sum (N := N) (N - 1)
  rw [ProjLe_top hN, show N - 1 + 1 = N by omega] at h
  exact h.symm

lemma Hlevel_bot {r : ℕ} (hr : N ≤ r) (hN : 1 ≤ N) : Hlevel N r = ⊥ := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  show Hle N (r' + 1) ⊓ (Hle N r')ᗮ = ⊥
  have : Hle N r' = ⊤ := by
    rw [eq_top_iff, ← Hle_top hN]; exact Hle_mono' (by omega)
  rw [this, Submodule.top_orthogonal_eq_bot, inf_bot_eq]

end W31P

namespace W31P

variable {N : ℕ}

lemma level_orth {r s : ℕ} (h : r < s) {ψ φ : Hil (Equiv.Perm (Fin N))} (hψ : ψ ∈ Hlevel N r)
    (hφ : φ ∈ Hlevel N s) : inner ℂ ψ φ = 0 := by
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have hφ' : φ ∈ (Hle N s')ᗮ := hφ.2
  have hψ' : ψ ∈ Hle N s' := Hle_mono' (by omega) (Hlevel_le_Hle r hψ)
  rw [inner_eq_zero_symm]
  exact (Submodule.mem_orthogonal' _ _).mp hφ' ψ hψ'

lemma level_orth' {r s : ℕ} (h : r ≠ s) {ψ φ : Hil (Equiv.Perm (Fin N))} (hψ : ψ ∈ Hlevel N r)
    (hφ : φ ∈ Hlevel N s) : inner ℂ ψ φ = 0 := by
  rcases Nat.lt_or_gt_of_ne h with h' | h'
  · exact level_orth h' hψ hφ
  · rw [inner_eq_zero_symm]; exact level_orth h' hφ hψ

lemma ProjLevel_mem (r : ℕ) (v : Hil (Equiv.Perm (Fin N))) : ProjLevel N r v ∈ Hlevel N r :=
  Submodule.starProjection_apply_mem _ _

lemma ProjLevel_idem (r : ℕ) (v : Hil (Equiv.Perm (Fin N))) :
    ProjLevel N r (ProjLevel N r v) = ProjLevel N r v := by
  unfold ProjLevel
  rw [Submodule.starProjection_eq_self_iff]
  exact Submodule.starProjection_apply_mem _ _

lemma ProjLevel_of_mem {r : ℕ} {v : Hil (Equiv.Perm (Fin N))} (hv : v ∈ Hlevel N r) :
    ProjLevel N r v = v := by
  unfold ProjLevel; rw [Submodule.starProjection_eq_self_iff]; exact hv

lemma ProjLevel_of_mem_ne {r s : ℕ} (h : r ≠ s) {v : Hil (Equiv.Perm (Fin N))}
    (hv : v ∈ Hlevel N r) : ProjLevel N s v = 0 := by
  unfold ProjLevel
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.zero_mem _)
  intro u hu
  rw [sub_zero]
  exact level_orth' h hv hu

lemma Lsub_coord {r : ℕ} {a : Hil (PartialPerm N)} (ha : a ∈ Lsub N r) (g : PartialPerm N)
    (hg : size g ≠ r) : a g = 0 := by
  unfold Lsub at ha
  induction ha using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨f, hf, rfl⟩ := hv
    rw [ket_apply, if_neg]
    intro h; subst h; exact hg hf
  | zero => simp
  | add x y _ _ hx hy => rw [PiLp.add_apply, hx, hy, add_zero]
  | smul c x _ hx => rw [PiLp.smul_apply, hx, smul_zero]

lemma Lsub_orth {r s : ℕ} (h : r ≠ s) {a b : Hil (PartialPerm N)} (ha : a ∈ Lsub N r)
    (hb : b ∈ Lsub N s) : inner ℂ a b = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero (fun g _ => ?_)
  by_cases hg : size g = r
  · rw [Lsub_coord hb g (by omega)]; simp
  · rw [Lsub_coord ha g hg]; simp

lemma synth_ket (r : ℕ) (g : PartialPerm N) :
    synth N r (ket g) = if size g = r then completion g else 0 := by
  unfold synth
  rw [ContinuousLinearMap.sum_apply]
  simp only [ketBra_apply, inner_ket_left, ket_apply]
  by_cases hg : size g = r
  · rw [if_pos hg, Finset.sum_eq_single g]
    · simp
    · intro f _ hf; simp [hf]
    · intro hg'; simp [levelSet, hg] at hg'
  · rw [if_neg hg, Finset.sum_eq_zero]
    intro f hf
    have hf' : size f = r := by simpa [levelSet] using hf
    have : g ≠ f := by intro h; subst h; exact hg hf'
    simp [this, Ne.symm this]

lemma adjSynth_mem (r : ℕ) (w : Hil (Equiv.Perm (Fin N))) :
    ContinuousLinearMap.adjoint (synth N r) w ∈ Lsub N r := by
  set u := ContinuousLinearMap.adjoint (synth N r) w
  rw [expand u]
  refine Submodule.sum_mem _ (fun g _ => ?_)
  by_cases hg : size g = r
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, hg, rfl⟩)
  · have : u g = 0 := by
      rw [← inner_ket_left, ContinuousLinearMap.adjoint_inner_right, synth_ket, if_neg hg,
        inner_zero_left]
    rw [this, zero_smul]
    exact Submodule.zero_mem _

lemma adjGam_mem (r : ℕ) (w : Hil (Equiv.Perm (Fin N))) :
    ContinuousLinearMap.adjoint (Gam N r) w ∈ Lsub N r := by
  unfold Gam
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply]
  exact adjSynth_mem r _

lemma Vtr_mem (r : ℕ) (w : Hil (Equiv.Perm (Fin N))) : Vtr N r w ∈ Lsub N r := by
  unfold Vtr; rw [ContinuousLinearMap.comp_apply]; exact adjGam_mem r _

lemma Vr_mem (r : ℕ) (w : Hil (Equiv.Perm (Fin N))) : Vr N r w ∈ Lsub N r := by
  unfold Vr; rw [ContinuousLinearMap.comp_apply]; exact adjGam_mem r _

lemma Vtmap_apply (ψ : Hil (Equiv.Perm (Fin N))) :
    Vtmap N ψ = ∑ r ∈ Finset.range N, Vtr N r (ProjLevel N r ψ) := by
  unfold Vtmap; rw [ContinuousLinearMap.sum_apply]; rfl

lemma Vmap_apply (ψ : Hil (Equiv.Perm (Fin N))) :
    Vmap N ψ = ∑ r ∈ Finset.range N, Vr N r (ProjLevel N r ψ) := by
  unfold Vmap; rw [ContinuousLinearMap.sum_apply]; rfl

lemma norm_sq_levels (hN : 1 ≤ N) (ψ : Hil (Equiv.Perm (Fin N))) :
    ∑ r ∈ Finset.range N, ‖ProjLevel N r ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  have h1 : ψ = ∑ r ∈ Finset.range N, ProjLevel N r ψ := by
    rw [← ContinuousLinearMap.sum_apply, sum_ProjLevel hN]; rfl
  conv_rhs => rw [h1]
  rw [norm_sq_sum_orth]
  intro i _ j _ hij
  exact level_orth' hij (ProjLevel_mem i ψ) (ProjLevel_mem j ψ)

lemma norm_Vtr_level (r : ℕ) (v : Hil (Equiv.Perm (Fin N))) :
    ‖Vtr N r (ProjLevel N r v)‖ = ‖ProjLevel N r v‖ := by
  have hD := (lemma_4_10 (N := N) (r := r)).2.2.2.1
  have h : inner ℂ (Vtr N r (ProjLevel N r v)) (Vtr N r (ProjLevel N r v)) =
      inner ℂ (ProjLevel N r v) (ProjLevel N r v) := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply, hD,
      ProjLevel_idem]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  apply sqrt_eq_of_sq (norm_nonneg _) (norm_nonneg _)
  exact_mod_cast h

lemma Vtmap_isometry (hN : 1 ≤ N) (ψ : Hil (Equiv.Perm (Fin N))) : ‖Vtmap N ψ‖ = ‖ψ‖ := by
  apply sqrt_eq_of_sq (norm_nonneg _) (norm_nonneg _)
  rw [Vtmap_apply, norm_sq_sum_orth, ← norm_sq_levels hN ψ]
  · refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [norm_Vtr_level]
  · intro i _ j _ hij
    exact Lsub_orth hij (Vtr_mem i _) (Vtr_mem j _)

lemma Vtmap_level (hN : 1 ≤ N) (r : ℕ) (ψ : Hil (Equiv.Perm (Fin N))) (hψ : ψ ∈ Hlevel N r) :
    Vtmap N ψ ∈ Lsub N r := by
  by_cases hr : r < N
  · rw [Vtmap_apply, Finset.sum_eq_single r]
    · rw [ProjLevel_of_mem hψ]; exact Vtr_mem r ψ
    · intro s _ hs; rw [ProjLevel_of_mem_ne (Ne.symm hs) hψ, map_zero]
    · intro hr'; exact absurd (Finset.mem_range.mpr hr) hr'
  · rw [Hlevel_bot (by omega) hN] at hψ
    rw [(Submodule.mem_bot ℂ).mp hψ, map_zero]
    exact Submodule.zero_mem _

end W31P

namespace W31P

open scoped ComplexOrder

variable {N : ℕ}

lemma size_eq_zero_iff (f : PartialPerm N) : size f = 0 ↔ f = ⊥ := by
  constructor
  · intro h
    unfold size at h
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
    ext1 x
    have := h (Finset.mem_univ x)
    unfold NotInDom at this
    push Not at this
    rw [this]; rfl
  · rintro rfl
    unfold size
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _
    unfold NotInDom
    simp

lemma completion_bot : completion (⊥ : PartialPerm N) = uniformPerm N := by
  unfold completion uniformPerm
  rw [(size_eq_zero_iff (⊥ : PartialPerm N)).mpr rfl, Nat.sub_zero]
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext φ
  simp

lemma uniformPerm_mem : uniformPerm N ∈ Hlevel N 0 := by
  rw [← completion_bot]
  exact Submodule.subset_span ⟨⊥, by rw [(size_eq_zero_iff _).mpr rfl], rfl⟩

lemma norm_uniformPerm : ‖uniformPerm N‖ = 1 := by
  apply sqrt_eq_of_sq (norm_nonneg _) zero_le_one
  unfold uniformPerm
  rw [norm_smul, mul_pow, norm_sq_eq_sum]
  have h1 : ∀ φ : Equiv.Perm (Fin N), ‖(∑ ψ : Equiv.Perm (Fin N), (ket ψ : Hil (Equiv.Perm (Fin N)))) φ‖ ^ 2 = 1 := by
    intro φ
    rw [sum_apply']
    simp only [ket_apply]
    rw [Finset.sum_ite_eq]
    simp
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  have hf : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt hf.le, one_pow, inv_mul_cancel₀ hf.ne']

lemma Lsub_zero_eq {a : Hil (PartialPerm N)} (ha : a ∈ Lsub N 0) : a = a ⊥ • ket ⊥ := by
  conv_lhs => rw [expand a]
  rw [Finset.sum_eq_single ⊥]
  · intro g _ hg
    rw [Lsub_coord ha g (fun h => hg ((size_eq_zero_iff g).mp h)), zero_smul]
  · simp

lemma Vtmap_uniform (hN : 1 ≤ N) : Vtmap N (uniformPerm N) = ket ⊥ := by
  set S := uniformPerm N
  have hS : S ∈ Hlevel N 0 := uniformPerm_mem
  have hV : Vtmap N S = Vtr N 0 S := by
    rw [Vtmap_apply, Finset.sum_eq_single 0]
    · rw [ProjLevel_of_mem hS]
    · intro s _ hs; rw [ProjLevel_of_mem_ne (Ne.symm hs) hS, map_zero]
    · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
  have hmem := Vtmap_level hN 0 S hS
  have heq := Lsub_zero_eq hmem
  set c := Vtmap N S ⊥ with hc
  -- the coefficient is a nonnegative real
  have hGam : Gam N 0 (ket ⊥) = S := by
    unfold Gam
    rw [ContinuousLinearMap.comp_apply, synth_ket, if_pos ((size_eq_zero_iff _).mpr rfl),
      completion_bot, ProjLevel_of_mem hS]
  have hcval : c = inner ℂ S (GramInvSqrt N 0 S) := by
    rw [hc, hV, ← inner_ket_left]
    unfold Vtr
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, hGam]
  have hpos : (GramInvSqrt N 0).IsPositive := by
    rw [← ContinuousLinearMap.nonneg_iff_isPositive]
    unfold GramInvSqrt
    exact cfc_nonneg (fun x _ => inv_nonneg.mpr (Real.sqrt_nonneg x))
  have hc0 : 0 ≤ c := by rw [hcval]; exact hpos.inner_nonneg_right S
  have hnorm : ‖c‖ = 1 := by
    have h1 : ‖Vtmap N S‖ = 1 := by rw [Vtmap_isometry hN, norm_uniformPerm]
    rw [heq, norm_smul, norm_ket, mul_one] at h1
    exact h1
  have hc1 : c = 1 := by
    rw [Complex.nonneg_iff] at hc0
    obtain ⟨hre, him⟩ := hc0
    have hcre : c = (c.re : ℂ) := Complex.ext rfl (by simp [← him])
    rw [hcre] at hnorm ⊢
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hre] at hnorm
    rw [hnorm, Complex.ofReal_one]
  rw [heq, hc1, one_smul]

end W31P

namespace W31P

variable {N : ℕ}

lemma assertP_ket (x y : Fin N) (g f : Equiv.Perm (Fin N)) :
    assertP x y (ket g) f = if f = g ∧ g x = y then 1 else 0 := by
  unfold assertP
  rw [ContinuousLinearMap.sum_apply, sum_apply']
  simp only [ketBra_apply, inner_ket_left, PiLp.smul_apply, ket_apply, smul_eq_mul]
  by_cases hg : g x = y
  · rw [Finset.sum_eq_single g]
    · by_cases hf : f = g <;> simp [hf, hg]
    · intro b _ hb; simp [Ne.symm hb, hb]
    · intro hg'; simp [hg] at hg'
  · rw [Finset.sum_eq_zero]
    · simp [hg]
    · intro b hb
      have hb' : b x = y := by simpa using hb
      have : g ≠ b := fun h => hg (h ▸ hb')
      simp [this, Ne.symm this]

lemma assertP_apply (x y : Fin N) (w : Hil (Equiv.Perm (Fin N))) (f : Equiv.Perm (Fin N)) :
    assertP x y w f = if f x = y then w f else 0 := by
  rw [clm_apply_eq_sum (assertP x y) w, sum_apply']
  simp only [PiLp.smul_apply, assertP_ket, smul_eq_mul]
  rw [Finset.sum_eq_single f]
  · by_cases h : f x = y <;> simp [h]
  · intro b _ hb; simp [Ne.symm hb]
  · simp

lemma opTensor_swap_assertP_apply (x y : Fin N) (v : Hil (Ans N × Equiv.Perm (Fin N)))
    (a : Ans N) (f : Equiv.Perm (Fin N)) : opTensor (swapOp y) (assertP x y) v (a, f) =
      if f x = y then v (Equiv.swap none (some y) a, f) else 0 := by
  have hfac : opTensor (swapOp y) (assertP x y) =
      (opTensor (swapOp y) (1 : Hil (Equiv.Perm (Fin N)) →L[ℂ] Hil (Equiv.Perm (Fin N)))).comp
        (opTensor (1 : Hil (Ans N) →L[ℂ] Hil (Ans N)) (assertP x y)) := by
    rw [opTensor_comp]; rfl
  rw [hfac, ContinuousLinearMap.comp_apply, opTensor_one_right_apply, swapOp_apply]
  show opTensor (1 : Hil (Ans N) →L[ℂ] Hil (Ans N)) (assertP x y) v
    (Equiv.swap none (some y) a, f) = _
  rw [opTensor_one_left_apply, assertP_apply]
  rfl

lemma purP_apply (x : Fin N) (v : Hil (Ans N × Equiv.Perm (Fin N))) (a : Ans N)
    (f : Equiv.Perm (Fin N)) : purP x v (a, f) = v (Equiv.swap none (some (f x)) a, f) := by
  unfold purP
  rw [ContinuousLinearMap.sum_apply, sum_apply']
  simp only [opTensor_swap_assertP_apply]
  rw [Finset.sum_eq_single (f x)]
  · simp
  · intro y _ hy; simp [Ne.symm hy]
  · simp

lemma norm_purP (x : Fin N) (v : Hil (Ans N × Equiv.Perm (Fin N))) : ‖purP x v‖ = ‖v‖ := by
  apply sqrt_eq_of_sq (norm_nonneg _) (norm_nonneg _)
  rw [norm_sq_prod', norm_sq_prod' v]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  rw [norm_sq_eq_sum, norm_sq_eq_sum]
  show ∑ a, ‖purP x v (a, f)‖ ^ 2 = ∑ a, ‖v (a, f)‖ ^ 2
  simp only [purP_apply]
  exact Equiv.sum_comp (Equiv.swap none (some (f x))) (fun a => ‖v (a, f)‖ ^ 2)

lemma assertP_Hle (x y : Fin N) (t : ℕ) {w : Hil (Equiv.Perm (Fin N))} (hw : w ∈ Hle N t) :
    assertP x y w ∈ Hle N (t + 1) := by
  have hband := (lemma_4_5 (N := N)).1 x y
  have hw' : w = ∑ s ∈ Finset.range (t + 1), ProjLevel N s w := by
    rw [← ContinuousLinearMap.sum_apply, ← ProjLe_eq_sum]
    unfold ProjLe; rw [Submodule.starProjection_eq_self_iff.mpr hw]
  rw [hw', map_sum]
  refine Submodule.sum_mem _ (fun s hs => ?_)
  have hs' : s ≤ t := by have := Finset.mem_range.mp hs; omega
  have h := hband s (ProjLevel N s w) (ProjLevel_mem s w)
  have hle : HlevelBelow N s ⊔ Hlevel N s ⊔ Hlevel N (s + 1) ≤ Hle N (t + 1) := by
    refine sup_le (sup_le ?_ ?_) ?_
    · cases s with
      | zero => exact bot_le
      | succ s => exact le_trans (Hlevel_le_Hle s) (Hle_mono' (by omega))
    · exact le_trans (Hlevel_le_Hle s) (Hle_mono' (by omega))
    · exact le_trans (Hlevel_le_Hle (s + 1)) (Hle_mono' (by omega))
  exact hle h

lemma proj_assertP_proj (x y : Fin N) (t : ℕ) :
    (ProjLe N (t + 1)).comp ((assertP x y).comp (ProjLe N t)) = (assertP x y).comp (ProjLe N t) := by
  ext1 v
  simp only [ContinuousLinearMap.comp_apply]
  unfold ProjLe
  rw [Submodule.starProjection_eq_self_iff]
  exact assertP_Hle x y t (Submodule.starProjection_apply_mem _ _)

lemma purP_band (x : Fin N) (t : ℕ) :
    (opTensor (1 : Hil (Ans N) →L[ℂ] Hil (Ans N)) (ProjLe N (t + 1))).comp
        ((purP x).comp (opTensor (1 : Hil (Ans N) →L[ℂ] Hil (Ans N)) (ProjLe N t))) =
      (purP x).comp (opTensor (1 : Hil (Ans N) →L[ℂ] Hil (Ans N)) (ProjLe N t)) := by
  unfold purP
  rw [ContinuousLinearMap.finsetSum_comp, ContinuousLinearMap.comp_finsetSum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [opTensor_comp, opTensor_comp, proj_assertP_proj]
  rfl

end W31P

namespace W31P

variable {N : ℕ}

lemma Vmap_level (hN : 1 ≤ N) (r : ℕ) (ψ : Hil (Equiv.Perm (Fin N))) (hψ : ψ ∈ Hlevel N r) :
    Vmap N ψ ∈ Lsub N r := by
  by_cases hr : r < N
  · rw [Vmap_apply, Finset.sum_eq_single r]
    · rw [ProjLevel_of_mem hψ]; exact Vr_mem r ψ
    · intro s _ hs; rw [ProjLevel_of_mem_ne (Ne.symm hs) hψ, map_zero]
    · intro hr'; exact absurd (Finset.mem_range.mpr hr) hr'
  · rw [Hlevel_bot (by omega) hN] at hψ
    rw [(Submodule.mem_bot ℂ).mp hψ, map_zero]
    exact Submodule.zero_mem _

lemma opTensor_one_left_bound {A X Y : Type} [Fintype A] [Fintype X] [Fintype Y]
    [DecidableEq A] [DecidableEq X] (T : Hil X →L[ℂ] Hil Y) (B : ℝ) (hB : 0 ≤ B)
    (hT : ∀ w, ‖T w‖ ≤ B * ‖w‖) (Φ : Hil (A × X)) :
    ‖opTensor (1 : Hil A →L[ℂ] Hil A) T Φ‖ ≤ B * ‖Φ‖ := by
  have h : ‖opTensor (1 : Hil A →L[ℂ] Hil A) T Φ‖ ^ 2 ≤ (B * ‖Φ‖) ^ 2 := by
    rw [norm_sq_prod, mul_pow, norm_sq_prod Φ, Finset.mul_sum]
    refine Finset.sum_le_sum (fun c _ => ?_)
    rw [regSlice_opTensor, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hT _) 2
  nlinarith [norm_nonneg (opTensor (1 : Hil A →L[ℂ] Hil A) T Φ), norm_nonneg Φ,
    mul_nonneg hB (norm_nonneg Φ)]

lemma delta_ProjLe_bound (hN : 1 ≤ N) (t : ℕ) (ht : 2 * t + 1 ≤ N)
    (hb : ∀ s : ℕ, 2 * s + 1 ≤ N →
      ‖(Vtmap N - Vmap N).comp (ProjLevel N s)‖ ≤ (s : ℝ) / (2 * ((N : ℝ) - 2 * s + 1)))
    (v : Hil (Equiv.Perm (Fin N))) :
    ‖(Vtmap N - Vmap N) (ProjLe N t v)‖ ≤ ((t : ℝ) / (2 * ((N : ℝ) - 2 * t + 1))) * ‖v‖ := by
  set bt := (t : ℝ) / (2 * ((N : ℝ) - 2 * t + 1)) with hbt
  have htR : (2 * t + 1 : ℝ) ≤ N := by exact_mod_cast ht
  have hbt0 : 0 ≤ bt := by
    rw [hbt]; apply div_nonneg (Nat.cast_nonneg _); linarith
  have hmono : ∀ s ∈ Finset.range (t + 1),
      (s : ℝ) / (2 * ((N : ℝ) - 2 * s + 1)) ≤ bt := by
    intro s hs
    have hs' : (s : ℝ) ≤ t := by
      have := Finset.mem_range.mp hs; exact_mod_cast (by omega : s ≤ t)
    rw [hbt]
    apply div_le_div₀ (Nat.cast_nonneg _) hs' (by linarith) (by linarith)
  have hsplit : (Vtmap N - Vmap N) (ProjLe N t v) =
      ∑ s ∈ Finset.range (t + 1), (Vtmap N - Vmap N) (ProjLevel N s v) := by
    rw [ProjLe_eq_sum, ContinuousLinearMap.sum_apply, map_sum]
  have hterm : ∀ s ∈ Finset.range (t + 1),
      ‖(Vtmap N - Vmap N) (ProjLevel N s v)‖ ≤ bt * ‖ProjLevel N s v‖ := by
    intro s hs
    have hs2 : 2 * s + 1 ≤ N := by have := Finset.mem_range.mp hs; omega
    have e : (Vtmap N - Vmap N) (ProjLevel N s v) =
        ((Vtmap N - Vmap N).comp (ProjLevel N s)) (ProjLevel N s v) := by
      rw [ContinuousLinearMap.comp_apply, ProjLevel_idem]
    rw [e]
    calc ‖((Vtmap N - Vmap N).comp (ProjLevel N s)) (ProjLevel N s v)‖
        ≤ ‖(Vtmap N - Vmap N).comp (ProjLevel N s)‖ * ‖ProjLevel N s v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ bt * ‖ProjLevel N s v‖ :=
          mul_le_mul_of_nonneg_right (le_trans (hb s hs2) (hmono s hs)) (norm_nonneg _)
  have horth : ∀ i ∈ Finset.range (t + 1), ∀ j ∈ Finset.range (t + 1), i ≠ j →
      inner ℂ ((Vtmap N - Vmap N) (ProjLevel N i v)) ((Vtmap N - Vmap N) (ProjLevel N j v)) = 0 := by
    intro i _ j _ hij
    apply Lsub_orth hij
    · rw [ContinuousLinearMap.sub_apply]
      exact Submodule.sub_mem _ (Vtmap_level hN i _ (ProjLevel_mem i v))
        (Vmap_level hN i _ (ProjLevel_mem i v))
    · rw [ContinuousLinearMap.sub_apply]
      exact Submodule.sub_mem _ (Vtmap_level hN j _ (ProjLevel_mem j v))
        (Vmap_level hN j _ (ProjLevel_mem j v))
  have hlev : ∑ s ∈ Finset.range (t + 1), ‖ProjLevel N s v‖ ^ 2 = ‖ProjLe N t v‖ ^ 2 := by
    rw [ProjLe_eq_sum, ContinuousLinearMap.sum_apply, norm_sq_sum_orth]
    intro i _ j _ hij
    exact level_orth' hij (ProjLevel_mem i v) (ProjLevel_mem j v)
  have hPle : ‖ProjLe N t v‖ ≤ ‖v‖ := by
    unfold ProjLe; exact Submodule.norm_starProjection_apply_le _ v
  have hsq : ‖(Vtmap N - Vmap N) (ProjLe N t v)‖ ^ 2 ≤ (bt * ‖v‖) ^ 2 := by
    rw [hsplit, norm_sq_sum_orth _ _ horth]
    calc ∑ s ∈ Finset.range (t + 1), ‖(Vtmap N - Vmap N) (ProjLevel N s v)‖ ^ 2
        ≤ ∑ s ∈ Finset.range (t + 1), bt ^ 2 * ‖ProjLevel N s v‖ ^ 2 := by
          refine Finset.sum_le_sum (fun s hs => ?_)
          rw [← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hterm s hs) 2
      _ = bt ^ 2 * ‖ProjLe N t v‖ ^ 2 := by rw [← Finset.mul_sum, hlev]
      _ ≤ bt ^ 2 * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hPle 2) (by positivity)
      _ = (bt * ‖v‖) ^ 2 := by ring
  nlinarith [norm_nonneg ((Vtmap N - Vmap N) (ProjLe N t v)), norm_nonneg v,
    mul_nonneg hbt0 (norm_nonneg v)]

end W31P

namespace W31P

variable {N : ℕ}

lemma opTensor_one_left_add {A X Y : Type} [Fintype A] [Fintype X] [Fintype Y]
    [DecidableEq A] [DecidableEq X] (T T' : Hil X →L[ℂ] Hil Y) (Φ : Hil (A × X)) :
    opTensor (1 : Hil A →L[ℂ] Hil A) (T + T') Φ =
      opTensor (1 : Hil A →L[ℂ] Hil A) T Φ + opTensor (1 : Hil A →L[ℂ] Hil A) T' Φ := by
  ext ⟨a, y⟩
  rw [PiLp.add_apply, opTensor_one_left_apply, opTensor_one_left_apply, opTensor_one_left_apply,
    ContinuousLinearMap.add_apply, PiLp.add_apply]

lemma qerr_Vt_fwd (hN : 3 ≤ N) (x : Fin N) (t : ℕ) (ht : 3 * t + 2 ≤ N) :
    ‖queryErr (Vtmap N) (cpOAt x) (purP x) t‖ ≤
      60 / Real.sqrt ((N : ℝ) - t) + ((t : ℝ) + 1) / ((N : ℝ) - 2 * t - 1) := by
  have hN1 : 1 ≤ N := by omega
  have hb := (lemma_4_9 (N := N) (r := 0) (by omega)).2.2.2.2.2.2.2.2.2
  have hV := proposition_4_8 ht x
  have htR : (3 * t + 2 : ℝ) ≤ N := by exact_mod_cast ht
  set Δ := Vtmap N - Vmap N with hΔ
  set bt := (t : ℝ) / (2 * ((N : ℝ) - 2 * t + 1)) with hbt
  set bt1 := ((t + 1 : ℕ) : ℝ) / (2 * ((N : ℝ) - 2 * ((t + 1 : ℕ) : ℝ) + 1)) with hbt1
  have hbt0 : 0 ≤ bt := by rw [hbt]; apply div_nonneg (Nat.cast_nonneg _); linarith
  have hbt10 : 0 ≤ bt1 := by rw [hbt1]; push_cast; apply div_nonneg (by positivity); linarith
  have hbtle : bt ≤ bt1 := by
    rw [hbt, hbt1]; push_cast
    apply div_le_div₀ (by positivity) (by linarith) (by linarith) (by linarith)
  have h2bt1 : 2 * bt1 = ((t : ℝ) + 1) / ((N : ℝ) - 2 * t - 1) := by
    rw [hbt1]; push_cast
    rw [show (N : ℝ) - 2 * ((t : ℝ) + 1) + 1 = (N : ℝ) - 2 * t - 1 by ring]
    have hd : (0 : ℝ) < (N : ℝ) - 2 * t - 1 := by linarith
    rw [mul_div_assoc', mul_comm (2 : ℝ) ((t : ℝ) + 1), mul_comm (2 : ℝ) ((N : ℝ) - 2 * t - 1),
      mul_div_mul_right _ _ (by norm_num : (2:ℝ) ≠ 0)]
  have hB1 : 0 ≤ 60 / Real.sqrt ((N : ℝ) - t) := by positivity
  have h11 : (1 : Hil (Ans N) →L[ℂ] Hil (Ans N)).comp (1 : Hil (Ans N) →L[ℂ] Hil (Ans N)) =
      (1 : Hil (Ans N) →L[ℂ] Hil (Ans N)) := by ext1 v; rfl
  apply ContinuousLinearMap.opNorm_le_bound _ (by linarith) (fun Φ => ?_)
  set Ψ := opTensor (1 : Hil (Ans N) →L[ℂ] Hil (Ans N)) (ProjLe N t) Φ with hΨ
  have hΨle : ‖Ψ‖ ≤ ‖Φ‖ := by
    have := opTensor_one_left_bound (A := Ans N) (ProjLe N t) 1 zero_le_one
      (fun w => by rw [one_mul]; unfold ProjLe; exact Submodule.norm_starProjection_apply_le _ w) Φ
    rw [one_mul] at this; exact this
  have hsplit : queryErr (Vtmap N) (cpOAt x) (purP x) t Φ =
      queryErr (Vmap N) (cpOAt x) (purP x) t Φ +
        (cpOAt x (opTensor (1 : Hil (Ans N) →L[ℂ] Hil (Ans N)) Δ Ψ) -
          opTensor (1 : Hil (Ans N) →L[ℂ] Hil (Ans N)) Δ (purP x Ψ)) := by
    unfold queryErr
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply]
    rw [← hΨ]
    have e : Vtmap N = Vmap N + Δ := by rw [hΔ]; abel
    rw [e, opTensor_one_left_add, opTensor_one_left_add, map_add]
    abel
  have hterm1 : ‖cpOAt x (opTensor (1 : Hil (Ans N) →L[ℂ] Hil (Ans N)) Δ Ψ)‖ ≤ bt * ‖Φ‖ := by
    rw [norm_cpOAt, hΨ, ← ContinuousLinearMap.comp_apply, opTensor_comp, h11]
    have hT : ∀ w, ‖(Δ.comp (ProjLe N t)) w‖ ≤ bt * ‖w‖ :=
      fun w => delta_ProjLe_bound hN1 t (by omega) hb w
    have := opTensor_one_left_bound (A := Ans N) (Δ.comp (ProjLe N t)) bt hbt0 hT Φ
    simpa using this
  have hterm2 : ‖opTensor (1 : Hil (Ans N) →L[ℂ] Hil (Ans N)) Δ (purP x Ψ)‖ ≤ bt1 * ‖Φ‖ := by
    have hband : opTensor (1 : Hil (Ans N) →L[ℂ] Hil (Ans N)) (ProjLe N (t + 1)) (purP x Ψ) =
        purP x Ψ := by
      have := congrArg (fun L => L Φ) (purP_band x t)
      simpa [ContinuousLinearMap.comp_apply, hΨ] using this
    rw [← hband, ← ContinuousLinearMap.comp_apply (opTensor 1 Δ), opTensor_comp, h11]
    have hT : ∀ w, ‖(Δ.comp (ProjLe N (t + 1))) w‖ ≤ bt1 * ‖w‖ :=
      fun w => delta_ProjLe_bound hN1 (t + 1) (by omega) hb w
    have h1 := opTensor_one_left_bound (A := Ans N) (Δ.comp (ProjLe N (t + 1))) bt1 hbt10 hT
      (purP x Ψ)
    rw [norm_purP] at h1
    calc _ ≤ bt1 * ‖Ψ‖ := by simpa using h1
      _ ≤ bt1 * ‖Φ‖ := mul_le_mul_of_nonneg_left hΨle hbt10
  rw [hsplit]
  calc ‖queryErr (Vmap N) (cpOAt x) (purP x) t Φ + (cpOAt x
          (opTensor (1 : Hil (Ans N) →L[ℂ] Hil (Ans N)) Δ Ψ) -
          opTensor (1 : Hil (Ans N) →L[ℂ] Hil (Ans N)) Δ (purP x Ψ))‖
      ≤ ‖queryErr (Vmap N) (cpOAt x) (purP x) t Φ‖ +
          (‖cpOAt x (opTensor (1 : Hil (Ans N) →L[ℂ] Hil (Ans N)) Δ Ψ)‖ +
            ‖opTensor (1 : Hil (Ans N) →L[ℂ] Hil (Ans N)) Δ (purP x Ψ)‖) :=
        le_trans (norm_add_le _ _) (add_le_add le_rfl (norm_sub_le _ _))
    _ ≤ 60 / Real.sqrt ((N : ℝ) - t) * ‖Φ‖ + (bt * ‖Φ‖ + bt1 * ‖Φ‖) := by
        refine add_le_add ?_ (add_le_add hterm1 hterm2)
        exact le_trans (ContinuousLinearMap.le_opNorm _ _)
          (mul_le_mul_of_nonneg_right hV (norm_nonneg _))
    _ ≤ (60 / Real.sqrt ((N : ℝ) - t) + ((t : ℝ) + 1) / ((N : ℝ) - 2 * t - 1)) * ‖Φ‖ := by
        rw [← h2bt1]
        nlinarith [norm_nonneg Φ]

end W31P

namespace W31P

variable {N : ℕ}

/-- `Inv|φ⟩ = |φ⁻¹⟩` on `𝒫`. -/
noncomputable def invP (N : ℕ) : Hil (Equiv.Perm (Fin N)) →L[ℂ] Hil (Equiv.Perm (Fin N)) :=
  ∑ φ : Equiv.Perm (Fin N), ketBra (ket φ⁻¹) (ket φ)

lemma invP_apply (w : Hil (Equiv.Perm (Fin N))) (ψ : Equiv.Perm (Fin N)) :
    invP N w ψ = w ψ⁻¹ := by
  unfold invP
  rw [ContinuousLinearMap.sum_apply, sum_apply']
  simp only [ketBra_apply, inner_ket_left, PiLp.smul_apply, ket_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_eq_single ψ⁻¹]
  · simp
  · intro b _ hb
    have : ψ ≠ b⁻¹ := by intro h; apply hb; rw [h, inv_inv]
    simp [this]
  · simp

lemma invP_invP (w : Hil (Equiv.Perm (Fin N))) : invP N (invP N w) = w := by
  ext ψ; rw [invP_apply, invP_apply, inv_inv]

lemma inner_invP (u w : Hil (Equiv.Perm (Fin N))) :
    inner ℂ (invP N u) w = inner ℂ u (invP N w) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [invP_apply]
  exact Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin N))) _ _ (fun ψ => by simp)

lemma norm_invP (w : Hil (Equiv.Perm (Fin N))) : ‖invP N w‖ = ‖w‖ := by
  apply sqrt_eq_of_sq (norm_nonneg _) (norm_nonneg _)
  rw [norm_sq_eq_sum, norm_sq_eq_sum w]
  simp only [invP_apply]
  exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin N))) (fun ψ => ‖w ψ‖ ^ 2)

lemma flipL_flipL (w : Hil (PartialPerm N)) : flipL (flipL w) = w := by
  ext g; rw [flipL_apply, flipL_apply, PEquiv.symm_symm]

lemma inner_flipL (u w : Hil (PartialPerm N)) :
    inner ℂ (flipL u) w = inner ℂ u (flipL w) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [flipL_apply]
  exact Fintype.sum_equiv (symmEquiv N) _ _ (fun g => by simp [symmEquiv])

lemma flipL_ket (g : PartialPerm N) : flipL (ket g) = ket g.symm := by
  ext h; rw [flipL_apply, ket_apply, ket_apply]
  by_cases hh : h = g.symm
  · subst hh; simp
  · have : h.symm ≠ g := by intro e; apply hh; rw [← e, PEquiv.symm_symm]
    simp [hh, this]

lemma adjoint_invP : ContinuousLinearMap.adjoint (invP N) = invP N := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; exact inner_invP

lemma adjoint_flipL : ContinuousLinearMap.adjoint (flipL (N := N)) = flipL := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; exact inner_flipL

lemma mem_domF (f : PartialPerm N) (x : Fin N) :
    x ∈ Finset.univ.filter (fun x => ¬ NotInDom f x) ↔ f x ≠ none := by
  rw [Finset.mem_filter]; unfold NotInDom; simp

lemma size_symm_le (f : PartialPerm N) : size f.symm ≤ size f := by
  unfold size
  refine Finset.card_le_card_of_injOn (fun y => (f.symm y).getD y) ?_ ?_
  · intro y hy
    rw [Finset.mem_coe, mem_domF] at hy
    rw [Finset.mem_coe, mem_domF]
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hy
    show f ((f.symm y).getD y) ≠ none
    rw [hx, Option.getD_some, (PEquiv.eq_some_iff f).mp hx]
    simp
  · intro y hy y' hy' hyy
    rw [Finset.mem_coe, mem_domF] at hy hy'
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hy
    obtain ⟨x', hx'⟩ := Option.ne_none_iff_exists'.mp hy'
    have hyy' : (f.symm y).getD y = (f.symm y').getD y' := hyy
    rw [hx, hx', Option.getD_some, Option.getD_some] at hyy'
    subst hyy'
    have e1 := (PEquiv.eq_some_iff f).mp hx
    have e2 := (PEquiv.eq_some_iff f).mp hx'
    rw [e1] at e2
    exact Option.some_injective _ e2

lemma size_symm (f : PartialPerm N) : size f.symm = size f := by
  apply le_antisymm (size_symm_le f)
  have := size_symm_le f.symm
  rwa [PEquiv.symm_symm] at this

lemma completion_apply (f : PartialPerm N) (ψ : Equiv.Perm (Fin N)) :
    completion f ψ = ((Real.sqrt ((N - size f).factorial : ℝ))⁻¹ : ℂ) *
      (if ∀ x y, f x = some y → ψ x = y then 1 else 0) := by
  unfold completion
  rw [PiLp.smul_apply, sum_apply', smul_eq_mul]
  congr 1
  simp only [ket_apply]
  rw [Finset.sum_ite_eq]
  simp

lemma completion_inv (f : PartialPerm N) : invP N (completion f) = completion f.symm := by
  ext ψ
  rw [invP_apply, completion_apply, completion_apply, size_symm]
  congr 1
  have : (∀ x y, f x = some y → ψ⁻¹ x = y) ↔ (∀ x y, f.symm x = some y → ψ x = y) := by
    constructor
    · intro h x y hxy
      have := h y x ((PEquiv.eq_some_iff f).mp hxy)
      rw [← this]; simp
    · intro h x y hxy
      have := h y x ((PEquiv.eq_some_iff f).mpr hxy)
      rw [← this]; simp
  by_cases hc : ∀ x y, f x = some y → ψ⁻¹ x = y
  · rw [if_pos hc, if_pos (this.mp hc)]
  · rw [if_neg hc, if_neg (fun h => hc (this.mpr h))]

end W31P

namespace W31P

variable {N : ℕ}

lemma invP_Hle (r : ℕ) {v : Hil (Equiv.Perm (Fin N))} (hv : v ∈ Hle N r) : invP N v ∈ Hle N r := by
  unfold Hle at hv ⊢
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨f, hf, rfl⟩ := hw
    rw [completion_inv]
    exact Submodule.subset_span ⟨f.symm, by rw [size_symm]; exact hf, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

lemma invP_proj_comm (K : Submodule ℂ (Hil (Equiv.Perm (Fin N)))) [K.HasOrthogonalProjection]
    (hK : ∀ v ∈ K, invP N v ∈ K) (v : Hil (Equiv.Perm (Fin N))) :
    K.starProjection (invP N v) = invP N (K.starProjection v) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hK _ (Submodule.starProjection_apply_mem _ _))
  intro w hw
  rw [← map_sub, inner_invP]
  have h := (Submodule.mem_orthogonal' _ _).mp (Submodule.sub_starProjection_mem_orthogonal v) _
    (hK w hw)
  exact h

lemma invP_Hlevel (r : ℕ) {v : Hil (Equiv.Perm (Fin N))} (hv : v ∈ Hlevel N r) :
    invP N v ∈ Hlevel N r := by
  cases r with
  | zero => exact invP_Hle 0 hv
  | succ r =>
    refine ⟨invP_Hle (r + 1) hv.1, ?_⟩
    show invP N v ∈ (Hle N r)ᗮ
    rw [Submodule.mem_orthogonal]
    intro k hk
    rw [← inner_invP]
    exact (Submodule.mem_orthogonal _ _).mp hv.2 _ (invP_Hle r hk)

lemma ProjLe_invP (t : ℕ) (v : Hil (Equiv.Perm (Fin N))) :
    ProjLe N t (invP N v) = invP N (ProjLe N t v) :=
  invP_proj_comm _ (fun _ h => invP_Hle t h) v

lemma ProjLevel_invP (r : ℕ) (v : Hil (Equiv.Perm (Fin N))) :
    ProjLevel N r (invP N v) = invP N (ProjLevel N r v) :=
  invP_proj_comm _ (fun _ h => invP_Hlevel r h) v

lemma synth_flipL (r : ℕ) (w : Hil (PartialPerm N)) :
    synth N r (flipL w) = invP N (synth N r w) := by
  have h : (synth N r).comp flipL = (invP N).comp (synth N r) := by
    apply clm_ext_ket
    intro g
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, flipL_ket, synth_ket,
      synth_ket, size_symm]
    split_ifs
    · rw [completion_inv]
    · rw [map_zero]
  exact congrArg (fun L => L w) h

lemma Gam_flipL (r : ℕ) (w : Hil (PartialPerm N)) :
    Gam N r (flipL w) = invP N (Gam N r w) := by
  unfold Gam
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, synth_flipL,
    ProjLevel_invP]

lemma adjGam_invP (r : ℕ) (v : Hil (Equiv.Perm (Fin N))) :
    ContinuousLinearMap.adjoint (Gam N r) (invP N v) =
      flipL (ContinuousLinearMap.adjoint (Gam N r) v) := by
  have h : (Gam N r).comp flipL = (invP N).comp (Gam N r) := by
    ext1 w; exact Gam_flipL r w
  have h2 := congrArg ContinuousLinearMap.adjoint h
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, adjoint_flipL,
    adjoint_invP] at h2
  exact (congrArg (fun L => L v) h2).symm

lemma Gram_invP (r : ℕ) : Commute (Gram N r) (invP N) := by
  show (Gram N r).comp (invP N) = (invP N).comp (Gram N r)
  ext1 v
  unfold Gram
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, adjGam_invP, Gam_flipL]

lemma GramInvSqrt_invP (r : ℕ) (v : Hil (Equiv.Perm (Fin N))) :
    GramInvSqrt N r (invP N v) = invP N (GramInvSqrt N r v) := by
  have h : Commute (GramInvSqrt N r) (invP N) := by
    unfold GramInvSqrt; exact (Gram_invP r).cfc_real _
  exact congrArg (fun L => L v) h.eq

lemma GramInv_invP (r : ℕ) (v : Hil (Equiv.Perm (Fin N))) :
    GramInv N r (invP N v) = invP N (GramInv N r v) := by
  have h : Commute (GramInv N r) (invP N) := by
    unfold GramInv; exact (Gram_invP r).cfc_real _
  exact congrArg (fun L => L v) h.eq

lemma Vtr_invP (r : ℕ) (v : Hil (Equiv.Perm (Fin N))) :
    Vtr N r (invP N v) = flipL (Vtr N r v) := by
  unfold Vtr
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, GramInvSqrt_invP,
    adjGam_invP]

lemma Vr_invP (r : ℕ) (v : Hil (Equiv.Perm (Fin N))) :
    Vr N r (invP N v) = flipL (Vr N r v) := by
  unfold Vr
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, GramInv_invP,
    adjGam_invP]

lemma Vtmap_invP (v : Hil (Equiv.Perm (Fin N))) : Vtmap N (invP N v) = flipL (Vtmap N v) := by
  rw [Vtmap_apply, Vtmap_apply, map_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [ProjLevel_invP, Vtr_invP]

lemma Vmap_invP (v : Hil (Equiv.Perm (Fin N))) : Vmap N (invP N v) = flipL (Vmap N v) := by
  rw [Vmap_apply, Vmap_apply, map_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [ProjLevel_invP, Vr_invP]

end W31P

namespace W31P

variable {N : ℕ}

lemma opTensor_swap_assertP_gen (z x y : Fin N) (v : Hil (Ans N × Equiv.Perm (Fin N)))
    (a : Ans N) (f : Equiv.Perm (Fin N)) : opTensor (swapOp z) (assertP x y) v (a, f) =
      if f x = y then v (Equiv.swap none (some z) a, f) else 0 := by
  have hfac : opTensor (swapOp z) (assertP x y) =
      (opTensor (swapOp z) (1 : Hil (Equiv.Perm (Fin N)) →L[ℂ] Hil (Equiv.Perm (Fin N)))).comp
        (opTensor (1 : Hil (Ans N) →L[ℂ] Hil (Ans N)) (assertP x y)) := by
    rw [opTensor_comp]; rfl
  rw [hfac, ContinuousLinearMap.comp_apply, opTensor_one_right_apply, swapOp_apply]
  show opTensor (1 : Hil (Ans N) →L[ℂ] Hil (Ans N)) (assertP x y) v
    (Equiv.swap none (some z) a, f) = _
  rw [opTensor_one_left_apply, assertP_apply]
  rfl

lemma purPInv_apply (y : Fin N) (v : Hil (Ans N × Equiv.Perm (Fin N))) (a : Ans N)
    (f : Equiv.Perm (Fin N)) : purPInv y v (a, f) = v (Equiv.swap none (some (f⁻¹ y)) a, f) := by
  unfold purPInv
  rw [ContinuousLinearMap.sum_apply, sum_apply', Finset.sum_eq_single (f⁻¹ y)]
  · rw [opTensor_swap_assertP_gen, if_pos (by simp)]
  · intro x _ hx
    have : f x ≠ y := by intro h; apply hx; rw [← h]; simp
    rw [opTensor_swap_assertP_gen, if_neg this]
  · simp

lemma opInv_apply (Ψ : Hil (Ans N × Equiv.Perm (Fin N))) (a : Ans N) (f : Equiv.Perm (Fin N)) :
    opTensor (1 : Hil (Ans N) →L[ℂ] Hil (Ans N)) (invP N) Ψ (a, f) = Ψ (a, f⁻¹) := by
  rw [opTensor_one_left_apply, invP_apply]; rfl

lemma purPInv_eq (y : Fin N) (v : Hil (Ans N × Equiv.Perm (Fin N))) :
    purPInv y v = opTensor (1 : Hil (Ans N) →L[ℂ] Hil (Ans N)) (invP N)
      (purP y (opTensor (1 : Hil (Ans N) →L[ℂ] Hil (Ans N)) (invP N) v)) := by
  ext ⟨a, f⟩
  rw [purPInv_apply, opInv_apply, purP_apply, opInv_apply, inv_inv]

lemma qerr_inv_le (W : Hil (Equiv.Perm (Fin N)) →L[ℂ] Hil (PartialPerm N))
    (hW : ∀ v, W (invP N v) = flipL (W v)) (x : Fin N) (t : ℕ) :
    ‖queryErr W (cpOInvAt x) (purPInv x) t‖ ≤ ‖queryErr W (cpOAt x) (purP x) t‖ := by
  set I := opTensor (1 : Hil (Ans N) →L[ℂ] Hil (Ans N)) (invP N) with hI
  set F' := opTensor (1 : Hil (Ans N) →L[ℂ] Hil (Ans N)) (flipL (N := N)) with hF'
  set Wt := opTensor (1 : Hil (Ans N) →L[ℂ] Hil (Ans N)) W with hWt
  set Pi := opTensor (1 : Hil (Ans N) →L[ℂ] Hil (Ans N)) (ProjLe N t) with hPi
  have h11 : ∀ {Z : Type} [Fintype Z] [DecidableEq Z],
      (1 : Hil Z →L[ℂ] Hil Z).comp (1 : Hil Z →L[ℂ] Hil Z) = (1 : Hil Z →L[ℂ] Hil Z) := by
    intro Z _ _; ext1 v; rfl
  have ha : ∀ u, F' (Wt u) = Wt (I u) := by
    intro u
    rw [hF', hWt, hI, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
      opTensor_comp, opTensor_comp]
    congr 2
    ext1 v; exact (hW v).symm
  have hc : ∀ u, Pi (I u) = I (Pi u) := by
    intro u
    rw [hPi, hI, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
      opTensor_comp, opTensor_comp]
    congr 2
    ext1 v; exact ProjLe_invP t v
  have hnI : ∀ u, ‖I u‖ = ‖u‖ := fun u => norm_opTensor_one_left _ norm_invP u
  have hnF : ∀ u, ‖F' u‖ = ‖u‖ := fun u => norm_opTensor_one_left _ norm_flipL u
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun Φ => ?_)
  have key : queryErr W (cpOInvAt x) (purPInv x) t Φ =
      F' (queryErr W (cpOAt x) (purP x) t (I Φ)) := by
    unfold queryErr
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply]
    rw [← hPi, ← hWt, purPInv_eq, ← hI]
    unfold cpOInvAt
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← hF', ha, hc, map_sub]
    congr 1
    rw [← ha]
  rw [key, hnF]
  calc ‖queryErr W (cpOAt x) (purP x) t (I Φ)‖
      ≤ ‖queryErr W (cpOAt x) (purP x) t‖ * ‖I Φ‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖queryErr W (cpOAt x) (purP x) t‖ * ‖Φ‖ := by rw [hnI]

lemma regSlice_sub {C R : Type} (a b : Hil (C × R)) (c : C) :
    regSlice (a - b) c = regSlice a c - regSlice b c := by ext r; rfl

lemma qerr_ctl_le {R : Type} [Fintype R] [DecidableEq R]
    (W : Hil (Equiv.Perm (Fin N)) →L[ℂ] Hil (PartialPerm N))
    (O : Fin N → Hil (Ans N × PartialPerm N) →L[ℂ] Hil (Ans N × PartialPerm N))
    (P : Fin N → Hil (Ans N × Equiv.Perm (Fin N)) →L[ℂ] Hil (Ans N × Equiv.Perm (Fin N)))
    (t : ℕ) (B : ℝ) (hB : 0 ≤ B) (h : ∀ x, ‖queryErr W (O x) (P x) t‖ ≤ B) :
    ‖queryErrCtl W (controlled O) (controlled P) t‖ ≤ B := by
  apply ContinuousLinearMap.opNorm_le_bound _ hB (fun Φ => ?_)
  have hslice : ∀ x, regSlice (queryErrCtl W (controlled O) (controlled P) t Φ) x =
      queryErr W (O x) (P x) t (regSlice Φ x) := by
    intro x
    unfold queryErrCtl queryErr
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply]
    simp only [regSlice_sub, regSlice_controlled, regSlice_opTensor]
  have hsq : ‖queryErrCtl W (controlled O) (controlled P) t Φ‖ ^ 2 ≤ (B * ‖Φ‖) ^ 2 := by
    rw [norm_sq_prod, mul_pow, norm_sq_prod Φ, Finset.mul_sum]
    refine Finset.sum_le_sum (fun x _ => ?_)
    rw [hslice, ← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact le_trans (ContinuousLinearMap.le_opNorm _ _)
      (mul_le_mul_of_nonneg_right (h x) (norm_nonneg _))
  nlinarith [norm_nonneg (queryErrCtl W (controlled O) (controlled P) t Φ), norm_nonneg Φ,
    mul_nonneg hB (norm_nonneg Φ)]

end W31P

theorem solution {N : ℕ} (hN : 3 ≤ N) :
    (∀ ψ, ‖Vtmap N ψ‖ = ‖ψ‖) ∧
    (∀ r, ∀ ψ ∈ Hlevel N r, Vtmap N ψ ∈ Lsub N r) ∧
    Vtmap N (uniformPerm N) = ket ⊥ ∧
    ∀ t : ℕ, 3 * t + 2 ≤ N →
      (∀ x : Fin N,
        ‖queryErr (Vmap N) (cpOAt x) (purP x) t‖ ≤ 60 / Real.sqrt ((N : ℝ) - t) ∧
        ‖queryErr (Vtmap N) (cpOAt x) (purP x) t‖ ≤
          60 / Real.sqrt ((N : ℝ) - t) + ((t : ℝ) + 1) / ((N : ℝ) - 2 * t - 1) ∧
        ‖queryErr (Vmap N) (cpOInvAt x) (purPInv x) t‖ ≤ 60 / Real.sqrt ((N : ℝ) - t) ∧
        ‖queryErr (Vtmap N) (cpOInvAt x) (purPInv x) t‖ ≤
          60 / Real.sqrt ((N : ℝ) - t) + ((t : ℝ) + 1) / ((N : ℝ) - 2 * t - 1)) ∧
      ‖queryErrCtl (Vmap N) cpOCtl purPCtl t‖ ≤ 60 / Real.sqrt ((N : ℝ) - t) ∧
      ‖queryErrCtl (Vtmap N) cpOCtl purPCtl t‖ ≤
        60 / Real.sqrt ((N : ℝ) - t) + ((t : ℝ) + 1) / ((N : ℝ) - 2 * t - 1) ∧
      ‖queryErrCtl (Vmap N) cpOInvCtl purPInvCtl t‖ ≤ 60 / Real.sqrt ((N : ℝ) - t) ∧
      ‖queryErrCtl (Vtmap N) cpOInvCtl purPInvCtl t‖ ≤
        60 / Real.sqrt ((N : ℝ) - t) + ((t : ℝ) + 1) / ((N : ℝ) - 2 * t - 1) := by
  have hN1 : 1 ≤ N := by omega
  refine ⟨W31P.Vtmap_isometry hN1, fun r ψ hψ => W31P.Vtmap_level hN1 r ψ hψ,
    W31P.Vtmap_uniform hN1, fun t ht => ?_⟩
  have hA : ∀ x : Fin N, ‖queryErr (Vmap N) (cpOAt x) (purP x) t‖ ≤
      60 / Real.sqrt ((N : ℝ) - t) := fun x => proposition_4_8 ht x
  have hB : ∀ x : Fin N, ‖queryErr (Vtmap N) (cpOAt x) (purP x) t‖ ≤
      60 / Real.sqrt ((N : ℝ) - t) + ((t : ℝ) + 1) / ((N : ℝ) - 2 * t - 1) :=
    fun x => W31P.qerr_Vt_fwd hN x t ht
  have hC : ∀ x : Fin N, ‖queryErr (Vmap N) (cpOInvAt x) (purPInv x) t‖ ≤
      60 / Real.sqrt ((N : ℝ) - t) :=
    fun x => le_trans (W31P.qerr_inv_le (Vmap N) W31P.Vmap_invP x t) (hA x)
  have hD : ∀ x : Fin N, ‖queryErr (Vtmap N) (cpOInvAt x) (purPInv x) t‖ ≤
      60 / Real.sqrt ((N : ℝ) - t) + ((t : ℝ) + 1) / ((N : ℝ) - 2 * t - 1) :=
    fun x => le_trans (W31P.qerr_inv_le (Vtmap N) W31P.Vtmap_invP x t) (hB x)
  have htR : (3 * t + 2 : ℝ) ≤ N := by exact_mod_cast ht
  have h0 : 0 ≤ 60 / Real.sqrt ((N : ℝ) - t) := by positivity
  have h1 : 0 ≤ 60 / Real.sqrt ((N : ℝ) - t) + ((t : ℝ) + 1) / ((N : ℝ) - 2 * t - 1) := by
    have : (0 : ℝ) ≤ ((t : ℝ) + 1) / ((N : ℝ) - 2 * t - 1) :=
      div_nonneg (by positivity) (by linarith)
    linarith
  refine ⟨fun x => ⟨hA x, hB x, hC x, hD x⟩, ?_, ?_, ?_, ?_⟩
  · exact W31P.qerr_ctl_le (R := Unit) (Vmap N) cpOAt purP t _ h0 hA
  · exact W31P.qerr_ctl_le (R := Unit) (Vtmap N) cpOAt purP t _ h1 hB
  · exact W31P.qerr_ctl_le (R := Unit) (Vmap N) cpOInvAt purPInv t _ h0 hC
  · exact W31P.qerr_ctl_le (R := Unit) (Vtmap N) cpOInvAt purPInv t _ h1 hD
