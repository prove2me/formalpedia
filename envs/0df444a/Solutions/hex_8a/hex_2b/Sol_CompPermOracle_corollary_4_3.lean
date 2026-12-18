-- Prove2me | solution 1 for CompPermOracle.corollary_4_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:35:43.306369+00:00
-- url     : https://prove2.me/submissions/a8a219c7-370e-4aed-b8e7-4df551690cbc
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_8d.hex_67.Thm_CompPermOracle_eq_31
import Theorems.hex_6c.hex_47.Thm_CompPermOracle_theorem_4_2
import Theorems.hex_42.hex_a1.Thm_CompPermOracle_remark_3_3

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

variable {N : ℕ} {W : Type} [Fintype W] [DecidableEq W]

lemma purified_slice (A : Alg N W) (j : ℕ) (c : Acc N W) :
    ∑ φ : Equiv.Perm (Fin N), ‖purifiedState A j (c, φ)‖ ^ 2 =
      ((N.factorial : ℝ))⁻¹ * ∑ φ : Equiv.Perm (Fin N), ‖realState A φ j c‖ ^ 2 := by
  have h := remark_3_3 A j c c
  have hz : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [hz] at h
  rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul] at h
  exact Complex.ofReal_injective h

lemma idealAccept_eq (A : Alg N W) (q : ℕ) :
    idealAccept A q = accP A (purifiedState A q) := by
  unfold idealAccept accP realAccept
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [purified_slice]

lemma norm_purifiedState (A : Alg N W) (q : ℕ) : ‖purifiedState A q‖ = 1 := by
  apply sqrt_eq_of_sq (norm_nonneg _) zero_le_one
  rw [norm_sq_prod, one_pow]
  have : ∀ c, ‖regSlice (purifiedState A q) c‖ ^ 2 =
      ((N.factorial : ℝ))⁻¹ * ∑ φ : Equiv.Perm (Fin N), ‖realState A φ q c‖ ^ 2 := by
    intro c
    rw [norm_sq_eq_sum, ← purified_slice]
    rfl
  simp only [this]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h1 : ∀ φ : Equiv.Perm (Fin N), ∑ c, ‖realState A φ q c‖ ^ 2 = 1 := by
    intro φ
    rw [← norm_sq_eq_sum, norm_realState, one_pow]
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  have : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos N).ne'
  field_simp

lemma accP_opTensor (A : Alg N W) {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (T : Hil X →L[ℂ] Hil Y) (hT : ∀ v, ‖T v‖ = ‖v‖) (Φ : Hil (Acc N W × X)) :
    accP A (opTensor (1 : Hil (Acc N W) →L[ℂ] Hil (Acc N W)) T Φ) = accP A Φ := by
  unfold accP
  refine Finset.sum_congr rfl (fun c _ => ?_)
  have h1 : ∑ r, ‖opTensor (1 : Hil (Acc N W) →L[ℂ] Hil (Acc N W)) T Φ (c, r)‖ ^ 2 =
      ‖regSlice (opTensor (1 : Hil (Acc N W) →L[ℂ] Hil (Acc N W)) T Φ) c‖ ^ 2 := by
    rw [norm_sq_eq_sum]; rfl
  have h2 : ∑ r, ‖Φ (c, r)‖ ^ 2 = ‖regSlice Φ c‖ ^ 2 := by
    rw [norm_sq_eq_sum]; rfl
  rw [h1, h2, regSlice_opTensor, hT]

lemma accept_zero (A : Alg N W) : idealAccept A 0 = compressedAccept A 0 := by
  unfold idealAccept compressedAccept realAccept
  have hc : compressedState A 0 = ketTensor A.init (ket ⊥) := rfl
  have hr : ∀ φ : Equiv.Perm (Fin N), realState A φ 0 = A.init := fun φ => rfl
  simp only [hr, hc, ketTensor_apply, norm_mul, mul_pow]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos N).ne'
  rw [inv_mul_cancel_left₀ this]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [← Finset.mul_sum]
  have hk : ∑ f : PartialPerm N, ‖(ket (⊥ : PartialPerm N) : Hil (PartialPerm N)) f‖ ^ 2 = 1 := by
    rw [← norm_sq_eq_sum, norm_ket, one_pow]
  rw [hk, mul_one]

end W31P

namespace W31P

lemma part1 (N q : ℕ) (W : Type) [Fintype W] [DecidableEq W] (A : Alg N W)
    (hq : 3 * q ≤ N + 1) :
    |idealAccept A q - compressedAccept A q| ≤
      120 * (q : ℝ) / Real.sqrt ((N : ℝ) - q + 1) +
        (q : ℝ) * ((q : ℝ) + 1) / ((N : ℝ) - 2 * q + 1) := by
  by_cases hN : 3 ≤ N
  · have h31 := eq_31 hN hq A
    have hiso := (theorem_4_2 hN).1
    set ψ := purifiedState A q
    set χ := compressedState A q
    set V := opTensor (1 : Hil (Acc N W) →L[ℂ] Hil (Acc N W)) (Vtmap N)
    have hVψ : ‖V ψ‖ = 1 := by
      rw [norm_opTensor_one_left _ hiso, norm_purifiedState]
    have hχ : ‖χ‖ = 1 := norm_compressedState A q
    have hid : idealAccept A q = accP A (V ψ) := by
      rw [idealAccept_eq, accP_opTensor A _ hiso]
    have hco : compressedAccept A q = accP A χ := rfl
    rw [hid, hco]
    calc |accP A (V ψ) - accP A χ| ≤ ‖V ψ - χ‖ * (‖V ψ‖ + ‖χ‖) := accP_diff A _ _
      _ = 2 * ‖χ - V ψ‖ := by rw [hVψ, hχ, norm_sub_rev]; ring
      _ ≤ 2 * (60 * (q : ℝ) / Real.sqrt ((N : ℝ) - q + 1) +
            (q : ℝ) * ((q : ℝ) + 1) / (2 * ((N : ℝ) - 2 * q + 1))) := by linarith
      _ = _ := by
        have hd : (0 : ℝ) < (N : ℝ) - 2 * q + 1 := by
          have : (3 * q : ℝ) ≤ N + 1 := by exact_mod_cast hq
          linarith
        rw [mul_add]
        congr 1
        · ring
        · field_simp
  · have hN3 : N ≤ 2 := by omega
    have hq1 : q ≤ 1 := by omega
    interval_cases q
    · rw [accept_zero, sub_self, abs_zero]
      simp
    · have hN2 : N = 2 := by omega
      subst hN2
      have h1 : 0 ≤ idealAccept A 1 := by rw [idealAccept_eq]; exact accP_nonneg A _
      have h2 : idealAccept A 1 ≤ 1 := by
        rw [idealAccept_eq]
        have := accP_le A (purifiedState A 1)
        rw [norm_purifiedState, one_pow] at this
        exact this
      have h3 : 0 ≤ compressedAccept A 1 := accP_nonneg A (compressedState A 1)
      have h4 : compressedAccept A 1 ≤ 1 := by
        have := accP_le A (compressedState A 1)
        rw [norm_compressedState, one_pow] at this
        exact this
      have hab : |idealAccept A 1 - compressedAccept A 1| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      have hpos : 0 ≤ 120 * ((1 : ℕ) : ℝ) / Real.sqrt (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) + 1) := by
        positivity
      have hlast : ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1) / (((2 : ℕ) : ℝ) - 2 * ((1 : ℕ) : ℝ) + 1)
          = 2 := by norm_num
      rw [hlast]
      linarith

end W31P

namespace W31P

lemma sqrt_nat_le (N : ℕ) : Real.sqrt (N : ℝ) ≤ (N : ℝ) + 1 := by
  have h1 : (N : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  calc Real.sqrt (N : ℝ) ≤ Real.sqrt (((N : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt h1
    _ = (N : ℝ) + 1 := Real.sqrt_sq (by positivity)

lemma part2 (ε : ℝ) (hε : 0 < ε) : ∃ c : ℝ, 0 < c ∧
    ∀ (N q : ℕ) (W : Type) [Fintype W] [DecidableEq W] (A : Alg N W),
      ε ≤ |idealAccept A q - compressedAccept A q| → c * Real.sqrt (N : ℝ) ≤ q := by
  set τ := min (ε / 300) (Real.sqrt (ε / 12)) with hτ
  have hτ0 : 0 < τ := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  refine ⟨min (1 / 3) τ, lt_min (by norm_num) hτ0, ?_⟩
  intro N q W _ _ A hle
  have hc3 : min (1 / 3) τ ≤ 1 / 3 := min_le_left _ _
  have hcτ : min (1 / 3) τ ≤ τ := min_le_right _ _
  have hc0 : 0 < min (1 / 3) τ := lt_min (by norm_num) hτ0
  have hsN : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
  by_cases hq : 3 * q ≤ N + 1
  · have hB := le_trans hle (part1 N q W A hq)
    have hqR : (3 * q : ℝ) ≤ N + 1 := by exact_mod_cast hq
    have hq1 : 1 ≤ q := by
      by_contra h0
      have : q = 0 := by omega
      subst this
      simp at hB
      linarith
    have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    by_contra hcon
    push Not at hcon
    set s := Real.sqrt ((N : ℝ) + 1) with hs
    have hs0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have hss : s ^ 2 = (N : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have hsNs : Real.sqrt (N : ℝ) ≤ s := Real.sqrt_le_sqrt (by linarith)
    set t := (q : ℝ) / s with ht
    have ht0 : 0 ≤ t := by positivity
    have htlt : t < τ := by
      rw [ht, div_lt_iff₀ hs0]
      calc (q : ℝ) < min (1 / 3) τ * Real.sqrt (N : ℝ) := hcon
        _ ≤ τ * s := mul_le_mul hcτ hsNs hsN hτ0.le
    have ht1 : t < ε / 300 := lt_of_lt_of_le htlt (min_le_left _ _)
    have ht2 : t ^ 2 < ε / 12 := by
      have h := lt_of_lt_of_le htlt (min_le_right _ _)
      have h' : t ^ 2 < (Real.sqrt (ε / 12)) ^ 2 := pow_lt_pow_left₀ h ht0 (by norm_num)
      rwa [Real.sq_sqrt (by positivity)] at h'
    -- first term
    have hden1 : (4 / 5 : ℝ) * s ≤ Real.sqrt ((N : ℝ) - q + 1) := by
      have h0 : (0 : ℝ) ≤ (4 / 5) * s := by positivity
      have hsq : ((4 / 5 : ℝ) * s) ^ 2 ≤ (N : ℝ) - q + 1 := by
        rw [mul_pow, hss]; nlinarith
      calc (4 / 5 : ℝ) * s = Real.sqrt (((4 / 5 : ℝ) * s) ^ 2) := (Real.sqrt_sq h0).symm
        _ ≤ Real.sqrt ((N : ℝ) - q + 1) := Real.sqrt_le_sqrt hsq
    have hterm1 : 120 * (q : ℝ) / Real.sqrt ((N : ℝ) - q + 1) ≤ 150 * t := by
      have hpos : 0 < Real.sqrt ((N : ℝ) - q + 1) := lt_of_lt_of_le (by positivity) hden1
      rw [div_le_iff₀ hpos, ht]
      have : 150 * ((q : ℝ) / s) * Real.sqrt ((N : ℝ) - q + 1) ≥
          150 * ((q : ℝ) / s) * ((4 / 5 : ℝ) * s) :=
        mul_le_mul_of_nonneg_left hden1 (by positivity)
      have h2 : 150 * ((q : ℝ) / s) * ((4 / 5 : ℝ) * s) = 120 * q := by
        field_simp; ring
      linarith
    -- second term
    have hterm2 : (q : ℝ) * ((q : ℝ) + 1) / ((N : ℝ) - 2 * q + 1) ≤ 6 * t ^ 2 := by
      have hd : (N + 1 : ℝ) / 3 ≤ (N : ℝ) - 2 * q + 1 := by linarith
      have hd0 : (0 : ℝ) < (N + 1 : ℝ) / 3 := by positivity
      rw [div_le_iff₀ (lt_of_lt_of_le hd0 hd), ht, div_pow, hss]
      have hnum : (q : ℝ) * ((q : ℝ) + 1) ≤ 2 * (q : ℝ) ^ 2 := by nlinarith
      have key : 6 * ((q : ℝ) ^ 2 / ((N : ℝ) + 1)) * ((N + 1 : ℝ) / 3) = 2 * (q : ℝ) ^ 2 := by
        field_simp; ring
      have : 6 * ((q : ℝ) ^ 2 / ((N : ℝ) + 1)) * ((N + 1 : ℝ) / 3) ≤
          6 * ((q : ℝ) ^ 2 / ((N : ℝ) + 1)) * ((N : ℝ) - 2 * q + 1) :=
        mul_le_mul_of_nonneg_left hd (by positivity)
      linarith
    linarith
  · have hq' : (N : ℝ) + 2 ≤ 3 * q := by
      have : N + 2 ≤ 3 * q := by omega
      exact_mod_cast this
    calc min (1 / 3) τ * Real.sqrt (N : ℝ) ≤ (1 / 3) * ((N : ℝ) + 1) :=
          mul_le_mul hc3 (sqrt_nat_le N) hsN (by norm_num)
      _ ≤ q := by linarith

end W31P

theorem solution :
    (∀ (N q : ℕ) (W : Type) [Fintype W] [DecidableEq W] (A : Alg N W), 3 * q ≤ N + 1 →
      |idealAccept A q - compressedAccept A q| ≤
        120 * (q : ℝ) / Real.sqrt ((N : ℝ) - q + 1) +
          (q : ℝ) * ((q : ℝ) + 1) / ((N : ℝ) - 2 * q + 1)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
      ∀ (N q : ℕ) (W : Type) [Fintype W] [DecidableEq W] (A : Alg N W),
        ε ≤ |idealAccept A q - compressedAccept A q| → c * Real.sqrt (N : ℝ) ≤ q) :=
  ⟨fun N q W _ _ A hq => W31P.part1 N q W A hq, fun ε hε => W31P.part2 ε hε⟩
