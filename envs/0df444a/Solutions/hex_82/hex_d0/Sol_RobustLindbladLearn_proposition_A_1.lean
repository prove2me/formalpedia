-- Prove2me | solution 1 for RobustLindbladLearn.proposition_A_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:47:10.418478+00:00
-- url     : https://prove2.me/submissions/0a94e868-ca5c-4c3d-ba2e-455fc80d70b9

import Mathlib
import Definitions.hex_a8.hex_02.Def_RobustLindbladLearn_PropA1
import Definitions.hex_4e.hex_2c.Def_RobustLindbladLearn_Recovery

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open scoped BigOperators Matrix ComplexOrder Classical

open RobustLindbladLearn
open LindbladTolerant.Testing

namespace PA1

section Pauli

variable {N : ℕ}

/-- The sign `∏_{i ∈ S} (−1)^{x_i}` of a Z-string. -/
def zs (S : Finset (Fin N)) (x : Qubits N) : ℂ :=
  ∏ i, (if i ∈ S then (if x i then (-1 : ℂ) else 1) else 1)

lemma onePauli0 (a b : Bool) : onePauli 0 a b = if a = b then 1 else 0 := by
  simp [onePauli]

lemma onePauli3 (a b : Bool) : onePauli 3 a b = if a = b then (if a then -1 else 1) else 0 := by
  cases a <;> cases b <;> simp [onePauli] <;> decide

lemma onePauli1 (a b : Bool) : onePauli 1 a b = if a = b then 0 else 1 := by
  cases a <;> cases b <;> simp [onePauli] <;> decide

lemma zmat (S : Finset (Fin N)) : pm (zString S) = Matrix.diagonal (zs S) := by
  ext x y
  simp only [pm, pauliMatrix, zString, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl, zs]
    apply Finset.prod_congr rfl; intro i _
    by_cases hi : i ∈ S
    · rw [if_pos hi, if_pos hi, onePauli3, if_pos rfl]
    · rw [if_neg hi, if_neg hi, onePauli0, if_pos rfl]
  · rw [if_neg hxy]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra h; push_neg at h; exact hxy (funext h)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    by_cases hS : i ∈ S
    · rw [if_pos hS, onePauli3, if_neg hi]
    · rw [if_neg hS, onePauli0, if_neg hi]

/-- Flip the bit `s`. -/
def flipQ (s : Fin N) (x : Qubits N) : Qubits N := Function.update x s (!x s)

lemma flipQ_flipQ (s : Fin N) (x : Qubits N) : flipQ s (flipQ s x) = x := by
  funext i
  unfold flipQ
  by_cases h : i = s
  · subst h; simp
  · simp [Function.update_of_ne h]

lemma flipQ_eq_iff (s : Fin N) (x y : Qubits N) : y = flipQ s x ↔ x = flipQ s y := by
  constructor
  · intro h; rw [h, flipQ_flipQ]
  · intro h; rw [h, flipQ_flipQ]

/-- The bit-flip `X_s` as a permutation matrix. -/
def xM (s : Fin N) : MOp N := Matrix.of fun x y => if y = flipQ s x then 1 else 0

lemma xmat (s : Fin N) : pm (single s 1) = xM s := by
  ext x y
  simp only [pm, pauliMatrix, single, xM, Matrix.of_apply]
  by_cases h : y = flipQ s x
  · rw [if_pos h]
    apply Finset.prod_eq_one; intro i _
    by_cases his : i = s
    · subst his
      rw [if_pos rfl, onePauli1, h]
      simp [flipQ]
    · rw [if_neg his, onePauli0, h]
      simp [flipQ, Function.update_of_ne his]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ flipQ s x i := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    by_cases his : i = s
    · subst his
      rw [if_pos rfl, onePauli1]
      simp only [flipQ, Function.update_self] at hi
      have : x i = y i := by cases hx : x i <;> cases hy : y i <;> simp_all
      rw [if_pos this]
    · rw [if_neg his, onePauli0]
      simp only [flipQ, Function.update_of_ne his] at hi
      rw [if_neg (Ne.symm hi)]

lemma xM_mul_apply (s : Fin N) (A : MOp N) (x y : Qubits N) : (xM s * A) x y = A (flipQ s x) y := by
  simp only [Matrix.mul_apply, xM, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (flipQ s x)]
  simp

lemma mul_xM_apply (s : Fin N) (A : MOp N) (x y : Qubits N) : (A * xM s) x y = A x (flipQ s y) := by
  simp only [Matrix.mul_apply, xM, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  have : ∀ a, (y = flipQ s a) ↔ (a = flipQ s y) := fun a => flipQ_eq_iff s a y
  simp_rw [this]
  rw [Finset.sum_ite_eq' Finset.univ (flipQ s y)]
  simp

lemma xM_sq (s : Fin N) : xM s * xM s = 1 := by
  ext x y
  rw [xM_mul_apply, Matrix.one_apply]
  simp only [xM, Matrix.of_apply, flipQ_flipQ]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h]

lemma zs_flip (S : Finset (Fin N)) (s : Fin N) (x : Qubits N) :
    zs S (flipQ s x) = (if s ∈ S then -1 else 1) * zs S x := by
  unfold zs
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s),
    ← Finset.mul_prod_erase Finset.univ (fun i => if i ∈ S then (if x i then (-1 : ℂ) else 1) else 1)
      (Finset.mem_univ s)]
  have hrest : ∏ i ∈ Finset.univ.erase s, (if i ∈ S then (if flipQ s x i then (-1 : ℂ) else 1) else 1) =
      ∏ i ∈ Finset.univ.erase s, (if i ∈ S then (if x i then (-1 : ℂ) else 1) else 1) := by
    apply Finset.prod_congr rfl; intro i hi
    rw [Finset.mem_erase] at hi
    simp [flipQ, Function.update_of_ne hi.1]
  rw [hrest, ← mul_assoc]
  congr 1
  simp only [flipQ, Function.update_self]
  by_cases hs : s ∈ S
  · rw [if_pos hs, if_pos hs, if_pos hs]; cases x s <;> simp
  · rw [if_neg hs, if_neg hs, if_neg hs]; ring

lemma xzx (S : Finset (Fin N)) (s : Fin N) :
    xM s * pm (zString S) * xM s = (if s ∈ S then (-1 : ℂ) else 1) • pm (zString S) := by
  ext x y
  rw [mul_xM_apply, xM_mul_apply, zmat, Matrix.smul_apply, Matrix.diagonal_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  by_cases h : x = y
  · subst h; rw [if_pos rfl, if_pos rfl, zs_flip]
  · rw [if_neg h, if_neg (fun h' => h (by
      have := congrArg (flipQ s) h'; rwa [flipQ_flipQ, flipQ_flipQ] at this)), mul_zero]

lemma zs_mul (S T : Finset (Fin N)) (x : Qubits N) :
    zs S x * zs T x = ∏ i, ((if i ∈ S then (if x i then (-1 : ℂ) else 1) else 1) *
      (if i ∈ T then (if x i then (-1 : ℂ) else 1) else 1)) := by
  unfold zs; rw [← Finset.prod_mul_distrib]

lemma trace_zz (S T : Finset (Fin N)) :
    (pm (zString S) * pm (zString T)).trace = if S = T then (2 : ℂ) ^ N else 0 := by
  rw [zmat, zmat, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  simp_rw [zs_mul]
  rw [← Fintype.prod_sum (fun i (b : Bool) => (if i ∈ S then (if b then (-1 : ℂ) else 1) else 1) *
      (if i ∈ T then (if b then (-1 : ℂ) else 1) else 1))]
  have hterm : ∀ i : Fin N, ∑ b : Bool, (if i ∈ S then (if b then (-1 : ℂ) else 1) else 1) *
      (if i ∈ T then (if b then (-1 : ℂ) else 1) else 1) = if (i ∈ S ↔ i ∈ T) then 2 else 0 := by
    intro i
    rw [Fintype.sum_bool]
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT] <;> norm_num
  simp_rw [hterm]
  by_cases hST : S = T
  · subst hST
    simp
  · rw [if_neg hST]
    obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ S ↔ i ∈ T) := by
      by_contra h; push_neg at h; exact hST (Finset.ext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

lemma zH (S : Finset (Fin N)) : (pm (zString S))ᴴ = pm (zString S) := by
  rw [zmat, Matrix.diagonal_conjTranspose]
  congr 1
  funext x
  simp only [Pi.star_apply, zs, star_prod]
  apply Finset.prod_congr rfl; intro i _
  split_ifs <;> simp

lemma zsq (S : Finset (Fin N)) : pm (zString S) * pm (zString S) = 1 := by
  rw [zmat, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext x
  rw [zs_mul]
  apply Finset.prod_eq_one; intro i _
  split_ifs <;> simp

lemma support_zString (S : Finset (Fin N)) : support (zString S) = S := by
  ext i; simp [support, zString]

lemma zString_inj {S T : Finset (Fin N)} (h : zString S = zString T) : S = T := by
  rw [← support_zString S, ← support_zString T, h]

lemma support_single (s : Fin N) : support (single s (1 : Fin 4)) = {s} := by
  ext i; simp [support, single]

end Pauli

section Super

variable {N : ℕ}

lemma adj_lr (A B : MOp N) : adjHS (lr A B) = lr Aᴴ Bᴴ := by
  ext ij rs
  simp only [adjHS, lr, leftRight, Matrix.conjTranspose_apply, star_mul']
  try ring

lemma app_lr (A B Y : MOp N) : app (lr A B) Y = A * Y * B := by
  ext i j
  simp only [app, applySuper, lr, leftRight, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro s _
  apply Finset.sum_congr rfl; intro r _
  ring

lemma app_add' (Y Z : SOp N) (X : MOp N) : app (Y + Z) X = app Y X + app Z X := by
  ext a b
  simp only [app, applySuper, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

lemma app_sub' (Y Z : SOp N) (X : MOp N) : app (Y - Z) X = app Y X - app Z X := by
  ext a b
  simp only [app, applySuper, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma app_smul' (c : ℂ) (Y : SOp N) (X : MOp N) : app (c • Y) X = c • app Y X := by
  ext a b
  simp only [app, applySuper, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro r _
  apply Finset.sum_congr rfl; intro s _
  ring

lemma app_zero' (X : MOp N) : app (0 : SOp N) X = 0 := by
  ext a b; simp [app, applySuper]

/-- `Y ↦ app Y X` as an additive map. -/
def appHom' (X : MOp N) : SOp N →+ MOp N where
  toFun Y := app Y X
  map_zero' := app_zero' X
  map_add' Y Z := app_add' Y Z X

lemma app_sum' {ι : Type*} (s : Finset ι) (f : ι → SOp N) (X : MOp N) :
    app (∑ i ∈ s, f i) X = ∑ i ∈ s, app (f i) X :=
  map_sum (appHom' X) f s

lemma adj_sum {ι : Type*} (s : Finset ι) (f : ι → SOp N) :
    adjHS (∑ i ∈ s, f i) = ∑ i ∈ s, adjHS (f i) := by
  unfold adjHS; exact Matrix.conjTranspose_sum _ _

lemma adj_smul (c : ℂ) (Y : SOp N) : adjHS (c • Y) = star c • adjHS Y := by
  unfold adjHS; exact Matrix.conjTranspose_smul _ _

/-- The Heisenberg action of a dissipator basis map on Z-strings. -/
lemma app_adj_diss (S T : Finset (Fin N)) (Y : MOp N) :
    app (adjHS (dissBasis (zString S) (zString T))) Y =
      pm (zString S) * Y * pm (zString T) - (1 / 2 : ℂ) •
        (pm (zString S) * pm (zString T) * Y + Y * (pm (zString S) * pm (zString T))) := by
  unfold dissBasis
  have h1 : adjHS (lr (pm (zString S)) (pm (zString T)) - (1 / 2 : ℂ) •
      (lr (pm (zString T) * pm (zString S)) 1 + lr 1 (pm (zString T) * pm (zString S)))) =
      lr (pm (zString S)) (pm (zString T)) - (1 / 2 : ℂ) •
        (lr (pm (zString S) * pm (zString T)) 1 + lr 1 (pm (zString S) * pm (zString T))) := by
    have hsub : ∀ A B : SOp N, adjHS (A - B) = adjHS A - adjHS B := fun A B => by
      unfold adjHS; exact Matrix.conjTranspose_sub _ _
    have hadd : ∀ A B : SOp N, adjHS (A + B) = adjHS A + adjHS B := fun A B => by
      unfold adjHS; exact Matrix.conjTranspose_add _ _
    rw [hsub, adj_smul, hadd, adj_lr, adj_lr, adj_lr, zH, zH, Matrix.conjTranspose_mul, zH, zH,
      Matrix.conjTranspose_one]
    congr 2
    norm_num
  rw [h1, app_sub', app_smul', app_add', app_lr, app_lr, app_lr, Matrix.mul_one, Matrix.one_mul]

/-- The trace `Tr[X_s L†(X_s)]` for a dissipator basis map on Z-strings. -/
lemma trace_diss (S T : Finset (Fin N)) (s : Fin N) :
    (pm (single s 1) * app (adjHS (dissBasis (zString S) (zString T))) (pm (single s 1))).trace =
      ((if s ∈ S then (-1 : ℂ) else 1) - 1) * (if S = T then (2 : ℂ) ^ N else 0) := by
  rw [app_adj_diss, xmat]
  set X := xM s
  set P := pm (zString S)
  set Q := pm (zString T)
  have hXX : X * X = 1 := xM_sq s
  have h1 : (X * (P * X * Q)).trace = (if s ∈ S then (-1 : ℂ) else 1) * (P * Q).trace := by
    have : X * (P * X * Q) = (X * P * X) * Q := by simp only [Matrix.mul_assoc]
    rw [this, xzx, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have h2 : (X * (P * Q * X)).trace = (P * Q).trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, hXX, Matrix.mul_one]
  have h3 : (X * (X * (P * Q))).trace = (P * Q).trace := by
    rw [← Matrix.mul_assoc, hXX, Matrix.one_mul]
  rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_add,
    Matrix.trace_add, h1, h2, h3, trace_zz, smul_eq_mul]
  ring

end Super

section Construction

variable {m : ℕ}

lemma mem_suppA1 (x : Fin (2 * m)) (j : Fin m) :
    x ∈ suppA1 j ↔ x.val = m + j.val ∨ x.val = j.val ∨ (1 ≤ j.val ∧ x.val + 1 = j.val) ∨
      (3 ≤ j.val ∧ x.val + 3 = j.val) := by
  unfold suppA1
  by_cases h1 : 1 ≤ j.val <;> by_cases h3 : 3 ≤ j.val <;>
    simp [h1, h3, pQ, sQ, Fin.ext_iff] <;> omega

lemma pQ_mem (j : Fin m) : pQ j ∈ suppA1 j := by
  rw [mem_suppA1]; left; rfl

lemma sQ_mem (j : Fin m) : sQ j ∈ suppA1 j := by
  rw [mem_suppA1]; right; left; rfl

lemma suppA1_inj {j l : Fin m} (h : suppA1 j = suppA1 l) : j = l := by
  have := pQ_mem j
  rw [h, mem_suppA1] at this
  simp only [pQ] at this
  apply Fin.ext
  omega

lemma suppA1_card (j : Fin m) : (suppA1 j).card ≤ 4 := by
  unfold suppA1
  have h1 : ({pQ j, sQ j} : Finset (Fin (2 * m))).card ≤ 2 := Finset.card_le_two
  have h2 : (if h : 1 ≤ j.val then ({sQ ⟨j.val - 1, by omega⟩} : Finset (Fin (2 * m))) else ∅).card ≤ 1 := by
    split_ifs <;> simp
  have h3 : (if h : 3 ≤ j.val then ({sQ ⟨j.val - 3, by omega⟩} : Finset (Fin (2 * m))) else ∅).card ≤ 1 := by
    split_ifs <;> simp
  calc _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ 4 := by omega

lemma PA1_inj {j l : Fin m} (h : PA1 j = PA1 l) : j = l :=
  suppA1_inj (zString_inj h)

lemma support_PA1 (j : Fin m) : support (PA1 j) = suppA1 j := support_zString _

lemma PA1_ne_zero (j : Fin m) : PA1 j ≠ 0 := by
  intro h
  have := support_PA1 j
  rw [h] at this
  have hm := pQ_mem j
  rw [← this] at hm
  simp [support] at hm

lemma trace_La (i : Fin m) (u : UnkA1 m → ℝ) :
    (pm (probeA1 i) * app (adjHS (LaA1 u)) (pm (probeA1 i))).trace =
      ∑ j : Fin m, (u (Sum.inl j) : ℂ) *
        (((if sQ i ∈ suppA1 j then (-1 : ℂ) else 1) - 1) * (2 : ℂ) ^ (2 * m)) := by
  unfold LaA1
  rw [adj_sum]
  simp_rw [adj_sum, adj_smul]
  rw [app_sum']
  simp_rw [app_sum', app_smul']
  rw [Matrix.mul_sum, Matrix.trace_sum]
  simp_rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.sum_eq_single j]
  · simp only [probeA1, PA1]
    rw [trace_diss, if_pos rfl, aOf, dif_pos rfl]
    simp
  · intro l _ hlj
    simp only [probeA1, PA1]
    rw [trace_diss, if_neg (fun h => hlj (suppA1_inj h).symm)]
    simp
  · intro h; exact absurd (Finset.mem_univ _) h

lemma row_inl (i j : Fin m) :
    rowA1 (probeA1 i) (probeA1 i) (Sum.inl j) = if sQ i ∈ suppA1 j then -2 else 0 := by
  unfold rowA1
  rw [trace_La]
  rw [Finset.sum_eq_single j]
  · simp only [if_true]
    have h2 : (2 : ℂ) ^ (2 * m) ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [Complex.ofReal_one, one_mul, mul_div_assoc, div_self h2, mul_one]
    split_ifs <;> norm_num
  · intro l _ hl
    rw [if_neg (fun h => hl (Sum.inl_injective h)), Complex.ofReal_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma row_inr (i : Fin m) (p : {p : Fin m × Fin m // p.1 < p.2} × Bool) :
    rowA1 (probeA1 i) (probeA1 i) (Sum.inr p) = 0 := by
  unfold rowA1
  rw [trace_La]
  rw [Finset.sum_eq_zero]
  · simp
  · intro j _
    rw [if_neg Sum.inl_ne_inr, Complex.ofReal_zero, zero_mul]

end Construction

section Bound

lemma lam_facts : lamStar ^ 3 = lamStar ^ 2 + 1 ∧ 1 < lamStar ∧ lamStar < 3 / 2 := by
  have hne : ({x : ℝ | x ^ 3 = x ^ 2 + 1}).Nonempty := by
    have hc : ContinuousOn (fun x : ℝ => x ^ 3 - x ^ 2 - 1) (Set.Icc 1 2) := by fun_prop
    have h0 : (0 : ℝ) ∈ Set.Icc ((fun x : ℝ => x ^ 3 - x ^ 2 - 1) 1)
        ((fun x : ℝ => x ^ 3 - x ^ 2 - 1) 2) := by norm_num
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hc h0
    refine ⟨x, ?_⟩
    simp only [Set.mem_setOf_eq]
    simp only at hx
    linarith
  have hbdd : BddAbove ({x : ℝ | x ^ 3 = x ^ 2 + 1}) := by
    refine ⟨2, fun x hx => ?_⟩
    simp only [Set.mem_setOf_eq] at hx
    by_contra h
    push_neg at h
    nlinarith [sq_nonneg x, mul_pos (by linarith : (0:ℝ) < x) (by linarith : (0:ℝ) < x)]
  have hcl : IsClosed ({x : ℝ | x ^ 3 = x ^ 2 + 1}) := isClosed_eq (by fun_prop) (by fun_prop)
  have hmem : lamStar ∈ ({x : ℝ | x ^ 3 = x ^ 2 + 1}) := hcl.csSup_mem hne hbdd
  simp only [Set.mem_setOf_eq] at hmem
  refine ⟨hmem, ?_, ?_⟩
  · by_contra h
    push_neg at h
    nlinarith [sq_nonneg lamStar]
  · by_contra h
    push_neg at h
    nlinarith [sq_nonneg lamStar]

variable {m : ℕ}

/-- Extension by zero of a vector on `Fin m` to `ℕ`. -/
def ext0 (g : Fin m → ℝ) (c : ℕ) : ℝ := if h : c < m then g ⟨c, h⟩ else 0

lemma sum_ind (g : Fin m → ℝ) (c : ℕ) :
    ∑ j : Fin m, (if j.val = c then g j else 0) = ext0 g c := by
  unfold ext0
  by_cases h : c < m
  · rw [dif_pos h, Finset.sum_eq_single ⟨c, h⟩]
    · simp
    · intro j _ hj
      rw [if_neg (fun h' => hj (Fin.ext h'))]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [dif_neg h]
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg (by have := j.isLt; omega)]

lemma row_relation (i : Fin m) (v : Fin m → ℝ) :
    ∑ j : Fin m, rowA1 (probeA1 i) (probeA1 i) (Sum.inl j) * v j =
      -2 * (ext0 v i.val + ext0 v (i.val + 1) + ext0 v (i.val + 3)) := by
  have key : ∀ j : Fin m, rowA1 (probeA1 i) (probeA1 i) (Sum.inl j) * v j =
      -2 * ((if j.val = i.val then v j else 0) + (if j.val = i.val + 1 then v j else 0) +
        (if j.val = i.val + 3 then v j else 0)) := by
    intro j
    rw [row_inl]
    have hi := i.isLt
    have hj := j.isLt
    have hmem := mem_suppA1 (sQ i) j
    simp only [sQ] at hmem
    by_cases h : sQ i ∈ suppA1 j
    · rw [if_pos h]
      have h' := hmem.mp h
      split_ifs <;> first | (exfalso; omega) | ring
    · rw [if_neg h]
      have h' : ¬ (i.val = m + j.val ∨ i.val = j.val ∨ (1 ≤ j.val ∧ i.val + 1 = j.val) ∨
          (3 ≤ j.val ∧ i.val + 3 = j.val)) := fun hh => h (hmem.mpr hh)
      split_ifs <;> first | (exfalso; omega) | ring
  simp_rw [key]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, sum_ind, sum_ind, sum_ind]

lemma row_li : LinearIndependent ℝ (fun i : Fin m => rowA1 (probeA1 i) (probeA1 i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hcoord : ∀ j : Fin m, ∑ i : Fin m, g i * rowA1 (probeA1 i) (probeA1 i) (Sum.inl j) = 0 := by
    intro j
    have := congrFun hg (Sum.inl j)
    simpa [Finset.sum_apply] using this
  have main : ∀ k : ℕ, ∀ i : Fin m, i.val = k → g i = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hik
      have h := hcoord i
      rw [Finset.sum_eq_single i] at h
      · rw [row_inl, if_pos (sQ_mem i)] at h
        linarith
      · intro i' _ hne
        rcases lt_or_gt_of_ne (Fin.val_injective.ne hne) with hlt | hgt
        · rw [ih i'.val (by omega) i' rfl, zero_mul]
        · rw [row_inl, if_neg, mul_zero]
          rw [mem_suppA1]
          simp only [sQ]
          have := i'.isLt
          omega
      · intro h'; exact absurd (Finset.mem_univ _) h'
  exact fun i => main i.val i rfl

end Bound

section Main

variable {m : ℕ}

lemma ext0_out (v : Fin m → ℝ) (c : ℕ) (hc : m ≤ c) : ext0 v c = 0 := by
  unfold ext0; rw [dif_neg (by omega)]

lemma main_bound (hm : 1 ≤ m) (C : Matrix (UnkA1 m) (UnkA1 m) ℝ) (σ : Fin m → UnkA1 m)
    (hσ : Function.Injective σ) (hrow : ∀ i : Fin m, C (σ i) = rowA1 (probeA1 i) (probeA1 i))
    (hdet : IsUnit C.det) : lamStar ^ (m - 1) / 2 ≤ infNormMat C⁻¹ := by
  obtain ⟨hl3, hl1, hl2⟩ := lam_facts
  have hCB : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C hdet
  let y : UnkA1 m → ℝ := fun a =>
    if h : ∃ i, σ i = a then -2 * (-1) ^ (m - 1 - (Classical.choose h).val) else 0
  have hy : ∀ i, y (σ i) = -2 * (-1) ^ (m - 1 - i.val) := by
    intro i
    have h : ∃ i', σ i' = σ i := ⟨i, rfl⟩
    simp only [y, dif_pos h]
    rw [hσ (Classical.choose_spec h)]
  have hyb : ∀ a, |y a| ≤ 2 := by
    intro a
    simp only [y]
    split_ifs
    · rw [abs_mul, abs_pow]; norm_num
    · norm_num
  obtain ⟨w, hw⟩ : ∃ w : UnkA1 m → ℝ, w = C⁻¹ *ᵥ y := ⟨_, rfl⟩
  have hCw : C *ᵥ w = y := by rw [hw, Matrix.mulVec_mulVec, hCB, Matrix.one_mulVec]
  obtain ⟨v, hv⟩ : ∃ v : Fin m → ℝ, ∀ j, v j = w (Sum.inl j) := ⟨fun j => w (Sum.inl j), fun _ => rfl⟩
  have hrel : ∀ i : Fin m, ext0 v i.val + ext0 v (i.val + 1) + ext0 v (i.val + 3) =
      (-1) ^ (m - 1 - i.val) := by
    intro i
    have h1 := congrFun hCw (σ i)
    rw [hy] at h1
    simp only [Matrix.mulVec, dotProduct] at h1
    rw [hrow i, Fintype.sum_sum_type] at h1
    simp only [row_inr, zero_mul, Finset.sum_const_zero, add_zero, ← hv] at h1
    rw [row_relation] at h1
    linarith
  have hind : ∀ k : ℕ, k < m → lamStar ^ k ≤ (-1) ^ k * ext0 v (m - 1 - k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have hr := hrel ⟨m - 1 - k, by omega⟩
      simp only at hr
      have he : m - 1 - (m - 1 - k) = k := by omega
      rw [he] at hr
      have hsq : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
      have hV : (-1 : ℝ) ^ k * ext0 v (m - 1 - k) =
          1 - (-1) ^ k * ext0 v (m - 1 - k + 1) - (-1) ^ k * ext0 v (m - 1 - k + 3) := by
        have : ext0 v (m - 1 - k) = (-1) ^ k - ext0 v (m - 1 - k + 1) - ext0 v (m - 1 - k + 3) := by
          linarith
        rw [this]
        linear_combination hsq
      rw [hV]
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with h0 | h1 | h2 | h3
      · subst h0
        rw [ext0_out v (m - 1 - 0 + 1) (by omega), ext0_out v (m - 1 - 0 + 3) (by omega)]
        norm_num
      · subst h1
        rw [ext0_out v (m - 1 - 1 + 3) (by omega)]
        have hih := ih 0 (by omega) (by omega)
        have hidx : m - 1 - 1 + 1 = m - 1 - 0 := by omega
        rw [hidx]
        norm_num at hih ⊢
        linarith
      · subst h2
        rw [ext0_out v (m - 1 - 2 + 3) (by omega)]
        have hih := ih 1 (by omega) (by omega)
        have hidx : m - 1 - 2 + 1 = m - 1 - 1 := by omega
        rw [hidx]
        norm_num at hih ⊢
        nlinarith
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 3 := ⟨k - 3, by omega⟩
        have hih1 := ih (k' + 2) (by omega) (by omega)
        have hih2 := ih k' (by omega) (by omega)
        have hidx1 : m - 1 - (k' + 3) + 1 = m - 1 - (k' + 2) := by omega
        have hidx2 : m - 1 - (k' + 3) + 3 = m - 1 - k' := by omega
        rw [hidx1, hidx2]
        have hp1 : (-1 : ℝ) ^ (k' + 3) = -(-1) ^ (k' + 2) := by rw [pow_succ]; ring
        have hp2 : (-1 : ℝ) ^ (k' + 3) = -(-1) ^ k' := by rw [pow_add]; norm_num
        have hlam : lamStar ^ (k' + 3) = lamStar ^ (k' + 2) + lamStar ^ k' := by
          rw [pow_add, pow_add, hl3]; ring
        calc lamStar ^ (k' + 3) = lamStar ^ (k' + 2) + lamStar ^ k' := hlam
          _ ≤ (-1) ^ (k' + 2) * ext0 v (m - 1 - (k' + 2)) + (-1) ^ k' * ext0 v (m - 1 - k') := by
            linarith
          _ ≤ 1 - (-1) ^ (k' + 3) * ext0 v (m - 1 - (k' + 2)) -
              (-1) ^ (k' + 3) * ext0 v (m - 1 - k') := by
            have e1 : (-1 : ℝ) ^ (k' + 3) * ext0 v (m - 1 - (k' + 2)) =
                -((-1) ^ (k' + 2) * ext0 v (m - 1 - (k' + 2))) := by rw [hp1]; ring
            have e2 : (-1 : ℝ) ^ (k' + 3) * ext0 v (m - 1 - k') =
                -((-1) ^ k' * ext0 v (m - 1 - k')) := by rw [hp2]; ring
            rw [e1, e2]; linarith
  have hfin := hind (m - 1) (by omega)
  rw [show m - 1 - (m - 1) = 0 by omega] at hfin
  have h0m : 0 < m := by omega
  have hv0 : ext0 v 0 = w (Sum.inl ⟨0, h0m⟩) := by
    unfold ext0; rw [dif_pos h0m, hv]
  have hle1 : (-1 : ℝ) ^ (m - 1) * ext0 v 0 ≤ |w (Sum.inl ⟨0, h0m⟩)| := by
    rw [hv0]
    calc (-1 : ℝ) ^ (m - 1) * w (Sum.inl ⟨0, h0m⟩) ≤ |(-1 : ℝ) ^ (m - 1) * w (Sum.inl ⟨0, h0m⟩)| :=
          le_abs_self _
      _ = |w (Sum.inl ⟨0, h0m⟩)| := by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hle2 : |w (Sum.inl ⟨0, h0m⟩)| ≤ 2 * infNormMat C⁻¹ := by
    rw [hw]
    simp only [Matrix.mulVec, dotProduct]
    calc |∑ b, C⁻¹ (Sum.inl ⟨0, h0m⟩) b * y b| ≤ ∑ b, |C⁻¹ (Sum.inl ⟨0, h0m⟩) b * y b| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b, |C⁻¹ (Sum.inl ⟨0, h0m⟩) b| * 2 := by
          apply Finset.sum_le_sum; intro b _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hyb b) (abs_nonneg _)
      _ = 2 * ∑ b, |C⁻¹ (Sum.inl ⟨0, h0m⟩) b| := by rw [← Finset.sum_mul]; ring
      _ ≤ 2 * infNormMat C⁻¹ := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          unfold infNormMat
          exact le_ciSup (f := fun i : UnkA1 m => ∑ j, |C⁻¹ i j|) (Set.finite_range _).bddAbove
            (Sum.inl (⟨0, h0m⟩ : Fin m))
  linarith

end Main

section Gen

variable {m : ℕ}

lemma lr_zero_left (B : MOp (2 * m)) : lr (0 : MOp (2 * m)) B = 0 := by
  ext ij rs; simp [lr, leftRight]

lemma lr_zero_right (A : MOp (2 * m)) : lr A (0 : MOp (2 * m)) = 0 := by
  ext ij rs; simp [lr, leftRight]

lemma hamSuper_zero : hamSuper (0 : MOp (2 * m)) = 0 := by
  unfold hamSuper; rw [lr_zero_left, lr_zero_right, sub_zero, smul_zero]

lemma half_add (X : SOp (2 * m)) : (1 / 2 : ℂ) • (X + X) = X := by
  rw [← two_smul ℂ X, smul_smul]; norm_num

lemma PA1_mem_paulisOnNI (j : Fin m) : PA1 j ∈ paulisOnNI (suppA1 j) := by
  simp only [paulisOnNI, paulisOn, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨by rw [support_PA1], PA1_ne_zero j⟩

lemma term_A1 (e : Finset (Fin (2 * m))) :
    termSuper e (DA1 m e) = if h : ∃ j, suppA1 j = e then
      lr (pm (PA1 h.choose)) (pm (PA1 h.choose)) - lr 1 1 else 0 := by
  unfold DA1
  by_cases h : ∃ j, suppA1 j = e
  · rw [dif_pos h, dif_pos h]
    unfold termSuper termHam termJump
    simp only [Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, hamSuper_zero, zero_add,
      Fin.sum_univ_one]
    have hJ : (∑ P ∈ paulisOnNI e, (if P = PA1 h.choose then (1 : ℂ) else 0) • pm P) =
        pm (PA1 h.choose) := by
      simp only [ite_smul, one_smul, zero_smul]
      rw [Finset.sum_ite_eq' (paulisOnNI e) (PA1 h.choose) (fun P => pm P)]
      rw [if_pos]
      have := PA1_mem_paulisOnNI h.choose
      rwa [h.choose_spec] at this
    rw [hJ]
    simp only [PA1]
    rw [zH, zsq, half_add]
  · rw [dif_neg h, dif_neg h]
    unfold termSuper termHam
    simp only [Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero]
    exact hamSuper_zero

lemma img_sub_regions : (Finset.univ.image (suppA1 (m := m))) ⊆ regions (2 * m) 4 := by
  intro e he
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at he
  obtain ⟨j, rfl⟩ := he
  simp only [regions, Finset.mem_filter, Finset.mem_univ, true_and]
  exact suppA1_card j

lemma term_img (j : Fin m) :
    termSuper (suppA1 j) (DA1 m (suppA1 j)) = lr (pm (PA1 j)) (pm (PA1 j)) - lr 1 1 := by
  rw [term_A1]
  have h : ∃ j', suppA1 j' = suppA1 j := ⟨j, rfl⟩
  rw [dif_pos h, suppA1_inj h.choose_spec]

lemma term_out (e : Finset (Fin (2 * m))) (he : e ∉ Finset.univ.image (suppA1 (m := m))) :
    termSuper e (DA1 m e) = 0 := by
  rw [term_A1, dif_neg]
  rintro ⟨j, rfl⟩
  exact he (Finset.mem_image_of_mem _ (Finset.mem_univ j))

lemma genK_A1 : genK 4 (DA1 m) = LA1 m := by
  unfold genK LA1
  simp only [Decomp.term]
  rw [← Finset.sum_subset img_sub_regions (fun e _ he => term_out e he)]
  rw [Finset.sum_image (fun j _ l _ h => suppA1_inj h)]
  apply Finset.sum_congr rfl; intro j _
  exact term_img j

lemma genHG_A1 : LA1 m = genHG ((fun _ => 0), fun P Q => if P = Q ∧ ∃ j : Fin m, P = PA1 j then 1 else 0) := by
  unfold genHG LA1
  simp only [zero_smul, Finset.sum_const_zero, hamSuper_zero, zero_add]
  have hinner : ∀ P ∈ Finset.univ.filter (fun P : Pauli (2 * m) => P ≠ 0),
      ∑ Q ∈ Finset.univ.filter (fun Q : Pauli (2 * m) => Q ≠ 0),
        (if P = Q ∧ ∃ j : Fin m, P = PA1 j then (1 : ℂ) else 0) • dissBasis P Q =
      if ∃ j : Fin m, P = PA1 j then dissBasis P P else 0 := by
    intro P hP
    rw [Finset.sum_eq_single P]
    · by_cases hj : ∃ j : Fin m, P = PA1 j
      · rw [if_pos ⟨rfl, hj⟩, if_pos hj, one_smul]
      · rw [if_neg (fun h => hj h.2), if_neg hj, zero_smul]
    · intro Q _ hQ
      rw [if_neg (fun h => hQ h.1.symm), zero_smul]
    · intro h; exact absurd hP h
  rw [Finset.sum_congr rfl hinner]
  rw [← Finset.sum_filter]
  have hfilt : (Finset.univ.filter (fun P : Pauli (2 * m) => P ≠ 0)).filter
      (fun P => ∃ j : Fin m, P = PA1 j) = Finset.univ.image PA1 := by
    ext P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨_, j, rfl⟩; exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨PA1_ne_zero j, j, rfl⟩
  rw [hfilt, Finset.sum_image (fun j _ l _ h => PA1_inj h)]
  apply Finset.sum_congr rfl; intro j _
  unfold dissBasis
  simp only [PA1]
  rw [zsq, half_add]

end Gen

section Norms

variable {N : ℕ}

lemma hsNorm_eq' (X : MOp N) :
    hsNorm X = @Norm.norm _ (Matrix.frobeniusNormedAddCommGroup (m := Qubits N) (n := Qubits N)
      (α := ℂ)).toNorm X := by
  rw [@Matrix.frobenius_norm_def (Qubits N) (Qubits N) ℂ _ _ _ X, hsNorm, Real.sqrt_eq_rpow]
  congr 1
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
  rw [Complex.normSq_eq_norm_sq, Real.rpow_two]

lemma hsNorm_sub_le' (X Y : MOp N) : hsNorm (X - Y) ≤ hsNorm X + hsNorm Y := by
  letI := Matrix.frobeniusNormedAddCommGroup (m := Qubits N) (n := Qubits N) (α := ℂ)
  simp only [hsNorm_eq']
  exact norm_sub_le X Y

lemma hsNorm_pos' (X : MOp N) (hX : X ≠ 0) : 0 < hsNorm X := by
  letI := Matrix.frobeniusNormedAddCommGroup (m := Qubits N) (n := Qubits N) (α := ℂ)
  simp only [hsNorm_eq']
  exact norm_pos_iff.mpr hX

lemma normSq_zs (S : Finset (Fin N)) (x : Qubits N) : Complex.normSq (zs S x) = 1 := by
  unfold zs
  rw [map_prod]
  apply Finset.prod_eq_one; intro i _
  split_ifs <;> simp

lemma hsNorm_conj_z (S : Finset (Fin N)) (X : MOp N) :
    hsNorm (pm (zString S) * X * pm (zString S)) = hsNorm X := by
  unfold hsNorm
  congr 1
  apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _
  rw [zmat, Matrix.mul_diagonal, Matrix.diagonal_mul, map_mul, map_mul, normSq_zs, normSq_zs]
  ring

lemma norm22_le (L : SOp N) (c : ℝ) (hc : 0 ≤ c) (h : ∀ X : MOp N, hsNorm (app L X) ≤ c * hsNorm X) :
    norm22 L ≤ c := by
  unfold norm22
  apply csSup_le
  · exact ⟨_, 1, one_ne_zero, rfl⟩
  · rintro r ⟨X, hX, rfl⟩
    rw [div_le_iff₀ (hsNorm_pos' X hX)]
    exact h X

lemma norm22_z (S : Finset (Fin N)) :
    norm22 (adjHS (lr (pm (zString S)) (pm (zString S)) - lr 1 1)) ≤ 2 := by
  have hadj : adjHS (lr (pm (zString S)) (pm (zString S)) - lr 1 1) =
      lr (pm (zString S)) (pm (zString S)) - lr 1 1 := by
    have hsub : ∀ A B : SOp N, adjHS (A - B) = adjHS A - adjHS B := fun A B => by
      unfold adjHS; exact Matrix.conjTranspose_sub _ _
    rw [hsub, adj_lr, adj_lr, zH, Matrix.conjTranspose_one]
  rw [hadj]
  apply norm22_le _ 2 (by norm_num)
  intro X
  rw [app_sub', app_lr, app_lr, Matrix.one_mul, Matrix.mul_one]
  calc hsNorm (pm (zString S) * X * pm (zString S) - X)
      ≤ hsNorm (pm (zString S) * X * pm (zString S)) + hsNorm X := hsNorm_sub_le' _ _
    _ = 2 * hsNorm X := by rw [hsNorm_conj_z]; ring

lemma norm22_zero : norm22 (adjHS (0 : SOp N)) ≤ 0 := by
  have : adjHS (0 : SOp N) = 0 := by unfold adjHS; exact Matrix.conjTranspose_zero
  rw [this]
  apply norm22_le _ 0 le_rfl
  intro X
  rw [app_zero']
  simp [hsNorm]

end Norms

section Alpha

variable {m : ℕ}

lemma count_le (u : Fin (2 * m)) :
    (Finset.univ.filter (fun j : Fin m => u ∈ suppA1 j)).card ≤ 3 := by
  have hu := u.isLt
  by_cases hum : m ≤ u.val
  · calc _ ≤ ({u.val - m} : Finset ℕ).card := by
          apply Finset.card_le_card_of_injOn (fun j : Fin m => j.val)
          · intro j hj
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, mem_suppA1] at hj
            simp only [Finset.coe_singleton, Set.mem_singleton_iff]
            have := j.isLt
            omega
          · intro a _ b _ h; exact Fin.ext h
      _ ≤ 3 := by simp
  · calc _ ≤ ({u.val, u.val + 1, u.val + 3} : Finset ℕ).card := by
          apply Finset.card_le_card_of_injOn (fun j : Fin m => j.val)
          · intro j hj
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, mem_suppA1] at hj
            simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff]
            have := j.isLt
            omega
          · intro a _ b _ h; exact Fin.ext h
      _ ≤ 3 := Finset.card_le_three

lemma alphaD_A1 (hm : 1 ≤ m) : alphaD 4 (DA1 m) ≤ 6 := by
  unfold alphaD
  haveI : Nonempty (Fin (2 * m)) := ⟨⟨0, by omega⟩⟩
  apply ciSup_le
  intro u
  set img := Finset.univ.image (suppA1 (m := m))
  have hg : ∀ e, norm22 (adjHS ((DA1 m).term e)) ≤ if e ∈ img then 2 else 0 := by
    intro e
    simp only [Decomp.term]
    by_cases he : e ∈ img
    · rw [if_pos he]
      simp only [img, Finset.mem_image, Finset.mem_univ, true_and] at he
      obtain ⟨j, rfl⟩ := he
      rw [term_img]
      simp only [PA1]
      exact norm22_z _
    · rw [if_neg he, term_out e he]
      exact norm22_zero
  calc ∑ e ∈ (regions (2 * m) 4).filter (fun e => u ∈ e), norm22 (adjHS ((DA1 m).term e))
      ≤ ∑ e ∈ (regions (2 * m) 4).filter (fun e => u ∈ e), (if e ∈ img then (2 : ℝ) else 0) :=
        Finset.sum_le_sum (fun e _ => hg e)
    _ = ∑ e ∈ ((regions (2 * m) 4).filter (fun e => u ∈ e)).filter (fun e => e ∈ img), (2 : ℝ) := by
        rw [Finset.sum_filter (fun e => e ∈ img)]
    _ = 2 * (((regions (2 * m) 4).filter (fun e => u ∈ e)).filter (fun e => e ∈ img)).card := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 2 * 3 := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        have hsub : ((regions (2 * m) 4).filter (fun e => u ∈ e)).filter (fun e => e ∈ img) ⊆
            (Finset.univ.filter (fun j : Fin m => u ∈ suppA1 j)).image suppA1 := by
          intro e he
          simp only [Finset.mem_filter, img, Finset.mem_image, Finset.mem_univ, true_and] at he
          obtain ⟨⟨_, hue⟩, j, rfl⟩ := he
          exact Finset.mem_image_of_mem _ (by simp [hue])
        have := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (count_le u))
        exact_mod_cast this
    _ = 6 := by norm_num

end Alpha

section Inter

variable {m : ℕ}

lemma close_of_meet (j l : Fin m) (hne : l ≠ j) (hd : ¬ Disjoint (suppA1 l) (suppA1 j)) :
    ((l.val : ℤ) - j.val) ∈ ({-3, -2, -1, 1, 2, 3} : Finset ℤ) := by
  rw [Finset.not_disjoint_iff] at hd
  obtain ⟨x, hxl, hxj⟩ := hd
  rw [mem_suppA1] at hxl hxj
  have hne' : l.val ≠ j.val := fun h => hne (Fin.ext h)
  have := l.isLt
  have := j.isLt
  have := x.isLt
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

lemma interdeg_A1 :
    InterDegLE ((Finset.univ : Finset (Fin m)).image (fun j => support (PA1 j))) 6 := by
  have hE : (Finset.univ : Finset (Fin m)).image (fun j => support (PA1 j)) =
      Finset.univ.image suppA1 := by
    apply Finset.image_congr; intro j _; exact support_PA1 j
  rw [hE]
  intro e he
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at he
  obtain ⟨j, rfl⟩ := he
  have hsub : (Finset.univ.image suppA1).filter (fun e' => e' ≠ suppA1 j ∧ ¬ Disjoint e' (suppA1 j)) ⊆
      (Finset.univ.filter (fun l : Fin m => l ≠ j ∧ ¬ Disjoint (suppA1 l) (suppA1 j))).image suppA1 := by
    intro e' he'
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at he'
    obtain ⟨⟨l, rfl⟩, hne, hd⟩ := he'
    refine Finset.mem_image_of_mem _ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => hne (by rw [h]), hd⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le
    _ ≤ ({-3, -2, -1, 1, 2, 3} : Finset ℤ).card := by
        apply Finset.card_le_card_of_injOn (fun l : Fin m => (l.val : ℤ) - j.val)
        · intro l hl
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hl
          exact close_of_meet j l hl.1 hl.2
        · intro a _ b _ h
          simp only at h
          exact Fin.ext (by omega)
    _ = 6 := by decide

end Inter

end PA1

open PA1 in
/-- Proposition A.1 (Rank-only completion can be ill-conditioned), arXiv:2606.23652v2, p. 58.
There is a universal `c > 0` such that for every `m ≥ 1`, on `2m` qubits, the diagonal Pauli
dissipator `L(ρ) = Σ_j (P_j ρ P_j − ρ)`, `P_j = Z_{p_j}Z_{s_j}Z_{s_{j−1}}Z_{s_{j−3}}`, is `4`-local
(a local-positive `4`-local decomposition into the terms `P_j ρ P_j − ρ` on `supp P_j`), has
support-intersection degree at most six and weighted interaction strength at most six, and its
candidate dissipative patches `supp P_j ∪ supp P_ℓ` have size at most eight; the `m` probes
`O_i = Q_i = X_{s_i}` are admissible (supported in the patch `supp P_i`) and their design rows
`a ↦ 2^{−2m} Tr[O_i L_a†(Q_i)]` on the Hermitian dissipative coefficient matrix of
`Ŝ_D = {P_1, …, P_m}` are linearly independent; and every square invertible design matrix
`C_full` (in the real coordinates of the Hermitian coefficient matrix) whose rows include these `m`
rows satisfies `‖C_full^{−1}‖_{∞→∞} ≥ c λ⋆^m`, `λ⋆ ≈ 1.46557` the largest real root of
`λ³ = λ² + 1`. -/
theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m →
      (genK 4 (DA1 m) = LA1 m ∧ alphaD 4 (DA1 m) ≤ 6 ∧
        LA1 m = genHG ((fun _ => 0), fun P Q => if P = Q ∧ ∃ j : Fin m, P = PA1 j then 1 else 0) ∧
        (∀ j : Fin m, weight (PA1 j) ≤ 4) ∧
        InterDegLE ((Finset.univ : Finset (Fin m)).image (fun j => support (PA1 j))) 6 ∧
        ∀ j l : Fin m, (suppPair (PA1 j) (PA1 l)).card ≤ 8) ∧
      (∀ i : Fin m, support (probeA1 i) ⊆ support (PA1 i)) ∧
      LinearIndependent ℝ (fun i : Fin m => rowA1 (probeA1 i) (probeA1 i)) ∧
      ∀ (C : Matrix (UnkA1 m) (UnkA1 m) ℝ) (σ : Fin m → UnkA1 m), Function.Injective σ →
        (∀ i : Fin m, C (σ i) = rowA1 (probeA1 i) (probeA1 i)) → IsUnit C.det →
        c * lamStar ^ m ≤ infNormMat C⁻¹ := by
  obtain ⟨hl3, hl1, hl2⟩ := lam_facts
  refine ⟨1 / (2 * lamStar), by positivity, fun m hm => ⟨⟨genK_A1, alphaD_A1 hm, genHG_A1, ?_,
    interdeg_A1, ?_⟩, ?_, row_li, ?_⟩⟩
  · intro j
    unfold weight
    rw [support_PA1]
    exact suppA1_card j
  · intro j l
    unfold suppPair
    rw [support_PA1, support_PA1]
    calc _ ≤ _ := Finset.card_union_le _ _
      _ ≤ 4 + 4 := Nat.add_le_add (suppA1_card j) (suppA1_card l)
  · intro i
    unfold probeA1
    rw [support_single, support_PA1, Finset.singleton_subset_iff]
    exact sQ_mem i
  · intro C σ hσ hrow hdet
    have hb := main_bound hm C σ hσ hrow hdet
    have hpow : lamStar ^ m = lamStar ^ (m - 1) * lamStar := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    have hl0 : 0 < lamStar := by linarith
    calc 1 / (2 * lamStar) * lamStar ^ m = lamStar ^ (m - 1) / 2 := by
          rw [hpow]; field_simp
      _ ≤ infNormMat C⁻¹ := hb
