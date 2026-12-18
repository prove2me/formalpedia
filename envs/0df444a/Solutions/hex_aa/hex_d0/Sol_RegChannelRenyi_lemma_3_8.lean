-- Prove2me | solution 1 for RegChannelRenyi.lemma_3_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:41:55.736274+00:00
-- url     : https://prove2.me/submissions/8a9b0806-08e8-492c-afff-283912dd86d4

import Mathlib
import Definitions.hex_2c.hex_8d.Def_RegChannelRenyi_Variational

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology

noncomputable section

open RegChannelRenyi

namespace L38

/-! ### Part 1: polynomial interpolation of the functional calculus -/

lemma exists_interp (f : ℝ → ℝ) (S : Finset ℝ) :
    ∃ p : Polynomial ℝ, ∀ x ∈ S, p.eval x = f x := by
  refine ⟨Lagrange.interpolate S id f, fun x hx => ?_⟩
  have := Lagrange.eval_interpolate_at_node (r := f) (Set.injOn_id (S : Set ℝ)) hx
  simpa using this

lemma cfc_eq_aeval_two {n : Type} [Fintype n] [DecidableEq n] (f : ℝ → ℝ)
    (X Y : Matrix n n ℂ) (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    ∃ p : Polynomial ℝ, cfc f X = Polynomial.aeval X p ∧ cfc f Y = Polynomial.aeval Y p := by
  classical
  obtain ⟨p, hp⟩ := exists_interp f
    (Finset.image hX.eigenvalues Finset.univ ∪ Finset.image hY.eigenvalues Finset.univ)
  refine ⟨p, ?_, ?_⟩
  · rw [← cfc_polynomial p X hX.isSelfAdjoint]
    apply cfc_congr
    intro x hx
    rw [hX.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact (hp _ (by simp)).symm
  · rw [← cfc_polynomial p Y hY.isSelfAdjoint]
    apply cfc_congr
    intro x hx
    rw [hY.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact (hp _ (by simp)).symm

lemma aeval_mulVec {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ)
    (p : Polynomial ℝ) (v : n → ℂ) :
    (Polynomial.aeval X p) *ᵥ v =
      ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i • ((X ^ i) *ᵥ v) := by
  rw [Polynomial.aeval_eq_sum_range, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mulVec]

/-- powers of `X` preserve an `X`-invariant submodule -/
lemma pow_mulVec_mem {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ)
    (S : Submodule ℂ (n → ℂ)) (hS : ∀ v ∈ S, X *ᵥ v ∈ S) :
    ∀ k : ℕ, ∀ v ∈ S, (X ^ k) *ᵥ v ∈ S := by
  intro k
  induction k with
  | zero => intro v hv; simpa using hv
  | succ k ih =>
    intro v hv
    rw [pow_succ, ← Matrix.mulVec_mulVec]
    exact ih _ (hS v hv)

lemma aeval_mulVec_mem {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ)
    (S : Submodule ℂ (n → ℂ)) (hS : ∀ v ∈ S, X *ᵥ v ∈ S) (p : Polynomial ℝ) :
    ∀ v ∈ S, (Polynomial.aeval X p) *ᵥ v ∈ S := by
  intro v hv
  rw [aeval_mulVec]
  refine Submodule.sum_mem _ fun i _ => ?_
  exact Submodule.smul_of_tower_mem _ _ (pow_mulVec_mem X S hS i v hv)

/-- if `X` and `Y` agree on a `Y`-invariant submodule, so do their powers -/
lemma pow_mulVec_eq {n : Type} [Fintype n] [DecidableEq n] (X Y : Matrix n n ℂ)
    (W : Submodule ℂ (n → ℂ)) (hW : ∀ u ∈ W, Y *ᵥ u ∈ W) (hXY : ∀ u ∈ W, X *ᵥ u = Y *ᵥ u) :
    ∀ k : ℕ, ∀ u ∈ W, (X ^ k) *ᵥ u = (Y ^ k) *ᵥ u := by
  intro k
  induction k with
  | zero => intro u _; simp
  | succ k ih =>
    intro u hu
    rw [pow_succ, pow_succ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hXY u hu,
      ih _ (hW u hu)]

lemma aeval_mulVec_eq {n : Type} [Fintype n] [DecidableEq n] (X Y : Matrix n n ℂ)
    (W : Submodule ℂ (n → ℂ)) (hW : ∀ u ∈ W, Y *ᵥ u ∈ W) (hXY : ∀ u ∈ W, X *ᵥ u = Y *ᵥ u)
    (p : Polynomial ℝ) :
    ∀ u ∈ W, (Polynomial.aeval X p) *ᵥ u = (Polynomial.aeval Y p) *ᵥ u := by
  intro u hu
  rw [aeval_mulVec, aeval_mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_mulVec_eq X Y W hW hXY i u hu]

/-! ### Part 2: binomial bounds -/

lemma choose_le_pow (m j : ℕ) : Nat.choose (m + j) j ≤ (m + 1) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := Nat.add_one_mul_choose_eq (m + j) j
    -- (m + j + 1) * choose (m+j) j = choose (m+j+1) (j+1) * (j+1)
    have h2 : Nat.choose (m + (j + 1)) (j + 1) * (j + 1) ≤ (m + 1) ^ (j + 1) * (j + 1) := by
      have e : m + (j + 1) = m + j + 1 := by omega
      rw [e, ← h1]
      calc (m + j + 1) * Nat.choose (m + j) j ≤ (m + j + 1) * (m + 1) ^ j :=
            Nat.mul_le_mul_left _ ih
        _ ≤ ((m + 1) * (j + 1)) * (m + 1) ^ j := by
            apply Nat.mul_le_mul_right
            nlinarith
        _ = (m + 1) ^ (j + 1) * (j + 1) := by ring
    exact Nat.le_of_mul_le_mul_right h2 (Nat.succ_pos j)

lemma choose_bound (m k : ℕ) :
    Nat.choose (m + k - 1) (k - 1) ≤ (m + 1) ^ (k - 1) := by
  rcases k with _ | j
  · simp
  · have e : m + (j + 1) - 1 = m + j := by omega
    simp only [e, Nat.add_sub_cancel]
    exact choose_le_pow m j

lemma sym_card_le (m k : ℕ) :
    (k + m - 1).choose m ≤ Nat.choose (m + k - 1) (k - 1) := by
  rcases k with _ | j
  · rcases m with _ | m
    · simp
    · simp
  · have e1 : j + 1 + m - 1 = m + j := by omega
    have e2 : m + (j + 1) - 1 = m + j := by omega
    rw [e1, e2, Nat.add_sub_cancel, Nat.choose_symm_add]

/-! ### Part 3: the symmetric subspace and permutation invariance -/

section SymPart

variable {d : Type} [Fintype d] [DecidableEq d] {m : ℕ}

/-- the symmetric subspace of `(ℂ^d)^{⊗m}` -/
def Ssym (d : Type) [Fintype d] [DecidableEq d] (m : ℕ) : Submodule ℂ ((Fin m → d) → ℂ) where
  carrier := {v | ∀ (π : Equiv.Perm (Fin m)) (x : Fin m → d), v (x ∘ π) = v x}
  add_mem' := by
    intro a b ha hb π x
    simp only [Set.mem_ofPred_eq] at ha hb
    simp [ha π x, hb π x]
  zero_mem' := by intro π x; simp
  smul_mem' := by
    intro c v hv π x
    simp only [Set.mem_ofPred_eq] at hv
    simp [hv π x]

/-- its orthogonal complement -/
def Wperp (d : Type) [Fintype d] [DecidableEq d] (m : ℕ) : Submodule ℂ ((Fin m → d) → ℂ) where
  carrier := {u | ∀ w ∈ Ssym d m, star w ⬝ᵥ u = 0}
  add_mem' := by
    intro a b ha hb w hw
    simp only [Set.mem_ofPred_eq] at ha hb
    rw [dotProduct_add, ha w hw, hb w hw, add_zero]
  zero_mem' := by intro w _; simp
  smul_mem' := by
    intro c u hu w hw
    simp only [Set.mem_ofPred_eq] at hu
    rw [dotProduct_smul, hu w hw, smul_zero]

/-- the reindexing `x ↦ x ∘ π` of tensor indices -/
def permEquiv (d : Type) (m : ℕ) (π : Equiv.Perm (Fin m)) : (Fin m → d) ≃ (Fin m → d) where
  toFun x := x ∘ π
  invFun x := x ∘ π.symm
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

/-- simultaneous permutation invariance of a matrix on `(ℂ^d)^{⊗m}` -/
def PermInv (M : Matrix (Fin m → d) (Fin m → d) ℂ) : Prop :=
  ∀ (π : Equiv.Perm (Fin m)) (x y : Fin m → d), M (x ∘ π) (y ∘ π) = M x y

lemma mulVec_mem_Ssym (M : Matrix (Fin m → d) (Fin m → d) ℂ) (hM : PermInv M)
    (v : (Fin m → d) → ℂ) (hv : v ∈ Ssym d m) : M *ᵥ v ∈ Ssym d m := by
  intro π x
  simp only [Matrix.mulVec, dotProduct]
  rw [← (permEquiv d m π).sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h1 := hM π x y
  have h2 := hv π y
  simp only [permEquiv, Equiv.coe_fn_mk] at h1 h2 ⊢
  rw [h1, h2]

lemma mulVec_mem_Wperp (M : Matrix (Fin m → d) (Fin m → d) ℂ) (hM : PermInv M)
    (hH : M.IsHermitian) (u : (Fin m → d) → ℂ) (hu : u ∈ Wperp d m) : M *ᵥ u ∈ Wperp d m := by
  intro w hw
  rw [dotProduct_mulVec]
  have : star w ᵥ* M = star (M *ᵥ w) := by rw [star_mulVec, hH.eq]
  rw [this]
  exact hu _ (mulVec_mem_Ssym M hM w hw)

lemma comp_perm_iff (x y : Fin m → d) (π σ : Equiv.Perm (Fin m)) :
    x ∘ σ = y ∘ π ↔ x = y ∘ ⇑(π * σ⁻¹) := by
  constructor
  · intro h
    funext i
    have := congrFun h (σ⁻¹ i)
    simpa [Equiv.Perm.mul_apply] using this
  · intro h
    funext i
    rw [h]
    simp

/-- the symmetrization of the basis vector `e_y` -/
def wvec (y : Fin m → d) : (Fin m → d) → ℂ :=
  ((Fintype.card (Equiv.Perm (Fin m)) : ℂ)⁻¹) • ∑ π : Equiv.Perm (Fin m), Pi.single (y ∘ π) (1 : ℂ)

lemma wvec_mem (y : Fin m → d) : wvec y ∈ Ssym d m := by
  intro σ x
  simp only [wvec, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  congr 1
  have : ∀ π : Equiv.Perm (Fin m),
      (Pi.single (y ∘ ⇑π) (1 : ℂ) : (Fin m → d) → ℂ) (x ∘ ⇑σ) =
      (Pi.single (y ∘ ⇑(π * σ⁻¹)) (1 : ℂ) : (Fin m → d) → ℂ) x := by
    intro π
    simp only [Pi.single_apply, comp_perm_iff x y π σ]
  simp_rw [this]
  exact Equiv.sum_comp (Equiv.mulRight σ⁻¹)
    (fun π : Equiv.Perm (Fin m) => (Pi.single (y ∘ ⇑π) (1 : ℂ) : (Fin m → d) → ℂ) x)

lemma dot_wvec (w : (Fin m → d) → ℂ) (hw : w ∈ Ssym d m) (y : Fin m → d) :
    star w ⬝ᵥ wvec y = star (w y) := by
  simp only [wvec, dotProduct_smul, dotProduct_sum, dotProduct_single, mul_one, Pi.star_apply]
  have : ∀ π : Equiv.Perm (Fin m), star (w (y ∘ ⇑π)) = star (w y) := by
    intro π; rw [hw π y]
  simp_rw [this]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀, one_mul]
  exact_mod_cast (Fintype.card_pos (α := Equiv.Perm (Fin m))).ne'

lemma uvec_mem (y : Fin m → d) : Pi.single y (1 : ℂ) - wvec y ∈ Wperp d m := by
  intro w hw
  rw [dotProduct_sub, dot_wvec w hw y, dotProduct_single, mul_one, Pi.star_apply, sub_self]

/-- the key invariance: rows `x ∘ π` and `x` of `f(A + tR)` differ by a `t`-independent amount -/
lemma key (f : ℝ → ℝ) (A R : Matrix (Fin m → d) (Fin m → d) ℂ)
    (hA : A.IsHermitian) (hR : R.IsHermitian) (hAP : PermInv A) (hRP : PermInv R)
    (hRW : ∀ u ∈ Wperp d m, R *ᵥ u = 0) (t : ℝ) (π : Equiv.Perm (Fin m)) (x y : Fin m → d) :
    cfc f (A + (t : ℂ) • R) (x ∘ π) y - cfc f (A + (t : ℂ) • R) x y =
      cfc f A (x ∘ π) y - cfc f A x y := by
  set X := A + (t : ℂ) • R with hXdef
  have hX : X.IsHermitian := by
    refine hA.add ?_
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, hR.eq, Complex.star_def, Complex.conj_ofReal]
  have hXP : PermInv X := by
    intro σ a b
    simp only [hXdef, Matrix.add_apply, Matrix.smul_apply, hAP σ a b, hRP σ a b]
  have hXY : ∀ u ∈ Wperp d m, X *ᵥ u = A *ᵥ u := by
    intro u hu
    rw [hXdef, Matrix.add_mulVec, Matrix.smul_mulVec, hRW u hu, smul_zero, add_zero]
  obtain ⟨p, hpX, hpA⟩ := cfc_eq_aeval_two f X A hX hA
  have hcol : ∀ (M : Matrix (Fin m → d) (Fin m → d) ℂ) (z : Fin m → d),
      M z y = (M *ᵥ wvec y) z + (M *ᵥ (Pi.single y (1 : ℂ) - wvec y)) z := by
    intro M z
    rw [← Pi.add_apply, ← Matrix.mulVec_add, add_sub_cancel, Matrix.mulVec_single_one]
    rfl
  have hwX : (Polynomial.aeval X p) *ᵥ wvec y ∈ Ssym d m :=
    aeval_mulVec_mem X (Ssym d m) (mulVec_mem_Ssym X hXP) p _ (wvec_mem y)
  have hwA : (Polynomial.aeval A p) *ᵥ wvec y ∈ Ssym d m :=
    aeval_mulVec_mem A (Ssym d m) (mulVec_mem_Ssym A hAP) p _ (wvec_mem y)
  have hu : (Polynomial.aeval X p) *ᵥ (Pi.single y (1 : ℂ) - wvec y) =
      (Polynomial.aeval A p) *ᵥ (Pi.single y (1 : ℂ) - wvec y) :=
    aeval_mulVec_eq X A (Wperp d m) (mulVec_mem_Wperp A hAP hA) hXY p _ (uvec_mem y)
  rw [hpX, hpA, hcol (Polynomial.aeval X p) (x ∘ π), hcol (Polynomial.aeval X p) x,
    hcol (Polynomial.aeval A p) (x ∘ π), hcol (Polynomial.aeval A p) x, hu, hwX π x, hwA π x]
  ring

lemma deriv_rows_eq {ι : Type} (g : ℝ → Matrix ι ι ℂ) (i' i j : ι)
    (h : ∀ t, g t i' j - g t i j = g 0 i' j - g 0 i j) :
    deriv (fun t => g t i' j) 0 = deriv (fun t => g t i j) 0 := by
  have : (fun t => g t i' j) = fun t => g t i j + (g 0 i' j - g 0 i j) := by
    funext t; rw [← h t]; ring
  rw [this, deriv_add_const]

end SymPart

/-! ### Part 4: dimension count -/

section Counting

variable {d : Type} [Fintype d] [DecidableEq d] {m : ℕ}

/-- the multiset of letters of a word -/
def mset (x : Fin m → d) : Sym d m := ⟨Multiset.map x Finset.univ.val, by simp⟩

lemma eq_of_mset_eq (v : (Fin m → d) → ℂ) (hv : v ∈ Ssym d m) (x y : Fin m → d)
    (h : mset x = mset y) : v x = v y := by
  set e := Fintype.equivFin d
  have hsort : x ∘ ⇑(Tuple.sort (e ∘ x)) = y ∘ ⇑(Tuple.sort (e ∘ y)) := by
    have hmono1 := Tuple.monotone_sort (e ∘ x)
    have hmono2 := Tuple.monotone_sort (e ∘ y)
    have hperm : List.Perm (List.ofFn ((e ∘ x) ∘ ⇑(Tuple.sort (e ∘ x))))
        (List.ofFn ((e ∘ y) ∘ ⇑(Tuple.sort (e ∘ y)))) := by
      refine ((Tuple.sort (e ∘ x)).ofFn_comp_perm (e ∘ x)).trans ?_
      refine List.Perm.trans ?_ ((Tuple.sort (e ∘ y)).ofFn_comp_perm (e ∘ y)).symm
      have h' : Multiset.map (e ∘ x) Finset.univ.val = Multiset.map (e ∘ y) Finset.univ.val := by
        have := congrArg (fun μ : Sym d m => Multiset.map e μ.1) h
        simp only [mset, Multiset.map_map] at this
        exact this
      rw [Fin.univ_val_map, Fin.univ_val_map] at h'
      exact Multiset.coe_eq_coe.mp h'
    have heq := hperm.eq_of_sortedLE hmono1.sortedLE_ofFn hmono2.sortedLE_ofFn
    have heq2 := List.ofFn_injective heq
    funext i
    exact e.injective (congrFun heq2 i)
  rw [← hv (Tuple.sort (e ∘ x)) x, ← hv (Tuple.sort (e ∘ y)) y, hsort]

lemma finrank_Ssym_le : Module.finrank ℂ (Ssym d m) ≤ Fintype.card (Sym d m) := by
  classical
  let T := {μ : Sym d m // ∃ x : Fin m → d, mset x = μ}
  let rep : T → (Fin m → d) := fun μ => Classical.choose μ.2
  have hrep : ∀ μ : T, mset (rep μ) = μ.1 := fun μ => Classical.choose_spec μ.2
  let Φ : (Ssym d m) →ₗ[ℂ] (T → ℂ) :=
    { toFun := fun v μ => v.1 (rep μ)
      map_add' := by intro a b; funext μ; simp
      map_smul' := by intro c a; funext μ; simp }
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    apply Subtype.ext
    funext x
    have h1 : Φ v ⟨mset x, x, rfl⟩ = 0 := by rw [hv]; rfl
    have h2 : v.1 x = v.1 (rep ⟨mset x, x, rfl⟩) :=
      eq_of_mset_eq v.1 v.2 _ _ (hrep ⟨mset x, x, rfl⟩).symm
    rw [h2]
    exact h1
  calc Module.finrank ℂ (Ssym d m) ≤ Module.finrank ℂ (T → ℂ) :=
        LinearMap.finrank_le_finrank_of_injective hinj
    _ = Fintype.card T := Module.finrank_fintype_fun_eq_card ℂ
    _ ≤ Fintype.card (Sym d m) := Fintype.card_subtype_le _

lemma rank_le_of_rowPerm (D : Matrix (Fin m → d) (Fin m → d) ℂ)
    (hD : ∀ (π : Equiv.Perm (Fin m)) (x y : Fin m → d), D (x ∘ π) y = D x y) :
    D.rank ≤ Fintype.card (Sym d m) := by
  have hle : LinearMap.range D.mulVecLin ≤ Ssym d m := by
    rintro _ ⟨v, rfl⟩
    intro π x
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hD π x]
  calc D.rank = Module.finrank ℂ (LinearMap.range D.mulVecLin) := rfl
    _ ≤ Module.finrank ℂ (Ssym d m) := Submodule.finrank_mono hle
    _ ≤ _ := finrank_Ssym_le

end Counting

/-! ### Part 5: tensor powers -/

section Tensor

variable {d : Type} [Fintype d] [DecidableEq d] {m : ℕ}

lemma kronPow_permInv (B : Matrix d d ℂ) : PermInv (kronPow B m) := by
  intro π x y
  simp only [kronPow, Matrix.of_apply, Function.comp]
  exact Equiv.prod_comp π (fun i => B (x i) (y i))

lemma kronPow_hermitian (B : Matrix d d ℂ) (hB : B.IsHermitian) :
    (kronPow B m).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, kronPow, Matrix.of_apply, star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact hB.apply (x i) (y i)

/-- the product vector `ψ^{⊗m}` -/
def Psi (ψ : d → ℂ) (m : ℕ) : (Fin m → d) → ℂ := fun x => ∏ i, ψ (x i)

lemma kronPow_pure (ψ : d → ℂ) :
    kronPow (pureState ψ) m = vecMulVec (Psi ψ m) (star (Psi ψ m)) := by
  ext x y
  simp only [kronPow, pureState, Matrix.of_apply, vecMulVec_apply, Psi, Pi.star_apply, star_prod,
    Finset.prod_mul_distrib]

lemma Psi_mem (ψ : d → ℂ) : Psi ψ m ∈ Ssym d m := by
  intro π x
  simp only [Psi, Function.comp]
  exact Equiv.prod_comp π (fun i => ψ (x i))

lemma pure_kills (ψ : d → ℂ) : ∀ u ∈ Wperp d m, kronPow (pureState ψ) m *ᵥ u = 0 := by
  intro u hu
  rw [kronPow_pure, vecMulVec_mulVec, hu _ (Psi_mem ψ)]
  simp

lemma pureState_hermitian (ψ : d → ℂ) : (pureState ψ).IsHermitian := by
  ext i j
  simp [pureState, vecMulVec_apply, mul_comm]

end Tensor

end L38

theorem solution {d : Type} [Fintype d] [DecidableEq d] (A : Matrix d d ℂ) (hA : A.PosDef)
    (ψ : d → ℂ) (hψ : IsUnitVec ψ) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) (m : ℕ) :
    (fsA s (kronPow A m) (kronPow (pureState ψ) m)).rank ≤
        Nat.choose (m + Fintype.card d - 1) (Fintype.card d - 1) ∧
      Nat.choose (m + Fintype.card d - 1) (Fintype.card d - 1) ≤
        (m + 1) ^ (Fintype.card d - 1) := by
  refine ⟨?_, L38.choose_bound m (Fintype.card d)⟩
  have hAH : (kronPow A m).IsHermitian := L38.kronPow_hermitian A hA.isHermitian
  have hRH : (kronPow (pureState ψ) m).IsHermitian :=
    L38.kronPow_hermitian _ (L38.pureState_hermitian ψ)
  have hrow : ∀ (π : Equiv.Perm (Fin m)) (x y : Fin m → d),
      fsA s (kronPow A m) (kronPow (pureState ψ) m) (x ∘ π) y =
        fsA s (kronPow A m) (kronPow (pureState ψ) m) x y := by
    intro π x y
    have hk : ∀ f : ℝ → ℝ, ∀ t : ℝ,
        cfc f (kronPow A m + (t : ℂ) • kronPow (pureState ψ) m) (x ∘ π) y -
          cfc f (kronPow A m + (t : ℂ) • kronPow (pureState ψ) m) x y =
        cfc f (kronPow A m + ((0 : ℝ) : ℂ) • kronPow (pureState ψ) m) (x ∘ π) y -
          cfc f (kronPow A m + ((0 : ℝ) : ℂ) • kronPow (pureState ψ) m) x y := by
      intro f t
      rw [L38.key f _ _ hAH hRH (L38.kronPow_permInv A) (L38.kronPow_permInv _)
        (L38.pure_kills ψ) t π x y]
      simp
    unfold fsA
    split_ifs with hs
    · simp only [Matrix.of_apply]
      exact L38.deriv_rows_eq
        (fun t : ℝ => mlog (kronPow A m + (t : ℂ) • kronPow (pureState ψ) m)) _ _ _
        (fun t => hk Real.log t)
    · simp only [Matrix.of_apply]
      congr 1
      exact L38.deriv_rows_eq
        (fun t : ℝ => mpow (kronPow A m + (t : ℂ) • kronPow (pureState ψ) m) s) _ _ _
        (fun t => hk (fun x => x ^ s) t)
  calc _ ≤ Fintype.card (Sym d m) := L38.rank_le_of_rowPerm _ hrow
    _ = (Fintype.card d + m - 1).choose m := Sym.card_sym_eq_choose m
    _ ≤ _ := L38.sym_card_le m (Fintype.card d)
