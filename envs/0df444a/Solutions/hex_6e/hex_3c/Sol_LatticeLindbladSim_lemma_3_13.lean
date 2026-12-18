-- Prove2me | solution 1 for LatticeLindbladSim.lemma_3_13
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:35:58.704755+00:00
-- url     : https://prove2.me/submissions/36b53776-06f9-46c6-9c6a-4895abf5a286

import Mathlib
import Definitions.hex_6a.hex_12.Def_LatticeLindbladSim_Model
import Definitions.hex_f0.hex_9c.Def_LatticeLindbladSim_Dilation
import Definitions.hex_29.hex_26.Def_LatticeLindbladSim_Collision
import Theorems.hex_f1.hex_42.Thm_LatticeLindbladSim_lemma_3_12

set_option autoImplicit false

open Matrix
open scoped Matrix Kronecker ComplexOrder

open LatticeLindbladSim

namespace L313Aux

/-- `P ⊗ |r⟩⟨r|` is positive semidefinite when `P` is. -/
lemma psd_kron_single {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (P : Matrix m m ℂ) (hP : P.PosSemidef) (a : n) :
    (P ⊗ₖ Matrix.single a a (1 : ℂ)).PosSemidef := by
  set B : Matrix m (m × n) ℂ := Matrix.of fun i q => if i = q.1 ∧ q.2 = a then 1 else 0 with hB
  have e : P ⊗ₖ Matrix.single a a (1 : ℂ) = Bᴴ * P * B := by
    ext ⟨i, b⟩ ⟨j, c⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, hB,
      Matrix.of_apply, Matrix.single_apply]
    by_cases hb : b = a
    · by_cases hc : c = a
      · subst hb; subst hc; simp
      · subst hb
        have hc' : ¬ b = c := fun h => hc h.symm
        simp [hc, hc']
    · have hb' : ¬ a = b := fun h => hb h.symm
      simp [hb, hb']
  rw [e]
  exact hP.conjTranspose_mul_mul_same B

/-- `X ⊗ diag(d)` is positive semidefinite when `X` is and `d ≥ 0`. -/
lemma psd_kron_diag {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (X : Matrix m m ℂ) (hX : X.PosSemidef) (d : n → ℝ) (hd : ∀ r, 0 ≤ d r) :
    (X ⊗ₖ diagonal (fun r => (d r : ℂ))).PosSemidef := by
  have e : X ⊗ₖ diagonal (fun r => (d r : ℂ)) =
      ∑ r, (d r : ℂ) • (X ⊗ₖ Matrix.single r r (1 : ℂ)) := by
    ext ⟨i, s⟩ ⟨j, s'⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    by_cases hs : s = s'
    · subst hs; simp [mul_comm]
    · rw [if_neg hs, mul_zero]
      symm
      apply Finset.sum_eq_zero
      intro x _
      rw [if_neg]
      · simp
      · rintro ⟨rfl, rfl⟩; exact hs rfl
  rw [e]
  apply Matrix.posSemidef_sum
  intro r _
  exact (psd_kron_single X hX r).smul (Complex.zero_le_real.mpr (hd r))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : ℕ}

/-- The registers other than `a`. -/
abbrev Rest (a : Fin K) := {j : Fin K // j ≠ a} → Fin 2

/-- The splitting `ι × (Fin K → Fin 2) ≃ (ι × Fin 2) × Rest a`. -/
def Φ (a : Fin K) : ι × (Fin K → Fin 2) ≃ (ι × Fin 2) × Rest a :=
  ((Equiv.refl ι).prodCongr (Equiv.funSplitAt a (Fin 2))).trans
    (Equiv.prodAssoc ι (Fin 2) (Rest a)).symm

/-- The weight `∏_j τ_j^{c_j}` of a configuration. -/
def wt (τ : Fin K → ℝ) (c : Fin K → Fin 2) : ℝ := ∏ j, (if c j = 1 then τ j else 1)

/-- The weight of the other registers. -/
def wtRest (a : Fin K) (τ : Fin K → ℝ) (r : Rest a) : ℝ :=
  ∏ j : {j : Fin K // j ≠ a}, (if r j = 1 then τ j else 1)

/-- `τ^{n̂} = ⊗_j τ_j^{n̂_j}` on the ancillas. -/
noncomputable def Tτ (τ : Fin K → ℝ) : Op (ι × (Fin K → Fin 2)) :=
  (1 : Op ι) ⊗ₖ diagonal (fun c => ((wt τ c : ℝ) : ℂ))

lemma wt_split (a : Fin K) (τ : Fin K → ℝ) (c : Fin K → Fin 2) :
    wt τ c = (if c a = 1 then τ a else 1) * wtRest a τ (fun j => c j) := by
  unfold wt wtRest
  rw [Fintype.prod_eq_mul_prod_compl a]
  congr 1
  rw [Finset.prod_subtype (p := fun x => x ≠ a) ({a}ᶜ) (fun x => by simp)
    (fun i => if c i = 1 then τ i else 1)]

/-- The configuration with `b` on register `a` and `r` on the others. -/
def mk (a : Fin K) (b : Fin 2) (r : Rest a) : Fin K → Fin 2 :=
  (Equiv.funSplitAt a (Fin 2)).symm (b, r)

lemma Φ_symm_apply (a : Fin K) (i : ι) (b : Fin 2) (r : Rest a) :
    (Φ a).symm ((i, b), r) = (i, mk a b r) := rfl

lemma mk_self (a : Fin K) (b : Fin 2) (r : Rest a) : mk a b r a = b := by
  simp [mk, Equiv.funSplitAt_symm_apply]

lemma mk_ne (a : Fin K) (b : Fin 2) (r : Rest a) (x : Fin K) (hx : x ≠ a) :
    mk a b r x = r ⟨x, hx⟩ := by
  simp [mk, Equiv.funSplitAt_symm_apply, hx]

lemma mk_rest (a : Fin K) (b : Fin 2) (r : Rest a) : (fun j : {j : Fin K // j ≠ a} => mk a b r j) = r := by
  funext ⟨x, hx⟩
  exact mk_ne a b r x hx

lemma mk_rest_iff (a : Fin K) (b b' : Fin 2) (r r' : Rest a) :
    (∀ x, x ≠ a → mk a b r x = mk a b' r' x) ↔ r = r' := by
  constructor
  · intro h
    funext ⟨x, hx⟩
    have := h x hx
    rwa [mk_ne _ _ _ x hx, mk_ne _ _ _ x hx] at this
  · rintro rfl x hx
    rw [mk_ne _ _ _ x hx, mk_ne _ _ _ x hx]

lemma mk_eq_iff (a : Fin K) (b b' : Fin 2) (r r' : Rest a) :
    mk a b r = mk a b' r' ↔ b = b' ∧ r = r' := by
  unfold mk
  rw [Equiv.apply_eq_iff_eq, Prod.mk.injEq]

lemma lowerQ_mk (a : Fin K) (b b' : Fin 2) (r r' : Rest a) :
    lowerQ a (mk a b r) (mk a b' r') =
      Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ) b b' * (1 : Matrix (Rest a) (Rest a) ℂ) r r' := by
  unfold lowerQ
  simp only [mk_self, mk_rest_iff]
  by_cases hr : r = r'
  · subst hr
    fin_cases b <;> fin_cases b' <;> simp [Matrix.single_apply]
  · simp [hr, Matrix.one_apply]

lemma reindex_coupling (L : Op ι) (a : Fin K) :
    (coupling L a).submatrix (Φ a).symm (Φ a).symm =
      (L ⊗ₖ (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ))ᴴ +
        Lᴴ ⊗ₖ Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)) ⊗ₖ (1 : Op (Rest a)) := by
  ext ⟨⟨i, b⟩, r⟩ ⟨⟨i', b'⟩, r'⟩
  simp only [Matrix.submatrix_apply, Φ_symm_apply, coupling, Matrix.add_apply,
    Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, lowerQ_mk]
  have h1 : star ((1 : Matrix (Rest a) (Rest a) ℂ) r' r) = (1 : Matrix (Rest a) (Rest a) ℂ) r r' := by
    by_cases hr : r = r'
    · subst hr; simp
    · simp [Matrix.one_apply, hr, Ne.symm hr]
  rw [star_mul', h1]
  ring

lemma reindex_T (a : Fin K) (τ : Fin K → ℝ) :
    (Tτ (ι := ι) τ).submatrix (Φ a).symm (Φ a).symm =
      ((1 : Op ι) ⊗ₖ diagonal ![(1 : ℂ), ((τ a : ℝ) : ℂ)]) ⊗ₖ
        diagonal (fun r => ((wtRest a τ r : ℝ) : ℂ)) := by
  ext ⟨⟨i, b⟩, r⟩ ⟨⟨i', b'⟩, r'⟩
  simp only [Matrix.submatrix_apply, Φ_symm_apply, Tτ, Matrix.kroneckerMap_apply,
    Matrix.diagonal_apply, mk_eq_iff]
  by_cases hb : b = b'
  · subst hb
    by_cases hr : r = r'
    · subst hr
      rw [wt_split a τ (mk a b r), mk_self, mk_rest]
      fin_cases b <;> simp <;> ring
    · simp [hr]
  · simp [hb]

lemma sub_kron {m n : Type} (A B : Matrix m m ℂ) (D : Matrix n n ℂ) :
    (A - B) ⊗ₖ D = A ⊗ₖ D - B ⊗ₖ D := by
  ext; simp [sub_mul]

lemma reindex_exp (a : Fin K) (X : Op (ι × (Fin K → Fin 2))) :
    (NormedSpace.exp X).submatrix (Φ a).symm (Φ a).symm =
      NormedSpace.exp (X.submatrix (Φ a).symm (Φ a).symm) := by
  have h : Matrix.reindexAlgEquiv ℂ ℂ (Φ a) (NormedSpace.exp X) =
      NormedSpace.exp (Matrix.reindexAlgEquiv ℂ ℂ (Φ a) X) := by
    open scoped Matrix.Norms.Operator in
    exact NormedSpace.map_exp (Matrix.reindexAlgEquiv ℂ ℂ (Φ a))
      (continuous_id.matrix_reindex _ _) X
  simpa [Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply] using h

/-- `X ↦ X ⊗ 1` as a ring homomorphism. -/
noncomputable def kronOne (m n : Type) [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] :
    Matrix m m ℂ →+* Matrix (m × n) (m × n) ℂ where
  toFun X := X ⊗ₖ (1 : Matrix n n ℂ)
  map_one' := Matrix.one_kronecker_one
  map_mul' X Y := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  map_zero' := Matrix.zero_kronecker _
  map_add' X Y := Matrix.add_kronecker X Y _

lemma exp_kron_one {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (X : Matrix m m ℂ) :
    NormedSpace.exp (X ⊗ₖ (1 : Matrix n n ℂ)) = NormedSpace.exp X ⊗ₖ (1 : Matrix n n ℂ) := by
  have hc : Continuous (kronOne m n) := by
    apply continuous_matrix
    rintro ⟨i, x⟩ ⟨j, y⟩
    exact (continuous_id.matrix_elem i j).mul continuous_const
  have h : kronOne m n (NormedSpace.exp X) = NormedSpace.exp (kronOne m n X) := by
    open scoped Matrix.Norms.Operator in
    exact NormedSpace.map_exp (kronOne m n) hc X
  exact h.symm

lemma wtRest_nonneg (a : Fin K) (τ : Fin K → ℝ) (hτ : ∀ j, 0 ≤ τ j) (r : Rest a) :
    0 ≤ wtRest a τ r := by
  unfold wtRest
  apply Finset.prod_nonneg
  intro j _
  split_ifs
  · exact hτ j
  · exact zero_le_one

/-- One collision step on register `a` (Lemma 3.12 on that register). -/
lemma step (L : Op ι) (hL : opNorm L ≤ 1) (δ : ℝ) (hδ : 0 ≤ δ) (a : Fin K) (τ : Fin K → ℝ)
    (hτa : 1 ≤ τ a) (hτ : ∀ j, 0 ≤ τ j) :
    ((((1 + 2 * δ * (τ a - 1)) : ℝ) : ℂ) • Tτ (ι := ι) (Function.update τ a (2 * τ a - 1)) -
      NormedSpace.exp ((Complex.I * (Real.sqrt δ : ℂ)) • coupling L a) * Tτ τ *
        NormedSpace.exp ((-Complex.I * (Real.sqrt δ : ℂ)) • coupling L a)).PosSemidef := by
  rw [← Matrix.posSemidef_submatrix_equiv (Φ a).symm]
  have hsub : ∀ (A B : Op (ι × (Fin K → Fin 2))) (c : ℂ),
      (c • A - B).submatrix (Φ a).symm (Φ a).symm =
        c • A.submatrix (Φ a).symm (Φ a).symm - B.submatrix (Φ a).symm (Φ a).symm :=
    fun A B c => rfl
  have hsm : ∀ (M : Op (ι × (Fin K → Fin 2))) (c : ℂ),
      (c • M).submatrix (Φ a).symm (Φ a).symm = c • M.submatrix (Φ a).symm (Φ a).symm :=
    fun M c => rfl
  rw [hsub, ← Matrix.submatrix_mul_equiv (e₂ := (Φ a).symm),
    ← Matrix.submatrix_mul_equiv (e₂ := (Φ a).symm)]
  rw [reindex_T, reindex_T, reindex_exp, reindex_exp, hsm, hsm, reindex_coupling]
  set V : Op (ι × Fin 2) := L ⊗ₖ (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ))ᴴ +
    Lᴴ ⊗ₖ Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ) with hV
  rw [← Matrix.smul_kronecker (Complex.I * (Real.sqrt δ : ℂ)) V (1 : Op (Rest a)),
    ← Matrix.smul_kronecker (-Complex.I * (Real.sqrt δ : ℂ)) V (1 : Op (Rest a)),
    exp_kron_one, exp_kron_one]
  have hD : (fun r => ((wtRest a (Function.update τ a (2 * τ a - 1)) r : ℝ) : ℂ)) =
      fun r => ((wtRest a τ r : ℝ) : ℂ) := by
    funext r
    congr 1
    unfold wtRest
    apply Finset.prod_congr rfl
    intro j _
    rw [Function.update_of_ne j.2]
  rw [hD, Function.update_self]
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    ← Matrix.smul_kronecker, ← sub_kron]
  have h312 := LatticeLindbladSim.lemma_3_12 L hL δ (τ a) hδ hτa
  simp only at h312
  exact psd_kron_diag _ h312 _ (wtRest_nonneg a τ hτ)

/-- `x†x = ‖x‖²`. -/
lemma dot_star_self {n : Type} [Fintype n] (y : n → ℂ) :
    star y ⬝ᵥ y = ((‖(WithLp.toLp 2 y : EuclideanSpace ℂ n)‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq]
  push_cast
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, PiLp.toLp_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact Complex.conj_mul' (y i)

/-- `X†X ⪯ β` gives `‖X‖ ≤ √β`. -/
lemma opNorm_le_of_psd {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) (β : ℝ)
    (hβ : 0 ≤ β) (h : ((β : ℂ) • (1 : Matrix n n ℂ) - Xᴴ * X).PosSemidef) :
    opNorm X ≤ Real.sqrt β := by
  unfold opNorm
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg β)
  intro v
  obtain ⟨x, rfl⟩ : ∃ x : n → ℂ, v = WithLp.toLp 2 x := ⟨WithLp.ofLp v, rfl⟩
  rw [Matrix.toEuclideanCLM_toLp]
  have hq := h.dotProduct_mulVec_nonneg x
  have e : star x ⬝ᵥ (((β : ℂ) • (1 : Matrix n n ℂ) - Xᴴ * X) *ᵥ x) =
      (β : ℂ) * (star x ⬝ᵥ x) - star (X *ᵥ x) ⬝ᵥ (X *ᵥ x) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec,
      Matrix.vecMul_conjTranspose, smul_eq_mul]
  rw [e, dot_star_self, dot_star_self] at hq
  have hq' : ‖(WithLp.toLp 2 (X *ᵥ x) : EuclideanSpace ℂ n)‖ ^ 2 ≤
      β * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ n)‖ ^ 2 := by
    have e2 : (β : ℂ) * ((‖(WithLp.toLp 2 x : EuclideanSpace ℂ n)‖ ^ 2 : ℝ) : ℂ) -
        ((‖(WithLp.toLp 2 (X *ᵥ x) : EuclideanSpace ℂ n)‖ ^ 2 : ℝ) : ℂ) =
        ((β * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ n)‖ ^ 2 -
          ‖(WithLp.toLp 2 (X *ᵥ x) : EuclideanSpace ℂ n)‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [e2] at hq
    have := Complex.zero_le_real.mp hq
    linarith
  rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 (X *ᵥ x) : EuclideanSpace ℂ n)),
    ← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 x : EuclideanSpace ℂ n)), ← Real.sqrt_mul hβ]
  exact Real.sqrt_le_sqrt hq'

lemma psd_of_diag {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (d : n → ℝ)
    (hM : M = diagonal (fun p => (d p : ℂ))) (hd : ∀ p, 0 ≤ d p) : M.PosSemidef := by
  rw [hM]
  apply Matrix.PosSemidef.diagonal
  intro p
  exact Complex.zero_le_real.mpr (hd p)

lemma coupling_herm (L : Op ι) (a : Fin K) : (coupling L a)ᴴ = coupling L a := by
  unfold coupling
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose, add_comm]

lemma exp_coupling_adj (L : Op ι) (a : Fin K) (δ : ℝ) :
    (NormedSpace.exp ((-Complex.I * (Real.sqrt δ : ℂ)) • coupling L a))ᴴ =
      NormedSpace.exp ((Complex.I * (Real.sqrt δ : ℂ)) • coupling L a) := by
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, coupling_herm]
  congr 2
  simp [Complex.conj_ofReal]

/-- The collision factor `W_i e^{-i√δ V_i}`. -/
noncomputable def Fac (W L : Fin K → Op ι) (δ : ℝ) (i : Fin K) : Op (ι × (Fin K → Fin 2)) :=
  (W i ⊗ₖ (1 : Op (Fin K → Fin 2))) *
    NormedSpace.exp ((-Complex.I * (Real.sqrt δ : ℂ)) • coupling (L i) i)

lemma fac_step (W L : Fin K → Op ι) (hW : ∀ i, W i ∈ Matrix.unitaryGroup ι ℂ)
    (hL : ∀ i, opNorm (L i) ≤ 1) (δ : ℝ) (hδ : 0 ≤ δ) (i : Fin K) (τ : Fin K → ℝ)
    (hτi : 1 ≤ τ i) (hτ : ∀ j, 0 ≤ τ j) :
    ((((1 + 2 * δ * (τ i - 1)) : ℝ) : ℂ) • Tτ (ι := ι) (Function.update τ i (2 * τ i - 1)) -
      (Fac W L δ i)ᴴ * Tτ τ * Fac W L δ i).PosSemidef := by
  have hWW : (W i)ᴴ * W i = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp (hW i)
  have hWT : (W i ⊗ₖ (1 : Op (Fin K → Fin 2)))ᴴ * Tτ τ * (W i ⊗ₖ (1 : Op (Fin K → Fin 2))) =
      Tτ (ι := ι) τ := by
    unfold Tτ
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, hWW]
  have e : (Fac W L δ i)ᴴ * Tτ τ * Fac W L δ i =
      NormedSpace.exp ((Complex.I * (Real.sqrt δ : ℂ)) • coupling (L i) i) * Tτ τ *
        NormedSpace.exp ((-Complex.I * (Real.sqrt δ : ℂ)) • coupling (L i) i) := by
    unfold Fac
    rw [Matrix.conjTranspose_mul, exp_coupling_adj]
    calc _ = NormedSpace.exp ((Complex.I * (Real.sqrt δ : ℂ)) • coupling (L i) i) *
          ((W i ⊗ₖ (1 : Op (Fin K → Fin 2)))ᴴ * Tτ τ * (W i ⊗ₖ (1 : Op (Fin K → Fin 2)))) *
          NormedSpace.exp ((-Complex.I * (Real.sqrt δ : ℂ)) • coupling (L i) i) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hWT]
  rw [e]
  exact step (L i) (hL i) δ hδ i τ hτi hτ

/-- The weights after `k` collision steps. -/
noncomputable def τs (K k : ℕ) : Fin K → ℝ :=
  fun j => if j.val < k then 2 * Real.exp 1 - 1 else Real.exp 1

lemma chain (W L : Fin K → Op ι) (hW : ∀ i, W i ∈ Matrix.unitaryGroup ι ℂ)
    (hL : ∀ i, opNorm (L i) ≤ 1) (δ : ℝ) (hδ : 0 ≤ δ) (k : ℕ) (hk : k ≤ K) :
    ((((1 + 2 * δ * (Real.exp 1 - 1)) ^ k : ℝ) : ℂ) • Tτ (ι := ι) (τs K k) -
      (((List.ofFn (Fac W L δ)).take k).prod)ᴴ * Tτ (τs K 0) *
        ((List.ofFn (Fac W L δ)).take k).prod).PosSemidef := by
  have he : 1 ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  induction k with
  | zero =>
    simp only [pow_zero, Complex.ofReal_one, one_smul, List.take_zero, List.prod_nil,
      Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, sub_self]
    exact Matrix.PosSemidef.zero
  | succ k ih =>
    have hk' : k < K := by omega
    have ih' := ih (by omega)
    rw [List.prod_take_succ _ k (by simp; omega)]
    simp only [List.getElem_ofFn]
    set Pk := ((List.ofFn (Fac W L δ)).take k).prod with hPk
    set F := Fac W L δ ⟨k, hk'⟩ with hF
    have hτk : τs K k ⟨k, hk'⟩ = Real.exp 1 := by simp [τs]
    have hupd : τs K (k + 1) = Function.update (τs K k) ⟨k, hk'⟩ (2 * τs K k ⟨k, hk'⟩ - 1) := by
      funext j
      by_cases hj : j = ⟨k, hk'⟩
      · subst hj
        rw [Function.update_self, hτk]
        simp [τs]
      · rw [Function.update_of_ne hj]
        have hjk : j.val ≠ k := fun h => hj (Fin.ext h)
        simp only [τs]
        by_cases h1 : j.val < k
        · rw [if_pos h1, if_pos (by omega)]
        · rw [if_neg h1, if_neg (by omega)]
    have hs := fac_step W L hW hL δ hδ ⟨k, hk'⟩ (τs K k) (by rw [hτk]; exact he)
      (fun j => by unfold τs; split_ifs <;> linarith)
    rw [← hupd, hτk] at hs
    have e : ((((1 + 2 * δ * (Real.exp 1 - 1)) ^ (k + 1)) : ℝ) : ℂ) • Tτ (ι := ι) (τs K (k + 1)) -
        (Pk * F)ᴴ * Tτ (τs K 0) * (Pk * F) =
        Fᴴ * (((((1 + 2 * δ * (Real.exp 1 - 1)) ^ k) : ℝ) : ℂ) • Tτ (τs K k) -
          Pkᴴ * Tτ (τs K 0) * Pk) * F +
        ((((1 + 2 * δ * (Real.exp 1 - 1)) ^ k) : ℝ) : ℂ) •
          ((((1 + 2 * δ * (Real.exp 1 - 1)) : ℝ) : ℂ) • Tτ (τs K (k + 1)) -
            Fᴴ * Tτ (τs K k) * F) := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub,
        smul_smul, Matrix.mul_assoc]
      push_cast
      module
    rw [e]
    refine (ih'.conjTranspose_mul_mul_same F).add (hs.smul ?_)
    apply Complex.zero_le_real.mpr
    apply pow_nonneg
    have : 0 ≤ Real.exp 1 - 1 := by linarith
    positivity

lemma wt_const (t : ℝ) (c : Fin K → Fin 2) : wt (fun _ => t) c = t ^ numExc c := by
  unfold wt numExc
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

lemma diag_real_herm {n : Type} [DecidableEq n] (d : n → ℝ) :
    (diagonal (fun p => (d p : ℂ)))ᴴ = diagonal (fun p => (d p : ℂ)) := by
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext p
  simp [Complex.conj_ofReal]

lemma diag_real_mul {n : Type} [Fintype n] [DecidableEq n] (d e : n → ℝ) :
    diagonal (fun p => (d p : ℂ)) * diagonal (fun p => (e p : ℂ)) =
      diagonal (fun p => ((d p * e p : ℝ) : ℂ)) := by
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext p
  push_cast
  rfl

lemma diag_real_smul {n : Type} [DecidableEq n] (r : ℝ) (d : n → ℝ) :
    (r : ℂ) • diagonal (fun p => (d p : ℂ)) = diagonal (fun p => ((r * d p : ℝ) : ℂ)) := by
  ext p q
  by_cases h : p = q
  · subst h; simp
  · simp [Matrix.diagonal_apply, h]

lemma diag_real_sub {n : Type} [DecidableEq n] (d e : n → ℝ) :
    diagonal (fun p => (d p : ℂ)) - diagonal (fun p => (e p : ℂ)) =
      diagonal (fun p => ((d p - e p : ℝ) : ℂ)) := by
  rw [Matrix.diagonal_sub]
  congr 1
  funext p
  push_cast
  rfl

lemma one_eq_diag {n : Type} [DecidableEq n] :
    (1 : Matrix n n ℂ) = diagonal (fun _ => ((1 : ℝ) : ℂ)) := by
  rw [Complex.ofReal_one]
  exact Matrix.diagonal_one.symm

end L313Aux


open L313Aux in
/-- **Lemma 3.13** (arXiv:2609.36203v1, p. 17). Let `Û = ∏_{i=1}^K W_i e^{−i√δ(L_i σ_i† + L_i† σ_i)}` on
`H_S ⊗ (ℂ²)^{⊗K}` with unitaries `W_i` and `‖L_i‖ ≤ 1`. Then
`‖(1 − Π^{≤m_f}) Û Π^{≤m_i}‖ ≤ e^{2δK} e^{m_i} e^{−m_f/2}`. -/
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (K : ℕ) (W L : Fin K → Op ι)
    (hW : ∀ i, W i ∈ Matrix.unitaryGroup ι ℂ) (hL : ∀ i, opNorm (L i) ≤ 1) (δ : ℝ) (hδ : 0 ≤ δ)
    (mi mf : ℕ) :
    let Uhat : Op (ι × (Fin K → Fin 2)) :=
      (List.ofFn fun i : Fin K => (W i ⊗ₖ (1 : Op (Fin K → Fin 2))) *
        NormedSpace.exp ((-Complex.I * (Real.sqrt δ : ℂ)) • coupling (L i) i)).prod
    opNorm ((1 - excProj mf) * Uhat * excProj mi) ≤
      Real.exp (2 * δ * K) * Real.exp mi * Real.exp (-(mf : ℝ) / 2) := by
  intro Uhat
  have he : 1 ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have he3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  set e1 := Real.exp 1 with he1
  set c : ℝ := 1 + 2 * δ * (e1 - 1) with hc
  have hc0 : 0 ≤ c := by
    have : 0 ≤ e1 - 1 := by linarith
    positivity
  have hch := chain W L hW hL δ hδ K le_rfl
  have hU : ((List.ofFn (Fac W L δ)).take K).prod = Uhat := by
    rw [List.take_of_length_le (by simp)]
    rfl
  rw [hU] at hch
  set Pf : Op (ι × (Fin K → Fin 2)) := excProj mf with hPf
  set Pi : Op (ι × (Fin K → Fin 2)) := excProj mi with hPi
  set T0 := Tτ (ι := ι) (τs K 0) with hT0
  set TK := Tτ (ι := ι) (τs K K) with hTK
  have hT0d : T0 = diagonal (fun p : ι × (Fin K → Fin 2) => ((e1 ^ numExc p.2 : ℝ) : ℂ)) := by
    rw [hT0, Tτ]
    have : τs K 0 = fun _ => e1 := by funext j; simp [τs, he1]
    rw [this, ← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
    congr 1
    funext p
    rw [wt_const, one_mul]
  have hTKd : TK = diagonal (fun p : ι × (Fin K → Fin 2) =>
      (((2 * e1 - 1) ^ numExc p.2 : ℝ) : ℂ)) := by
    rw [hTK, Tτ]
    have : τs K K = fun _ => 2 * e1 - 1 := by funext j; simp [τs, he1, j.2]
    rw [this, ← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
    congr 1
    funext p
    rw [wt_const, one_mul]
  have hPfd : Pf = diagonal (fun p : ι × (Fin K → Fin 2) =>
      ((if numExc p.2 ≤ mf then 1 else 0 : ℝ) : ℂ)) := by
    rw [hPf, excProj]
    congr 1
    funext p
    split_ifs <;> simp
  have hPid : Pi = diagonal (fun p : ι × (Fin K → Fin 2) =>
      ((if numExc p.2 ≤ mi then 1 else 0 : ℝ) : ℂ)) := by
    rw [hPi, excProj]
    congr 1
    funext p
    split_ifs <;> simp
  set r : ℝ := Real.exp (-(mf : ℝ)) with hr
  set q : ℝ := (2 * e1 - 1) ^ mi with hq
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hq0 : 0 ≤ q := pow_nonneg (by linarith) _
  -- (a) `1 - Π^{≤m_f} ⪯ e^{-m_f} e^{n̂}`
  have ha : ((r : ℂ) • T0 - (1 - Pf)ᴴ * (1 - Pf)).PosSemidef := by
    refine psd_of_diag _ (fun p => r * e1 ^ numExc p.2 -
      (1 - (if numExc p.2 ≤ mf then 1 else 0)) * (1 - (if numExc p.2 ≤ mf then 1 else 0))) ?_ ?_
    · rw [hT0d, hPfd, one_eq_diag, diag_real_sub, diag_real_herm, diag_real_mul, diag_real_smul,
        diag_real_sub]
    · intro p
      by_cases hp : numExc p.2 ≤ mf
      · rw [if_pos hp]; simp only [sub_self, mul_zero, sub_zero]; positivity
      · rw [if_neg hp]
        simp only [sub_zero, mul_one]
        rw [hr, he1, Real.exp_one_pow, ← Real.exp_add, sub_nonneg]
        apply Real.one_le_exp
        push_neg at hp
        have : (mf : ℝ) ≤ numExc p.2 := by exact_mod_cast hp.le
        linarith
  -- (d) `Π^{≤m_i} (2e-1)^{n̂} Π^{≤m_i} ⪯ (2e-1)^{m_i}`
  have hd : ((q : ℂ) • (1 : Op (ι × (Fin K → Fin 2))) - Piᴴ * TK * Pi).PosSemidef := by
    refine psd_of_diag _ (fun p => q * 1 - (if numExc p.2 ≤ mi then 1 else 0) *
      (2 * e1 - 1) ^ numExc p.2 * (if numExc p.2 ≤ mi then 1 else 0)) ?_ ?_
    · rw [hTKd, hPid, one_eq_diag, diag_real_herm, diag_real_mul, diag_real_mul, diag_real_smul,
        diag_real_sub]
    · intro p
      by_cases hp : numExc p.2 ≤ mi
      · rw [if_pos hp]
        simp only [mul_one, one_mul, sub_nonneg]
        exact pow_le_pow_right₀ (by linarith) hp
      · rw [if_neg hp]
        simp only [mul_zero, zero_mul, sub_zero, mul_one]
        exact hq0
  -- (b), (c): conjugations
  have hb := ha.conjTranspose_mul_mul_same (Uhat * Pi)
  have hcc := hch.conjTranspose_mul_mul_same Pi
  set D := (1 : Op (ι × (Fin K → Fin 2))) - Pf with hD
  set X := D * Uhat * Pi with hX
  have key : (((r * c ^ K * q : ℝ)) : ℂ) • (1 : Op (ι × (Fin K → Fin 2))) - Xᴴ * X =
      (r : ℂ) • (((c ^ K : ℝ) : ℂ) • ((q : ℂ) • (1 : Op (ι × (Fin K → Fin 2))) - Piᴴ * TK * Pi) +
        Piᴴ * (((c ^ K : ℝ) : ℂ) • TK - Uhatᴴ * T0 * Uhat) * Pi) +
      (Uhat * Pi)ᴴ * ((r : ℂ) • T0 - Dᴴ * D) * (Uhat * Pi) := by
    rw [hX]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_sub, smul_add, smul_smul, Matrix.mul_assoc]
    push_cast
    module
  have hβ : 0 ≤ r * c ^ K * q := by positivity
  have hpsd : (((r * c ^ K * q : ℝ)) : ℂ) • (1 : Op (ι × (Fin K → Fin 2))) - Xᴴ * X |>.PosSemidef := by
    rw [key]
    refine Matrix.PosSemidef.add (Matrix.PosSemidef.smul ?_ (Complex.zero_le_real.mpr hr0)) hb
    exact (hd.smul (Complex.zero_le_real.mpr (pow_nonneg hc0 K))).add hcc
  have hnorm := opNorm_le_of_psd X _ hβ hpsd
  show opNorm X ≤ _
  refine hnorm.trans ?_
  -- numerical bound
  have hcK : c ^ K ≤ Real.exp (4 * δ * K) := by
    have h1 : c ≤ Real.exp (4 * δ) := by
      have := Real.add_one_le_exp (4 * δ)
      have : 2 * δ * (e1 - 1) ≤ 4 * δ := by nlinarith
      linarith
    calc c ^ K ≤ Real.exp (4 * δ) ^ K := pow_le_pow_left₀ hc0 h1 K
      _ = Real.exp (4 * δ * K) := by rw [← Real.exp_nat_mul]; ring_nf
  have hqb : q ≤ Real.exp (2 * mi) := by
    have h1 : 2 * e1 - 1 ≤ Real.exp 2 := by
      have : Real.exp 2 = e1 * e1 := by rw [he1, ← Real.exp_add]; norm_num
      rw [this]
      nlinarith [sq_nonneg (e1 - 1)]
    calc q ≤ Real.exp 2 ^ mi := pow_le_pow_left₀ (by linarith) h1 mi
      _ = Real.exp (2 * mi) := by rw [← Real.exp_nat_mul]; ring_nf
  have hsq : (Real.exp (2 * δ * K) * Real.exp mi * Real.exp (-(mf : ℝ) / 2)) ^ 2 =
      r * Real.exp (4 * δ * K) * Real.exp (2 * mi) := by
    rw [hr, ← Real.exp_add, ← Real.exp_add, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hle : r * c ^ K * q ≤ (Real.exp (2 * δ * K) * Real.exp mi * Real.exp (-(mf : ℝ) / 2)) ^ 2 := by
    rw [hsq]
    have h2 : r * c ^ K ≤ r * Real.exp (4 * δ * K) := mul_le_mul_of_nonneg_left hcK hr0
    calc r * c ^ K * q ≤ r * Real.exp (4 * δ * K) * q := mul_le_mul_of_nonneg_right h2 hq0
      _ ≤ r * Real.exp (4 * δ * K) * Real.exp (2 * mi) :=
          mul_le_mul_of_nonneg_left hqb (by positivity)
  calc Real.sqrt (r * c ^ K * q)
      ≤ Real.sqrt ((Real.exp (2 * δ * K) * Real.exp mi * Real.exp (-(mf : ℝ) / 2)) ^ 2) :=
        Real.sqrt_le_sqrt hle
    _ = _ := Real.sqrt_sq (by positivity)
