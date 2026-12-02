-- Prove2me | solution 1 for GuanQinQDP.Restricted.maximum_rule
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:38:23.367374+00:00
-- url     : https://prove2.me/submissions/da30b784-3269-4565-862f-afec3c73e390

import Theorems.hex_a5.hex_89.Thm_GuanQinQDP_Restricted_exact_sdp_characterization
import Theorems.hex_d8.hex_99.Thm_GuanQinQDP_Restricted_binary_separable_bound
import Definitions.hex_10.hex_b3.Def_GuanQinQDP_Restricted_Measurements
import Mathlib
import Definitions.hex_e3.hex_b0.Def_QAlgorithms_Defs_BipartiteSeparability
import Definitions.hex_27.hex_66.Def_GuanQinQDP_Restricted_Model

section
open QAlgorithms WildeQIT.EntBreaking QAlgorithms.Entanglement
namespace GuanQinQDP.Dev.MaxRule
open GuanQinQDP.Restricted
open scoped Matrix ComplexOrder
/-- The complement register space. -/
abbrev Cc (n : ℕ) (i : Fin n) : Type := {j : Fin n // j ≠ i} → Qubit

end GuanQinQDP.Dev.MaxRule
end

section
open QAlgorithms WildeQIT.EntBreaking QAlgorithms.Entanglement
namespace GuanQinQDP.Dev.MaxRule
open GuanQinQDP.Restricted
open scoped Matrix ComplexOrder
namespace PartA
abbrev Mat (n : ℕ) : Type := Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ

abbrev QMap : Type := Matrix Qubit Qubit ℂ →ₗ[ℂ] Matrix Qubit Qubit ℂ

noncomputable def piLin {n : ℕ} (Φ : Fin n → QMap) : Mat n →ₗ[ℂ] Mat n where
  toFun := tensorChannel Φ
  map_add' X Y := by
    ext y y'
    simp only [tensorChannel, piSuperop, Matrix.of_apply, Matrix.add_apply, add_mul,
      Finset.sum_add_distrib]
  map_smul' c X := by
    ext y y'
    simp only [tensorChannel, piSuperop, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
    ring

theorem piLin_apply {n : ℕ} (Φ : Fin n → QMap) (X : Mat n) (y y' : Fin n → Qubit) :
    piLin Φ X y y' = ∑ x : Fin n → Qubit, ∑ x' : Fin n → Qubit,
      X x x' * ∏ i, Φ i (Matrix.single (x i) (x' i) 1) (y i) (y' i) := rfl

theorem piLin_single {n : ℕ} (Φ : Fin n → QMap) (x x' y y' : Fin n → Qubit) :
    piLin Φ (Matrix.single x x' 1) y y' = ∏ i, Φ i (Matrix.single (x i) (x' i) 1) (y i) (y' i) := by
  rw [piLin_apply]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single x']
    · simp
    · intro b _ hb
      simp [Matrix.single_apply, Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro c _
    simp [Matrix.single_apply, Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem lin_ext {a W : Type} [Fintype a] [DecidableEq a] [AddCommGroup W] [Module ℂ W]
    (f g : Matrix a a ℂ →ₗ[ℂ] W) (h : ∀ i j, f (Matrix.single i j 1) = g (Matrix.single i j 1)) :
    f = g := by
  apply LinearMap.ext
  intro X
  rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have : Matrix.single i j (X i j) = X i j • Matrix.single i j (1 : ℂ) := by
    ext p q; simp [Matrix.single_apply]
  rw [this, map_smul, map_smul, h]

theorem linear_expand' (F : Matrix Qubit Qubit ℂ →ₗ[ℂ] Matrix Qubit Qubit ℂ) (ρ : Matrix Qubit Qubit ℂ) :
    F ρ = ∑ c, ∑ d, ρ c d • F (Matrix.single c d 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single ρ]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [← map_smul]
  congr 1
  ext x y
  simp [Matrix.single_apply]

theorem sum_prod_two {n : ℕ} (g : Fin n → Qubit → Qubit → ℂ) :
    ∑ z : Fin n → Qubit, ∑ z' : Fin n → Qubit, ∏ i, g i (z i) (z' i) =
      ∏ i, ∑ q, ∑ q', g i q q' := by
  have h1 : ∀ z : Fin n → Qubit, ∑ z' : Fin n → Qubit, ∏ i, g i (z i) (z' i) =
      ∏ i, ∑ q', g i (z i) q' := by
    intro z
    have e := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Qubit))
      (fun i q' => g i (z i) q')
    rw [Fintype.piFinset_univ] at e
    exact e.symm
  simp only [h1]
  have e := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Qubit))
    (fun i q => ∑ q', g i q q')
  rw [Fintype.piFinset_univ] at e
  exact e.symm

theorem piLin_comp {n : ℕ} (Φ Ψ : Fin n → QMap) :
    piLin Φ ∘ₗ piLin Ψ = piLin (fun j => Φ j ∘ₗ Ψ j) := by
  apply lin_ext
  intro x x'
  ext y y'
  simp only [LinearMap.comp_apply]
  rw [piLin_single, piLin_apply]
  simp only [piLin_single]
  have : ∀ i, (Φ i) (Ψ i (Matrix.single (x i) (x' i) 1)) (y i) (y' i) =
      ∑ q, ∑ q', Ψ i (Matrix.single (x i) (x' i) 1) q q' *
        Φ i (Matrix.single q q' 1) (y i) (y' i) := by
    intro i
    rw [linear_expand' (Φ i)]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [LinearMap.comp_apply, this]
  rw [← sum_prod_two]
  simp only [Finset.prod_mul_distrib]

theorem piLin_id {n : ℕ} : piLin (fun _ : Fin n => (LinearMap.id : QMap)) = LinearMap.id := by
  apply lin_ext
  intro x x'
  ext y y'
  rw [piLin_single]
  simp only [LinearMap.id_apply, Matrix.single_apply, Prod.mk.injEq]
  rw [Finset.prod_boole]
  by_cases h : x = y ∧ x' = y'
  · rw [if_pos, if_pos h]
    intro j _
    exact ⟨congrFun h.1 j, congrFun h.2 j⟩
  · rw [if_neg h, if_neg]
    intro hh
    exact h ⟨funext fun j => (hh j (Finset.mem_univ _)).1, funext fun j => (hh j (Finset.mem_univ _)).2⟩

theorem cp_ref {I J R : Type} [Fintype I] [Fintype J] [Fintype R]
    (Φ : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ) (hΦ : IsCompletelyPositive Φ)
    (X : Matrix (R × I) (R × I) ℂ) (hX : X.PosSemidef) : (idTensorSuperop Φ X).PosSemidef := by
  let ε := Fintype.equivFin R
  have h1 := hΦ (Fintype.card R) (X.submatrix (fun p : Fin (Fintype.card R) × I => (ε.symm p.1, p.2))
    (fun p : Fin (Fintype.card R) × I => (ε.symm p.1, p.2))) (hX.submatrix _)
  have h2 := h1.submatrix (fun p : R × J => (ε p.1, p.2))
  convert h2 using 1
  ext p q
  simp [idTensorSuperop, ε]

theorem cp_comp {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (Φ : Matrix J J ℂ →ₗ[ℂ] Matrix K K ℂ) (Ψ : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ)
    (hΦ : IsCompletelyPositive Φ) (hΨ : IsCompletelyPositive Ψ) : IsCompletelyPositive (Φ ∘ₗ Ψ) := by
  intro r X hX
  have := hΦ r _ (hΨ r X hX)
  convert this using 1
  ext p q
  rfl

theorem cp_id {I : Type} [Fintype I] : IsCompletelyPositive (LinearMap.id : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ) := by
  intro r X hX
  exact hX

theorem piLin_trace {n : ℕ} (A : Fin n → QMap) (hA : ∀ j X, (A j X).trace = X.trace) (X : Mat n) :
    (piLin A X).trace = X.trace := by
  have key : ∀ x x' : Fin n → Qubit, ∑ y : Fin n → Qubit,
      ∏ i, A i (Matrix.single (x i) (x' i) 1) (y i) (y i) = if x = x' then 1 else 0 := by
    intro x x'
    have e := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Qubit))
      (fun i q => A i (Matrix.single (x i) (x' i) 1) q q)
    rw [Fintype.piFinset_univ] at e
    rw [← e]
    have : ∀ i, ∑ q, A i (Matrix.single (x i) (x' i) 1) q q = if x i = x' i then 1 else 0 := by
      intro i
      have := hA i (Matrix.single (x i) (x' i) 1)
      simp only [Matrix.trace, Matrix.diag] at this
      rw [this]
      by_cases hh : x i = x' i
      · rw [if_pos hh, Finset.sum_eq_single (x i)]
        · simp [Matrix.single_apply, hh]
        · intro b _ hb
          simp [Matrix.single_apply, Ne.symm hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hh]
        apply Finset.sum_eq_zero
        intro q _
        rw [Matrix.single_apply, if_neg (fun h2 => hh (h2.1.trans h2.2.symm))]
    simp only [this]
    rw [Finset.prod_boole]
    by_cases h : x = x'
    · subst h; simp
    · rw [if_neg h, if_neg]
      intro hh
      exact h (funext fun j => hh j (Finset.mem_univ _))
  simp only [Matrix.trace, Matrix.diag, piLin_apply]
  rw [Finset.sum_comm]
  have : ∀ x : Fin n → Qubit, ∑ y : Fin n → Qubit, ∑ x' : Fin n → Qubit,
      X x x' * ∏ i, A i (Matrix.single (x i) (x' i) 1) (y i) (y i) = X x x := by
    intro x
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, key]
    simp
  simp only [this]

theorem symm_i {n : ℕ} (i : Fin n) (a1 : Qubit) (r : {j : Fin n // j ≠ i} → Qubit) :
    (splitEquiv i).symm (a1, r) i = a1 := by
  simp [splitEquiv, Equiv.piSplitAt]

theorem symm_ne {n : ℕ} (i : Fin n) (a1 : Qubit) (r : {j : Fin n // j ≠ i} → Qubit)
    (j : {j : Fin n // j ≠ i}) : (splitEquiv i).symm (a1, r) j.1 = r j := by
  simp [splitEquiv, Equiv.piSplitAt, j.2]

theorem split_fst {n : ℕ} (i : Fin n) (y : Fin n → Qubit) : (splitEquiv i y).1 = y i := by
  simp [splitEquiv, Equiv.piSplitAt]

theorem sum_split {n : ℕ} (i : Fin n) (f : (Fin n → Qubit) → ℂ) :
    ∑ y, f y = ∑ c : Qubit, ∑ r : Cc n i, f ((splitEquiv i).symm (c, r)) := by
  rw [← Equiv.sum_comp (splitEquiv i).symm f, Fintype.sum_prod_type]

theorem piLin_lift {n : ℕ} (a : Fin n) (Φ : QMap) (X : Mat n) :
    piLin (Function.update (fun _ => (LinearMap.id : QMap)) a Φ) X =
      Matrix.reindex (splitEquiv a).symm (splitEquiv a).symm (applyFirst (⇑Φ) (splitAt a X)) := by
  ext y y'
  rw [piLin_apply]
  have hP : ∀ x x' : Fin n → Qubit,
      ∏ j, (Function.update (fun _ => (LinearMap.id : QMap)) a Φ j)
        (Matrix.single (x j) (x' j) 1) (y j) (y' j) =
      Φ (Matrix.single (x a) (x' a) 1) (y a) (y' a) *
        (if (∀ j : {j // j ≠ a}, x j = y j ∧ x' j = y' j) then 1 else 0) := by
    intro x x'
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ a]
    simp only [Function.update_self]
    congr 1
    have : ∀ j : {j // j ≠ a}, (Function.update (fun _ => (LinearMap.id : QMap)) a Φ j)
        (Matrix.single (x j) (x' j) 1) (y j) (y' j) = if x j = y j ∧ x' j = y' j then 1 else 0 := by
      intro j
      rw [Function.update_of_ne j.2]
      simp [Matrix.single_apply]
    simp only [this]
    rw [Finset.prod_boole]
    simp
  simp only [hP]
  simp only [sum_split a, symm_i, symm_ne]
  set ry : Cc n a := fun j => y j.1 with hry
  set ry' : Cc n a := fun j => y' j.1 with hry'
  have hL : ∀ c : Qubit, ∑ r : Cc n a, ∑ d : Qubit, ∑ r' : Cc n a,
      X ((splitEquiv a).symm (c, r)) ((splitEquiv a).symm (d, r')) *
        (Φ (Matrix.single c d 1) (y a) (y' a) *
          if ∀ j : {j // j ≠ a}, r j = y j.1 ∧ r' j = y' j.1 then 1 else 0) =
      ∑ d : Qubit, X ((splitEquiv a).symm (c, ry)) ((splitEquiv a).symm (d, ry')) *
        Φ (Matrix.single c d 1) (y a) (y' a) := by
    intro c
    rw [Finset.sum_eq_single ry]
    · refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_eq_single ry']
      · rw [if_pos (fun j => ⟨rfl, rfl⟩)]
        ring
      · intro b _ hb
        rw [if_neg, mul_zero, mul_zero]
        intro h
        exact hb (funext fun j => (h j).2)
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb
      apply Finset.sum_eq_zero
      intro d _
      apply Finset.sum_eq_zero
      intro r' _
      rw [if_neg, mul_zero, mul_zero]
      intro h
      exact hb (funext fun j => (h j).1)
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [hL]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, applyFirst, Matrix.of_apply, splitAt,
    split_fst]
  rw [linear_expand' Φ]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.of_apply]
  congr 3 <;> (funext j; rw [split_snd])

theorem lift_cp {n : ℕ} (a : Fin n) (Φ : QMap) (hΦ : IsCompletelyPositive Φ) :
    IsCompletelyPositive (piLin (Function.update (fun _ => (LinearMap.id : QMap)) a Φ)) := by
  intro r X hX
  have h := cp_ref Φ hΦ (X.submatrix
    (fun p : (Fin r × Cc n a) × Qubit => (p.1.1, (splitEquiv a).symm (p.2, p.1.2)))
    (fun p : (Fin r × Cc n a) × Qubit => (p.1.1, (splitEquiv a).symm (p.2, p.1.2))))
    (hX.submatrix _)
  have h2 := h.submatrix (fun p : Fin r × (Fin n → Qubit) => ((p.1, (splitEquiv a p.2).2), (splitEquiv a p.2).1))
  convert h2 using 1
  ext p q
  simp [idTensorSuperop, piLin_lift, applyFirst, splitAt]

theorem piLin_cp {n : ℕ} (A : Fin n → QMap) (hA : ∀ j, IsCompletelyPositive (A j)) :
    IsCompletelyPositive (piLin A) := by
  have key : ∀ S : Finset (Fin n),
      IsCompletelyPositive (piLin (fun j => if j ∈ S then A j else (LinearMap.id : QMap))) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have : (fun j => if j ∈ (∅ : Finset (Fin n)) then A j else (LinearMap.id : QMap)) =
          fun _ => (LinearMap.id : QMap) := by
        funext j; simp
      rw [this, piLin_id]
      exact cp_id
    | insert a S ha ih =>
      have : (fun j => if j ∈ insert a S then A j else (LinearMap.id : QMap)) =
          fun j => (Function.update (fun _ => (LinearMap.id : QMap)) a (A a)) j ∘ₗ
            (if j ∈ S then A j else (LinearMap.id : QMap)) := by
        funext j
        by_cases h : j = a
        · subst h
          simp [ha]
        · simp [Function.update_of_ne h, h]
      rw [this, ← piLin_comp]
      exact cp_comp _ _ (lift_cp a (A a) (hA a)) ih
  have := key Finset.univ
  simpa using this

theorem cp_pos {I J : Type} [Fintype I] [Fintype J] (Φ : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ)
    (hΦ : IsCompletelyPositive Φ) (X : Matrix I I ℂ) (hX : X.PosSemidef) : (Φ X).PosSemidef := by
  have h1 := hΦ 1 (X.submatrix (fun p : Fin 1 × I => p.2) (fun p : Fin 1 × I => p.2))
    (hX.submatrix _)
  have h2 := h1.submatrix (fun j : J => ((0 : Fin 1), j))
  convert h2 using 1
  ext p q
  rfl

theorem psd_of_forms {ι : Type} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℂ)
    (h : ∀ v : ι → ℂ, 0 ≤ star v ⬝ᵥ (B.mulVec v)) : B.PosSemidef := by
  have hH : B.IsHermitian := by
    rw [← Matrix.isSymmetric_toEuclideanLin_iff, LinearMap.isSymmetric_iff_inner_map_self_real]
    intro x
    have := h (WithLp.ofLp x)
    simp only [Matrix.toEuclideanLin_apply]
    rw [← inner_conj_symm (WithLp.toLp 2 (B *ᵥ x.ofLp)) x]
    have e : inner ℂ x (WithLp.toLp 2 (B *ᵥ x.ofLp)) = star x.ofLp ⬝ᵥ B *ᵥ x.ofLp := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [e]
    obtain ⟨_, him⟩ := Complex.nonneg_iff.mp this
    apply Complex.ext
    · simp
    · simp [← him]
  exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH h

theorem spec {n : Type} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) (hH : H.IsHermitian) :
    ∃ U : Matrix n n ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      H = U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
  refine ⟨(hH.eigenvectorUnitary : Matrix n n ℂ), ?_, ?_, ?_⟩
  · exact Unitary.coe_star_mul_self hH.eigenvectorUnitary
  · exact Unitary.coe_mul_star_self hH.eigenvectorUnitary
  · have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    rw [Matrix.star_eq_conjTranspose] at this
    exact this

theorem factor {n : Type} [Fintype n] [DecidableEq n] (σ : Matrix n n ℂ) (h : σ.PosSemidef) :
    ∃ B : Matrix n n ℂ, σ = Bᴴ * B := by
  obtain ⟨U, hU1, hU2, hs⟩ := spec σ h.isHermitian
  set D : Matrix n n ℂ := Matrix.diagonal (fun i => ((Real.sqrt (h.isHermitian.eigenvalues i) : ℝ) : ℂ)) with hDdef
  have hD : Dᴴ * D = Matrix.diagonal (fun i => ((h.isHermitian.eigenvalues i : ℝ) : ℂ)) := by
    rw [hDdef, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i : 1
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (h.eigenvalues_nonneg i)]
  refine ⟨D * Uᴴ, ?_⟩
  calc σ = U * (Dᴴ * D) * Uᴴ := by rw [hD, ← hs]
    _ = (D * Uᴴ)ᴴ * (D * Uᴴ) := by simp [Matrix.mul_assoc]

theorem trace_mul_nonneg {n : Type} [Fintype n] [DecidableEq n] (M Y : Matrix n n ℂ)
    (hM : M.PosSemidef) (hY : Y.PosSemidef) : 0 ≤ (M * Y).trace := by
  obtain ⟨C, hC⟩ := factor Y hY
  have h1 : (M * Y).trace = (C * M * Cᴴ).trace := by
    rw [hC, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [h1]
  exact (hM.mul_mul_conjTranspose_same C).trace_nonneg

theorem pullback_trace {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (F : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (M : Matrix κ κ ℂ) (Z : Matrix ι ι ℂ) :
    (pullback (⇑F) M * Z).trace = (M * F Z).trace := by
  conv_rhs => rw [Matrix.matrix_eq_sum_single Z]
  simp only [map_sum, Matrix.mul_sum, Matrix.trace_sum]
  have h1 : (pullback (⇑F) M * Z).trace = ∑ a, ∑ b, (M * F (Matrix.single b a 1)).trace * Z b a := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pullback, Matrix.of_apply]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  have : Matrix.single b a (Z b a) = Z b a • Matrix.single b a (1 : ℂ) := by
    ext p q; simp [Matrix.single_apply]
  rw [this, map_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_comm]

theorem pullback_psd {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (F : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (hF : ∀ Z, Z.PosSemidef → (F Z).PosSemidef)
    (M : Matrix κ κ ℂ) (hM : M.PosSemidef) : (pullback (⇑F) M).PosSemidef := by
  apply psd_of_forms
  intro v
  have h1 : star v ⬝ᵥ (pullback (⇑F) M).mulVec v =
      (pullback (⇑F) M * Matrix.vecMulVec v (star v)).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Pi.star_apply]
    ring
  rw [h1, pullback_trace]
  exact trace_mul_nonneg M _ hM (hF _ (Matrix.posSemidef_vecMulVec_self_star v))

end PartA
end GuanQinQDP.Dev.MaxRule
end

section
open QAlgorithms WildeQIT.EntBreaking QAlgorithms.Entanglement
namespace GuanQinQDP.Dev.MaxRule
open GuanQinQDP.Restricted
open scoped Matrix ComplexOrder
theorem MaxRulePartA.tensor_isChannel (n : ℕ) (A : Fin n → (Matrix Qubit Qubit ℂ →ₗ[ℂ] Matrix Qubit Qubit ℂ))
    (hA : ∀ j, IsQuantumChannel (A j)) :
    ∃ L : Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ →ₗ[ℂ] Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ,
      IsQuantumChannel L ∧ ⇑L = tensorChannel A := by
  exact ⟨PartA.piLin A, ⟨PartA.piLin_cp A fun j => (hA j).1,
    fun X => PartA.piLin_trace A (fun j => (hA j).2) X⟩, rfl⟩

/-! ### Sorried ingredients (not yet published / not yet proved) -/
alias tensor_isChannel := GuanQinQDP.Dev.MaxRule.MaxRulePartA.tensor_isChannel

end GuanQinQDP.Dev.MaxRule
end

section
open QAlgorithms WildeQIT.EntBreaking QAlgorithms.Entanglement
namespace GuanQinQDP.Dev.MaxRule
open GuanQinQDP.Restricted
open scoped Matrix ComplexOrder
namespace PartB
/-- Single-register case `s = 1`: a PSD operator on `ℂ² ⊗ ℂ¹` is `t • (density ⊗ 1)`. -/
theorem sep_one (X : Matrix (Qubit × Fin 1) (Qubit × Fin 1) ℂ) (hX : X.PosSemidef) :
    IsSeparablePositive X := by
  set Y : Matrix Qubit Qubit ℂ := X.submatrix (fun i => (i, (0 : Fin 1))) (fun i => (i, (0 : Fin 1))) with hY
  have hYp : Y.PosSemidef := hX.submatrix _
  have hXY : X = Matrix.kronecker Y (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    have ha : a = 0 := Subsingleton.elim _ _
    have hb : b = 0 := Subsingleton.elim _ _
    subst ha hb
    simp [Matrix.kronecker, hY]
  by_cases ht : Y.trace = 0
  · have : Y = 0 := hYp.trace_eq_zero_iff.mp ht
    refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, ?_, ?_, ?_⟩
    · intro j; exact Fin.elim0 j
    · intro j; exact Fin.elim0 j
    · rw [hXY, this]; ext p q; simp [Matrix.kronecker]
  · have hnn : 0 ≤ Y.trace := hYp.trace_nonneg
    have hpos : 0 < Y.trace := lt_of_le_of_ne hnn (Ne.symm ht)
    have hre : 0 < Y.trace.re := by
      have := (Complex.lt_def.mp hpos).1
      simpa using this
    refine ⟨1, fun _ => Y.trace.re, fun _ => (Y.trace)⁻¹ • Y, fun _ => 1, ?_, ?_, ?_⟩
    · intro j; exact hre.le
    · intro j
      refine ⟨⟨?_, ?_⟩, ⟨Matrix.PosSemidef.one, by simp⟩⟩
      · have hinv : 0 ≤ (Y.trace)⁻¹ := inv_nonneg.mpr hnn
        exact hYp.smul hinv
      · simp [Matrix.trace_smul, ht]
    · have him : Y.trace.im = 0 := by
        have := (Complex.le_def.mp hnn).2
        simpa using this.symm
      have hc : ((Y.trace.re : ℝ) : ℂ) = Y.trace := Complex.ext (by simp) (by simp [him])
      rw [hXY]
      ext ⟨i, a⟩ ⟨j, b⟩
      simp [Matrix.kronecker, hc]
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ ht, one_mul]

/-- The additive monoid generated by products of PSD matrices. -/
def SepS {I J : Type} [Fintype I] [Fintype J] : AddSubmonoid (Matrix (I × J) (I × J) ℂ) :=
  AddSubmonoid.closure {M | ∃ (A : Matrix I I ℂ) (B : Matrix J J ℂ),
    A.PosSemidef ∧ B.PosSemidef ∧ M = Matrix.kronecker A B}

theorem kron_mem_SepS {I J : Type} [Fintype I] [Fintype J] {A : Matrix I I ℂ} {B : Matrix J J ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : Matrix.kronecker A B ∈ (SepS : AddSubmonoid (Matrix (I × J) (I × J) ℂ)) :=
  AddSubmonoid.subset_closure ⟨A, B, hA, hB, rfl⟩

theorem sep_add {I J : Type} [Fintype I] [Fintype J] {X Y : Matrix (I × J) (I × J) ℂ}
    (hX : IsSeparablePositive X) (hY : IsSeparablePositive Y) : IsSeparablePositive (X + Y) := by
  obtain ⟨q1, w1, A1, B1, hw1, hd1, rfl⟩ := hX
  obtain ⟨q2, w2, A2, B2, hw2, hd2, rfl⟩ := hY
  refine ⟨q1 + q2, Fin.append w1 w2, Fin.append A1 A2, Fin.append B1 B2, ?_, ?_, ?_⟩
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [hw1, hw2]
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [hd1, hd2]
  · rw [Fin.sum_univ_add]
    simp

theorem sep_zero {I J : Type} [Fintype I] [Fintype J] : IsSeparablePositive (0 : Matrix (I × J) (I × J) ℂ) := by
  refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, ?_, ?_, ?_⟩
  · intro j; exact Fin.elim0 j
  · intro j; exact Fin.elim0 j
  · simp

/-- A product of PSD matrices is separable. -/
theorem sep_kron {I J : Type} [Fintype I] [Fintype J] {A : Matrix I I ℂ} {B : Matrix J J ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : IsSeparablePositive (Matrix.kronecker A B) := by
  by_cases h1 : A.trace = 0
  · have : A = 0 := hA.trace_eq_zero_iff.mp h1
    subst this
    have : Matrix.kronecker (0 : Matrix I I ℂ) B = 0 := by ext p q; simp [Matrix.kronecker]
    rw [this]; exact sep_zero
  by_cases h2 : B.trace = 0
  · have : B = 0 := hB.trace_eq_zero_iff.mp h2
    subst this
    have : Matrix.kronecker A (0 : Matrix J J ℂ) = 0 := by ext p q; simp [Matrix.kronecker]
    rw [this]; exact sep_zero
  have hn1 : 0 ≤ A.trace := hA.trace_nonneg
  have hn2 : 0 ≤ B.trace := hB.trace_nonneg
  have hp1 : 0 < A.trace.re := by
    have := (Complex.lt_def.mp (lt_of_le_of_ne hn1 (Ne.symm h1))).1
    simpa using this
  have hp2 : 0 < B.trace.re := by
    have := (Complex.lt_def.mp (lt_of_le_of_ne hn2 (Ne.symm h2))).1
    simpa using this
  have hc1 : ((A.trace.re : ℝ) : ℂ) = A.trace := by
    have := (Complex.le_def.mp hn1).2
    exact Complex.ext (by simp) (by simp [← this])
  have hc2 : ((B.trace.re : ℝ) : ℂ) = B.trace := by
    have := (Complex.le_def.mp hn2).2
    exact Complex.ext (by simp) (by simp [← this])
  refine ⟨1, fun _ => A.trace.re * B.trace.re, fun _ => (A.trace)⁻¹ • A, fun _ => (B.trace)⁻¹ • B, ?_, ?_, ?_⟩
  · intro j; exact (mul_pos hp1 hp2).le
  · intro j
    refine ⟨⟨hA.smul (inv_nonneg.mpr hn1), by simp [Matrix.trace_smul, h1]⟩,
      ⟨hB.smul (inv_nonneg.mpr hn2), by simp [Matrix.trace_smul, h2]⟩⟩
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Complex.ofReal_mul, hc1, hc2, Matrix.smul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply, smul_eq_mul]
    field_simp

theorem sep_iff {I J : Type} [Fintype I] [Fintype J] {X : Matrix (I × J) (I × J) ℂ} :
    IsSeparablePositive X ↔ X ∈ (SepS : AddSubmonoid (Matrix (I × J) (I × J) ℂ)) := by
  constructor
  · rintro ⟨q, w, A, B, hw, hd, rfl⟩
    refine AddSubmonoid.sum_mem _ fun j _ => ?_
    have : (w j : ℂ) • Matrix.kronecker (A j) (B j) = Matrix.kronecker ((w j : ℂ) • A j) (B j) := by
      ext p q; simp [Matrix.kronecker, Matrix.kroneckerMap_apply]; ring
    rw [this]
    exact kron_mem_SepS ((hd j).1.1.smul (by exact_mod_cast hw j)) (hd j).2.1
  · intro h
    induction h using AddSubmonoid.closure_induction with
    | mem x hx => obtain ⟨A, B, hA, hB, rfl⟩ := hx; exact sep_kron hA hB
    | zero => exact sep_zero
    | add x y _ _ hx hy => exact sep_add hx hy

/-! ### partial transpose and congruences -/
theorem pt_add {I J : Type} (X Y : Matrix (I × J) (I × J) ℂ) :
    partialTransposeFirst (X + Y) = partialTransposeFirst X + partialTransposeFirst Y := by
  ext p q; simp [partialTransposeFirst]

theorem pt_smul {I J : Type} (c : ℂ) (X : Matrix (I × J) (I × J) ℂ) :
    partialTransposeFirst (c • X) = c • partialTransposeFirst X := by
  ext p q; simp [partialTransposeFirst]

theorem pt_sub {I J : Type} (X Y : Matrix (I × J) (I × J) ℂ) :
    partialTransposeFirst (X - Y) = partialTransposeFirst X - partialTransposeFirst Y := by
  ext p q; simp [partialTransposeFirst]

theorem pt_zero {I J : Type} : partialTransposeFirst (0 : Matrix (I × J) (I × J) ℂ) = 0 := by
  ext p q; simp [partialTransposeFirst]

theorem pt_pt {I J : Type} (X : Matrix (I × J) (I × J) ℂ) :
    partialTransposeFirst (partialTransposeFirst X) = X := rfl

theorem pt_conjTranspose {I J : Type} (X : Matrix (I × J) (I × J) ℂ) :
    partialTransposeFirst Xᴴ = (partialTransposeFirst X)ᴴ := by
  ext p q; simp [partialTransposeFirst]

theorem pt_kron {I J : Type} (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    partialTransposeFirst (Matrix.kronecker A B) = Matrix.kronecker Aᵀ B := by
  ext p q; simp [partialTransposeFirst, Matrix.kronecker, Matrix.kroneckerMap_apply]

theorem sep_pt {I J : Type} [Fintype I] [Fintype J] {X : Matrix (I × J) (I × J) ℂ}
    (hX : IsSeparablePositive X) : IsSeparablePositive (partialTransposeFirst X) := by
  rw [sep_iff] at hX ⊢
  induction hX using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨A, B, hA, hB, rfl⟩ := hx
    rw [pt_kron]; exact kron_mem_SepS hA.transpose hB
  | zero => rw [pt_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [pt_add]; exact add_mem hx hy

theorem sep_congr {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (S : Matrix I I ℂ) (T : Matrix J J ℂ) {X : Matrix (I × J) (I × J) ℂ}
    (hX : IsSeparablePositive X) :
    IsSeparablePositive (Matrix.kronecker S T * X * (Matrix.kronecker S T)ᴴ) := by
  rw [sep_iff] at hX ⊢
  induction hX using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨A, B, hA, hB, rfl⟩ := hx
    have : Matrix.kronecker S T * Matrix.kronecker A B * (Matrix.kronecker S T)ᴴ
        = Matrix.kronecker (S * A * Sᴴ) (T * B * Tᴴ) := by
      simp only [Matrix.kronecker, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    rw [this]
    exact kron_mem_SepS (hA.mul_mul_conjTranspose_same S) (hB.mul_mul_conjTranspose_same T)
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, add_mul]; exact add_mem hx hy

theorem pt_congr (S T : Matrix (Fin 2) (Fin 2) ℂ) (X : Matrix (Qubit × Fin 2) (Qubit × Fin 2) ℂ) :
    partialTransposeFirst ((Matrix.kronecker S T)ᴴ * X * Matrix.kronecker S T) =
      (Matrix.kronecker (S.map star) T)ᴴ * partialTransposeFirst X * Matrix.kronecker (S.map star) T := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [partialTransposeFirst, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply]
  ring

theorem star_dot {n : Type} [Fintype n] (v w : n → ℂ) : star (v ⬝ᵥ w) = star w ⬝ᵥ star v := by
  simp [dotProduct, star_sum, mul_comm]

theorem quad_vecMulVec {n : Type} [Fintype n] (m ξ : n → ℂ) :
    star ξ ⬝ᵥ (Matrix.vecMulVec m (star m) *ᵥ ξ) = (star ξ ⬝ᵥ m) * (star m ⬝ᵥ ξ) := by
  simp [Matrix.vecMulVec_mulVec, dotProduct_smul, mul_comm]

theorem schur_step {n : Type} [Fintype n] [DecidableEq n] {R : Matrix n n ℂ} (hR : R.PosSemidef)
    (e : n → ℂ) :
    (R - (star e ⬝ᵥ R *ᵥ e)⁻¹ • Matrix.vecMulVec (R *ᵥ e) (star (R *ᵥ e))).PosSemidef := by
  set s : ℂ := star e ⬝ᵥ R *ᵥ e with hs
  have hs0 : 0 ≤ s := hR.dotProduct_mulVec_nonneg e
  have hsa : star s = s := (IsSelfAdjoint.of_nonneg hs0).star_eq
  have hP : ((s⁻¹ : ℂ) • Matrix.vecMulVec (R *ᵥ e) (star (R *ᵥ e))).PosSemidef :=
    (Matrix.posSemidef_vecMulVec_self_star _).smul (inv_nonneg.mpr hs0)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hR.1.sub hP.1) fun ξ => ?_
  by_cases h : s = 0
  · have : R *ᵥ e = 0 := (hR.dotProduct_mulVec_zero_iff e).mp h
    have hz : ((s⁻¹ : ℂ) • Matrix.vecMulVec (R *ᵥ e) (star (R *ᵥ e))) = 0 := by
      ext i j; simp [Matrix.vecMulVec, this]
    rw [hz, sub_zero]
    exact hR.dotProduct_mulVec_nonneg ξ
  · set a : ℂ := star e ⬝ᵥ R *ᵥ ξ with ha
    have hb : star ξ ⬝ᵥ R *ᵥ e = star a := by
      rw [ha, star_dot, star_star, Matrix.star_mulVec, hR.1.eq, Matrix.dotProduct_mulVec]
    have hb' : star (R *ᵥ e) ⬝ᵥ ξ = a := by
      rw [Matrix.star_mulVec, hR.1.eq, ← Matrix.dotProduct_mulVec]
    have key := hR.dotProduct_mulVec_nonneg (ξ - (s⁻¹ * a) • e)
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, star_sub, star_smul, sub_dotProduct,
      dotProduct_sub, dotProduct_sub, smul_dotProduct, smul_dotProduct, dotProduct_smul,
      dotProduct_smul, hb, ← hs, ← ha] at key
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, quad_vecMulVec, hb, hb']
    refine le_of_le_of_eq key ?_
    simp only [smul_eq_mul, star_mul', star_inv₀, hsa]
    field_simp
    ring

theorem herm_dot {n : Type} [Fintype n] {R : Matrix n n ℂ} (hR : R.IsHermitian) (e e' : n → ℂ) :
    star (R *ᵥ e) ⬝ᵥ e' = star e ⬝ᵥ R *ᵥ e' := by
  rw [Matrix.star_mulVec, hR.eq, ← Matrix.dotProduct_mulVec]

theorem schur_mulVec {n : Type} [Fintype n] [DecidableEq n] {R : Matrix n n ℂ} (hR : R.PosSemidef)
    (e e' : n → ℂ) :
    (R - (star e ⬝ᵥ R *ᵥ e)⁻¹ • Matrix.vecMulVec (R *ᵥ e) (star (R *ᵥ e))) *ᵥ e' =
      R *ᵥ e' - ((star e ⬝ᵥ R *ᵥ e)⁻¹ * (star e ⬝ᵥ R *ᵥ e')) • (R *ᵥ e) := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, herm_dot hR.1]
  simp only [op_smul_eq_smul, smul_smul, mul_comm]

theorem schur_kills_self {n : Type} [Fintype n] [DecidableEq n] {R : Matrix n n ℂ} (hR : R.PosSemidef)
    (e : n → ℂ) :
    (R - (star e ⬝ᵥ R *ᵥ e)⁻¹ • Matrix.vecMulVec (R *ᵥ e) (star (R *ᵥ e))) *ᵥ e = 0 := by
  rw [schur_mulVec hR]
  by_cases h : star e ⬝ᵥ R *ᵥ e = 0
  · have : R *ᵥ e = 0 := (hR.dotProduct_mulVec_zero_iff e).mp h
    simp [this]
  · rw [inv_mul_cancel₀ h, one_smul, sub_self]

theorem schur_kills_other {n : Type} [Fintype n] [DecidableEq n] {R : Matrix n n ℂ} (hR : R.PosSemidef)
    (e e' : n → ℂ) (h : R *ᵥ e' = 0) :
    (R - (star e ⬝ᵥ R *ᵥ e)⁻¹ • Matrix.vecMulVec (R *ᵥ e) (star (R *ᵥ e))) *ᵥ e' = 0 := by
  rw [schur_mulVec hR, h]; simp

abbrev Idx := Qubit × Fin 2

theorem col_of_kill {n : Type} [Fintype n] [DecidableEq n] {R : Matrix n n ℂ} {j : n}
    (h : R *ᵥ Pi.single j 1 = 0) (p : n) : R p j = 0 := by
  have := congrFun h p
  simpa [Matrix.mulVec_single_one] using this

theorem row_of_kill {n : Type} [Fintype n] [DecidableEq n] {R : Matrix n n ℂ} (hR : R.IsHermitian) {j : n}
    (h : R *ᵥ Pi.single j 1 = 0) (q : n) : R j q = 0 := by
  rw [← hR.apply, col_of_kill h q]; simp

theorem sep_rank_one_prod (c : ℂ) (hc : 0 ≤ c) (a : Qubit → ℂ) (b : Fin 2 → ℂ) :
    IsSeparablePositive (c • Matrix.vecMulVec (fun p : Idx => a p.1 * b p.2)
      (star fun p : Idx => a p.1 * b p.2)) := by
  have h : (c • Matrix.vecMulVec (fun p : Idx => a p.1 * b p.2) (star fun p : Idx => a p.1 * b p.2)) =
      Matrix.kronecker (c • Matrix.vecMulVec a (star a)) (Matrix.vecMulVec b (star b)) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp [Matrix.vecMulVec, Matrix.kronecker, Matrix.kroneckerMap_apply]; ring
  rw [h]
  exact sep_kron ((Matrix.posSemidef_vecMulVec_self_star a).smul hc)
    (Matrix.posSemidef_vecMulVec_self_star b)

theorem sep_rank_one_right (c : ℂ) (hc : 0 ≤ c) (v : Idx → ℂ) (h0 : v (0, 0) = 0) (h1 : v (1, 0) = 0) :
    IsSeparablePositive (c • Matrix.vecMulVec v (star v)) := by
  have hv : v = fun p : Idx => (fun i => v (i, 1)) p.1 * (![0, 1] : Fin 2 → ℂ) p.2 := by
    funext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [h0, h1]
  have := sep_rank_one_prod c hc (fun i => v (i, 1)) ![0, 1]
  rwa [← hv] at this

theorem sep_rank_one_left (c : ℂ) (hc : 0 ≤ c) (v : Idx → ℂ) (h0 : v (0, 0) = 0) (h1 : v (0, 1) = 0) :
    IsSeparablePositive (c • Matrix.vecMulVec v (star v)) := by
  have hv : v = fun p : Idx => (![0, 1] : Qubit → ℂ) p.1 * (fun j => v (1, j)) p.2 := by
    funext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [h0, h1]
  have := sep_rank_one_prod c hc ![0, 1] (fun j => v (1, j))
  rwa [← hv] at this

/-- Core of the Peres–Horodecki argument: a PPT operator killing `e₀ ⊗ f₀` is separable. -/
theorem sep_of_kills_00 (X : Matrix Idx Idx ℂ) (hX : X.PosSemidef)
    (hT : (partialTransposeFirst X).PosSemidef) (h0 : X *ᵥ Pi.single ((0 : Qubit), (0 : Fin 2)) 1 = 0) :
    IsSeparablePositive X := by
  have hrow := row_of_kill hX.1 h0
  have hTe : partialTransposeFirst X *ᵥ Pi.single ((0 : Qubit), (0 : Fin 2)) 1 = 0 := by
    refine (hT.dotProduct_mulVec_zero_iff _).mp ?_
    have := col_of_kill h0 ((0 : Qubit), (0 : Fin 2))
    simp [dotProduct, partialTransposeFirst, Pi.single_apply, this]
  have h1 : X (0, 1) (1, 0) = 0 := by
    have := col_of_kill hTe (1, 1)
    simpa [partialTransposeFirst] using this
  have h1' : X (1, 0) (0, 1) = 0 := by rw [← hX.1.apply, h1]; simp
  -- step 1: peel off the column of `e₀ ⊗ f₁`
  set e01 : Idx → ℂ := Pi.single ((0 : Qubit), (1 : Fin 2)) 1 with he01
  set P1 : Matrix Idx Idx ℂ := (star e01 ⬝ᵥ X *ᵥ e01)⁻¹ •
    Matrix.vecMulVec (X *ᵥ e01) (star (X *ᵥ e01)) with hP1
  have hR1 : (X - P1).PosSemidef := schur_step hX e01
  have hR1_00 : (X - P1) *ᵥ Pi.single ((0 : Qubit), (0 : Fin 2)) 1 = 0 :=
    schur_kills_other hX e01 _ h0
  have hR1_01 : (X - P1) *ᵥ e01 = 0 := schur_kills_self hX e01
  have hsep1 : IsSeparablePositive P1 := by
    refine sep_rank_one_right _ (inv_nonneg.mpr (hX.dotProduct_mulVec_nonneg e01)) _ ?_ ?_
    · simpa [Matrix.mulVec_single_one, he01] using hrow (0, 1) ▸ rfl
    · simpa [Matrix.mulVec_single_one, he01] using h1'
  -- step 2: peel off the column of `e₁ ⊗ f₀`
  set R1 : Matrix Idx Idx ℂ := X - P1 with hR1def
  set e10 : Idx → ℂ := Pi.single ((1 : Qubit), (0 : Fin 2)) 1 with he10
  set P2 : Matrix Idx Idx ℂ := (star e10 ⬝ᵥ R1 *ᵥ e10)⁻¹ •
    Matrix.vecMulVec (R1 *ᵥ e10) (star (R1 *ᵥ e10)) with hP2
  have hR2 : (R1 - P2).PosSemidef := schur_step hR1 e10
  have hR2_00 : (R1 - P2) *ᵥ Pi.single ((0 : Qubit), (0 : Fin 2)) 1 = 0 :=
    schur_kills_other hR1 e10 _ hR1_00
  have hR2_01 : (R1 - P2) *ᵥ e01 = 0 := schur_kills_other hR1 e10 _ hR1_01
  have hR2_10 : (R1 - P2) *ᵥ e10 = 0 := schur_kills_self hR1 e10
  have hsep2 : IsSeparablePositive P2 := by
    refine sep_rank_one_left _ (inv_nonneg.mpr (hR1.dotProduct_mulVec_nonneg e10)) _ ?_ ?_
    · simpa [Matrix.mulVec_single_one, he10] using row_of_kill hR1.1 hR1_00 (1, 0) 
    · simpa [Matrix.mulVec_single_one, he10] using row_of_kill hR1.1 hR1_01 (1, 0)
  -- the remainder lives on `e₁ ⊗ f₁`
  set R2 : Matrix Idx Idx ℂ := R1 - P2 with hR2def
  have hsep3 : IsSeparablePositive R2 := by
    have hd : 0 ≤ R2 (1, 1) (1, 1) := hR2.diag_nonneg
    have hc := col_of_kill hR2_00
    have hc' := col_of_kill hR2_01
    have hc'' := col_of_kill hR2_10
    have hr := row_of_kill hR2.1 hR2_00
    have hr' := row_of_kill hR2.1 hR2_01
    have hr'' := row_of_kill hR2.1 hR2_10
    have := sep_rank_one_prod (R2 (1, 1) (1, 1)) hd ![0, 1] ![0, 1]
    convert this using 1
    ext ⟨i, j⟩ ⟨k, l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [Matrix.vecMulVec, hc, hc', hc'', hr, hr', hr'', he01, he10]
  have hX' : X = P1 + (P2 + R2) := by
    simp only [hR2def, hR1def]; abel
  rw [hX']
  exact sep_add hsep1 (sep_add hsep2 hsep3)

/-- The invertible `2 × 2` matrix with first column `a`. -/
def colMat (a : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![a 0, -star (a 1); a 1, star (a 0)]

theorem colMat_det_ne {a : Fin 2 → ℂ} (ha : a ≠ 0) : (colMat a).det ≠ 0 := by
  have h : (colMat a).det = ((Complex.normSq (a 0) + Complex.normSq (a 1) : ℝ) : ℂ) := by
    simp only [colMat, Matrix.det_fin_two_of, Complex.ofReal_add, Complex.normSq_eq_conj_mul_self]
    simp; ring
  rw [h]
  have : 0 < Complex.normSq (a 0) + Complex.normSq (a 1) := by
    by_contra hneg
    have h0 : Complex.normSq (a 0) = 0 := by
      have := Complex.normSq_nonneg (a 0); have := Complex.normSq_nonneg (a 1); linarith
    have h1 : Complex.normSq (a 1) = 0 := by
      have := Complex.normSq_nonneg (a 0); have := Complex.normSq_nonneg (a 1); linarith
    apply ha
    funext i
    fin_cases i
    · simpa using Complex.normSq_eq_zero.mp h0
    · simpa using Complex.normSq_eq_zero.mp h1
  exact_mod_cast this.ne'

theorem colMat_col {a : Fin 2 → ℂ} (i : Fin 2) : colMat a i 0 = a i := by
  fin_cases i <;> simp [colMat]

/-- A PPT operator with a product vector in its kernel is separable. -/
theorem sep_of_kernel_prod (X : Matrix Idx Idx ℂ) (hX : X.PosSemidef)
    (hT : (partialTransposeFirst X).PosSemidef) (a : Qubit → ℂ) (b : Fin 2 → ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0) (h : X *ᵥ (fun p : Idx => a p.1 * b p.2) = 0) :
    IsSeparablePositive X := by
  set S := colMat a with hS
  set T := colMat b with hTT
  set M : Matrix Idx Idx ℂ := Matrix.kronecker S T with hM
  have hSu : IsUnit S.det := isUnit_iff_ne_zero.mpr (colMat_det_ne ha)
  have hTu : IsUnit T.det := isUnit_iff_ne_zero.mpr (colMat_det_ne hb)
  have hX' : (Mᴴ * X * M).PosSemidef := hX.conjTranspose_mul_mul_same M
  have hT' : (partialTransposeFirst (Mᴴ * X * M)).PosSemidef := by
    rw [hM, pt_congr]
    exact hT.conjTranspose_mul_mul_same _
  have hk : (Mᴴ * X * M) *ᵥ Pi.single ((0 : Qubit), (0 : Fin 2)) 1 = 0 := by
    have : M *ᵥ Pi.single ((0 : Qubit), (0 : Fin 2)) 1 = fun p : Idx => a p.1 * b p.2 := by
      funext p
      simp [Matrix.mulVec_single_one, hM, Matrix.kronecker, Matrix.kroneckerMap_apply, hS, hTT,
        colMat_col]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, this, h]
    simp
  have hsep := sep_of_kills_00 _ hX' hT' hk
  have := sep_congr (Sᴴ⁻¹) (Tᴴ⁻¹) hsep
  have e : Matrix.kronecker (Sᴴ⁻¹) (Tᴴ⁻¹) * (Mᴴ * X * M) * (Matrix.kronecker (Sᴴ⁻¹) (Tᴴ⁻¹))ᴴ = X := by
    have h1 : Sᴴ⁻¹ * Sᴴ = 1 := Matrix.nonsing_inv_mul _ (by simpa using hSu)
    have h2 : Tᴴ⁻¹ * Tᴴ = 1 := Matrix.nonsing_inv_mul _ (by simpa using hTu)
    have hKM : Matrix.kronecker (Sᴴ⁻¹) (Tᴴ⁻¹) * Mᴴ = 1 := by
      simp only [hM, Matrix.kronecker, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        h1, h2, Matrix.one_kronecker_one]
    have hMK : M * (Matrix.kronecker (Sᴴ⁻¹) (Tᴴ⁻¹))ᴴ = 1 := by
      have := congrArg Matrix.conjTranspose hKM
      simpa [Matrix.conjTranspose_mul] using this
    calc Matrix.kronecker (Sᴴ⁻¹) (Tᴴ⁻¹) * (Mᴴ * X * M) * (Matrix.kronecker (Sᴴ⁻¹) (Tᴴ⁻¹))ᴴ
        = (Matrix.kronecker (Sᴴ⁻¹) (Tᴴ⁻¹) * Mᴴ) * X * (M * (Matrix.kronecker (Sᴴ⁻¹) (Tᴴ⁻¹))ᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = X := by rw [hKM, hMK]; simp
  rwa [e] at this

theorem rank_one_of_det (K : Idx → ℂ) (hK : K ≠ 0) (hd : K (0, 0) * K (1, 1) = K (0, 1) * K (1, 0)) :
    ∃ (a : Qubit → ℂ) (b : Fin 2 → ℂ), a ≠ 0 ∧ b ≠ 0 ∧ K = fun p : Idx => a p.1 * b p.2 := by
  by_cases h00 : K (0, 0) = 0
  · by_cases h01 : K (0, 1) = 0
    · by_cases h10 : K (1, 0) = 0
      · have h11 : K (1, 1) ≠ 0 := by
          intro h11; apply hK; funext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp_all
        refine ⟨![0, 1], ![0, K (1, 1)], ?_, ?_, ?_⟩
        · intro h; have := congrFun h 1; simp at this
        · intro h; have := congrFun h 1; simp at this; exact h11 this
        · funext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp_all
      · refine ⟨![0, 1], ![K (1, 0), K (1, 1)], ?_, ?_, ?_⟩
        · intro h; have := congrFun h 1; simp at this
        · intro h; have := congrFun h 0; simp at this; exact h10 this
        · funext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp_all
    · have h10 : K (1, 0) = 0 := by
        rw [h00, zero_mul] at hd
        rcases mul_eq_zero.mp hd.symm with h | h
        · exact absurd h h01
        · exact h
      refine ⟨![K (0, 1), K (1, 1)], ![0, 1], ?_, ?_, ?_⟩
      · intro h; have := congrFun h 0; simp at this; exact h01 this
      · intro h; have := congrFun h 1; simp at this
      · funext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp_all
  · refine ⟨![K (0, 0), K (1, 0)], ![1, K (0, 1) / K (0, 0)], ?_, ?_, ?_⟩
    · intro h; have := congrFun h 0; simp at this; exact h00 this
    · intro h; have := congrFun h 0; simp at this
    · funext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp
      · field_simp
      · field_simp; linear_combination hd

theorem exists_root_pair (u v : Idx → ℂ) :
    ∃ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) ∧
      (s * u (0, 0) + t * v (0, 0)) * (s * u (1, 1) + t * v (1, 1)) =
        (s * u (0, 1) + t * v (0, 1)) * (s * u (1, 0) + t * v (1, 0)) := by
  set α := u (0, 0) * u (1, 1) - u (0, 1) * u (1, 0) with hα
  set γ := v (0, 0) * v (1, 1) - v (0, 1) * v (1, 0) with hγ
  set β := u (0, 0) * v (1, 1) + u (1, 1) * v (0, 0) - u (0, 1) * v (1, 0) - u (1, 0) * v (0, 1) with hβ
  by_cases hα0 : α = 0
  · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
    simp; linear_combination hα0
  · obtain ⟨r, hr⟩ := IsAlgClosed.exists_eq_mul_self (discrim α β γ)
    refine ⟨(-β + r) / (2 * α), 1, Or.inr one_ne_zero, ?_⟩
    have := (quadratic_eq_zero_iff hα0 hr ((-β + r) / (2 * α))).mpr (Or.inl rfl)
    linear_combination this

theorem exists_prod_mem_of_finrank (W : Submodule ℂ (Idx → ℂ)) (hW : 1 < Module.finrank ℂ W) :
    ∃ (a : Qubit → ℂ) (b : Fin 2 → ℂ), a ≠ 0 ∧ b ≠ 0 ∧ (fun p : Idx => a p.1 * b p.2) ∈ W := by
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (by omega : 0 < Module.finrank ℂ W)
  obtain ⟨y, hxy⟩ := exists_linearIndependent_pair_of_one_lt_finrank hW hx
  obtain ⟨s, t, hst, hdet⟩ := exists_root_pair (x : Idx → ℂ) (y : Idx → ℂ)
  have hmem : s • (x : Idx → ℂ) + t • (y : Idx → ℂ) ∈ W := W.add_mem (W.smul_mem _ x.2) (W.smul_mem _ y.2)
  have hne : s • (x : Idx → ℂ) + t • (y : Idx → ℂ) ≠ 0 := by
    intro h
    have h' : s • x + t • y = 0 := by ext1; simpa using h
    have := LinearIndependent.pair_iff.mp hxy s t h'
    rcases hst with h1 | h1 <;> simp_all
  obtain ⟨a, b, ha, hb, hab⟩ := rank_one_of_det _ hne (by simpa using hdet)
  exact ⟨a, b, ha, hb, hab ▸ hmem⟩

theorem small_one_add {n : Type} [Fintype n] [DecidableEq n] {Z : Matrix n n ℂ} (hZ : Z.IsHermitian) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → (1 + (t : ℂ) • Z).PosSemidef := by
  set c : ℝ := ∑ i, |hZ.eigenvalues i| with hc
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨1 / (1 + c), by positivity, fun t ht => ?_⟩
  have hspec := hZ.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  set U : Matrix n n ℂ := (hZ.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hUU : U * star U = 1 := by
    have := Unitary.mul_star_self_of_mem (hZ.eigenvectorUnitary).2
    simpa [hU] using this
  have hpos : ∀ i, 0 ≤ 1 + t * hZ.eigenvalues i := by
    intro i
    have h1 : |hZ.eigenvalues i| ≤ c := Finset.single_le_sum (f := fun i => |hZ.eigenvalues i|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 : |t| * c < 1 := by
      have : |t| * (1 + c) < 1 := by
        have := mul_lt_mul_of_pos_right ht (by positivity : (0 : ℝ) < 1 + c)
        rwa [one_div, inv_mul_cancel₀ (by positivity)] at this
      nlinarith [abs_nonneg t]
    have h3 : |t * hZ.eigenvalues i| ≤ |t| * c := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg t)
    have := neg_abs_le (t * hZ.eigenvalues i)
    linarith
  have h1 : (1 + (t : ℂ) • Z) = U * Matrix.diagonal (fun i => (((1 + t * hZ.eigenvalues i : ℝ)) : ℂ)) * Uᴴ := by
    have : Matrix.diagonal (fun i => (((1 + t * hZ.eigenvalues i : ℝ)) : ℂ)) =
        1 + (t : ℂ) • Matrix.diagonal (RCLike.ofReal ∘ hZ.eigenvalues : n → ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [this, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    have hUU' : U * Uᴴ = 1 := hUU
    rw [hUU']
    have hZ' : Z = U * Matrix.diagonal (RCLike.ofReal ∘ hZ.eigenvalues : n → ℂ) * Uᴴ := hspec
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc, ← hZ']
  rw [h1]
  refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ U
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  exact Complex.zero_le_real.mpr (hpos i)

theorem exists_ginv {n : Type} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ) :
    ∃ G : Matrix n n ℂ, B * G * B = B := by
  set f := Matrix.toLin' B with hf
  obtain ⟨r, hr⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (LinearMap.surjective_rangeRestrict f))
  obtain ⟨g, hg⟩ := LinearMap.exists_extend r
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  simp only [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_toMatrix']
  have h1 : g (f v) = r ⟨f v, LinearMap.mem_range_self f v⟩ := by
    have := congrArg (fun φ => φ ⟨f v, LinearMap.mem_range_self f v⟩) hg
    simpa using this
  have h2 := congrArg (fun φ => (φ ⟨f v, LinearMap.mem_range_self f v⟩ : (n → ℂ))) hr
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at h2
  change f (g (f v)) = f v
  rw [h1]
  exact h2

theorem small_perturb {n : Type} [Fintype n] [DecidableEq n] {X Y : Matrix n n ℂ}
    (hX : X.PosSemidef) (hY : Y.IsHermitian) (hker : ∀ ξ, X *ᵥ ξ = 0 → Y *ᵥ ξ = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → (X + (t : ℂ) • Y).PosSemidef := by
  obtain ⟨B, hB⟩ : ∃ B : Matrix n n ℂ, X = Bᴴ * B := by
    open scoped MatrixOrder in
    refine ⟨CFC.sqrt X, ?_⟩
    have h1 := CFC.sqrt_mul_sqrt_self X hX.nonneg
    have h2 : (CFC.sqrt X)ᴴ = CFC.sqrt X := by
      have := (CFC.sqrt_nonneg X).1
      rw [sub_zero] at this
      exact this.eq
    rw [h2]; exact h1.symm
  obtain ⟨G, hG⟩ := exists_ginv B
  have hYG : Y * (G * B) = Y := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    simp only [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_apply]
    have h0 : B *ᵥ (G *ᵥ (B *ᵥ v) - v) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hG, sub_self]
    have h1 : X *ᵥ (G *ᵥ (B *ᵥ v) - v) = 0 := by
      rw [hB, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
    have := hker _ h1
    rwa [Matrix.mulVec_sub, sub_eq_zero] at this
  have hGBY : (G * B)ᴴ * Y = Y := by
    have := congrArg Matrix.conjTranspose hYG
    rwa [Matrix.conjTranspose_mul, hY.eq] at this
  set Z : Matrix n n ℂ := Gᴴ * Y * G with hZdef
  have hZ : Z.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul G hY
  have hYZ : Bᴴ * Z * B = Y := by
    have : Bᴴ * Z * B = (G * B)ᴴ * Y * (G * B) := by
      simp only [hZdef, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [this, hGBY, hYG]
  obtain ⟨δ, hδ, hδ'⟩ := small_one_add hZ
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have : X + (t : ℂ) • Y = Bᴴ * (1 + (t : ℂ) • Z) * B := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hYZ, Matrix.mul_one, hB]
  rw [this]
  exact (hδ' t ht).conjTranspose_mul_mul_same B

/-- `partialTransposeFirst` as a linear map. -/
def ptLin : Matrix Idx Idx ℂ →ₗ[ℂ] Matrix Idx Idx ℂ where
  toFun := partialTransposeFirst
  map_add' := pt_add
  map_smul' := pt_smul

/-- `Y ↦ Y *ᵥ k` as a linear map in `Y`. -/
def mulVecK (k : Idx → ℂ) : Matrix Idx Idx ℂ →ₗ[ℂ] (Idx → ℂ) where
  toFun Y := Y *ᵥ k
  map_add' Y Z := Matrix.add_mulVec _ _ _
  map_smul' c Y := Matrix.smul_mulVec _ _ _

/-- `Y ↦ star k ᵥ* Y` as a linear map in `Y`. -/
def vecMulK (k : Idx → ℂ) : Matrix Idx Idx ℂ →ₗ[ℂ] (Idx → ℂ) where
  toFun Y := star k ᵥ* Y
  map_add' Y Z := Matrix.vecMul_add _ _ _
  map_smul' c Y := Matrix.vecMul_smul _ _ _

theorem conjT_mulVec (Y : Matrix Idx Idx ℂ) (k : Idx → ℂ) : Yᴴ *ᵥ k = star (star k ᵥ* Y) := by
  ext i
  simp [Matrix.mulVec, Matrix.vecMul, dotProduct, star_sum, mul_comm]

theorem card_ne (j₀ : Idx) : Fintype.card {j : Idx // j ≠ j₀} = 3 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  simp

theorem row_zero_of (Y : Matrix Idx Idx ℂ) (k : Idx → ℂ) (j₀ : Idx) (hk : k j₀ ≠ 0)
    (h1 : Y *ᵥ k = 0) (h2 : ∀ j : {j : Idx // j ≠ j₀}, (star k ᵥ* Y) j.1 = 0) :
    star k ᵥ* Y = 0 := by
  have hsum : (star k ᵥ* Y) ⬝ᵥ k = 0 := by
    rw [← Matrix.dotProduct_mulVec, h1, dotProduct_zero]
  rw [dotProduct, Finset.sum_eq_single j₀] at hsum
  · funext j
    by_cases hj : j = j₀
    · subst hj
      rcases mul_eq_zero.mp hsum with h | h
      · simpa using h
      · exact absurd h hk
    · exact h2 ⟨j, hj⟩
  · intro j _ hj
    rw [h2 ⟨j, hj⟩, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Properties wanted of the direction `Y`. -/
def GoodDir (k k' : Idx → ℂ) (H : Matrix Idx Idx ℂ) : Prop :=
  H.IsHermitian ∧ H.trace = 0 ∧ H *ᵥ k = 0 ∧ partialTransposeFirst H *ᵥ k' = 0

theorem good_comb (k k' : Idx → ℂ) (Y₀ : Matrix Idx Idx ℂ) (h1 : Y₀ *ᵥ k = 0) (h2 : Y₀ᴴ *ᵥ k = 0)
    (h3 : partialTransposeFirst Y₀ *ᵥ k' = 0) (h4 : (partialTransposeFirst Y₀)ᴴ *ᵥ k' = 0)
    (h5 : Y₀.trace = 0) :
    GoodDir k k' (Y₀ + Y₀ᴴ) ∧ GoodDir k k' (Complex.I • (Y₀ - Y₀ᴴ)) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · simp [Matrix.IsHermitian, Matrix.conjTranspose_add, add_comm]
  · simp [Matrix.trace_add, h5]
  · rw [Matrix.add_mulVec, h1, h2, add_zero]
  · rw [pt_add, pt_conjTranspose, Matrix.add_mulVec, h3, h4, add_zero]
  · simp [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, smul_sub]
    abel
  · simp [Matrix.trace_smul, Matrix.trace_sub, h5]
  · rw [Matrix.smul_mulVec, Matrix.sub_mulVec, h1, h2, sub_zero, smul_zero]
  · rw [pt_smul, pt_sub, pt_conjTranspose, Matrix.smul_mulVec, Matrix.sub_mulVec, h3, h4, sub_zero,
      smul_zero]

theorem exists_Y (k k' : Idx → ℂ) (hk : k ≠ 0) (hk' : k' ≠ 0) :
    ∃ Y : Matrix Idx Idx ℂ, Y ≠ 0 ∧ GoodDir k k' Y := by
  obtain ⟨j₀, hj₀⟩ : ∃ j, k j ≠ 0 := by
    by_contra h; push Not at h; exact hk (funext h)
  obtain ⟨j₁, hj₁⟩ : ∃ j, k' j ≠ 0 := by
    by_contra h; push Not at h; exact hk' (funext h)
  let Φ : Matrix Idx Idx ℂ →ₗ[ℂ] (Idx → ℂ) × ({j : Idx // j ≠ j₀} → ℂ) × (Idx → ℂ) ×
      ({j : Idx // j ≠ j₁} → ℂ) × ℂ :=
    (mulVecK k).prod ((((LinearMap.funLeft ℂ ℂ (Subtype.val : {j : Idx // j ≠ j₀} → Idx))) ∘ₗ (vecMulK k)).prod
      ((mulVecK k' ∘ₗ ptLin).prod
        ((((LinearMap.funLeft ℂ ℂ (Subtype.val : {j : Idx // j ≠ j₁} → Idx))) ∘ₗ (vecMulK k' ∘ₗ ptLin)).prod
          (Matrix.traceLinearMap Idx ℂ ℂ))))
  have hdim : Module.finrank ℂ (LinearMap.ker Φ) ≥ 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Φ
    have h2 := Submodule.finrank_le (LinearMap.range Φ)
    simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, card_ne,
      Module.finrank_matrix, Fintype.card_prod, Fintype.card_fin, Module.finrank_self] at h1 h2
    omega
  obtain ⟨Y₀, hY₀mem, hY₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.mp hdim)
  have hΦ : Φ Y₀ = 0 := hY₀mem
  have hc1 : Y₀ *ᵥ k = 0 := congrArg Prod.fst hΦ
  have hc2 : ∀ j : {j : Idx // j ≠ j₀}, (star k ᵥ* Y₀) j.1 = 0 := fun j =>
    congrFun (congrArg (fun x => x.2.1) hΦ) j
  have hc3 : partialTransposeFirst Y₀ *ᵥ k' = 0 := congrArg (fun x => x.2.2.1) hΦ
  have hc4 : ∀ j : {j : Idx // j ≠ j₁}, (star k' ᵥ* partialTransposeFirst Y₀) j.1 = 0 := fun j =>
    congrFun (congrArg (fun x => x.2.2.2.1) hΦ) j
  have hc5 : Y₀.trace = 0 := congrArg (fun x => x.2.2.2.2) hΦ
  have hr1 := row_zero_of Y₀ k j₀ hj₀ hc1 hc2
  have hr2 := row_zero_of (partialTransposeFirst Y₀) k' j₁ hj₁ hc3 hc4
  have h2 : Y₀ᴴ *ᵥ k = 0 := by rw [conjT_mulVec, hr1]; simp
  have h4 : (partialTransposeFirst Y₀)ᴴ *ᵥ k' = 0 := by rw [conjT_mulVec, hr2]; simp
  obtain ⟨g1, g2⟩ := good_comb k k' Y₀ hc1 h2 hc3 h4 hc5
  by_cases h1z : Y₀ + Y₀ᴴ = 0
  · refine ⟨Complex.I • (Y₀ - Y₀ᴴ), ?_, g2⟩
    intro h2z
    apply hY₀
    have : (2 : ℂ) • Y₀ = (Y₀ + Y₀ᴴ) - Complex.I • (Complex.I • (Y₀ - Y₀ᴴ)) := by
      simp only [smul_smul, Complex.I_mul_I, neg_smul, one_smul, sub_neg_eq_add, two_smul]
      abel
    rw [h1z, h2z] at this
    simpa using this
  · exact ⟨_, h1z, g1⟩

theorem sep_smul {I J : Type} [Fintype I] [Fintype J] {X : Matrix (I × J) (I × J) ℂ}
    (hX : IsSeparablePositive X) {c : ℝ} (hc : 0 ≤ c) :
    IsSeparablePositive ((c : ℂ) • X) := by
  obtain ⟨q, w, A, B, hw, hd, rfl⟩ := hX
  refine ⟨q, fun j => c * w j, A, B, fun j => mul_nonneg hc (hw j), hd, ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul]; push_cast; rfl

theorem pt_isHermitian {Y : Matrix Idx Idx ℂ} (hY : Y.IsHermitian) :
    (partialTransposeFirst Y).IsHermitian := by
  have := pt_conjTranspose Y
  rw [hY.eq] at this
  exact this.symm

/-- Kernel of a matrix as a submodule. -/
def kerS (M : Matrix Idx Idx ℂ) : Submodule ℂ (Idx → ℂ) := LinearMap.ker (Matrix.mulVecLin M)

theorem mem_kerS {M : Matrix Idx Idx ℂ} {ξ : Idx → ℂ} : ξ ∈ kerS M ↔ M *ᵥ ξ = 0 := by
  simp [kerS]

/-- Total kernel dimension of `X` and `X^Γ`. -/
noncomputable def mu (X : Matrix Idx Idx ℂ) : ℕ :=
  Module.finrank ℂ (kerS X) + Module.finrank ℂ (kerS (partialTransposeFirst X))

theorem finrank_kerS_le (M : Matrix Idx Idx ℂ) : Module.finrank ℂ (kerS M) ≤ 4 := by
  have := Submodule.finrank_le (kerS M)
  simpa using this

theorem ker_cases (W : Submodule ℂ (Idx → ℂ)) (hW : Module.finrank ℂ W ≤ 1) :
    ∃ k : Idx → ℂ, k ≠ 0 ∧ ∀ ξ ∈ W, ∃ c : ℂ, ξ = c • k := by
  by_cases hb : W = ⊥
  · refine ⟨fun _ => 1, ?_, ?_⟩
    · intro h; have := congrFun h (0, 0); simp at this
    · intro ξ hξ; rw [hb] at hξ; rw [Submodule.mem_bot] at hξ; exact ⟨0, by simp [hξ]⟩
  · obtain ⟨x, hxW, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
    have h1 : Module.finrank ℂ W = 1 := by
      have : 0 < Module.finrank ℂ W := Submodule.one_le_finrank_iff.mpr hb
      omega
    have hx' : (⟨x, hxW⟩ : W) ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
    have := (finrank_eq_one_iff_of_nonzero' (⟨x, hxW⟩ : W) hx').mp h1
    refine ⟨x, hx0, fun ξ hξ => ?_⟩
    obtain ⟨c, hc⟩ := this ⟨ξ, hξ⟩
    exact ⟨c, (congrArg Subtype.val hc).symm⟩

theorem closed_psd {A B : Matrix Idx Idx ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    IsClosed {t : ℝ | (A + (t : ℂ) • B).PosSemidef} := by
  have hset : {t : ℝ | (A + (t : ℂ) • B).PosSemidef} =
      ⋂ ξ : Idx → ℂ, {t : ℝ | 0 ≤ star ξ ⬝ᵥ (A + (t : ℂ) • B) *ᵥ ξ} := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    constructor
    · intro h ξ; exact h.dotProduct_mulVec_nonneg ξ
    · intro h
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ h
      have : ((t : ℝ) : ℂ) • B |>.IsHermitian := by
        simp [Matrix.IsHermitian, Matrix.conjTranspose_smul, hB.eq]
      exact hA.add this
  rw [hset]
  refine isClosed_iInter fun ξ => ?_
  have : (fun t : ℝ => star ξ ⬝ᵥ (A + (t : ℂ) • B) *ᵥ ξ) =
      fun t : ℝ => star ξ ⬝ᵥ A *ᵥ ξ + (t : ℂ) * (star ξ ⬝ᵥ B *ᵥ ξ) := by
    funext t
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hc : Continuous (fun t : ℝ => star ξ ⬝ᵥ (A + (t : ℂ) • B) *ᵥ ξ) := by
    rw [this]; fun_prop
  exact isClosed_le continuous_const hc

theorem ppt_bdry (X Y : Matrix Idx Idx ℂ) (hX : X.PosSemidef)
    (hT : (partialTransposeFirst X).PosSemidef)
    (hY : Y.IsHermitian) (hY0 : Y ≠ 0) (htr : Y.trace = 0)
    (hkX : ∀ ξ, X *ᵥ ξ = 0 → Y *ᵥ ξ = 0)
    (hkT : ∀ ξ, partialTransposeFirst X *ᵥ ξ = 0 → partialTransposeFirst Y *ᵥ ξ = 0) :
    ∃ t : ℝ, 0 < t ∧ (X + (t : ℂ) • Y).PosSemidef ∧
      (partialTransposeFirst (X + (t : ℂ) • Y)).PosSemidef ∧ mu X < mu (X + (t : ℂ) • Y) := by
  have hYT := pt_isHermitian hY
  have hptX : ∀ t : ℝ, partialTransposeFirst (X + (t : ℂ) • Y) =
      partialTransposeFirst X + (t : ℂ) • partialTransposeFirst Y := by
    intro t; rw [pt_add, pt_smul]
  set S : Set ℝ := {t | 0 ≤ t ∧ (X + (t : ℂ) • Y).PosSemidef ∧
    (partialTransposeFirst X + (t : ℂ) • partialTransposeFirst Y).PosSemidef} with hS
  have h0 : (0 : ℝ) ∈ S := ⟨le_refl _, by simpa using hX, by simpa using hT⟩
  have hbdd : BddAbove S := by
    obtain ⟨ξ, hξ⟩ : ∃ ξ, ¬ 0 ≤ star ξ ⬝ᵥ Y *ᵥ ξ := by
      by_contra h
      push Not at h
      have hp : Y.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hY h
      have : Y.trace = 0 := htr
      exact hY0 (hp.trace_eq_zero_iff.mp this)
    set c : ℂ := star ξ ⬝ᵥ Y *ᵥ ξ with hc
    have hcim : c.im = 0 := hY.im_star_dotProduct_mulVec_self ξ
    have hcre : c.re < 0 := by
      by_contra h
      push Not at h
      exact hξ (Complex.le_def.mpr ⟨by simpa using h, by simpa using hcim.symm⟩)
    refine ⟨(star ξ ⬝ᵥ X *ᵥ ξ).re / (-c.re), fun t ht => ?_⟩
    have h1 := ht.2.1.dotProduct_mulVec_nonneg ξ
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul] at h1
    have h2 := (Complex.le_def.mp h1).1
    simp only [Complex.zero_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at h2
    rw [← hc] at h2
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcl : IsClosed S := by
    have := (isClosed_Ici (a := (0 : ℝ))).inter
      ((closed_psd hX.1 hY).inter (closed_psd hT.1 hYT))
    exact (Set.ext fun t => Iff.rfl : S = _) ▸ this
  have htp : sSup S ∈ S := hcl.csSup_mem ⟨0, h0⟩ hbdd
  obtain ⟨δ₁, hδ₁, h₁⟩ := small_perturb hX hY hkX
  obtain ⟨δ₂, hδ₂, h₂⟩ := small_perturb hT hYT hkT
  have hpos : 0 < sSup S := by
    have hm : min δ₁ δ₂ / 2 ∈ S := by
      have hp : 0 < min δ₁ δ₂ / 2 := by positivity
      have hlt : |min δ₁ δ₂ / 2| < min δ₁ δ₂ := by
        rw [abs_of_pos hp]; have := lt_min hδ₁ hδ₂; linarith
      exact ⟨hp.le, h₁ _ (lt_of_lt_of_le hlt (min_le_left _ _)),
        h₂ _ (lt_of_lt_of_le hlt (min_le_right _ _))⟩
    exact lt_of_lt_of_le (by positivity) (le_csSup hbdd hm)
  set tp := sSup S with htpdef
  refine ⟨tp, hpos, htp.2.1, by rw [hptX]; exact htp.2.2, ?_⟩
  by_contra hnot
  have hk1 : kerS X ≤ kerS (X + (tp : ℂ) • Y) := by
    intro ξ hξ
    rw [mem_kerS] at hξ ⊢
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, hξ, hkX ξ hξ]; simp
  have hk2 : kerS (partialTransposeFirst X) ≤ kerS (partialTransposeFirst (X + (tp : ℂ) • Y)) := by
    intro ξ hξ
    rw [mem_kerS] at hξ ⊢
    rw [hptX, Matrix.add_mulVec, Matrix.smul_mulVec, hξ, hkT ξ hξ]; simp
  have m1 := Submodule.finrank_mono hk1
  have m2 := Submodule.finrank_mono hk2
  have hle : mu (X + (tp : ℂ) • Y) ≤ mu X := not_lt.mp hnot
  unfold mu at hle
  have e1 : kerS X = kerS (X + (tp : ℂ) • Y) := Submodule.eq_of_le_of_finrank_le hk1 (by omega)
  have e2 : kerS (partialTransposeFirst X) = kerS (partialTransposeFirst (X + (tp : ℂ) • Y)) :=
    Submodule.eq_of_le_of_finrank_le hk2 (by omega)
  have hker1 : ∀ ξ, (X + (tp : ℂ) • Y) *ᵥ ξ = 0 → Y *ᵥ ξ = 0 := by
    intro ξ hξ
    apply hkX
    rw [← mem_kerS, e1, mem_kerS]; exact hξ
  have hker2 : ∀ ξ, partialTransposeFirst (X + (tp : ℂ) • Y) *ᵥ ξ = 0 →
      partialTransposeFirst Y *ᵥ ξ = 0 := by
    intro ξ hξ
    apply hkT
    rw [← mem_kerS, e2, mem_kerS]; exact hξ
  have hP1 : (X + (tp : ℂ) • Y).PosSemidef := htp.2.1
  have hP2 : (partialTransposeFirst (X + (tp : ℂ) • Y)).PosSemidef := by rw [hptX]; exact htp.2.2
  obtain ⟨δ₃, hδ₃, h₃⟩ := small_perturb hP1 hY hker1
  obtain ⟨δ₄, hδ₄, h₄⟩ := small_perturb hP2 hYT hker2
  have hm : tp + min δ₃ δ₄ / 2 ∈ S := by
    have hp : 0 < min δ₃ δ₄ / 2 := by positivity
    have hlt : |min δ₃ δ₄ / 2| < min δ₃ δ₄ := by
      rw [abs_of_pos hp]; have := lt_min hδ₃ hδ₄; linarith
    refine ⟨by linarith, ?_, ?_⟩
    · have := h₃ _ (lt_of_lt_of_le hlt (min_le_left _ _))
      convert this using 1
      push_cast; rw [add_smul, add_assoc]
    · have := h₄ _ (lt_of_lt_of_le hlt (min_le_right _ _))
      rw [hptX] at this
      convert this using 1
      push_cast; rw [add_smul, add_assoc]
  have := le_csSup hbdd hm
  have hp : 0 < min δ₃ δ₄ / 2 := by positivity
  linarith

theorem pt_neg (Y : Matrix Idx Idx ℂ) : partialTransposeFirst (-Y) = -partialTransposeFirst Y := by
  ext p q; simp [partialTransposeFirst]

theorem sep_of_two_ker (X : Matrix Idx Idx ℂ) (hX : X.PosSemidef)
    (hT : (partialTransposeFirst X).PosSemidef) (h : 1 < Module.finrank ℂ (kerS X)) :
    IsSeparablePositive X := by
  obtain ⟨a, b, ha, hb, hm⟩ := exists_prod_mem_of_finrank (kerS X) h
  exact sep_of_kernel_prod X hX hT a b ha hb (mem_kerS.mp hm)

theorem mu_le (X : Matrix Idx Idx ℂ) : mu X ≤ 8 := by
  unfold mu
  have := finrank_kerS_le X
  have := finrank_kerS_le (partialTransposeFirst X)
  omega

theorem ppt_sep : ∀ n : ℕ, ∀ X : Matrix Idx Idx ℂ, X.PosSemidef → (partialTransposeFirst X).PosSemidef →
    8 - mu X = n → IsSeparablePositive X := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X hX hT hn
  by_cases h1 : 1 < Module.finrank ℂ (kerS X)
  · exact sep_of_two_ker X hX hT h1
  by_cases h2 : 1 < Module.finrank ℂ (kerS (partialTransposeFirst X))
  · have hT' : (partialTransposeFirst (partialTransposeFirst X)).PosSemidef := by
      rw [pt_pt]; exact hX
    have := sep_pt (sep_of_two_ker _ hT hT' h2)
    rwa [pt_pt] at this
  push Not at h1 h2
  obtain ⟨k, hk, hkx⟩ := ker_cases (kerS X) h1
  obtain ⟨k', hk', hkx'⟩ := ker_cases (kerS (partialTransposeFirst X)) h2
  obtain ⟨Y, hY0, hYH, hYtr, hYk, hYk'⟩ := exists_Y k k' hk hk'
  have hkX : ∀ ξ, X *ᵥ ξ = 0 → Y *ᵥ ξ = 0 := by
    intro ξ hξ
    obtain ⟨c, rfl⟩ := hkx ξ (mem_kerS.mpr hξ)
    rw [Matrix.mulVec_smul, hYk, smul_zero]
  have hkT : ∀ ξ, partialTransposeFirst X *ᵥ ξ = 0 → partialTransposeFirst Y *ᵥ ξ = 0 := by
    intro ξ hξ
    obtain ⟨c, rfl⟩ := hkx' ξ (mem_kerS.mpr hξ)
    rw [Matrix.mulVec_smul, hYk', smul_zero]
  obtain ⟨t₁, ht₁, hP₁, hQ₁, hm₁⟩ := ppt_bdry X Y hX hT hYH hY0 hYtr hkX hkT
  obtain ⟨t₂, ht₂, hP₂, hQ₂, hm₂⟩ := ppt_bdry X (-Y) hX hT hYH.neg (neg_ne_zero.mpr hY0)
    (by simp [hYtr]) (fun ξ hξ => by rw [Matrix.neg_mulVec, hkX ξ hξ, neg_zero])
    (fun ξ hξ => by rw [pt_neg, Matrix.neg_mulVec, hkT ξ hξ, neg_zero])
  have s₁ := ih (8 - mu (X + (t₁ : ℂ) • Y)) (by have := mu_le (X + (t₁ : ℂ) • Y); omega) _ hP₁ hQ₁ rfl
  have s₂ := ih (8 - mu (X + (t₂ : ℂ) • (-Y))) (by have := mu_le (X + (t₂ : ℂ) • (-Y)); omega) _ hP₂ hQ₂ rfl
  have hsum : 0 < t₁ + t₂ := by linarith
  have e : X = ((t₂ / (t₁ + t₂) : ℝ) : ℂ) • (X + (t₁ : ℂ) • Y) +
      ((t₁ / (t₁ + t₂) : ℝ) : ℂ) • (X + (t₂ : ℂ) • (-Y)) := by
    have hne : ((t₁ : ℂ) + (t₂ : ℂ)) ≠ 0 := by exact_mod_cast hsum.ne'
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    push_cast
    field_simp
    ring
  rw [e]
  exact sep_add (sep_smul s₁ (by positivity)) (sep_smul s₂ (by positivity))

theorem ppt_two_qubit' (X : Matrix (Qubit × Fin 2) (Qubit × Fin 2) ℂ)
    (hX : X.PosSemidef) (hT : (partialTransposeFirst X).PosSemidef) : IsSeparablePositive X :=
  ppt_sep _ X hX hT rfl

/-- The genuine two-qubit Peres–Horodecki theorem. -/
theorem ppt_two_qubit (X : Matrix (Qubit × Fin 2) (Qubit × Fin 2) ℂ)
    (hX : X.PosSemidef) (hT : (partialTransposeFirst X).PosSemidef) : IsSeparablePositive X :=
  ppt_two_qubit' X hX hT

end PartB
end GuanQinQDP.Dev.MaxRule
end

section
open QAlgorithms WildeQIT.EntBreaking QAlgorithms.Entanglement
namespace GuanQinQDP.Dev.MaxRule
open GuanQinQDP.Restricted
open scoped Matrix ComplexOrder
/-- S2: Peres–Horodecki for `2 × s`, `s ≤ 2`. -/
theorem MaxRulePartB.peres_horodecki {s : ℕ} (hs : s ≤ 2) (X : Matrix (Qubit × Fin s) (Qubit × Fin s) ℂ)
    (hX : X.PosSemidef) (hT : (partialTransposeFirst X).PosSemidef) : IsSeparablePositive X := by
  interval_cases s
  · refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, ?_, ?_, ?_⟩
    · intro j; exact Fin.elim0 j
    · intro j; exact Fin.elim0 j
    · ext ⟨i, a⟩; exact Fin.elim0 a
  · exact PartB.sep_one X hX
  · exact PartB.ppt_two_qubit X hX hT

alias peres_horodecki := GuanQinQDP.Dev.MaxRule.MaxRulePartB.peres_horodecki

end GuanQinQDP.Dev.MaxRule
end

section
open QAlgorithms WildeQIT.EntBreaking QAlgorithms.Entanglement
namespace GuanQinQDP.Dev.MaxRule
open GuanQinQDP.Restricted
open scoped Matrix ComplexOrder
namespace PartA
theorem pullback_one_sub {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (F : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (hF : ∀ X, (F X).trace = X.trace) (M : Matrix κ κ ℂ) :
    pullback (⇑F) (1 - M) = 1 - pullback (⇑F) M := by
  ext a b
  simp only [pullback, Matrix.of_apply, Matrix.sub_apply, Matrix.sub_mul, Matrix.trace_sub,
    Matrix.one_mul, hF, Matrix.one_apply]
  congr 1
  by_cases h : a = b
  · subst h; simp [Matrix.trace, Matrix.single_apply]
  · rw [if_neg h]
    simp only [Matrix.trace, Matrix.diag, Matrix.single_apply]
    apply Finset.sum_eq_zero
    intro q _
    rw [if_neg (fun hh => h (hh.2.trans hh.1.symm))]

theorem pt_sub' {n d : ℕ} (i : Fin n) (X Y : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) :
    partialTransposeAt i (X - Y) = partialTransposeAt i X - partialTransposeAt i Y := by
  ext x y
  simp [partialTransposeAt]

theorem pt_one' {n d : ℕ} (i : Fin n) :
    partialTransposeAt i (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) = 1 := by
  ext x y
  simp only [partialTransposeAt, Matrix.of_apply, Matrix.one_apply]
  congr 1
  apply propext
  constructor
  · intro h
    funext j
    by_cases hj : j = i
    · subst hj
      have := congrFun h j
      simpa using this.symm
    · have := congrFun h j
      simpa [Function.update_of_ne hj] using this
  · intro h
    subst h
    funext j
    by_cases hj : j = i <;> simp [hj]

theorem pt_one_sub' {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (K : Matrix (I × J) (I × J) ℂ) :
    partialTransposeFirst (1 - K) = 1 - partialTransposeFirst K := by
  ext p q
  simp only [partialTransposeFirst, Matrix.of_apply, Matrix.sub_apply, Matrix.one_apply]
  congr 1
  by_cases h : p = q
  · subst h; simp
  · have : ¬ ((q.1, p.2) = (p.1, q.2)) := by
      intro h'
      apply h
      simp only [Prod.mk.injEq] at h'
      exact Prod.ext h'.1.symm h'.2
    rw [if_neg this, if_neg h]

theorem wsand {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] {s : ℕ} (V : Matrix C (Fin s) ℂ)
    (X : Matrix (I × C) (I × C) ℂ) (p q : I × Fin s) :
    ((Matrix.kronecker (1 : Matrix I I ℂ) V)ᴴ * X * Matrix.kronecker (1 : Matrix I I ℂ) V) p q =
      ∑ c, ∑ c', star (V c p.2) * X (p.1, c) (q.1, c') * V c' q.2 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  simp [Finset.sum_mul, ite_mul, mul_ite, apply_ite star, Finset.sum_ite_eq, Finset.sum_ite_eq']
  exact Finset.sum_comm

theorem wsand_one {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] {s : ℕ}
    (V : Matrix C (Fin s) ℂ) (hV : Vᴴ * V = 1) :
    (Matrix.kronecker (1 : Matrix I I ℂ) V)ᴴ * Matrix.kronecker (1 : Matrix I I ℂ) V = 1 := by
  have e1 : (Matrix.kronecker (1 : Matrix I I ℂ) V)ᴴ = Matrix.kronecker (1 : Matrix I I ℂ) Vᴴ :=
    (Matrix.conjTranspose_kronecker (1 : Matrix I I ℂ) V).trans (by simp)
  have e2 : Matrix.kronecker (1 : Matrix I I ℂ) Vᴴ * Matrix.kronecker (1 : Matrix I I ℂ) V =
      Matrix.kronecker ((1 : Matrix I I ℂ) * 1) (Vᴴ * V) :=
    (Matrix.mul_kronecker_mul (1 : Matrix I I ℂ) 1 Vᴴ V).symm
  rw [e1, e2, hV]
  simp

theorem pt_conj {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] {s : ℕ}
    (V : Matrix C (Fin s) ℂ) (X : Matrix (I × C) (I × C) ℂ) :
    partialTransposeFirst ((Matrix.kronecker (1 : Matrix I I ℂ) V)ᴴ * X *
      Matrix.kronecker (1 : Matrix I I ℂ) V) =
    (Matrix.kronecker (1 : Matrix I I ℂ) V)ᴴ * partialTransposeFirst X *
      Matrix.kronecker (1 : Matrix I I ℂ) V := by
  ext p q
  simp only [partialTransposeFirst, Matrix.of_apply, wsand]

theorem wsand' {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] {s : ℕ} (V : Matrix C (Fin s) ℂ)
    (X : Matrix (I × Fin s) (I × Fin s) ℂ) (p q : I × C) :
    (Matrix.kronecker (1 : Matrix I I ℂ) V * X * (Matrix.kronecker (1 : Matrix I I ℂ) V)ᴴ) p q =
      ∑ k, ∑ k', V p.2 k * X (p.1, k) (q.1, k') * star (V q.2 k') := by
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Finset.sum_mul, ite_mul, mul_ite, apply_ite star,
    Finset.sum_ite_eq]
  exact Finset.sum_comm

theorem applyFirst_conj {I J C : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype C] {s : ℕ} (Φ : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ) (V : Matrix C (Fin s) ℂ)
    (X : Matrix (I × Fin s) (I × Fin s) ℂ) :
    applyFirst (⇑Φ) (Matrix.kronecker (1 : Matrix I I ℂ) V * X *
        (Matrix.kronecker (1 : Matrix I I ℂ) V)ᴴ) =
      Matrix.kronecker (1 : Matrix J J ℂ) V * applyFirst (⇑Φ) X *
        (Matrix.kronecker (1 : Matrix J J ℂ) V)ᴴ := by
  ext p q
  rw [wsand' V (applyFirst (⇑Φ) X) p q]
  have h : (Matrix.of fun i i' : I => (Matrix.kronecker (1 : Matrix I I ℂ) V * X *
        (Matrix.kronecker (1 : Matrix I I ℂ) V)ᴴ) (i, p.2) (i', q.2)) =
      ∑ k, ∑ k', (V p.2 k * star (V q.2 k')) • (Matrix.of fun a b : I => X (a, k) (b, k')) := by
    ext a b
    simp only [wsand', Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
    ring
  simp only [applyFirst, Matrix.of_apply]
  rw [h]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
  ring

noncomputable def A' {n : ℕ} (A : Fin n → QMap) (i : Fin n) : Fin n → QMap :=
  Function.update A i LinearMap.id

noncomputable def Fl {n : ℕ} (A : Fin n → QMap) (i : Fin n) :
    Matrix (Qubit × Cc n i) (Qubit × Cc n i) ℂ →ₗ[ℂ] Mat n :=
  piLin (A' A i) ∘ₗ
    (Matrix.reindexLinearEquiv ℂ ℂ (splitEquiv i).symm (splitEquiv i).symm).toLinearMap

theorem Fl_apply {n : ℕ} (A : Fin n → QMap) (i : Fin n) (X : Matrix (Qubit × Cc n i) (Qubit × Cc n i) ℂ) :
    Fl A i X = piLin (A' A i) (Matrix.reindex (splitEquiv i).symm (splitEquiv i).symm X) := rfl

theorem piLin_split {n : ℕ} (A : Fin n → QMap) (i : Fin n) :
    piLin A = piLin (A' A i) ∘ₗ piLin (Function.update (fun _ => (LinearMap.id : QMap)) i (A i)) := by
  rw [piLin_comp]
  congr 1
  funext j
  by_cases h : j = i
  · subst h; ext X : 1; simp [A']
  · ext X : 1; simp [A', Function.update_of_ne h]

theorem piLin_factor {n : ℕ} (A : Fin n → QMap) (i : Fin n)
    (X : Matrix (Qubit × Cc n i) (Qubit × Cc n i) ℂ) :
    piLin A (Matrix.reindex (splitEquiv i).symm (splitEquiv i).symm X) =
      Fl A i (applyFirst (⇑(A i)) X) := by
  rw [piLin_split A i, LinearMap.comp_apply, piLin_lift, Fl_apply]
  have : splitAt i (Matrix.reindex (splitEquiv i).symm (splitEquiv i).symm X) = X := by
    ext p q
    simp [splitAt]
  rw [this]

theorem Fl_pos {n : ℕ} (A : Fin n → QMap) (hA : ∀ j, IsQuantumChannel (A j)) (i : Fin n)
    (Z : Matrix (Qubit × Cc n i) (Qubit × Cc n i) ℂ) (hZ : Z.PosSemidef) : (Fl A i Z).PosSemidef := by
  have hcp : IsCompletelyPositive (piLin (A' A i)) := by
    apply piLin_cp
    intro j
    by_cases h : j = i
    · subst h; simpa [A'] using (cp_id : IsCompletelyPositive (LinearMap.id : QMap))
    · simpa [A', Function.update_of_ne h] using (hA j).1
  exact cp_pos _ hcp _ (hZ.submatrix _)

theorem Fl_trace {n : ℕ} (A : Fin n → QMap) (hA : ∀ j, IsQuantumChannel (A j)) (i : Fin n)
    (Z : Matrix (Qubit × Cc n i) (Qubit × Cc n i) ℂ) : (Fl A i Z).trace = Z.trace := by
  rw [Fl_apply, piLin_trace]
  · simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp (splitEquiv i) (fun a => Z a a)
  · intro j X
    by_cases h : j = i
    · subst h; simp [A']
    · simpa [A', Function.update_of_ne h] using (hA j).2 X

theorem pb_Fl {n : ℕ} (A : Fin n → QMap) (i : Fin n) (M : Mat n) (a1 b1 : Qubit)
    (a2 b2 : Cc n i) :
    pullback (⇑(Fl A i)) M (a1, a2) (b1, b2) =
      ∑ u : Cc n i, ∑ u' : Cc n i,
        M ((splitEquiv i).symm (a1, u)) ((splitEquiv i).symm (b1, u')) *
          ∏ j : {j : Fin n // j ≠ i}, A j.1 (Matrix.single (b2 j) (a2 j) 1) (u' j) (u j) := by
  simp only [pullback, Matrix.of_apply]
  have hs : Fl A i (Matrix.single (b1, b2) (a1, a2) 1) =
      piLin (A' A i) (Matrix.single ((splitEquiv i).symm (b1, b2)) ((splitEquiv i).symm (a1, a2)) 1) := by
    rw [Fl_apply]
    congr 1
    ext x y
    simp [Matrix.single_apply, Equiv.symm_apply_eq]
  rw [hs]
  have hP : ∀ y y' : Fin n → Qubit,
      piLin (A' A i) (Matrix.single ((splitEquiv i).symm (b1, b2)) ((splitEquiv i).symm (a1, a2)) 1)
        y' y = (if b1 = y' i ∧ a1 = y i then 1 else 0) *
          ∏ j : {j : Fin n // j ≠ i}, A j.1 (Matrix.single (b2 j) (a2 j) 1) (y' j) (y j) := by
    intro y y'
    rw [piLin_single, Fintype.prod_eq_mul_prod_subtype_ne _ i]
    congr 1
    · simp [A', Function.update_self, symm_i, Matrix.single_apply]
    · refine Finset.prod_congr rfl fun j _ => ?_
      simp [A', Function.update_of_ne j.2, symm_ne]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hP]
  simp only [sum_split i, symm_i, symm_ne]
  rw [Finset.sum_eq_single a1]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single b1]
    · refine Finset.sum_congr rfl fun u' _ => ?_
      rw [if_pos ⟨rfl, rfl⟩, one_mul]
    · intro c' _ hc'
      apply Finset.sum_eq_zero
      intro u' _
      rw [if_neg (fun h => hc' h.1.symm), zero_mul, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro c _ hc
    apply Finset.sum_eq_zero
    intro u _
    apply Finset.sum_eq_zero
    intro c' _
    apply Finset.sum_eq_zero
    intro u' _
    rw [if_neg (fun h => hc h.2.symm), zero_mul, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem pt_pb {n : ℕ} (A : Fin n → QMap) (i : Fin n) (M N : Mat n)
    (hMN : ∀ c u c' u', N ((splitEquiv i).symm (c, u)) ((splitEquiv i).symm (c', u')) =
      M ((splitEquiv i).symm (c', u)) ((splitEquiv i).symm (c, u'))) :
    partialTransposeFirst (pullback (⇑(Fl A i)) M) = pullback (⇑(Fl A i)) N := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  simp only [partialTransposeFirst, Matrix.of_apply]
  rw [pb_Fl, pb_Fl]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
  rw [hMN]

theorem update_symm {n : ℕ} (i : Fin n) (c u d) :
    Function.update ((splitEquiv i).symm (c, u)) i d = (splitEquiv i).symm (d, u) := by
  funext j
  by_cases h : j = i
  · subst h; simp [symm_i]
  · rw [Function.update_of_ne h]
    have h1 := symm_ne i c u ⟨j, h⟩
    have h2 := symm_ne i d u ⟨j, h⟩
    simp only at h1 h2
    rw [h1, h2]

theorem pt_mn {n : ℕ} (i : Fin n) (M : Mat n) :
    ∀ c u c' u', partialTransposeAt i M ((splitEquiv i).symm (c, u)) ((splitEquiv i).symm (c', u')) =
      M ((splitEquiv i).symm (c', u)) ((splitEquiv i).symm (c, u')) := by
  intro c u c' u'
  simp only [partialTransposeAt, Matrix.of_apply, symm_i, update_symm]

end PartA
end GuanQinQDP.Dev.MaxRule
end

section
open QAlgorithms WildeQIT.EntBreaking QAlgorithms.Entanglement
namespace GuanQinQDP.Dev.MaxRule
open GuanQinQDP.Restricted
open scoped Matrix ComplexOrder
theorem MaxRulePartA.kernel_lemma (n : ℕ) (A : Fin n → (Matrix Qubit Qubit ℂ →ₗ[ℂ] Matrix Qubit Qubit ℂ))
    (hA : ∀ j, IsQuantumChannel (A j))
    (L : Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ →ₗ[ℂ] Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ)
    (hL : ⇑L = tensorChannel A) (i : Fin n) (M : Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ)
    (hM : M ∈ pptEventsAt i) (s : ℕ) (V : Matrix (Cc n i) (Fin s) ℂ) (hV : Vᴴ * V = 1)
    (L' : Matrix (Qubit × Cc n i) (Qubit × Cc n i) ℂ →ₗ[ℂ] Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ)
    (hL' : ∀ X, L' X = L (Matrix.reindex (splitEquiv i).symm (splitEquiv i).symm X)) :
    ∃ K : Matrix (Qubit × Fin s) (Qubit × Fin s) ℂ, IsEffect K ∧ IsEffect (partialTransposeFirst K) ∧
      ∀ X, (compress L' M V * X).trace = (K * applyFirst (A i) X).trace := by
  have hLX : ∀ X, L' X = PartA.Fl A i (applyFirst (⇑(A i)) X) := by
    intro X
    rw [hL', hL]
    exact PartA.piLin_factor A i X
  have hK'psd : (pullback (⇑(PartA.Fl A i)) M).PosSemidef :=
    PartA.pullback_psd _ (PartA.Fl_pos A hA i) M hM.1.1
  have hK'1 : (1 - pullback (⇑(PartA.Fl A i)) M).PosSemidef := by
    rw [← PartA.pullback_one_sub _ (PartA.Fl_trace A hA i) M]
    exact PartA.pullback_psd _ (PartA.Fl_pos A hA i) _ hM.1.2
  have hPT : (partialTransposeFirst (pullback (⇑(PartA.Fl A i)) M)).PosSemidef := by
    rw [PartA.pt_pb A i M (partialTransposeAt i M) (PartA.pt_mn i M)]
    exact PartA.pullback_psd _ (PartA.Fl_pos A hA i) _ hM.2.1
  have hPT1 : (partialTransposeFirst (1 - pullback (⇑(PartA.Fl A i)) M)).PosSemidef := by
    rw [← PartA.pullback_one_sub _ (PartA.Fl_trace A hA i) M,
      PartA.pt_pb A i (1 - M) (partialTransposeAt i (1 - M)) (PartA.pt_mn i (1 - M))]
    refine PartA.pullback_psd _ (PartA.Fl_pos A hA i) _ ?_
    rw [PartA.pt_sub', PartA.pt_one']
    exact hM.2.2
  have hW := PartA.wsand_one (I := Qubit) V hV
  have hsub : 1 - (Matrix.kronecker (1 : Matrix Qubit Qubit ℂ) V)ᴴ *
      pullback (⇑(PartA.Fl A i)) M * Matrix.kronecker (1 : Matrix Qubit Qubit ℂ) V =
      (Matrix.kronecker (1 : Matrix Qubit Qubit ℂ) V)ᴴ *
      (1 - pullback (⇑(PartA.Fl A i)) M) * Matrix.kronecker (1 : Matrix Qubit Qubit ℂ) V := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hW]
  refine ⟨(Matrix.kronecker (1 : Matrix Qubit Qubit ℂ) V)ᴴ * pullback (⇑(PartA.Fl A i)) M *
    Matrix.kronecker (1 : Matrix Qubit Qubit ℂ) V, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · exact hK'psd.conjTranspose_mul_mul_same _
  · rw [hsub]; exact hK'1.conjTranspose_mul_mul_same _
  · rw [PartA.pt_conj]; exact hPT.conjTranspose_mul_mul_same _
  · rw [← PartA.pt_one_sub', hsub, PartA.pt_conj]
    exact hPT1.conjTranspose_mul_mul_same _
  · intro X
    set W := Matrix.kronecker (1 : Matrix Qubit Qubit ℂ) V with hWdef
    set Bp := pullback (⇑(PartA.Fl A i)) M with hBp
    have h1 : (compress (⇑L') M V * X).trace = (pullback (⇑L') M * (W * X * Wᴴ)).trace := by
      unfold compress
      rw [← hWdef]
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm Wᴴ]
      simp only [Matrix.mul_assoc]
    have h2 : (pullback (⇑L') M * (W * X * Wᴴ)).trace = (M * L' (W * X * Wᴴ)).trace :=
      PartA.pullback_trace L' M _
    have h3 : L' (W * X * Wᴴ) = PartA.Fl A i (W * applyFirst (⇑(A i)) X * Wᴴ) := by
      rw [hLX, PartA.applyFirst_conj]
    have h4 : (M * PartA.Fl A i (W * applyFirst (⇑(A i)) X * Wᴴ)).trace =
        (Bp * (W * applyFirst (⇑(A i)) X * Wᴴ)).trace :=
      (PartA.pullback_trace (PartA.Fl A i) M _).symm
    rw [h1, h2, h3, h4]
    have e : Wᴴ * Bp * W * applyFirst (⇑(A i)) X = Wᴴ * (Bp * W * applyFirst (⇑(A i)) X) := by
      simp only [Matrix.mul_assoc]
    rw [e, Matrix.trace_mul_comm Wᴴ]
    simp only [Matrix.mul_assoc]

alias kernel_lemma := GuanQinQDP.Dev.MaxRule.MaxRulePartA.kernel_lemma

/-- The event `P ⊗ I` at register `i`. -/
def liftEff {n : ℕ} (i : Fin n) (P : Matrix Qubit Qubit ℂ) :
    Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ :=
  Matrix.of fun y y' => P (y i) (y' i) * (open Classical in if ∀ j, j ≠ i → y j = y' j then 1 else 0)

end GuanQinQDP.Dev.MaxRule
end

section
open QAlgorithms WildeQIT.EntBreaking QAlgorithms.Entanglement
namespace GuanQinQDP.Dev.MaxRule
open GuanQinQDP.Restricted
open scoped Matrix ComplexOrder
namespace PartC
variable {n : ℕ} {d : Fin n → ℕ} (j : Fin n) {d' : ℕ}
theorem lift_apply (K : Matrix (Fin d') (Fin (d j)) ℂ) (u : (k : Fin n) → Fin (Function.update d j d' k))
    (x : (k : Fin n) → Fin (d k)) :
    liftLocal j K u x =
      if ∀ k, k ≠ j → ((u k : ℕ) = (x k : ℕ)) then K (Fin.cast (Function.update_self j d' d) (u j)) (x j)
      else 0 := by
  classical
  simp only [liftLocal, Matrix.of_apply]

/-- Embed `c : Fin d'` and the off-`j` part of `x` into the enlarged space. -/
def sub (x : (k : Fin n) → Fin (d k)) (c : Fin d') : (k : Fin n) → Fin (Function.update d j d' k) :=
  fun k => if h : k = j then ⟨c, by subst h; rw [Function.update_self]; exact c.2⟩
    else ⟨(x k : ℕ), by rw [Function.update_of_ne h]; exact (x k).2⟩

theorem sub_inj (x : (k : Fin n) → Fin (d k)) : Function.Injective (sub (j := j) (d' := d') x) := by
  intro c c' h
  have := congrFun h j
  simp only [sub, dif_pos rfl] at this
  exact Fin.ext (by simpa using congrArg Fin.val this)

theorem sum_sub (F : ((k : Fin n) → Fin (Function.update d j d' k)) → ℂ)
    (x : (k : Fin n) → Fin (d k))
    (hF : ∀ u, ¬ (∀ k, k ≠ j → ((u k : ℕ) = (x k : ℕ))) → F u = 0) :
    ∑ u, F u = ∑ c : Fin d', F (sub j x c) := by
  symm
  refine Finset.sum_of_injOn (sub j x) (fun a _ b _ h => sub_inj j x h) (fun _ _ => Finset.mem_univ _)
    ?_ (fun _ _ => rfl)
  intro u _ hu
  apply hF
  intro hc
  apply hu
  refine ⟨Fin.cast (Function.update_self j d' d) (u j), Finset.mem_coe.2 (Finset.mem_univ _), ?_⟩
  funext k
  by_cases hk : k = j
  · subst hk
    apply Fin.ext
    simp [sub]
  · apply Fin.ext
    simp [sub, hk, hc k hk]

theorem lift_sub_left (K : Matrix (Fin d') (Fin (d j)) ℂ) (x : (k : Fin n) → Fin (d k)) (c : Fin d') :
    liftLocal j K (sub j x c) x = K c (x j) := by
  rw [lift_apply, if_pos]
  · congr 1
    apply Fin.ext
    simp [sub]
  · intro k hk
    simp [sub, hk]

theorem lift_sub_right (K : Matrix (Fin d') (Fin (d j)) ℂ) (x y : (k : Fin n) → Fin (d k)) (c : Fin d') :
    liftLocal j K (sub j x c) y =
      if ∀ k, k ≠ j → ((x k : ℕ) = (y k : ℕ)) then K c (y j) else 0 := by
  rw [lift_apply]
  have e : (Fin.cast (Function.update_self j d' d) (sub j x c j)) = c := by
    apply Fin.ext
    simp [sub]
  have e2 : (∀ k, k ≠ j → (((sub j x c k : Fin _) : ℕ) = (y k : ℕ))) ↔
      (∀ k, k ≠ j → ((x k : ℕ) = (y k : ℕ))) := by
    refine forall_congr' fun k => forall_congr' fun hk => ?_
    simp [sub, hk]
  rw [e]
  simp only [e2]

theorem lift_gram (K : Matrix (Fin d') (Fin (d j)) ℂ) (x y : (k : Fin n) → Fin (d k)) :
    ((liftLocal j K)ᴴ * liftLocal j K) x y =
      if ∀ k, k ≠ j → ((x k : ℕ) = (y k : ℕ)) then (Kᴴ * K) (x j) (y j) else 0 := by
  classical
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [sum_sub j (fun u => star (liftLocal j K u x) * liftLocal j K u y) x]
  · simp only [lift_sub_left, lift_sub_right]
    by_cases h : ∀ k, k ≠ j → ((x k : ℕ) = (y k : ℕ))
    · simp [h]
    · simp [h]
  · intro u hu
    rw [lift_apply, if_neg hu]
    simp

theorem lift_gram_sum {m : ℕ} (K : Fin m → Matrix (Fin d') (Fin (d j)) ℂ)
    (hK : ∑ a, (K a)ᴴ * K a = 1) :
    ∑ a, (liftLocal j (K a))ᴴ * liftLocal j (K a) = 1 := by
  classical
  ext x y
  rw [Matrix.sum_apply]
  simp only [lift_gram]
  by_cases h : ∀ k, k ≠ j → ((x k : ℕ) = (y k : ℕ))
  · simp only [if_pos h]
    rw [← Matrix.sum_apply, hK]
    simp only [Matrix.one_apply]
    by_cases hj : x j = y j
    · rw [if_pos hj, if_pos]
      funext k
      by_cases hk : k = j
      · subst hk; exact hj
      · exact Fin.ext (h k hk)
    · rw [if_neg hj, if_neg]
      intro hxy
      exact hj (by rw [hxy])
  · simp only [if_neg h, Finset.sum_const_zero]
    rw [Matrix.one_apply, if_neg]
    intro hxy
    apply h
    intro k _
    rw [hxy]

end PartC
end GuanQinQDP.Dev.MaxRule
end

section
open QAlgorithms WildeQIT.EntBreaking QAlgorithms.Entanglement
namespace GuanQinQDP.Dev.MaxRule
open GuanQinQDP.Restricted
open scoped Matrix ComplexOrder
namespace PartC
/-- Partial transpose at site `i` for a dimension vector `d`. -/
def ptd {n : ℕ} {d : Fin n → ℕ} (i : Fin n) (M : Matrix ((k : Fin n) → Fin (d k)) ((k : Fin n) → Fin (d k)) ℂ) :
    Matrix ((k : Fin n) → Fin (d k)) ((k : Fin n) → Fin (d k)) ℂ :=
  Matrix.of fun x y => M (Function.update x i (y i)) (Function.update y i (x i))

end PartC
end GuanQinQDP.Dev.MaxRule
end

section
open QAlgorithms WildeQIT.EntBreaking QAlgorithms.Entanglement
namespace GuanQinQDP.Dev.MaxRule
open GuanQinQDP.Restricted
open scoped Matrix ComplexOrder
namespace PartC
variable {n : ℕ} {d : Fin n → ℕ}
theorem ptd_sum {ι : Type*} (i : Fin n) (s : Finset ι)
    (X : ι → Matrix ((k : Fin n) → Fin (d k)) ((k : Fin n) → Fin (d k)) ℂ) :
    ptd i (∑ k ∈ s, X k) = ∑ k ∈ s, ptd i (X k) := by
  ext x y
  simp [ptd, Matrix.sum_apply]

theorem ptd_zero (i : Fin n) :
    ptd i (0 : Matrix ((k : Fin n) → Fin (d k)) ((k : Fin n) → Fin (d k)) ℂ) = 0 := by
  ext x y
  simp [ptd]

theorem ptd_one (i : Fin n) :
    ptd i (1 : Matrix ((k : Fin n) → Fin (d k)) ((k : Fin n) → Fin (d k)) ℂ) = 1 := by
  classical
  ext x y
  simp only [ptd, Matrix.of_apply, Matrix.one_apply]
  congr 1
  apply propext
  constructor
  · intro h
    funext j
    by_cases hj : j = i
    · subst hj
      have := congrFun h j
      simpa using this.symm
    · have := congrFun h j
      simpa [Function.update_of_ne hj] using this
  · intro h
    subst h
    funext j
    by_cases hj : j = i <;> simp [hj]

end PartC
end GuanQinQDP.Dev.MaxRule
end

section
open QAlgorithms WildeQIT.EntBreaking QAlgorithms.Entanglement
namespace GuanQinQDP.Dev.MaxRule
open GuanQinQDP.Restricted
open scoped Matrix ComplexOrder
namespace PartC
variable {n : ℕ} {d : Fin n → ℕ} (j : Fin n) {d' : ℕ}
abbrev U (d : Fin n → ℕ) (j : Fin n) (d' : ℕ) : Type := (k : Fin n) → Fin (Function.update d j d' k)

/-- The involution `(u, v) ↦ (u[i := v i], v[i := u i])`. -/
def swapE {m : Fin n → ℕ} (i : Fin n) :
    (((k : Fin n) → Fin (m k)) × ((k : Fin n) → Fin (m k))) ≃
      (((k : Fin n) → Fin (m k)) × ((k : Fin n) → Fin (m k))) where
  toFun p := (Function.update p.1 i (p.2 i), Function.update p.2 i (p.1 i))
  invFun p := (Function.update p.1 i (p.2 i), Function.update p.2 i (p.1 i))
  left_inv p := by simp
  right_inv p := by simp

theorem cong_apply {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (L : Matrix A B ℂ) (E : Matrix A A ℂ) (x y : B) :
    (Lᴴ * E * L) x y = ∑ p : A × A, star (L p.1 x) * E p.1 p.2 * L p.2 y := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- `L` for `i ≠ j` with the `i`-th coordinate condition removed. -/
def Wd (K : Matrix (Fin d') (Fin (d j)) ℂ) (i : Fin n) (u : U d j d') (x : (k : Fin n) → Fin (d k)) : ℂ :=
  open Classical in
  if ∀ k, k ≠ j → k ≠ i → ((u k : ℕ) = (x k : ℕ)) then
    K (Fin.cast (Function.update_self j d' d) (u j)) (x j) else 0

theorem lift_ne (K : Matrix (Fin d') (Fin (d j)) ℂ) (i : Fin n) (hij : i ≠ j) (u : U d j d')
    (x : (k : Fin n) → Fin (d k)) :
    liftLocal j K u x = if (u i : ℕ) = (x i : ℕ) then Wd j K i u x else 0 := by
  classical
  rw [lift_apply]
  unfold Wd
  by_cases h1 : (u i : ℕ) = (x i : ℕ)
  · rw [if_pos h1]
    have : (∀ k, k ≠ j → ((u k : ℕ) = (x k : ℕ))) ↔ (∀ k, k ≠ j → k ≠ i → ((u k : ℕ) = (x k : ℕ))) := by
      constructor
      · intro h k hk _; exact h k hk
      · intro h k hk
        by_cases hki : k = i
        · subst hki; exact h1
        · exact h k hk hki
    simp only [this]
  · rw [if_neg h1]
    rw [if_neg]
    intro h
    exact h1 (h i hij)

theorem Wd_upd (K : Matrix (Fin d') (Fin (d j)) ℂ) (i : Fin n) (hij : i ≠ j) (u : U d j d')
    (x : (k : Fin n) → Fin (d k)) (a : Fin (Function.update d j d' i)) (b : Fin (d i)) :
    Wd j K i (Function.update u i a) (Function.update x i b) = Wd j K i u x := by
  classical
  unfold Wd
  have e1 : ∀ k, k ≠ i → ((Function.update u i a k : Fin _) : ℕ) = (u k : ℕ) := by
    intro k hk; rw [Function.update_of_ne hk]
  have e2 : ∀ k, k ≠ i → ((Function.update x i b k : Fin _) : ℕ) = (x k : ℕ) := by
    intro k hk; rw [Function.update_of_ne hk]
  have hji : j ≠ i := fun h => hij h.symm
  have : (∀ k, k ≠ j → k ≠ i → (((Function.update u i a k : Fin _) : ℕ) = ((Function.update x i b k : Fin _) : ℕ))) ↔
      (∀ k, k ≠ j → k ≠ i → ((u k : ℕ) = (x k : ℕ))) := by
    refine forall_congr' fun k => forall_congr' fun _ => forall_congr' fun hk => ?_
    rw [e1 k hk, e2 k hk]
  simp only [this, Function.update_of_ne hji]

theorem ptd_cong_ne (K : Matrix (Fin d') (Fin (d j)) ℂ) (i : Fin n) (hij : i ≠ j)
    (E : Matrix (U d j d') (U d j d') ℂ) :
    ptd i ((liftLocal j K)ᴴ * E * liftLocal j K) =
      (liftLocal j K)ᴴ * ptd i E * liftLocal j K := by
  classical
  ext x y
  simp only [ptd, Matrix.of_apply]
  rw [cong_apply, cong_apply]
  rw [← Equiv.sum_comp (swapE i)]
  refine Finset.sum_congr rfl fun p _ => ?_
  have key : star (liftLocal j K (swapE i p).1 (Function.update x i (y i))) *
      liftLocal j K (swapE i p).2 (Function.update y i (x i)) =
      star (liftLocal j K p.1 x) * liftLocal j K p.2 y := by
    simp only [swapE, Equiv.coe_fn_mk]
    rw [lift_ne j K i hij, lift_ne j K i hij, lift_ne j K i hij, lift_ne j K i hij]
    simp only [Function.update_self, Wd_upd j K i hij]
    by_cases c1 : (p.1 i : ℕ) = (x i : ℕ) <;> by_cases c2 : (p.2 i : ℕ) = (y i : ℕ) <;>
      simp [c1, c2]
  show _ = star (liftLocal j K p.1 x) * E (swapE i p).1 (swapE i p).2 * liftLocal j K p.2 y
  linear_combination (E (swapE i p).1 (swapE i p).2) * key

theorem ptd_cong_eq (K : Matrix (Fin d') (Fin (d j)) ℂ)
    (E : Matrix (U d j d') (U d j d') ℂ) :
    ptd j ((liftLocal j K)ᴴ * E * liftLocal j K) =
      (liftLocal j (K.map star))ᴴ * ptd j E * liftLocal j (K.map star) := by
  classical
  ext x y
  simp only [ptd, Matrix.of_apply]
  rw [cong_apply, cong_apply]
  rw [← Equiv.sum_comp (swapE j)]
  refine Finset.sum_congr rfl fun p _ => ?_
  have key : star (liftLocal j K (swapE j p).1 (Function.update x j (y j))) *
      liftLocal j K (swapE j p).2 (Function.update y j (x j)) =
      star (liftLocal j (K.map star) p.1 x) * liftLocal j (K.map star) p.2 y := by
    simp only [swapE, Equiv.coe_fn_mk]
    rw [lift_apply, lift_apply, lift_apply, lift_apply]
    have e1 : (∀ k, k ≠ j → (((Function.update p.1 j (p.2 j) k : Fin _) : ℕ) =
        ((Function.update x j (y j) k : Fin _) : ℕ))) ↔ (∀ k, k ≠ j → ((p.1 k : ℕ) = (x k : ℕ))) := by
      refine forall_congr' fun k => forall_congr' fun hk => ?_
      simp only [Function.update_of_ne hk]
    have e2 : (∀ k, k ≠ j → (((Function.update p.2 j (p.1 j) k : Fin _) : ℕ) =
        ((Function.update y j (x j) k : Fin _) : ℕ))) ↔ (∀ k, k ≠ j → ((p.2 k : ℕ) = (y k : ℕ))) := by
      refine forall_congr' fun k => forall_congr' fun hk => ?_
      simp only [Function.update_of_ne hk]
    simp only [e1, e2, Function.update_self]
    split_ifs <;> simp [mul_comm]
  show _ = star (liftLocal j (K.map star) p.1 x) * E (swapE j p).1 (swapE j p).2 *
    liftLocal j (K.map star) p.2 y
  linear_combination (E (swapE j p).1 (swapE j p).2) * key

end PartC
end GuanQinQDP.Dev.MaxRule
end

section
open QAlgorithms WildeQIT.EntBreaking QAlgorithms.Entanglement
namespace GuanQinQDP.Dev.MaxRule
open GuanQinQDP.Restricted
open scoped Matrix ComplexOrder
namespace PartC
theorem spec {n : Type} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) (hH : H.IsHermitian) :
    ∃ U : Matrix n n ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      H = U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
  refine ⟨(hH.eigenvectorUnitary : Matrix n n ℂ), ?_, ?_, ?_⟩
  · exact Unitary.coe_star_mul_self hH.eigenvectorUnitary
  · exact Unitary.coe_mul_star_self hH.eigenvectorUnitary
  · have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    rw [Matrix.star_eq_conjTranspose] at this
    exact this

theorem factor {n : Type} [Fintype n] [DecidableEq n] (σ : Matrix n n ℂ) (h : σ.PosSemidef) :
    ∃ B : Matrix n n ℂ, σ = Bᴴ * B := by
  obtain ⟨U, hU1, hU2, hs⟩ := spec σ h.isHermitian
  set D : Matrix n n ℂ := Matrix.diagonal (fun i => ((Real.sqrt (h.isHermitian.eigenvalues i) : ℝ) : ℂ)) with hDdef
  have hD : Dᴴ * D = Matrix.diagonal (fun i => ((h.isHermitian.eigenvalues i : ℝ) : ℂ)) := by
    rw [hDdef, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i : 1
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (h.eigenvalues_nonneg i)]
  refine ⟨D * Uᴴ, ?_⟩
  calc σ = U * (Dᴴ * D) * Uᴴ := by rw [hD, ← hs]
    _ = (D * Uᴴ)ᴴ * (D * Uᴴ) := by simp [Matrix.mul_assoc]

theorem cong_effect {A B ι : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Fintype ι] (C : ι → Matrix A B ℂ) (hC : ∑ a, (C a)ᴴ * C a = 1) (E : ι → Matrix A A ℂ)
    (hE : ∀ a, IsEffect (E a)) : IsEffect (∑ a, (C a)ᴴ * E a * C a) := by
  refine ⟨Matrix.posSemidef_sum _ fun a _ => (hE a).1.conjTranspose_mul_mul_same _, ?_⟩
  have : (1 : Matrix B B ℂ) - ∑ a, (C a)ᴴ * E a * C a = ∑ a, (C a)ᴴ * (1 - E a) * C a := by
    conv_lhs => rw [← hC]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
  rw [this]
  exact Matrix.posSemidef_sum _ fun a _ => (hE a).2.conjTranspose_mul_mul_same _

theorem zero_eff {ι : Type} [Fintype ι] [DecidableEq ι] : IsEffect (0 : Matrix ι ι ℂ) :=
  ⟨Matrix.PosSemidef.zero, by simpa using Matrix.PosSemidef.one⟩

theorem one_eff {ι : Type} [Fintype ι] [DecidableEq ι] : IsEffect (1 : Matrix ι ι ℂ) :=
  ⟨Matrix.PosSemidef.one, by simpa using Matrix.PosSemidef.zero⟩

theorem conj_kraus {n : ℕ} {d : Fin n → ℕ} {j : Fin n} {d' m : ℕ}
    (K : Fin m → Matrix (Fin d') (Fin (d j)) ℂ) (hK : ∑ a, (K a)ᴴ * K a = 1) :
    ∑ a, ((K a).map star)ᴴ * (K a).map star = 1 := by
  ext x y
  have h := congrArg star (congrFun (congrFun hK x) y)
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, star_mul',
    star_star] at h
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
    star_star]
  rw [Matrix.one_apply] at h ⊢
  simpa [mul_comm, apply_ite (star : ℂ → ℂ)] using h

theorem inv {n : ℕ} (d : Fin n → ℕ)
    (E : Matrix ((k : Fin n) → Fin (d k)) ((k : Fin n) → Fin (d k)) ℂ) (h : IsLOCCEventFin d E) :
    IsEffect E ∧ ∀ i, IsEffect (ptd i E) := by
  induction h with
  | reject d => exact ⟨zero_eff, fun i => by rw [ptd_zero]; exact zero_eff⟩
  | accept d => exact ⟨one_eff, fun i => by rw [ptd_one]; exact one_eff⟩
  | round d j d' m K hK E hE ih =>
    refine ⟨cong_effect (fun a => liftLocal j (K a)) (lift_gram_sum j K hK) _ (fun a => (ih a).1),
      fun i => ?_⟩
    rw [ptd_sum]
    by_cases hij : i = j
    · rw [hij]
      rw [Finset.sum_congr rfl (fun a _ => ptd_cong_eq j (K a) (E a))]
      exact cong_effect (fun a => liftLocal j ((K a).map star)) (lift_gram_sum j _ (conj_kraus K hK))
        _ (fun a => (ih a).2 j)
    · rw [Finset.sum_congr rfl (fun a _ => ptd_cong_ne j (K a) i hij (E a))]
      exact cong_effect (fun a => liftLocal j (K a)) (lift_gram_sum j K hK) _ (fun a => (ih a).2 i)

theorem isClosed_psd {n : Type} [Fintype n] [DecidableEq n] :
    IsClosed {ρ : Matrix n n ℂ | ρ.PosSemidef} := by
  have : {ρ : Matrix n n ℂ | ρ.PosSemidef} =
      {ρ : Matrix n n ℂ | ρᴴ = ρ} ∩ ⋂ x : n → ℂ, {ρ : Matrix n n ℂ | 0 ≤ star x ⬝ᵥ (ρ *ᵥ x)} := by
    ext ρ
    simp [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian]
  rw [this]
  refine IsClosed.inter (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  exact isClosed_iInter fun x => isClosed_le continuous_const (by fun_prop)

theorem isClosed_eff {ι : Type} [Fintype ι] [DecidableEq ι] :
    IsClosed {M : Matrix ι ι ℂ | IsEffect M} := by
  refine IsClosed.inter isClosed_psd (isClosed_psd.preimage (by fun_prop))

theorem isClosed_ppt (n : ℕ) : IsClosed (pptEvents n 2) := by
  have hP : ∀ i : Fin n, IsClosed {M : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ |
      IsEffect (partialTransposeAt i M)} := by
    intro i
    refine isClosed_eff.preimage ?_
    unfold partialTransposeAt
    fun_prop
  have : pptEvents n 2 = {M : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ | IsEffect M} ∩
      ⋂ i : Fin n, {M | IsEffect (partialTransposeAt i M)} := by
    ext M
    simp [pptEvents]
  rw [this]
  exact IsClosed.inter isClosed_eff (isClosed_iInter hP)

end PartC
end GuanQinQDP.Dev.MaxRule
end

section
open QAlgorithms WildeQIT.EntBreaking QAlgorithms.Entanglement
namespace GuanQinQDP.Dev.MaxRule
open GuanQinQDP.Restricted
open scoped Matrix ComplexOrder
/-- LOCC events are PPT (finite-round induction, then closure). -/
theorem MaxRulePartC.locc_sub_ppt (n : ℕ) : loccEvents n 2 ⊆ pptEvents n 2 := by
  apply closure_minimal _ (PartC.isClosed_ppt n)
  intro M hM
  have := PartC.inv (fun _ : Fin n => 2) M hM
  exact ⟨this.1, fun i => this.2 i⟩

alias locc_sub_ppt := GuanQinQDP.Dev.MaxRule.MaxRulePartC.locc_sub_ppt

/-- `P ⊗ I` is an LOCC event (one local instrument round). -/
theorem MaxRulePartC.liftEff_locc (n : ℕ) (i : Fin n) (P : Matrix Qubit Qubit ℂ) (hP : IsEffect P) :
    liftEff i P ∈ loccEvents n 2 := by
  classical
  apply subset_closure
  obtain ⟨B0, h0⟩ := PartC.factor P hP.1
  obtain ⟨B1, h1⟩ := PartC.factor (1 - P) hP.2
  let K : Fin 2 → Matrix (Fin 2) (Fin ((fun _ : Fin n => 2) i)) ℂ := ![B0, B1]
  have hK : ∑ a, (K a)ᴴ * K a = 1 := by
    rw [Fin.sum_univ_two]
    show B0ᴴ * B0 + B1ᴴ * B1 = 1
    rw [← h0, ← h1]
    abel
  have hr := IsLOCCEventFin.round (n := n) (fun _ => 2) i 2 2 K hK
    (fun a => if a = 0 then 1 else 0)
    (fun a => by
      by_cases ha : a = 0
      · simp only [ha, if_true]; exact IsLOCCEventFin.accept _
      · simp only [ha, if_false]; exact IsLOCCEventFin.reject _)
  have e : ∑ a : Fin 2, (liftLocal (d := fun _ : Fin n => 2) i (K a))ᴴ *
      (if a = 0 then (1 : Matrix ((k : Fin n) → Fin (Function.update (fun _ : Fin n => 2) i 2 k))
        ((k : Fin n) → Fin (Function.update (fun _ : Fin n => 2) i 2 k)) ℂ) else 0) *
      liftLocal (d := fun _ : Fin n => 2) i (K a) = liftEff i P := by
    rw [Fin.sum_univ_two]
    simp only [if_true, one_ne_zero, if_false, Matrix.mul_one, Matrix.mul_zero,
      Matrix.zero_mul, add_zero]
    ext x y
    rw [PartC.lift_gram]
    simp only [liftEff, Matrix.of_apply]
    have hK0 : (K 0)ᴴ * K 0 = P := by
      show B0ᴴ * B0 = P
      exact h0.symm
    rw [hK0]
    have hiff : (∀ k : Fin n, k ≠ i → ((x k : ℕ) = (y k : ℕ))) ↔ (∀ j : Fin n, j ≠ i → x j = y j) :=
      forall_congr' fun k => forall_congr' fun _ => Fin.val_inj
    by_cases hc : ∀ j : Fin n, j ≠ i → x j = y j
    · rw [if_pos (hiff.mpr hc), if_pos hc, mul_one]
    · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc, mul_zero]
  rw [e] at hr
  exact hr

alias liftEff_locc := GuanQinQDP.Dev.MaxRule.MaxRulePartC.liftEff_locc

/-! ### Reindexing helpers -/
theorem dens_reindex {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (X : Matrix ι ι ℂ)
    (h : IsDensityMatrix X) : IsDensityMatrix (Matrix.reindex e e X) := by
  refine ⟨?_, ?_⟩
  · exact h.1.submatrix e.symm
  · have := h.2
    simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply] at this ⊢
    rw [← this]
    exact Equiv.sum_comp e.symm (fun a => X a a)

theorem chan_pos {a b : Type} [Fintype a] [Fintype b] (L : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ)
    (hL : IsQuantumChannel L) (X : Matrix a a ℂ) (hX : X.PosSemidef) : (L X).PosSemidef := by
  have h1 := hL.1 1 (X.submatrix (fun p : Fin 1 × a => p.2) (fun p : Fin 1 × a => p.2))
    (hX.submatrix _)
  have h2 := h1.submatrix (fun j : b => ((0 : Fin 1), j))
  convert h2 using 1
  ext p q
  rfl

/-- Split a map on the full register space along register `i`. -/
noncomputable def splitMap {n : ℕ} (i : Fin n)
    (L : Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ →ₗ[ℂ] Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ) :
    Matrix (Qubit × Cc n i) (Qubit × Cc n i) ℂ →ₗ[ℂ] Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ :=
  L ∘ₗ (Matrix.reindexLinearEquiv ℂ ℂ (splitEquiv i).symm (splitEquiv i).symm).toLinearMap

theorem splitMap_apply {n : ℕ} (i : Fin n)
    (L : Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ →ₗ[ℂ] Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ)
    (X : Matrix (Qubit × Cc n i) (Qubit × Cc n i) ℂ) :
    splitMap i L X = L (Matrix.reindex (splitEquiv i).symm (splitEquiv i).symm X) := rfl

theorem splitMap_channel {n : ℕ} (i : Fin n)
    (L : Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ →ₗ[ℂ] Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ)
    (hL : IsQuantumChannel L) : IsQuantumChannel (splitMap i L) := by
  refine ⟨?_, ?_⟩
  · intro r X hX
    have h := hL.1 r (X.submatrix (Equiv.prodCongr (Equiv.refl _) (splitEquiv i)) 
      (Equiv.prodCongr (Equiv.refl _) (splitEquiv i)))
      (hX.submatrix _)
    convert h using 1
    ext p q
    simp only [idTensorSuperop, splitMap_apply, Matrix.of_apply]
    congr 2
  · intro X
    rw [splitMap_apply, hL.2]
    simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp (splitEquiv i) (fun a => X a a)

theorem profileAt_eq_profileFirst {n : ℕ} (E : Set (Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ))
    (i : Fin n) (γ : ℝ)
    (L : Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ →ₗ[ℂ] Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ) :
    profileAt E (⇑L) i γ = profileFirst E (⇑(splitMap i L)) γ := by
  unfold profileAt profileFirst
  congr 1
  ext x
  constructor
  · rintro ⟨ρ, σ, M, hM, hρ, hσ, hn, rfl⟩
    refine ⟨splitAt i ρ, splitAt i σ, M, hM, dens_reindex _ _ hρ, dens_reindex _ _ hσ, hn, ?_⟩
    simp [deficit, splitMap_apply, splitAt]
  · rintro ⟨ρ', σ', M, hM, hρ, hσ, hn, rfl⟩
    refine ⟨Matrix.reindex (splitEquiv i).symm (splitEquiv i).symm ρ',
      Matrix.reindex (splitEquiv i).symm (splitEquiv i).symm σ', M, hM,
      dens_reindex _ _ hρ, dens_reindex _ _ hσ, ?_, ?_⟩
    · simpa [NeighborAt, splitAt] using hn
    · simp [deficit, splitMap_apply]

/-! ### Positivity helpers (copied from the published binary-separable proof) -/
theorem spec {n : Type} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) (hH : H.IsHermitian) :
    ∃ U : Matrix n n ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      H = U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
  refine ⟨(hH.eigenvectorUnitary : Matrix n n ℂ), ?_, ?_, ?_⟩
  · exact Unitary.coe_star_mul_self hH.eigenvectorUnitary
  · exact Unitary.coe_mul_star_self hH.eigenvectorUnitary
  · have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    rw [Matrix.star_eq_conjTranspose] at this
    exact this

theorem factor {n : Type} [Fintype n] [DecidableEq n] (σ : Matrix n n ℂ) (h : σ.PosSemidef) :
    ∃ B : Matrix n n ℂ, σ = Bᴴ * B := by
  obtain ⟨U, hU1, hU2, hs⟩ := spec σ h.isHermitian
  set D : Matrix n n ℂ := Matrix.diagonal (fun i => ((Real.sqrt (h.isHermitian.eigenvalues i) : ℝ) : ℂ)) with hDdef
  have hD : Dᴴ * D = Matrix.diagonal (fun i => ((h.isHermitian.eigenvalues i : ℝ) : ℂ)) := by
    rw [hDdef, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i : 1
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (h.eigenvalues_nonneg i)]
  refine ⟨D * Uᴴ, ?_⟩
  calc σ = U * (Dᴴ * D) * Uᴴ := by rw [hD, ← hs]
    _ = (D * Uᴴ)ᴴ * (D * Uᴴ) := by simp [Matrix.mul_assoc]

theorem trace_mul_re_nonneg {n : Type} [Fintype n] [DecidableEq n] (M Y : Matrix n n ℂ)
    (hM : M.PosSemidef) (hY : Y.PosSemidef) : 0 ≤ (M * Y).trace.re := by
  obtain ⟨C, hC⟩ := factor Y hY
  have h1 : (M * Y).trace = (C * M * Cᴴ).trace := by
    rw [hC, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [h1]
  exact (Complex.nonneg_iff.mp (hM.mul_mul_conjTranspose_same C).trace_nonneg).1

theorem effectProb_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] (M Y : Matrix ι ι ℂ)
    (hM : IsEffect M) (hY : Y.PosSemidef) : 0 ≤ effectProb M Y :=
  trace_mul_re_nonneg M Y hM.1 hY

theorem effectProb_le_one {ι : Type} [Fintype ι] [DecidableEq ι] (M Y : Matrix ι ι ℂ)
    (hM : IsEffect M) (hY : IsDensityMatrix Y) : effectProb M Y ≤ 1 := by
  have h := trace_mul_re_nonneg (1 - M) Y hM.2 hY.1
  have h2 : ((1 - M) * Y).trace = Y.trace - (M * Y).trace := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub]
  rw [h2, hY.2] at h
  simp only [Complex.sub_re, Complex.one_re] at h
  unfold effectProb
  linarith

theorem deficit_le_one {a b : Type} [Fintype a] [Fintype b] [DecidableEq b]
    (F : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ) (hF : IsQuantumChannel F) (M ρ σ : Matrix _ _ ℂ)
    (hM : IsEffect M) (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) (γ : ℝ) (hγ : 0 ≤ γ) :
    deficit (⇑F) M ρ σ γ ≤ 1 := by
  have dF : ∀ X, IsDensityMatrix X → IsDensityMatrix (F X) := fun X hX =>
    ⟨chan_pos F hF X hX.1, by rw [hF.2, hX.2]⟩
  have h1 := effectProb_le_one M (F ρ) hM (dF ρ hρ)
  have h2 := effectProb_nonneg M (F σ) hM (dF σ hσ).1
  unfold deficit
  nlinarith

theorem exists_density : ∃ ρ : Matrix Qubit Qubit ℂ, IsDensityMatrix ρ := by
  refine ⟨Matrix.diagonal (fun p => if p = 0 then 1 else 0), ?_, ?_⟩
  · refine Matrix.PosSemidef.diagonal ?_
    intro p
    show (0 : ℂ) ≤ (if p = 0 then 1 else 0)
    split_ifs <;> simp
  · simp [Matrix.trace, Matrix.diag_diagonal, Fin.sum_univ_two]

theorem pt_one_sub {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (K : Matrix (I × J) (I × J) ℂ) :
    partialTransposeFirst (1 - K) = 1 - partialTransposeFirst K := by
  ext p q
  simp only [partialTransposeFirst, Matrix.of_apply, Matrix.sub_apply, Matrix.one_apply]
  congr 1
  by_cases h : p = q
  · subst h; simp
  · have : ¬ ((q.1, p.2) = (p.1, q.2)) := by
      intro h'
      apply h
      simp only [Prod.mk.injEq] at h'
      exact Prod.ext h'.1.symm h'.2
    rw [if_neg this, if_neg h]

/-! ### The single-register witness -/
/-- The replacement channel `X ↦ Tr(X) σ`. -/
noncomputable def replChan {a : Type} [Fintype a] (σ : Matrix a a ℂ) :
    Matrix a a ℂ →ₗ[ℂ] Matrix a a ℂ :=
  (Matrix.traceLinearMap a ℂ ℂ).smulRight σ

theorem replChan_apply {a : Type} [Fintype a] (σ X : Matrix a a ℂ) :
    replChan σ X = X.trace • σ := rfl

theorem replChan_isChannel {a : Type} [Fintype a] (σ : Matrix a a ℂ) (hσ : IsDensityMatrix σ) :
    IsQuantumChannel (replChan σ) := by
  refine ⟨?_, ?_⟩
  · intro m X hX
    have hc : (Matrix.of fun r r' : Fin m => ∑ i, X (r, i) (r', i)).PosSemidef := by
      have : (Matrix.of fun r r' : Fin m => ∑ i, X (r, i) (r', i)) =
          ∑ i, X.submatrix (fun r => (r, i)) (fun r => (r, i)) := by
        ext r r'; simp [Matrix.sum_apply]
      rw [this]
      exact Matrix.posSemidef_sum _ (fun i _ => hX.submatrix _)
    have := hc.kronecker hσ.1
    have h2 : idTensorSuperop (replChan σ) X = Matrix.kroneckerMap (fun x1 x2 => x1 * x2)
        (Matrix.of fun r r' : Fin m => ∑ i, X (r, i) (r', i)) σ := by
      ext p q
      simp [idTensorSuperop, replChan, Matrix.kroneckerMap_apply, Matrix.trace]
    rw [h2]
    exact this
  · intro X
    simp [replChan, hσ.2]

/-- The basis vector `|0…0⟩` with `a` at register `i`. -/
def uvec (n : ℕ) (i : Fin n) (a : Qubit) : Fin n → Qubit := Function.update (fun _ => (0 : Qubit)) i a

/-- Embed a single-register operator as `ρ ⊗ |0…0⟩⟨0…0|`. -/
def embed {n : ℕ} (i : Fin n) (ρ : Matrix Qubit Qubit ℂ) :
    Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ :=
  Matrix.of fun x x' => ∑ a, ∑ b, (if x = uvec n i a then (1 : ℂ) else 0) * ρ a b *
    (if x' = uvec n i b then (1 : ℂ) else 0)

def embedE (n : ℕ) (i : Fin n) : Matrix Qubit (Fin n → Qubit) ℂ :=
  Matrix.of fun a y => if y = uvec n i a then (1 : ℂ) else 0

theorem uvec_inj {n : ℕ} (i : Fin n) {a b : Qubit} (h : uvec n i a = uvec n i b) : a = b := by
  have := congrFun h i
  simpa [uvec] using this

theorem embedE_mul {n : ℕ} (i : Fin n) : embedE n i * (embedE n i)ᴴ = 1 := by
  ext a b
  simp only [Matrix.mul_apply, embedE, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  by_cases h : a = b
  · subst h; simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro y _
    by_cases h1 : y = uvec n i a
    · have : y ≠ uvec n i b := fun h2 => h (uvec_inj i (h1.symm.trans h2))
      simp [this]
    · simp [h1]

theorem embed_eq {n : ℕ} (i : Fin n) (ρ : Matrix Qubit Qubit ℂ) :
    embed i ρ = (embedE n i)ᴴ * ρ * embedE n i := by
  ext x x'
  simp only [embed, embedE, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  simp only [apply_ite (star : ℂ → ℂ), star_one, star_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]

theorem embed_dens {n : ℕ} (i : Fin n) (ρ : Matrix Qubit Qubit ℂ) (h : IsDensityMatrix ρ) :
    IsDensityMatrix (embed i ρ) := by
  rw [embed_eq]
  refine ⟨h.1.conjTranspose_mul_mul_same _, ?_⟩
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, embedE_mul, Matrix.one_mul]
  exact h.2

theorem sum_embed {n : ℕ} (i : Fin n) (ρ : Matrix Qubit Qubit ℂ)
    (f : (Fin n → Qubit) → (Fin n → Qubit) → ℂ) :
    ∑ x, ∑ x', embed i ρ x x' * f x x' = ∑ a, ∑ b, ρ a b * f (uvec n i a) (uvec n i b) := by
  simp only [embed, Matrix.of_apply, Finset.sum_mul]
  calc _ = ∑ x, ∑ a, ∑ b, ∑ x', (if x = uvec n i a then (1 : ℂ) else 0) * ρ a b *
          (if x' = uvec n i b then (1 : ℂ) else 0) * f x x' :=
        Finset.sum_congr rfl fun x _ => by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ x, ∑ b, ∑ x', (if x = uvec n i a then (1 : ℂ) else 0) * ρ a b *
          (if x' = uvec n i b then (1 : ℂ) else 0) * f x x' := Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ x, ∑ x', (if x = uvec n i a then (1 : ℂ) else 0) * ρ a b *
          (if x' = uvec n i b then (1 : ℂ) else 0) * f x x' :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        simp

theorem symm_i {n : ℕ} (i : Fin n) (a1 : Qubit) (r : {j : Fin n // j ≠ i} → Qubit) :
    (splitEquiv i).symm (a1, r) i = a1 := by
  simp [splitEquiv, Equiv.piSplitAt]

theorem symm_ne {n : ℕ} (i : Fin n) (a1 : Qubit) (r : {j : Fin n // j ≠ i} → Qubit)
    (j : {j : Fin n // j ≠ i}) : (splitEquiv i).symm (a1, r) j.1 = r j := by
  simp [splitEquiv, Equiv.piSplitAt, j.2]

theorem linear_expand (F : Matrix Qubit Qubit ℂ →ₗ[ℂ] Matrix Qubit Qubit ℂ) (ρ : Matrix Qubit Qubit ℂ) :
    F ρ = ∑ c, ∑ d, ρ c d • F (Matrix.single c d 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single ρ]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [← map_smul]
  congr 1
  ext x y
  simp [Matrix.single_apply]

theorem trace_liftEff_embed (n : ℕ) (A : Fin n → (Matrix Qubit Qubit ℂ →ₗ[ℂ] Matrix Qubit Qubit ℂ))
    (hA : ∀ j, IsQuantumChannel (A j)) (i : Fin n) (P ρ : Matrix Qubit Qubit ℂ) :
    (liftEff i P * tensorChannel A (embed i ρ)).trace = (P * A i ρ).trace := by
  set g : {j : Fin n // j ≠ i} → Matrix Qubit Qubit ℂ := fun j => A j.1 (Matrix.single 0 0 1) with hg
  have hZ : ∀ y y', tensorChannel A (embed i ρ) y y' = ∑ a, ∑ b, ρ a b *
      (A i (Matrix.single a b 1) (y i) (y' i) * ∏ j : {j : Fin n // j ≠ i}, g j (y j) (y' j)) := by
    intro y y'
    unfold tensorChannel piSuperop
    simp only [Matrix.of_apply]
    rw [sum_embed]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    congr 1
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
    congr 1
    · simp [uvec]
    · refine Finset.prod_congr rfl fun j _ => ?_
      simp [uvec, Function.update_of_ne j.2, hg]
  have hL : ∀ a1 b1 r r', liftEff i P ((splitEquiv i).symm (a1, r)) ((splitEquiv i).symm (b1, r')) =
      P a1 b1 * (if r = r' then 1 else 0) := by
    intro a1 b1 r r'
    simp only [liftEff, Matrix.of_apply]
    rw [symm_i, symm_i]
    congr 1
    by_cases h : r = r'
    · subst h
      rw [if_pos rfl, if_pos]
      intro j hj
      have e1 := symm_ne i a1 r ⟨j, hj⟩
      have e2 := symm_ne i b1 r ⟨j, hj⟩
      simp only at e1 e2
      rw [e1, e2]
    · rw [if_neg h, if_neg]
      intro hh
      apply h
      funext j
      have := hh j.1 j.2
      simpa [symm_ne] using this
  have h1 : ∀ f : (Fin n → Qubit) → ℂ, ∑ y, f y =
      ∑ a1, ∑ r, f ((splitEquiv i).symm (a1, r)) := fun f => by
    rw [← Equiv.sum_comp (splitEquiv i).symm f, Fintype.sum_prod_type]
  have hZ' : ∀ y y', tensorChannel A (embed i ρ) y y' =
      A i ρ (y i) (y' i) * ∏ j : {j : Fin n // j ≠ i}, g j (y j) (y' j) := by
    intro y y'
    rw [hZ, linear_expand (A i) ρ]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have hprod : ∑ r : {j : Fin n // j ≠ i} → Qubit, ∑ r' : {j : Fin n // j ≠ i} → Qubit,
      (if r = r' then (1 : ℂ) else 0) * ∏ j, g j (r' j) (r j) = 1 := by
    have e1 : ∀ r : {j : Fin n // j ≠ i} → Qubit, ∑ r' : {j : Fin n // j ≠ i} → Qubit,
        (if r = r' then (1 : ℂ) else 0) * ∏ j, g j (r' j) (r j) = ∏ j, g j (r j) (r j) := by
      intro r
      simp
    simp only [e1]
    have e2 := Finset.prod_univ_sum (fun _ : {j : Fin n // j ≠ i} => (Finset.univ : Finset Qubit))
      (fun j q => g j q q)
    rw [Fintype.piFinset_univ] at e2
    rw [← e2]
    refine Finset.prod_eq_one fun j _ => ?_
    have := (hA j.1).2 (Matrix.single (0 : Qubit) 0 1)
    simpa [Matrix.trace, hg] using this
  have key : ∀ a1 b1 : Qubit, ∑ r : {j : Fin n // j ≠ i} → Qubit, ∑ r' : {j : Fin n // j ≠ i} → Qubit,
      (P a1 b1 * (if r = r' then (1 : ℂ) else 0)) * (A i ρ b1 a1 * ∏ j, g j (r' j) (r j)) =
        P a1 b1 * A i ρ b1 a1 := by
    intro a1 b1
    have : ∑ r : {j : Fin n // j ≠ i} → Qubit, ∑ r' : {j : Fin n // j ≠ i} → Qubit,
      (P a1 b1 * (if r = r' then (1 : ℂ) else 0)) * (A i ρ b1 a1 * ∏ j, g j (r' j) (r j)) =
        (P a1 b1 * A i ρ b1 a1) * ∑ r : {j : Fin n // j ≠ i} → Qubit, ∑ r' : {j : Fin n // j ≠ i} → Qubit,
      (if r = r' then (1 : ℂ) else 0) * ∏ j, g j (r' j) (r j) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
      ring
    rw [this, hprod, mul_one]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  simp only [h1, hL, hZ', symm_i, symm_ne]
  calc _ = ∑ a1 : Qubit, ∑ b1 : Qubit, ∑ r : {j : Fin n // j ≠ i} → Qubit,
        ∑ r' : {j : Fin n // j ≠ i} → Qubit,
        (P a1 b1 * (if r = r' then (1 : ℂ) else 0)) * (A i ρ b1 a1 * ∏ j, g j (r' j) (r j)) := by
        refine Finset.sum_congr rfl fun a1 _ => Finset.sum_comm
    _ = _ := by
        simp only [key]

theorem splitAt_apply {n : ℕ} (i : Fin n) (X : Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ) (c d : Qubit)
    (r r' : {j : Fin n // j ≠ i} → Qubit) :
    splitAt i X (c, r) (d, r') = X ((splitEquiv i).symm (c, r)) ((splitEquiv i).symm (d, r')) := by
  simp [splitAt, Matrix.reindex_apply, Matrix.submatrix_apply]

theorem uvec_eq {n : ℕ} (i : Fin n) (a : Qubit) :
    uvec n i a = (splitEquiv i).symm (a, fun _ => 0) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [uvec, symm_i]
  · have := symm_ne i a (fun _ => 0) ⟨j, hj⟩
    simp only at this
    rw [this]
    simp [uvec, Function.update_of_ne hj]

theorem embed_symm {n : ℕ} (i : Fin n) (ρ : Matrix Qubit Qubit ℂ) (c d : Qubit)
    (r r' : {j : Fin n // j ≠ i} → Qubit) :
    embed i ρ ((splitEquiv i).symm (c, r)) ((splitEquiv i).symm (d, r')) =
      if r = (fun _ => 0) ∧ r' = (fun _ => 0) then ρ c d else 0 := by
  simp only [embed, Matrix.of_apply, uvec_eq, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases hr : r = (fun _ => 0) <;> by_cases hr' : r' = (fun _ => 0) <;> simp [hr, hr']

theorem witness (n : ℕ) (A : Fin n → (Matrix Qubit Qubit ℂ →ₗ[ℂ] Matrix Qubit Qubit ℂ))
    (hA : ∀ j, IsQuantumChannel (A j)) (i : Fin n) (γ : ℝ)
    (ρ σ P : Matrix Qubit Qubit ℂ) (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) (hP : IsEffect P) :
    ∃ ρ' σ' : Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ, IsDensityMatrix ρ' ∧ IsDensityMatrix σ' ∧
      NeighborAt i ρ' σ' ∧ deficit (tensorChannel A) (liftEff i P) ρ' σ' γ = deficit (A i) P ρ σ γ := by
  refine ⟨embed i ρ, embed i σ, embed_dens i ρ hρ, embed_dens i σ hσ, ?_, ?_⟩
  · refine ⟨replChan σ, replChan_isChannel σ hσ, Or.inl ?_⟩
    ext ⟨p1, p2⟩ ⟨q1, q2⟩
    simp only [applyFirst, Matrix.of_apply, splitAt_apply, embed_symm, replChan_apply,
      Matrix.smul_apply, smul_eq_mul]
    by_cases h : p2 = (fun _ => 0) ∧ q2 = (fun _ => 0)
    · simp only [h, and_self, if_true]
      have : (Matrix.of fun i_1 i' : Qubit => ρ i_1 i').trace = 1 := hρ.2
      rw [this, one_mul]
    · simp only [h, if_false]
      simp [Matrix.trace]
  · unfold deficit effectProb
    rw [trace_liftEff_embed n A hA i P ρ, trace_liftEff_embed n A hA i P σ]

end GuanQinQDP.Dev.MaxRule
end

section
open QAlgorithms WildeQIT.EntBreaking QAlgorithms.Entanglement
namespace GuanQinQDP.Dev.MaxRule
open GuanQinQDP.Restricted
open scoped Matrix ComplexOrder
variable {n d : ℕ}
/-! ### Class inclusions: product ⊆ sep ⊆ ppt, and the events `P ⊗ I` -/
theorem piKron_mul (A B : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    Restricted.piKron A * Restricted.piKron B = Restricted.piKron (fun j => A j * B j) := by
  ext x y
  simp only [Matrix.mul_apply, Restricted.piKron, Matrix.of_apply]
  have e := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Fin d)))
    (fun j q => A j (x j) q * B j q (y j))
  rw [Fintype.piFinset_univ] at e
  simp only [← Finset.prod_mul_distrib]
  exact e.symm

theorem piKron_sum {m : ℕ} (P : Fin n → Fin m → Matrix (Fin d) (Fin d) ℂ) :
    ∑ z : Fin n → Fin m, Restricted.piKron (fun j => P j (z j)) = Restricted.piKron (fun j => ∑ z, P j z) := by
  ext x y
  simp only [Restricted.piKron, Matrix.of_apply, Matrix.sum_apply]
  have e := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Fin m)))
    (fun j z => P j z (x j) (y j))
  rw [Fintype.piFinset_univ] at e
  exact e.symm

theorem piKron_one : Restricted.piKron (fun _ : Fin n => (1 : Matrix (Fin d) (Fin d) ℂ)) = 1 := by
  ext x y
  simp only [Restricted.piKron, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

theorem piKron_conjT (A : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    (Restricted.piKron A)ᴴ = Restricted.piKron (fun j => (A j)ᴴ) := by
  ext x y
  simp [Restricted.piKron, Matrix.conjTranspose_apply, map_prod]

theorem piKron_psd (A : Fin n → Matrix (Fin d) (Fin d) ℂ) (h : ∀ j, (A j).PosSemidef) :
    (Restricted.piKron A).PosSemidef := by
  choose B hB using fun j => factor (A j) (h j)
  have : Restricted.piKron A = (Restricted.piKron B)ᴴ * Restricted.piKron B := by
    rw [piKron_conjT, piKron_mul]
    exact congrArg Restricted.piKron (funext hB)
  rw [this]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem piKron_smul_at (j0 : Fin n) (c : ℂ) (Q : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    Restricted.piKron (fun j => (if j = j0 then c else 1) • Q j) = c • Restricted.piKron Q := by
  ext x y
  simp only [Restricted.piKron, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib]
  simp

theorem pt_sum {ι : Type*} (i : Fin n) (s : Finset ι) (X : ι → Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) :
    partialTransposeAt i (∑ k ∈ s, X k) = ∑ k ∈ s, partialTransposeAt i (X k) := by
  ext x y
  simp [partialTransposeAt, Matrix.sum_apply]

theorem pt_sub (i : Fin n) (X Y : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) :
    partialTransposeAt i (X - Y) = partialTransposeAt i X - partialTransposeAt i Y := by
  ext x y
  simp [partialTransposeAt]

theorem pt_one (i : Fin n) :
    partialTransposeAt i (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) = 1 := by
  ext x y
  simp only [partialTransposeAt, Matrix.of_apply, Matrix.one_apply]
  congr 1
  apply propext
  constructor
  · intro h
    funext j
    by_cases hj : j = i
    · subst hj
      have := congrFun h j
      simpa using this.symm
    · have := congrFun h j
      simpa [Function.update_of_ne hj] using this
  · intro h
    subst h
    funext j
    by_cases hj : j = i <;> simp [hj]

theorem pt_piKron (i : Fin n) (P : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    partialTransposeAt i (Restricted.piKron P) = Restricted.piKron (Function.update P i (P i)ᵀ) := by
  ext x y
  simp only [partialTransposeAt, Restricted.piKron, Matrix.of_apply]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst hj; simp [Matrix.transpose_apply]
  · simp [Function.update_of_ne hj]

theorem pt_fullysep (i : Fin n) (X : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (hX : IsFullySeparable X) : (partialTransposeAt i X).PosSemidef := by
  obtain ⟨q, P, hP, rfl⟩ := hX
  rw [pt_sum]
  refine Matrix.posSemidef_sum _ fun k _ => ?_
  rw [pt_piKron]
  apply piKron_psd
  intro j
  by_cases hj : j = i
  · subst hj; simpa using (hP k j).transpose
  · simp [Function.update_of_ne hj, hP k j]

theorem sep_sub_ppt : sepEvents n d ⊆ pptEvents n d := by
  rintro M ⟨hM, h1, h2⟩
  refine ⟨hM, fun i => ⟨pt_fullysep i M h1, ?_⟩⟩
  have := pt_fullysep i (1 - M) h2
  rwa [pt_sub, pt_one] at this

theorem fullysep_of_prod (hn : 0 < n) {m : ℕ} (P : Fin n → Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hP : ∀ j z, (P j z).PosSemidef) (f : (Fin n → Fin m) → ℝ) (hf : ∀ z, 0 ≤ f z) :
    IsFullySeparable (∑ z : Fin n → Fin m, (f z : ℂ) • Restricted.piKron fun j => P j (z j)) := by
  let j0 : Fin n := ⟨0, hn⟩
  let e := Fintype.equivFin (Fin n → Fin m)
  refine ⟨Fintype.card (Fin n → Fin m),
    fun k j => (if j = j0 then (f (e.symm k) : ℂ) else 1) • P j (e.symm k j), ?_, ?_⟩
  · intro k j
    refine Matrix.PosSemidef.smul (hP _ _) ?_
    split_ifs
    · exact_mod_cast hf _
    · exact zero_le_one
  · refine Fintype.sum_equiv e _ _ fun z => ?_
    rw [piKron_smul_at]
    simp

theorem prod_sub_sep (hn : 0 < n) : productEvents n d ⊆ sepEvents n d := by
  rintro M ⟨m, P, hP, hs, f, hf, rfl⟩
  have hone : ∑ z : Fin n → Fin m, Restricted.piKron (fun j => P j (z j)) = 1 := by
    rw [piKron_sum]
    simp only [hs]
    exact piKron_one
  have h1 : (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) -
      ∑ z, (f z : ℂ) • Restricted.piKron (fun j => P j (z j)) =
      ∑ z, ((1 - f z : ℝ) : ℂ) • Restricted.piKron (fun j => P j (z j)) := by
    calc _ = ∑ z : Fin n → Fin m, Restricted.piKron (fun j => P j (z j)) -
          ∑ z, (f z : ℂ) • Restricted.piKron (fun j => P j (z j)) := by rw [hone]
      _ = ∑ z : Fin n → Fin m, (Restricted.piKron (fun j => P j (z j)) -
          (f z : ℂ) • Restricted.piKron (fun j => P j (z j))) := by rw [Finset.sum_sub_distrib]
      _ = _ := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  have hpsd : ∀ g : (Fin n → Fin m) → ℝ, (∀ z, 0 ≤ g z) →
      (∑ z : Fin n → Fin m, (g z : ℂ) • Restricted.piKron (fun j => P j (z j))).PosSemidef := by
    intro g hg
    refine Matrix.posSemidef_sum _ fun z _ => ?_
    refine Matrix.PosSemidef.smul (piKron_psd _ fun j => hP j (z j)) ?_
    exact_mod_cast hg z
  refine ⟨⟨hpsd f fun z => (hf z).1, ?_⟩, fullysep_of_prod hn P hP f fun z => (hf z).1, ?_⟩
  · rw [h1]; exact hpsd _ fun z => by linarith [(hf z).2]
  · rw [h1]; exact fullysep_of_prod hn P hP (fun z => 1 - f z) fun z => by linarith [(hf z).2]

end GuanQinQDP.Dev.MaxRule
end

section
open QAlgorithms WildeQIT.EntBreaking QAlgorithms.Entanglement
namespace GuanQinQDP.Dev.MaxRule
open GuanQinQDP.Restricted
open scoped Matrix ComplexOrder
theorem liftEff_prod (n : ℕ) (i : Fin n) (P : Matrix Qubit Qubit ℂ) (hP : IsEffect P) :
    liftEff i P ∈ productEvents n 2 := by
  classical
  let Q : Fin n → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun j z =>
    if j = i then (if z = 0 then P else 1 - P) else (if z = 0 then 1 else 0)
  refine ⟨2, Q, ?_, ?_, fun z => if z i = 0 then 1 else 0, ?_, ?_⟩
  · intro j z
    simp only [Q]
    split_ifs
    · exact hP.1
    · exact hP.2
    · exact Matrix.PosSemidef.one
    · exact Matrix.PosSemidef.zero
  · intro j
    by_cases hj : j = i <;> simp [Q, hj, Fin.sum_univ_two]
  · intro z
    by_cases h : z i = 0 <;> simp [h]
  · ext x y
    rw [Matrix.sum_apply, Finset.sum_eq_single (fun _ => (0 : Fin 2))]
    · simp only [liftEff, Matrix.of_apply, Restricted.piKron, Matrix.smul_apply, Q]
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
      simp only [if_true, smul_eq_mul]
      have hj : ∀ j : {j : Fin n // j ≠ i},
          (if (j : Fin n) = i then P else (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := fun j => if_neg j.2
      simp only [hj, Matrix.one_apply]
      rw [Finset.prod_boole]
      have : (∀ j : Fin n, j ≠ i → x j = y j) ↔
          (∀ j ∈ (Finset.univ : Finset {j : Fin n // j ≠ i}), x j = y j) :=
        ⟨fun h j _ => h j j.2, fun h j hj => h ⟨j, hj⟩ (Finset.mem_univ _)⟩
      simp only [Complex.ofReal_one, one_mul]
      by_cases hc : ∀ j : Fin n, j ≠ i → x j = y j
      · rw [if_pos hc, if_pos (this.mp hc)]
      · rw [if_neg hc, if_neg (fun h => hc (this.mpr h))]
    · intro z _ hz
      by_cases h : z i = 0
      · obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
          by_contra hc; push Not at hc; exact hz (funext hc)
        have hji : j ≠ i := fun e => hj (e ▸ h)
        have : Restricted.piKron (fun j => Q j (z j)) x y = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Q, hji, hj])
        simp [this]
      · simp [h]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem liftEff_mem (n : ℕ) (c : MeasClass) (hc : c ≠ MeasClass.all) (i : Fin n)
    (P : Matrix Qubit Qubit ℂ) (hP : IsEffect P) : liftEff i P ∈ eventSet n 2 c := by
  have hn : 0 < n := Fin.pos i
  cases c with
  | product => exact liftEff_prod n i P hP
  | locc => exact liftEff_locc n i P hP
  | sep => exact prod_sub_sep hn (liftEff_prod n i P hP)
  | ppt => exact sep_sub_ppt (prod_sub_sep hn (liftEff_prod n i P hP))
  | all => exact absurd rfl hc

theorem class_sub_ppt (n : ℕ) (hn : 0 < n) (c : MeasClass) (hc : c ≠ MeasClass.all) :
    eventSet n 2 c ⊆ pptEvents n 2 := by
  cases c with
  | product => exact fun M hM => sep_sub_ppt (prod_sub_sep hn hM)
  | locc => exact locc_sub_ppt n
  | sep => exact sep_sub_ppt
  | ppt => exact fun M hM => hM
  | all => exact absurd rfl hc

/-! ### Upper bound (10) -/
theorem standalone_nonneg {n : ℕ} (A : Fin n → (Matrix Qubit Qubit ℂ →ₗ[ℂ] Matrix Qubit Qubit ℂ))
    (hA : ∀ j, IsQuantumChannel (A j)) (i : Fin n) (γ : ℝ) (hγ : 0 ≤ γ) :
    0 ≤ standaloneProfile (A i) γ := by
  obtain ⟨ρ0, hρ0⟩ := exists_density
  unfold standaloneProfile
  apply le_csSup
  · refine ⟨1, ?_⟩
    rintro _ ⟨ρ, σ, M, hρ, hσ, hM, rfl⟩
    exact deficit_le_one (A i) (hA i) M ρ σ hM hρ hσ γ hγ
  · refine ⟨ρ0, ρ0, 0, hρ0, hρ0, ⟨Matrix.PosSemidef.zero, by simpa using Matrix.PosSemidef.one⟩, ?_⟩
    simp [deficit, effectProb]

theorem upper_ppt (n : ℕ) (A : Fin n → (Matrix Qubit Qubit ℂ →ₗ[ℂ] Matrix Qubit Qubit ℂ))
    (hA : ∀ j, IsQuantumChannel (A j)) (γ : ℝ) (hγ : 1 ≤ γ) (i : Fin n)
    (L : Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ →ₗ[ℂ] Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ)
    (hLc : IsQuantumChannel L) (hL : ⇑L = tensorChannel A) :
    profileAt (pptEventsAt i) (tensorChannel A) i γ ≤ standaloneProfile (A i) γ := by
  have hδ := standalone_nonneg A hA i γ (by linarith)
  rw [← hL, profileAt_eq_profileFirst]
  obtain ⟨_, hsdp⟩ := exact_sdp_characterization (splitMap i L) (splitMap_channel i L hLc) γ hγ
    (pptEventsAt i) (fun M hM => hM.1)
  rw [hsdp]
  apply Real.sSup_le _ hδ
  rintro _ ⟨M, hM, rfl⟩
  unfold compressedValue
  apply Real.sSup_le _ hδ
  rintro _ ⟨s, hs1, hs2, V, hV, rfl⟩
  unfold Lval
  apply Real.sSup_le _ hδ
  rintro _ ⟨ρ, σ, hρ, hσ, hm, rfl⟩
  obtain ⟨K, hK1, hK2, hKX⟩ := kernel_lemma n A hA L hL i M hM s V hV (splitMap i L) (fun X => rfl)
  unfold pairValue
  rw [hKX]
  refine binary_separable_bound (A i) (hA i) γ hγ K hK1 (peres_horodecki hs2 K hK1.1 hK2.1) ?_
    ρ σ hρ hσ hm
  refine peres_horodecki hs2 _ hK1.2 ?_
  rw [pt_one_sub]
  exact hK2.2

theorem bdd_set (n : ℕ) (A : Fin n → (Matrix Qubit Qubit ℂ →ₗ[ℂ] Matrix Qubit Qubit ℂ))
    (L : Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ →ₗ[ℂ] Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ)
    (hLc : IsQuantumChannel L) (hL : ⇑L = tensorChannel A)
    (E : Set (Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ)) (hE : ∀ M ∈ E, IsEffect M) (i : Fin n)
    (γ : ℝ) (hγ : 0 ≤ γ) :
    BddAbove {x | ∃ ρ σ : Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ, ∃ M ∈ E,
      IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧ NeighborAt i ρ σ ∧
        x = deficit (tensorChannel A) M ρ σ γ} := by
  refine ⟨1, ?_⟩
  rintro _ ⟨ρ, σ, M, hM, hρ, hσ, _, rfl⟩
  rw [← hL]
  exact deficit_le_one L hLc M ρ σ (hE M hM) hρ hσ γ hγ

theorem lower (n : ℕ) (A : Fin n → (Matrix Qubit Qubit ℂ →ₗ[ℂ] Matrix Qubit Qubit ℂ))
    (hA : ∀ j, IsQuantumChannel (A j)) (γ : ℝ) (hγ : 1 ≤ γ) (i : Fin n)
    (L : Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ →ₗ[ℂ] Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ)
    (hLc : IsQuantumChannel L) (hL : ⇑L = tensorChannel A)
    (E : Set (Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ)) (hE : ∀ M ∈ E, IsEffect M)
    (hP : ∀ P, IsEffect P → liftEff i P ∈ E) :
    standaloneProfile (A i) γ ≤ profileAt E (tensorChannel A) i γ := by
  have hb := bdd_set n A L hLc hL E hE i γ (by linarith)
  obtain ⟨ρ0, hρ0⟩ := exists_density
  unfold standaloneProfile profileAt
  have h0 : (0 : ℝ) ≤ sSup {x | ∃ ρ σ : Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ, ∃ M ∈ E,
      IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧ NeighborAt i ρ σ ∧
        x = deficit (tensorChannel A) M ρ σ γ} := by
    have h0E : IsEffect (0 : Matrix Qubit Qubit ℂ) :=
      ⟨Matrix.PosSemidef.zero, by simpa using Matrix.PosSemidef.one⟩
    obtain ⟨ρ', σ', h1, h2, h3, h4⟩ := witness n A hA i γ ρ0 ρ0 0 hρ0 hρ0 h0E
    apply le_csSup hb
    refine ⟨ρ', σ', liftEff i 0, hP 0 h0E, h1, h2, h3, ?_⟩
    rw [h4]
    simp [deficit, effectProb]
  apply Real.sSup_le _ h0
  rintro _ ⟨ρ, σ, P, hρ, hσ, hPe, rfl⟩
  obtain ⟨ρ', σ', h1, h2, h3, h4⟩ := witness n A hA i γ ρ σ P hρ hσ hPe
  apply le_csSup hb
  exact ⟨ρ', σ', liftEff i P, hP P hPe, h1, h2, h3, h4.symm⟩

end GuanQinQDP.Dev.MaxRule
end

section
namespace GuanQinQDP.Restricted
open QAlgorithms WildeQIT.EntBreaking
open GuanQinQDP.Dev.MaxRule
theorem chk_maximum_rule (n : ℕ)
    (A : Fin n → (Matrix Qubit Qubit ℂ →ₗ[ℂ] Matrix Qubit Qubit ℂ))
    (hA : ∀ j, IsQuantumChannel (A j)) (γ : ℝ) (hγ : 1 ≤ γ) :
    (∀ i : Fin n, profileAt (pptEventsAt i) (tensorChannel A) i γ = standaloneProfile (A i) γ) ∧
    (0 < n → ∀ c : MeasClass, c ≠ MeasClass.all →
      profile (eventSet n 2 c) (tensorChannel A) γ = ⨆ i : Fin n, standaloneProfile (A i) γ) := by
  obtain ⟨L, hLc, hL⟩ := tensor_isChannel n A hA
  have part1 : ∀ i : Fin n,
      profileAt (pptEventsAt i) (tensorChannel A) i γ = standaloneProfile (A i) γ := by
    intro i
    refine le_antisymm (upper_ppt n A hA γ hγ i L hLc hL) ?_
    refine lower n A hA γ hγ i L hLc hL (pptEventsAt i) (fun M hM => hM.1) ?_
    intro P hP
    have h := liftEff_mem n MeasClass.ppt (by decide) i P hP
    exact ⟨h.1, h.2 i⟩
  refine ⟨part1, fun hn c hc => ?_⟩
  have hsub : ∀ i : Fin n, eventSet n 2 c ⊆ pptEventsAt i := fun i M hM =>
    ⟨(class_sub_ppt n hn c hc hM).1, (class_sub_ppt n hn c hc hM).2 i⟩
  unfold profile
  refine iSup_congr fun i => ?_
  have hδ := standalone_nonneg A hA i γ (by linarith)
  refine le_antisymm ?_ ?_
  · unfold profileAt
    apply Real.sSup_le _ hδ
    intro x hx
    have hb := bdd_set n A L hLc hL (pptEventsAt i) (fun M hM => hM.1) i γ (by linarith)
    obtain ⟨ρ, σ, M, hM, hρ, hσ, hn, rfl⟩ := hx
    have : deficit (tensorChannel A) M ρ σ γ ≤ profileAt (pptEventsAt i) (tensorChannel A) i γ :=
      le_csSup hb ⟨ρ, σ, M, hsub i hM, hρ, hσ, hn, rfl⟩
    rw [part1 i] at this
    exact this
  · refine lower n A hA γ hγ i L hLc hL (eventSet n 2 c) (fun M hM => (class_sub_ppt n hn c hc hM).1) ?_
    intro P hP
    exact liftEff_mem n c hc i P hP

end GuanQinQDP.Restricted
end

section
open GuanQinQDP
open GuanQinQDP.Restricted
open QAlgorithms WildeQIT.EntBreaking
open GuanQinQDP.Dev.MaxRule
theorem solution (n : ℕ)
    (A : Fin n → (Matrix Qubit Qubit ℂ →ₗ[ℂ] Matrix Qubit Qubit ℂ))
    (hA : ∀ j, IsQuantumChannel (A j)) (γ : ℝ) (hγ : 1 ≤ γ) :
    (∀ i : Fin n, profileAt (pptEventsAt i) (tensorChannel A) i γ = standaloneProfile (A i) γ) ∧
    (0 < n → ∀ c : MeasClass, c ≠ MeasClass.all →
      profile (eventSet n 2 c) (tensorChannel A) γ = ⨆ i : Fin n, standaloneProfile (A i) γ) := by
  exact GuanQinQDP.Restricted.chk_maximum_rule n A hA γ hγ
end
