-- Prove2me | solution 1 for GuanQinQDP.Restricted.Supplement.unrestricted_composition
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:03:23.245348+00:00
-- url     : https://prove2.me/submissions/72f5cbc5-31b2-459d-a4b6-956a14d57aad

import Definitions.hex_52.hex_76.Def_GuanQinQDP_Restricted_Supplement_Model
import Definitions.hex_10.hex_b3.Def_GuanQinQDP_Restricted_Measurements
import Theorems.hex_aa.hex_e6.Thm_GuanQinQDP_Restricted_Supplement_measure_prepare_sandwich

section
section
open QAlgorithms WildeQIT.EntBreaking QAlgorithms.Entanglement
namespace GuanQinQDP.Dev.Transport
open GuanQinQDP.Restricted
open scoped Matrix ComplexOrder

/-- The complement register space. -/
abbrev Cc (n : ℕ) (i : Fin n) : Type := {j : Fin n // j ≠ i} → Qubit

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

end PartA

theorem chan_pos {a b : Type} [Fintype a] [Fintype b] (L : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ)
    (hL : IsQuantumChannel L) (X : Matrix a a ℂ) (hX : X.PosSemidef) : (L X).PosSemidef := by
  have h1 := hL.1 1 (X.submatrix (fun p : Fin 1 × a => p.2) (fun p : Fin 1 × a => p.2))
    (hX.submatrix _)
  have h2 := h1.submatrix (fun j : b => ((0 : Fin 1), j))
  convert h2 using 1
  ext p q
  rfl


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


section comp
end comp
end GuanQinQDP.Dev.Transport
end

section
open QAlgorithms WildeQIT.EntBreaking QAlgorithms.Entanglement
namespace GuanQinQDP.Dev.Transport
open GuanQinQDP.Restricted
open GuanQinQDP.Restricted.Supplement
open BaconThesis.ExchangeUniv
open scoped Matrix ComplexOrder Pointwise

theorem exists_density : ∃ ρ : Matrix Qubit Qubit ℂ, IsDensityMatrix ρ := by
  refine ⟨Matrix.diagonal (fun p => if p = 0 then 1 else 0), ?_, ?_⟩
  · refine Matrix.PosSemidef.diagonal ?_
    intro p
    show (0 : ℂ) ≤ (if p = 0 then 1 else 0)
    split_ifs <;> simp
  · simp [Matrix.trace, Matrix.diag_diagonal, Fin.sum_univ_two]


/-! ### Section 2: channel facts -/



end GuanQinQDP.Dev.Transport
end

section
open QAlgorithms WildeQIT.EntBreaking QAlgorithms.Entanglement
namespace GuanQinQDP.Dev.Transport
open GuanQinQDP.Restricted
open GuanQinQDP.Restricted.Supplement
open BaconThesis.ExchangeUniv
open PartA
open scoped Matrix ComplexOrder Pointwise

/-- The single-register lift `Ψ ⊗ id`, on all of `Mat n`. -/
noncomputable def Lft {n : ℕ} (i : Fin n) (Ψ : QMap) : Mat n →ₗ[ℂ] Mat n :=
  piLin (Function.update (fun _ => (LinearMap.id : QMap)) i Ψ)

theorem piLin_chan {n : ℕ} (A : Fin n → QMap) (hA : ∀ j, IsQuantumChannel (A j)) :
    IsQuantumChannel (piLin A) :=
  ⟨piLin_cp A fun j => (hA j).1, fun X => piLin_trace A (fun j => (hA j).2) X⟩

theorem splitAt_inj {n : ℕ} (i : Fin n) {X Y : Mat n} (h : splitAt i X = splitAt i Y) : X = Y := by
  have := congrArg (Matrix.reindex (splitEquiv i).symm (splitEquiv i).symm) h
  simpa [splitAt] using this

theorem lft_split {n : ℕ} (i : Fin n) (Ψ : QMap) (X : Mat n) :
    splitAt i (Lft i Ψ X) = applyFirst (⇑Ψ) (splitAt i X) := by
  unfold Lft
  rw [piLin_lift]
  simp [splitAt]

/-- Neighbors, unsplit. -/
theorem nb_iff {n : ℕ} (i : Fin n) (ρ σ : Mat n) :
    NeighborAt i ρ σ ↔ ∃ Φ : QMap, IsQuantumChannel Φ ∧ (σ = Lft i Φ ρ ∨ ρ = Lft i Φ σ) := by
  constructor
  · rintro ⟨Φ, hΦ, h | h⟩
    · exact ⟨Φ, hΦ, Or.inl (splitAt_inj i (by rw [lft_split]; exact h))⟩
    · exact ⟨Φ, hΦ, Or.inr (splitAt_inj i (by rw [lft_split]; exact h))⟩
  · rintro ⟨Φ, hΦ, h | h⟩
    · exact ⟨Φ, hΦ, Or.inl (by rw [← lft_split, h])⟩
    · exact ⟨Φ, hΦ, Or.inr (by rw [← lft_split, h])⟩

theorem nb_refl {n : ℕ} (i : Fin n) (ρ : Mat n) : NeighborAt i ρ ρ :=
  neighborFirst_refl _

/-- Trace preserving maps keep the partial trace. -/
theorem tl_applyFirst {n : ℕ} (i : Fin n) (Φ : QMap) (hΦ : ∀ X, (Φ X).trace = X.trace)
    (Y : Matrix (Qubit × Cc n i) (Qubit × Cc n i) ℂ) :
    traceLeft (applyFirst (⇑Φ) Y) = traceLeft Y := by
  ext r s
  have := hΦ (Matrix.of fun c d => Y (c, r) (d, s))
  simp only [traceLeft, applyFirst, Matrix.of_apply]
  simpa [Matrix.trace] using this

theorem tl_lft {n : ℕ} (i : Fin n) (Φ : QMap) (hΦ : ∀ X, (Φ X).trace = X.trace) (X : Mat n) :
    traceLeft (splitAt i (Lft i Φ X)) = traceLeft (splitAt i X) := by
  rw [lft_split, tl_applyFirst i Φ hΦ]

theorem nb_tl {n : ℕ} (i : Fin n) {ρ σ : Mat n} (h : NeighborAt i ρ σ) :
    traceLeft (splitAt i ρ) = traceLeft (splitAt i σ) := by
  obtain ⟨Φ, hΦ, h | h⟩ := (nb_iff i ρ σ).1 h
  · rw [h, tl_lft i Φ hΦ.2]
  · rw [h, tl_lft i Φ hΦ.2]

end GuanQinQDP.Dev.Transport
end


section
open QAlgorithms WildeQIT.EntBreaking QAlgorithms.Entanglement
namespace GuanQinQDP.Dev.Transport
open GuanQinQDP.Restricted
open scoped Matrix ComplexOrder

theorem dens_chan {a b : Type} [Fintype a] [Fintype b] (L : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ)
    (hL : IsQuantumChannel L) {X : Matrix a a ℂ} (hX : IsDensityMatrix X) :
    IsDensityMatrix (L X) :=
  ⟨chan_pos L hL X hX.1, by rw [hL.2, hX.2]⟩

end GuanQinQDP.Dev.Transport
end

open QAlgorithms WildeQIT.EntBreaking QAlgorithms.Entanglement GuanQinQDP.Restricted
open scoped Matrix ComplexOrder

namespace GuanQinQDP.Dev.UnrestrictedComp

open GuanQinQDP.Restricted.Supplement
open GuanQinQDP.Dev.Transport.PartA (Mat QMap piLin piLin_apply piLin_single piLin_cp piLin_comp
  linear_expand' cp_pos psd_of_forms pullback_trace)
open GuanQinQDP.Dev.Transport (Cc)

/-! ### The pullback as a linear map -/

noncomputable def pb (F : QMap) : QMap where
  toFun := pullback (⇑F)
  map_add' X Y := by
    ext a b
    simp [pullback, Matrix.add_mul, Matrix.trace_add]
  map_smul' c X := by
    ext a b
    simp [pullback, Matrix.trace_smul]

theorem pb_apply (F : QMap) (M : Matrix Qubit Qubit ℂ) : pb F M = pullback (⇑F) M := rfl

theorem pb_trace (F : QMap) (M Z : Matrix Qubit Qubit ℂ) :
    (pb F M * Z).trace = (M * F Z).trace := pullback_trace F M Z

theorem pb_unital (F : QMap) (hF : ∀ X, (F X).trace = X.trace) : pb F 1 = 1 := by
  ext a b
  simp only [pb_apply, pullback, Matrix.of_apply, Matrix.one_mul, hF]
  by_cases h : a = b
  · subst h; simp [Matrix.trace, Matrix.single_apply]
  · simp [Matrix.trace, Matrix.single_apply, h]

/-- `Tr[(id ⊗ pb F)(X) Z] = Tr[X (id ⊗ F)(Z)]`. -/
theorem idTensor_pb_trace {R : Type} [Fintype R] (F : QMap) (X Z : Matrix (R × Qubit) (R × Qubit) ℂ) :
    (idTensorSuperop (⇑(pb F)) X * Z).trace = (X * idTensorSuperop (⇑F) Z).trace := by
  have h : ∀ p q : R, ∑ a, ∑ b, pb F (Matrix.of fun a a' => X (p, a) (q, a')) a b *
      Z (q, b) (p, a) = ∑ a, ∑ b, X (p, a) (q, b) * F (Matrix.of fun a a' => Z (q, a) (p, a')) b a :=
    fun p q => by
      have := pb_trace F (Matrix.of fun a a' => X (p, a) (q, a'))
        (Matrix.of fun a a' => Z (q, a) (p, a'))
      simpa [Matrix.trace, Matrix.mul_apply] using this
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, idTensorSuperop,
    Matrix.of_apply]
  rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm]
  rw [Finset.sum_congr rfl fun p _ => (Finset.sum_comm (f := fun a q => ∑ b, X (p, a) (q, b) *
    F (Matrix.of fun a a' => Z (q, a) (p, a')) b a))]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  exact h p q

theorem pb_cp (F : QMap) (hF : IsCompletelyPositive F) : IsCompletelyPositive (pb F) := by
  intro r X hX
  apply psd_of_forms
  intro v
  have h1 : star v ⬝ᵥ (idTensorSuperop (⇑(pb F)) X).mulVec v =
      (idTensorSuperop (⇑(pb F)) X * Matrix.vecMulVec v (star v)).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Pi.star_apply]
    ring
  rw [h1, idTensor_pb_trace]
  exact GuanQinQDP.Dev.Transport.PartA.trace_mul_nonneg X _ hX
    (hF r _ (Matrix.posSemidef_vecMulVec_self_star v))


/-! ### Pure-privacy factor and the spectral ratio -/

open GuanQinQDP.Dev.Transport (dens_chan effectProb_nonneg effectProb_le_one)

theorem pure_bound (E : QMap) (hE : IsQuantumChannel E) (γ0 : ℝ) (h1 : 1 ≤ γ0)
    (h0 : standaloneProfile ⇑E γ0 = 0) (ρ σ M : Matrix Qubit Qubit ℂ)
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) (hM : IsEffect M) :
    effectProb M (E ρ) ≤ γ0 * effectProb M (E σ) := by
  have hb : BddAbove {x | ∃ ρ σ : Matrix Qubit Qubit ℂ, ∃ M : Matrix Qubit Qubit ℂ,
      IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧ IsEffect M ∧ x = deficit (⇑E) M ρ σ γ0} := by
    refine ⟨1, ?_⟩
    rintro x ⟨ρ, σ, M, hρ, hσ, hM, rfl⟩
    have a := effectProb_le_one M (E ρ) hM (dens_chan E hE hρ)
    have b := effectProb_nonneg M (E σ) hM (dens_chan E hE hσ).1
    unfold deficit
    nlinarith
  have := le_csSup hb ⟨ρ, σ, M, hρ, hσ, hM, rfl⟩
  unfold standaloneProfile at h0
  rw [h0] at this
  unfold deficit at this
  linarith

theorem pure_factor_spec (E : QMap) (hE : IsQuantumChannel E)
    (hfin : ∃ γ₀ : ℝ, 1 ≤ γ₀ ∧ standaloneProfile ⇑E γ₀ = 0) :
    1 ≤ pureFactor ⇑E ∧ ∀ ρ σ M : Matrix Qubit Qubit ℂ, IsDensityMatrix ρ → IsDensityMatrix σ →
      IsEffect M → effectProb M (E ρ) ≤ pureFactor ⇑E * effectProb M (E σ) := by
  obtain ⟨γ₀, h1, h0⟩ := hfin
  have hne : {γ : ℝ | 1 ≤ γ ∧ standaloneProfile ⇑E γ = 0}.Nonempty := ⟨γ₀, h1, h0⟩
  refine ⟨le_csInf hne fun γ hγ => hγ.1, ?_⟩
  intro ρ σ M hρ hσ hM
  have eσ := effectProb_nonneg M (E σ) hM (dens_chan E hE hσ).1
  unfold pureFactor
  rcases eσ.eq_or_lt with h | h
  · have : ∀ γ ∈ {γ : ℝ | 1 ≤ γ ∧ standaloneProfile ⇑E γ = 0}, effectProb M (E ρ) ≤ 0 := by
      intro γ hγ
      have := pure_bound E hE γ hγ.1 hγ.2 ρ σ M hρ hσ hM
      rw [← h] at this; simpa using this
    obtain ⟨γ, hγ⟩ := hne
    rw [← h]; simpa using this γ hγ
  · have : effectProb M (E ρ) / effectProb M (E σ) ≤
        sInf {γ : ℝ | 1 ≤ γ ∧ standaloneProfile ⇑E γ = 0} := by
      refine le_csInf hne fun γ hγ => ?_
      rw [div_le_iff₀ h]
      exact pure_bound E hE γ hγ.1 hγ.2 ρ σ M hρ hσ hM
    rwa [div_le_iff₀ h] at this

theorem scale_effect (N : Matrix Qubit Qubit ℂ) (hN : N.PosSemidef) :
    ∃ c : ℝ, 0 < c ∧ IsEffect (((c⁻¹ : ℝ) : ℂ) • N) := by
  obtain ⟨U, hU1, hU2, hs⟩ := GuanQinQDP.Dev.Transport.spec N hN.isHermitian
  have hev := hN.eigenvalues_nonneg
  generalize hN.isHermitian.eigenvalues = ev at hs hev
  set c : ℝ := ∑ k, ev k + 1 with hc
  have hsum : 0 ≤ ∑ k, ev k := Finset.sum_nonneg fun k _ => hev k
  have hcpos : 0 < c := by linarith
  have hcle : ∀ k, ev k ≤ c := fun k => by
    have := Finset.single_le_sum (f := ev) (fun k _ => hev k) (Finset.mem_univ k)
    linarith
  refine ⟨c, hcpos, ?_, ?_⟩
  · exact hN.smul (by
      rw [Complex.nonneg_iff]; simp [inv_nonneg.mpr hcpos.le])
  · have e : (U * Matrix.diagonal (fun k => ((c - ev k : ℝ) : ℂ)) * Uᴴ) =
          (c : ℂ) • (1 : Matrix Qubit Qubit ℂ) - N := by
      conv_rhs => rw [hs]
      have : Matrix.diagonal (fun k => ((c - ev k : ℝ) : ℂ)) =
          (c : ℂ) • (1 : Matrix Qubit Qubit ℂ) -
            Matrix.diagonal (fun k => ((ev k : ℝ) : ℂ)) := by
        ext a b
        by_cases hab : a = b
        · subst hab; simp
        · simp [hab]
      rw [this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU2]
    have h1 : (1 : Matrix Qubit Qubit ℂ) - ((c⁻¹ : ℝ) : ℂ) • N =
        ((c⁻¹ : ℝ) : ℂ) • (U * Matrix.diagonal (fun k => ((c - ev k : ℝ) : ℂ)) * Uᴴ) := by
      rw [e, smul_sub, smul_smul]
      have : ((c⁻¹ : ℝ) : ℂ) * (c : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, inv_mul_cancel₀ hcpos.ne']; simp
      rw [this, one_smul]
    rw [h1]
    refine Matrix.PosSemidef.smul ?_ ?_
    · exact (Matrix.PosSemidef.diagonal (fun k => by
        show (0 : ℂ) ≤ _
        rw [Complex.nonneg_iff]; simp [hcle k])).mul_mul_conjTranspose_same U
    · rw [Complex.nonneg_iff]; simp [inv_nonneg.mpr hcpos.le]


theorem trace_vec {ι : Type} [Fintype ι] (B : Matrix ι ι ℂ) (v : ι → ℂ) :
    (B * Matrix.vecMulVec v (star v)).trace = star v ⬝ᵥ B.mulVec v := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Pi.star_apply]
  ring

theorem eig_unit {ι : Type} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℂ} (h : B.IsHermitian) (k : ι) :
    star (⇑(h.eigenvectorBasis k)) ⬝ᵥ (⇑(h.eigenvectorBasis k)) = 1 := by
  have h1 := (h.eigenvectorBasis.orthonormal).1 k
  have h2 : inner ℂ (h.eigenvectorBasis k) (h.eigenvectorBasis k) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, h1]; simp
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h2
  rw [dotProduct_comm]; exact h2

theorem pb_spectral (E : QMap) (hE : IsQuantumChannel E)
    (hfin : ∃ γ₀ : ℝ, 1 ≤ γ₀ ∧ standaloneProfile ⇑E γ₀ = 0) :
    SpectralRatioLe (pb E) (pureFactor ⇑E) := by
  intro N hN h
  obtain ⟨hr1, hbound⟩ := pure_factor_spec E hE hfin
  obtain ⟨c, hc, heff⟩ := scale_effect N hN
  set r := pureFactor ⇑E
  have prob : ∀ k, effectProb (((c⁻¹ : ℝ) : ℂ) • N)
      (E (Matrix.vecMulVec (⇑(h.eigenvectorBasis k)) (star ⇑(h.eigenvectorBasis k)))) =
      c⁻¹ * h.eigenvalues k := by
    intro k
    set u : Qubit → ℂ := ⇑(h.eigenvectorBasis k)
    unfold effectProb
    rw [Matrix.smul_mul, Matrix.trace_smul, ← pb_trace, trace_vec]
    have e1 : (pb E) N *ᵥ u = (h.eigenvalues k : ℂ) • u := h.mulVec_eigenvectorBasis k
    rw [e1, dotProduct_smul, eig_unit h k]
    simp [Complex.re_ofReal_mul]
  have dens : ∀ k, IsDensityMatrix
      (Matrix.vecMulVec (⇑(h.eigenvectorBasis k)) (star ⇑(h.eigenvectorBasis k))) := by
    intro k
    refine ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
    have := trace_vec (1 : Matrix Qubit Qubit ℂ) (⇑(h.eigenvectorBasis k))
    rw [Matrix.one_mul, Matrix.one_mulVec] at this
    rw [this]; exact eig_unit h k
  have key : ∀ k l, h.eigenvalues k ≤ r * h.eigenvalues l := by
    intro k l
    have := hbound _ _ _ (dens k) (dens l) heff
    rw [prob, prob] at this
    have h2 : c⁻¹ * h.eigenvalues k ≤ c⁻¹ * (r * h.eigenvalues l) := by linarith
    exact le_of_mul_le_mul_left h2 (inv_pos.mpr hc)
  obtain ⟨l0, hl0⟩ := exists_eq_ciInf_of_finite (f := h.eigenvalues)
  rw [← hl0]
  exact ciSup_le fun k => key k l0


/-! ### Tensor products and the CP order -/

theorem cp_add {I J : Type} [Fintype I] [Fintype J] (S T : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ)
    (hS : IsCompletelyPositive S) (hT : IsCompletelyPositive T) : IsCompletelyPositive (S + T) := by
  intro r X hX
  have : idTensorSuperop (⇑(S + T)) X = idTensorSuperop (⇑S) X + idTensorSuperop (⇑T) X := by
    ext p q; simp [idTensorSuperop]
  rw [this]; exact (hS r X hX).add (hT r X hX)

theorem cp_smul {I J : Type} [Fintype I] [Fintype J] (c : ℝ) (hc : 0 ≤ c)
    (T : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ) (hT : IsCompletelyPositive T) :
    IsCompletelyPositive ((c : ℂ) • T) := by
  intro r X hX
  have : idTensorSuperop (⇑((c : ℂ) • T)) X = (c : ℂ) • idTensorSuperop (⇑T) X := by
    ext p q; simp [idTensorSuperop]
  rw [this]
  exact (hT r X hX).smul (by rw [Complex.nonneg_iff]; simpa using hc)

theorem cp_zero' {I J : Type} [Fintype I] [Fintype J] :
    IsCompletelyPositive (0 : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ) := by
  intro r X _
  have h : idTensorSuperop (0 : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ) X = 0 := rfl
  rw [h]; exact Matrix.PosSemidef.zero

theorem prod_upd {n : ℕ} (Φ : Fin n → QMap) (a : Fin n) (Ψ : QMap) (x x' y y' : Fin n → Qubit) :
    ∏ j, (Function.update Φ a Ψ j) (Matrix.single (x j) (x' j) 1) (y j) (y' j) =
      Ψ (Matrix.single (x a) (x' a) 1) (y a) (y' a) *
        ∏ j ∈ Finset.univ.erase a, Φ j (Matrix.single (x j) (x' j) 1) (y j) (y' j) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
  simp only [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem piLin_update_sub {n : ℕ} (Φ : Fin n → QMap) (a : Fin n) (Ψ Ψ' : QMap) :
    piLin (Function.update Φ a (Ψ - Ψ')) = piLin (Function.update Φ a Ψ) - piLin (Function.update Φ a Ψ') := by
  ext X y y'
  rw [LinearMap.sub_apply, Matrix.sub_apply, piLin_apply, piLin_apply, piLin_apply,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [prod_upd, prod_upd, prod_upd]
  simp only [LinearMap.sub_apply, Matrix.sub_apply]
  ring

theorem piLin_update_smul {n : ℕ} (Φ : Fin n → QMap) (a : Fin n) (c : ℂ) (Ψ : QMap) :
    piLin (Function.update Φ a (c • Ψ)) = c • piLin (Function.update Φ a Ψ) := by
  ext X y y'
  rw [LinearMap.smul_apply, Matrix.smul_apply, piLin_apply, piLin_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [prod_upd, prod_upd]
  simp only [LinearMap.smul_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem family_ins {n : ℕ} (P Q : Fin n → QMap) (S : Finset (Fin n)) (a : Fin n) (ha : a ∉ S) :
    (fun j => if j ∈ insert a S then P j else Q j) =
      Function.update (fun j => if j ∈ S then P j else Q j) a (P a) := by
  funext j
  by_cases h : j = a
  · subst h; simp
  · simp [Function.update_of_ne h, h]

theorem family_ins' {n : ℕ} (P Q : Fin n → QMap) (S : Finset (Fin n)) (a : Fin n) (ha : a ∉ S) :
    (fun j => if j ∈ S then P j else Q j) =
      Function.update (fun j => if j ∈ S then P j else Q j) a (Q a) := by
  funext j
  by_cases h : j = a
  · subst h; simp [ha]
  · simp [Function.update_of_ne h]

theorem tensor_order_lower {n : ℕ} (Λ Φ : Fin n → QMap) (hΛ : ∀ j, IsCompletelyPositive (Λ j))
    (hΦ : ∀ j, IsCompletelyPositive (Φ j)) (h1 : ∀ j, IsCompletelyPositive (Φ j - Λ j)) :
    IsCompletelyPositive (piLin Φ - piLin Λ) := by
  have key : ∀ S : Finset (Fin n),
      IsCompletelyPositive (piLin (fun j => if j ∈ S then Φ j else Λ j) - piLin Λ) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using (cp_zero' : IsCompletelyPositive (0 : Mat n →ₗ[ℂ] Mat n))
    | insert a S ha ih =>
      have e : piLin (fun j => if j ∈ insert a S then Φ j else Λ j) - piLin Λ =
          piLin (Function.update (fun j => if j ∈ S then Φ j else Λ j) a (Φ a - Λ a)) +
            (piLin (fun j => if j ∈ S then Φ j else Λ j) - piLin Λ) := by
        rw [family_ins Φ Λ S a ha, piLin_update_sub]
        have := family_ins' Φ Λ S a ha
        rw [← this]; abel
      rw [e]
      refine cp_add _ _ (piLin_cp _ fun j => ?_) ih
      by_cases hj : j = a
      · subst hj; simpa using h1 j
      · rw [Function.update_of_ne hj]
        by_cases hS : j ∈ S <;> simp [hS, hΦ, hΛ]
  simpa using key Finset.univ

theorem tensor_order_upper {n : ℕ} (Λ Φ : Fin n → QMap) (c : Fin n → ℝ) (hc : ∀ j, 0 ≤ c j)
    (hΛ : ∀ j, IsCompletelyPositive (Λ j))
    (hΦ : ∀ j, IsCompletelyPositive (Φ j))
    (h2 : ∀ j, IsCompletelyPositive (((c j : ℝ) : ℂ) • Λ j - Φ j)) :
    IsCompletelyPositive ((((∏ j, c j : ℝ)) : ℂ) • piLin Λ - piLin Φ) := by
  have key : ∀ S : Finset (Fin n),
      IsCompletelyPositive ((((∏ j ∈ S, c j : ℝ)) : ℂ) • piLin (fun j => if j ∈ S then Λ j else Φ j)
        - piLin Φ) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using (cp_zero' : IsCompletelyPositive (0 : Mat n →ₗ[ℂ] Mat n))
    | insert a S ha ih =>
      have hcS : 0 ≤ ∏ j ∈ S, c j := Finset.prod_nonneg fun j _ => hc j
      have e : (((∏ j ∈ insert a S, c j : ℝ)) : ℂ) •
            piLin (fun j => if j ∈ insert a S then Λ j else Φ j) - piLin Φ =
          (((∏ j ∈ S, c j : ℝ)) : ℂ) • piLin (Function.update (fun j => if j ∈ S then Λ j else Φ j) a
            (((c a : ℝ) : ℂ) • Λ a - Φ a)) +
          ((((∏ j ∈ S, c j : ℝ)) : ℂ) • piLin (fun j => if j ∈ S then Λ j else Φ j) - piLin Φ) := by
        rw [family_ins Λ Φ S a ha, piLin_update_sub, piLin_update_smul, Finset.prod_insert ha]
        have := family_ins' Λ Φ S a ha
        rw [← this]
        push_cast
        module
      rw [e]
      refine cp_add _ _ (cp_smul _ hcS _ (piLin_cp _ fun j => ?_)) ih
      by_cases hj : j = a
      · subst hj; simpa using h2 j
      · rw [Function.update_of_ne hj]
        by_cases hS : j ∈ S <;> simp [hS, hΦ, hΛ]
  simpa using key Finset.univ


/-! ### Heisenberg expansion of a tensor product with measure-and-prepare factors -/

open GuanQinQDP.Dev.Transport.PartA (sum_split symm_i symm_ne)

abbrev Kt {n : ℕ} (i : Fin n) (m : Fin n → ℕ) : Type := (j : {j : Fin n // j ≠ i}) → Fin (m j.1)

def emb {n : ℕ} (i : Fin n) (a : Qubit) (r : Cc n i) : Fin n → Qubit := (splitEquiv i).symm (a, r)

noncomputable def contr {n : ℕ} (i : Fin n) (τ : Matrix (Cc n i) (Cc n i) ℂ) (Y : Mat n) :
    Matrix Qubit Qubit ℂ :=
  Matrix.of fun a a' => ∑ r, ∑ r', Y (emb i a r) (emb i a' r') * τ r' r

def kronK {n : ℕ} (i : Fin n) (m : Fin n → ℕ) (P : (j : Fin n) → Fin (m j) → Matrix Qubit Qubit ℂ)
    (k : Kt i m) : Matrix (Cc n i) (Cc n i) ℂ :=
  Matrix.of fun r r' => ∏ j : {j : Fin n // j ≠ i}, P j.1 (k j) (r j) (r' j)

theorem trace_single_mul (τ : Matrix Qubit Qubit ℂ) (a b : Qubit) :
    (τ * Matrix.single a b 1).trace = τ b a := by
  fin_cases a <;> fin_cases b <;> simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two]

theorem phi_expand {n : ℕ} (i : Fin n) (Φ : Fin n → QMap) (m : Fin n → ℕ)
    (τ F : (j : Fin n) → Fin (m j) → Matrix Qubit Qubit ℂ)
    (hΦ : ∀ j, j ≠ i → ∀ N, Φ j N = ∑ x, ((τ j x * N).trace) • F j x) (M : Mat n)
    (y y' : Fin n → Qubit) :
    piLin Φ M y y' = ∑ k : Kt i m, Φ i (contr i (kronK i m τ k) M) (y i) (y' i) *
      kronK i m F k (fun j => y j.1) (fun j => y' j.1) := by
  classical
  have hfac : ∀ (x x' : Fin n → Qubit),
      ∏ j, Φ j (Matrix.single (x j) (x' j) 1) (y j) (y' j) =
      ∑ k : Kt i m, Φ i (Matrix.single (x i) (x' i) 1) (y i) (y' i) *
        ((∏ j : {j : Fin n // j ≠ i}, τ j.1 (k j) (x' j.1) (x j.1)) *
         (∏ j : {j : Fin n // j ≠ i}, F j.1 (k j) (y j.1) (y' j.1))) := by
    intro x x'
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, ← Finset.mul_sum]
    congr 1
    have : ∀ j : {j : Fin n // j ≠ i}, Φ j.1 (Matrix.single (x j.1) (x' j.1) 1) (y j.1) (y' j.1) =
        ∑ q : Fin (m j.1), τ j.1 q (x' j.1) (x j.1) * F j.1 q (y j.1) (y' j.1) := by
      intro j
      rw [hΦ j.1 j.2]
      simp only [Matrix.sum_apply, Matrix.smul_apply, trace_single_mul, smul_eq_mul]
    simp only [this]
    rw [Fintype.prod_sum (fun (j : {j : Fin n // j ≠ i}) (q : Fin (m j.1)) =>
      τ j.1 q (x' j.1) (x j.1) * F j.1 q (y j.1) (y' j.1))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.prod_mul_distrib]
  rw [piLin_apply]
  have e0 : ∀ x x' : Fin n → Qubit, M x x' * ∏ j, Φ j (Matrix.single (x j) (x' j) 1) (y j) (y' j) =
      ∑ k : Kt i m, M x x' * (Φ i (Matrix.single (x i) (x' i) 1) (y i) (y' i) *
        ((∏ j : {j : Fin n // j ≠ i}, τ j.1 (k j) (x' j.1) (x j.1)) *
         (∏ j : {j : Fin n // j ≠ i}, F j.1 (k j) (y j.1) (y' j.1)))) := by
    intro x x'
    rw [hfac, Finset.mul_sum]
  simp only [e0]
  have e1 : ∀ g : (Fin n → Qubit) → Kt i m → ℂ,
      ∑ x' : Fin n → Qubit, ∑ k : Kt i m, g x' k = ∑ k : Kt i m, ∑ x' : Fin n → Qubit, g x' k :=
    fun g => Finset.sum_comm
  simp only [e1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [linear_expand' (Φ i) (contr i (kronK i m τ k) M)]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, contr, kronK, Matrix.of_apply,
    Finset.sum_mul]
  simp only [sum_split i]
  simp only [symm_i, symm_ne]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun r _ => ?_
  refine Finset.sum_congr rfl fun r' _ => ?_
  simp only [emb]
  ring


/-! ### Positivity of the pieces -/

open GuanQinQDP.Dev.Transport.PartA (factor)

theorem kronK_psd {n : ℕ} (i : Fin n) (m : Fin n → ℕ)
    (P : (j : Fin n) → Fin (m j) → Matrix Qubit Qubit ℂ) (hP : ∀ j, j ≠ i → ∀ x, (P j x).PosSemidef)
    (k : Kt i m) : (kronK i m P k).PosSemidef := by
  classical
  have hG : ∀ j : {j : Fin n // j ≠ i}, ∃ G : Matrix Qubit Qubit ℂ, P j.1 (k j) = Gᴴ * G :=
    fun j => factor _ (hP j.1 j.2 (k j))
  choose G hG using hG
  have : kronK i m P k = (Matrix.of fun (s : {j : Fin n // j ≠ i} → Qubit) (r : Cc n i) =>
      ∏ j, G j (s j) (r j))ᴴ * (Matrix.of fun (s : {j : Fin n // j ≠ i} → Qubit) (r : Cc n i) =>
      ∏ j, G j (s j) (r j)) := by
    ext r r'
    simp only [kronK, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    have e : ∀ j : {j : Fin n // j ≠ i}, P j.1 (k j) (r j) (r' j) =
        ∑ s : Qubit, star (G j s (r j)) * G j s (r' j) := by
      intro j; rw [hG j]; simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp only [e]
    rw [Fintype.prod_sum (fun (j : {j : Fin n // j ≠ i}) (s : Qubit) =>
      star (G j s (r j)) * G j s (r' j))]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.prod_mul_distrib, star_prod]
  rw [this]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem kronK_trace {n : ℕ} (i : Fin n) (m : Fin n → ℕ)
    (P : (j : Fin n) → Fin (m j) → Matrix Qubit Qubit ℂ) (k : Kt i m) :
    (kronK i m P k).trace = ∏ j : {j : Fin n // j ≠ i}, (P j.1 (k j)).trace := by
  classical
  simp only [Matrix.trace, Matrix.diag, kronK, Matrix.of_apply]
  rw [Fintype.prod_sum (fun (j : {j : Fin n // j ≠ i}) (s : Qubit) => P j.1 (k j) s s)]

theorem sum5 {S A R : Type} [Fintype S] [Fintype A] [Fintype R] (f : S → A → R → A → R → ℂ) :
    ∑ s, ∑ a, ∑ r, ∑ a', ∑ r', f s a r a' r' = ∑ a, ∑ a', ∑ r, ∑ r', ∑ s, f s a r a' r' := by
  calc ∑ s, ∑ a, ∑ r, ∑ a', ∑ r', f s a r a' r' = ∑ a, ∑ s, ∑ r, ∑ a', ∑ r', f s a r a' r' :=
        Finset.sum_comm
    _ = ∑ a, ∑ r, ∑ s, ∑ a', ∑ r', f s a r a' r' :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ r, ∑ a', ∑ s, ∑ r', f s a r a' r' :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => Finset.sum_comm
    _ = ∑ a, ∑ r, ∑ a', ∑ r', ∑ s, f s a r a' r' :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ =>
          Finset.sum_congr rfl fun a' _ => Finset.sum_comm
    _ = ∑ a, ∑ a', ∑ r, ∑ r', ∑ s, f s a r a' r' :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm

theorem contr_psd {n : ℕ} (i : Fin n) (τ : Matrix (Cc n i) (Cc n i) ℂ) (hτ : τ.PosSemidef)
    (Y : Mat n) (hY : Y.PosSemidef) : (contr i τ Y).PosSemidef := by
  classical
  obtain ⟨G, hG⟩ := factor τ hτ
  apply psd_of_forms
  intro w
  set v : (Cc n i) → (Fin n → Qubit) → ℂ := fun s x => w (x i) * star (G s (fun j => x j.1)) with hv
  have key : star w ⬝ᵥ (contr i τ Y).mulVec w = ∑ s : Cc n i, star (v s) ⬝ᵥ Y.mulVec (v s) := by
    have e1 : ∀ s : Cc n i, star (v s) ⬝ᵥ Y.mulVec (v s) =
        ∑ a, ∑ r, ∑ a', ∑ r', star (w a) * G s r * Y (emb i a r) (emb i a' r') *
          (w a' * star (G s r')) := by
      intro s
      simp only [dotProduct, Matrix.mulVec, hv, Pi.star_apply, sum_split i, symm_i, symm_ne, emb,
        Finset.mul_sum, star_mul', star_star]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => ?_
      refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun r' _ => ?_
      ring
    simp only [e1, sum5]
    subst hG
    simp only [dotProduct, Matrix.mulVec, contr, Matrix.of_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul, Pi.star_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [key]
  exact Finset.sum_nonneg fun s _ => hY.dotProduct_mulVec_nonneg (v s)


theorem sum4 {A R : Type} [Fintype A] [Fintype R] (f : A → R → A → R → ℂ) :
    ∑ a, ∑ r, ∑ a', ∑ r', f a r a' r' = ∑ a, ∑ a', ∑ r', ∑ r, f a r a' r' := by
  refine Finset.sum_congr rfl fun a _ => ?_
  calc ∑ r, ∑ a', ∑ r', f a r a' r' = ∑ a', ∑ r, ∑ r', f a r a' r' := Finset.sum_comm
    _ = ∑ a', ∑ r', ∑ r, f a r a' r' :=
        Finset.sum_congr rfl fun a' _ => Finset.sum_comm

theorem trace_expand {n : ℕ} (i : Fin n) (Φ : Fin n → QMap) (m : Fin n → ℕ)
    (τ F : (j : Fin n) → Fin (m j) → Matrix Qubit Qubit ℂ)
    (hΦ : ∀ j, j ≠ i → ∀ N, Φ j N = ∑ x, ((τ j x * N).trace) • F j x) (M Z : Mat n) :
    (piLin Φ M * Z).trace = ∑ k : Kt i m,
      (Φ i (contr i (kronK i m τ k) M) * contr i (kronK i m F k) Z).trace := by
  classical
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, phi_expand i Φ m τ F hΦ,
    Finset.sum_mul]
  have e1 : ∀ g : (Fin n → Qubit) → (Fin n → Qubit) → Kt i m → ℂ,
      ∑ y, ∑ y', ∑ k, g y y' k = ∑ k, ∑ y, ∑ y', g y y' k := by
    intro g
    simp only [Finset.sum_comm (s := (Finset.univ : Finset (Fin n → Qubit))) (t := (Finset.univ : Finset (Kt i m)))]
  simp only [e1]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [sum_split i, symm_i, symm_ne, contr, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  rw [sum4]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
  refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun r _ => ?_
  simp only [kronK, Matrix.of_apply, emb]
  ring


theorem emb_inj {n : ℕ} (i : Fin n) {a b : Qubit} {r s : Cc n i} (h : emb i a r = emb i b s) :
    a = b ∧ r = s := by
  have := (splitEquiv i).symm.injective h
  simpa using this

theorem contr_one {n : ℕ} (i : Fin n) (τ : Matrix (Cc n i) (Cc n i) ℂ) :
    contr i τ 1 = τ.trace • (1 : Matrix Qubit Qubit ℂ) := by
  classical
  ext a a'
  simp only [contr, Matrix.of_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.trace,
    Matrix.diag, smul_eq_mul]
  by_cases h : a = a'
  · subst h
    simp only [if_true, mul_one]
    have : ∀ r r' : Cc n i, ((if emb i a r = emb i a r' then (1 : ℂ) else 0) * τ r' r) =
        if r = r' then τ r' r else 0 := by
      intro r r'
      by_cases hr : r = r'
      · subst hr; simp
      · have : emb i a r ≠ emb i a r' := fun h => hr (emb_inj i h).2
        simp [this, hr]
    simp only [this]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp
  · simp only [h, if_false, mul_zero]
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun r' _ => ?_
    have : emb i a r ≠ emb i a' r' := fun h' => h (emb_inj i h').1
    simp [this]

theorem contr_sub {n : ℕ} (i : Fin n) (τ : Matrix (Cc n i) (Cc n i) ℂ) (Y Z : Mat n) :
    contr i τ (Y - Z) = contr i τ Y - contr i τ Z := by
  ext a a'
  simp only [contr, Matrix.of_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem contr_trace_eq {n : ℕ} (i : Fin n) (τ : Matrix (Cc n i) (Cc n i) ℂ) {ρ σ : Mat n}
    (h : traceLeft (splitAt i ρ) = traceLeft (splitAt i σ)) :
    (contr i τ ρ).trace = (contr i τ σ).trace := by
  have key : ∀ X : Mat n, (contr i τ X).trace =
      ∑ r, ∑ r', traceLeft (splitAt i X) r r' * τ r' r := by
    intro X
    simp only [contr, Matrix.trace, Matrix.diag, Matrix.of_apply, traceLeft, splitAt,
      Matrix.reindex_apply, Matrix.submatrix_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rfl
  rw [key ρ, key σ, h]


theorem trace_single_mul' (N : Matrix Qubit Qubit ℂ) (u v : Qubit) :
    (Matrix.single u v (1 : ℂ) * N).trace = N v u := by
  fin_cases u <;> fin_cases v <;>
    simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two]

theorem pb_pi {n : ℕ} (A : Fin n → QMap) (M : Mat n) :
    piLin (fun j => pb (A j)) M = pullback (⇑(piLin A)) M := by
  ext a b
  rw [pullback, Matrix.of_apply, piLin_apply]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
  have : (piLin A) (Matrix.single b a 1) x' x = ∏ j, A j (Matrix.single (b j) (a j) 1) (x' j) (x j) :=
    piLin_single A b a x' x
  show _ = M x x' * (piLin A) (Matrix.single b a 1) x' x
  rw [this]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [pb_apply, pullback, Matrix.of_apply]
  simpa [Matrix.trace, Matrix.mul_apply] using trace_single_mul' (A j (Matrix.single (b j) (a j) 1)) (x j) (x' j)


theorem effectProb_smul {ι : Type} [Fintype ι] (N Z : Matrix ι ι ℂ) (c : ℝ) :
    effectProb N ((c : ℂ) • Z) = c * effectProb N Z := by
  unfold effectProb
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

theorem effectProb_zero {ι : Type} [Fintype ι] (N : Matrix ι ι ℂ) : effectProb N 0 = 0 := by
  simp [effectProb]

theorem hpriv_scaled (A : QMap) (γ δ : ℝ)
    (hpriv : ∀ ρ σ M : Matrix Qubit Qubit ℂ, IsDensityMatrix ρ → IsDensityMatrix σ → IsEffect M →
      effectProb M (A ρ) ≤ γ * effectProb M (A σ) + δ)
    (N : Matrix Qubit Qubit ℂ) (hN : IsEffect N) (X Y : Matrix Qubit Qubit ℂ)
    (hX : X.PosSemidef) (hY : Y.PosSemidef) (ht : X.trace = Y.trace) :
    effectProb N (A X) ≤ γ * effectProb N (A Y) + δ * X.trace.re := by
  have hXt := hX.trace_nonneg
  have hre : X.trace = ((X.trace.re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using ((Complex.nonneg_iff.mp hXt).2).symm
  rcases (Complex.nonneg_iff.mp hXt).1.eq_or_lt with h0 | hpos
  · have hX0 : X = 0 := (hX.trace_eq_zero_iff).1 (by rw [hre, ← h0]; simp)
    have hY0 : Y = 0 := (hY.trace_eq_zero_iff).1 (by rw [← ht, hre, ← h0]; simp)
    subst hX0; subst hY0
    simp [effectProb_zero]
  · set t := X.trace.re with ht'
    have hX' : IsDensityMatrix (((t⁻¹ : ℝ) : ℂ) • X) := by
      refine ⟨hX.smul (by rw [Complex.nonneg_iff]; simp [inv_nonneg.mpr hpos.le]), ?_⟩
      rw [Matrix.trace_smul, hre, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne']; simp
    have hY' : IsDensityMatrix (((t⁻¹ : ℝ) : ℂ) • Y) := by
      refine ⟨hY.smul (by rw [Complex.nonneg_iff]; simp [inv_nonneg.mpr hpos.le]), ?_⟩
      rw [Matrix.trace_smul, ← ht, hre, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne']; simp
    have := hpriv _ _ N hX' hY' hN
    rw [map_smul, map_smul, effectProb_smul, effectProb_smul] at this
    have h2 := mul_le_mul_of_nonneg_left this hpos.le
    have e : t * (t⁻¹ * effectProb N (A X)) = effectProb N (A X) := by field_simp
    have e2 : t * (γ * (t⁻¹ * effectProb N (A Y)) + δ) = γ * effectProb N (A Y) + δ * t := by
      field_simp
    linarith


theorem reg_data (A : QMap) (hA : IsQuantumChannel A)
    (hfin : ∃ γ₀ : ℝ, 1 ≤ γ₀ ∧ standaloneProfile ⇑A γ₀ = 0) :
    ∃ (m : ℕ) (τ F : Fin m → Matrix Qubit Qubit ℂ) (T : QMap),
      (∀ x, IsDensityMatrix (τ x)) ∧ (∀ x, (F x).PosSemidef) ∧
      (∀ N, T N = ∑ x, ((τ x * N).trace) • F x) ∧
      IsCompletelyPositive (T - pb A) ∧
      IsCompletelyPositive (((gcost (pureFactor ⇑A) : ℝ) : ℂ) • pb A - T) := by
  obtain ⟨hr1, -⟩ := pure_factor_spec A hA hfin
  have h := (measure_prepare_sandwich.1) (pb A) (pb_cp A hA.1) (pb_unital A hA.2)
    (pureFactor ⇑A) hr1 (pb_spectral A hA hfin)
  obtain ⟨T, ⟨m, τ, F, hτ, hF, hT⟩, h1, h2⟩ := h
  exact ⟨m, τ, F, T, hτ, hF, hT, h1, h2⟩

theorem pullback_one_of_tp {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (hF : ∀ X, (F X).trace = X.trace) :
    pullback (⇑F) (1 : Matrix ι ι ℂ) = 1 := by
  ext a b
  simp only [pullback, Matrix.of_apply, Matrix.one_mul, hF]
  by_cases h : a = b
  · subst h; simp [Matrix.trace, Matrix.single_apply]
  · simp [Matrix.trace, Matrix.single_apply, h]

theorem pos_part {ι : Type} [Fintype ι] [DecidableEq ι]
    (Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (hΨ : IsCompletelyPositive Ψ)
    (Q ρ : Matrix ι ι ℂ) (hQ : Q.PosSemidef) (hρ : ρ.PosSemidef) : 0 ≤ (Ψ Q * ρ).trace.re :=
  GuanQinQDP.Dev.Transport.trace_mul_re_nonneg _ _ (cp_pos Ψ hΨ Q hQ) hρ

theorem arith (γ δ G pρ pσ qρ qσ w : ℝ) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (a : pρ ≤ qρ) (b : qσ ≤ G * pσ) (c : w - qρ ≤ G * (1 - pρ)) (d : qρ ≤ γ * qσ + δ * w) :
    pρ * (1 + (G - 1) * δ) ≤ γ * G * pσ + G * δ := by
  have s1 : (1 - δ) * pρ ≤ (1 - δ) * qρ := mul_le_mul_of_nonneg_left a (by linarith)
  have s2 : γ * qσ ≤ γ * (G * pσ) := mul_le_mul_of_nonneg_left b hγ
  have s3 : δ * (w - qρ) ≤ δ * (G * (1 - pρ)) := mul_le_mul_of_nonneg_left c hδ
  nlinarith


theorem main_ineq {n : ℕ} (A : Fin n → QMap) (hA : ∀ j, IsQuantumChannel (A j)) (i : Fin n)
    (γ δ : ℝ) (hγ : 0 < γ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hpriv : ∀ ρ σ M : Matrix Qubit Qubit ℂ, IsDensityMatrix ρ → IsDensityMatrix σ → IsEffect M →
      effectProb M (A i ρ) ≤ γ * effectProb M (A i σ) + δ)
    (hfin : ∀ j, j ≠ i → ∃ γ₀ : ℝ, 1 ≤ γ₀ ∧ standaloneProfile ⇑(A j) γ₀ = 0)
    (ρ σ : Mat n) (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hm : traceLeft (splitAt i ρ) = traceLeft (splitAt i σ)) (M : Mat n) (hM : IsEffect M) :
    effectProb M (tensorChannel A ρ) * (1 + (compCost A i - 1) * δ) ≤
      γ * compCost A i * effectProb M (tensorChannel A σ) + compCost A i * δ := by
  have hreg : ∀ j, ∃ (m : ℕ) (τ F : Fin m → Matrix Qubit Qubit ℂ) (T : QMap), j ≠ i →
      ((∀ x, IsDensityMatrix (τ x)) ∧ (∀ x, (F x).PosSemidef) ∧
      (∀ N, T N = ∑ x, ((τ x * N).trace) • F x) ∧
      IsCompletelyPositive (T - pb (A j)) ∧
      IsCompletelyPositive (((gcost (pureFactor ⇑(A j)) : ℝ) : ℂ) • pb (A j) - T)) := by
    intro j
    by_cases h : j = i
    · exact ⟨0, fun _ => 0, fun _ => 0, 0, fun hh => absurd h hh⟩
    · obtain ⟨m, τ, F, T, h1⟩ := reg_data (A j) (hA j) (hfin j h)
      exact ⟨m, τ, F, T, fun _ => h1⟩
  choose m τ F T hT using hreg
  let Φ : Fin n → QMap := fun j => if j = i then pb (A i) else T j
  let Λ : Fin n → QMap := fun j => pb (A j)
  let c : Fin n → ℝ := fun j => if j ≠ i then gcost (pureFactor ⇑(A j)) else 1
  have hc0 : ∀ j, 0 ≤ c j := by
    intro j; by_cases h : j = i
    · simp [c, h]
    · simp only [c, h, ne_eq, not_false_eq_true, if_true]
      exact le_trans zero_le_one (le_max_left _ _)
  have hG : ∏ j, c j = compCost A i := by
    unfold compCost
    rw [Finset.prod_filter]
  have hΦi : Φ i = pb (A i) := by simp [Φ]
  have hΦne : ∀ j, j ≠ i → Φ j = T j := fun j hj => by simp [Φ, hj]
  have hΦcp : ∀ j, IsCompletelyPositive (Φ j) := by
    intro j; by_cases h : j = i
    · subst h; rw [hΦi]; exact pb_cp _ (hA _).1
    · rw [hΦne j h]
      have := cp_add (pb (A j)) (T j - pb (A j)) (pb_cp _ (hA j).1) (hT j h).2.2.2.1
      simpa using this
  have hΛcp : ∀ j, IsCompletelyPositive (Λ j) := fun j => pb_cp _ (hA j).1
  have h1 : ∀ j, IsCompletelyPositive (Φ j - Λ j) := by
    intro j; by_cases h : j = i
    · subst h; rw [hΦi]; simpa [Λ] using (cp_zero' : IsCompletelyPositive (0 : QMap))
    · rw [hΦne j h]; exact (hT j h).2.2.2.1
  have h2 : ∀ j, IsCompletelyPositive (((c j : ℝ) : ℂ) • Λ j - Φ j) := by
    intro j; by_cases h : j = i
    · subst h; rw [hΦi]; simpa [Λ, c] using (cp_zero' : IsCompletelyPositive (0 : QMap))
    · rw [hΦne j h]; simpa [Λ, c, h] using (hT j h).2.2.2.2
  have low := tensor_order_lower Λ Φ hΛcp hΦcp h1
  have up := tensor_order_upper Λ Φ c hc0 hΛcp hΦcp h2
  rw [hG] at up
  set G := compCost A i with hGdef
  have hΦ' : ∀ j, j ≠ i → ∀ N, Φ j N = ∑ x, ((τ j x * N).trace) • F j x :=
    fun j hj N => by rw [hΦne j hj]; exact (hT j hj).2.2.1 N
  have hp : ∀ (Z : Mat n) (M' : Mat n),
      effectProb M' (tensorChannel A Z) = ((piLin Λ M') * Z).trace.re := by
    intro Z M'
    show (M' * (piLin A) Z).trace.re = _
    rw [show piLin Λ M' = pullback (⇑(piLin A)) M' from pb_pi A M', pullback_trace]
  have hone : piLin Λ 1 = 1 := by
    rw [show piLin Λ 1 = pullback (⇑(piLin A)) 1 from pb_pi A 1]
    exact pullback_one_of_tp (piLin A) (fun X => GuanQinQDP.Dev.Transport.PartA.piLin_trace A
      (fun j => (hA j).2) X)
  have trone : ∀ Z : Mat n, IsDensityMatrix Z → (1 * Z).trace.re = 1 := by
    intro Z hZ; rw [Matrix.one_mul, hZ.2]; simp
  -- the inequalities from the CP order
  have ia : ((piLin Λ M) * ρ).trace.re ≤ ((piLin Φ M) * ρ).trace.re := by
    have := pos_part _ low M ρ hM.1 hρ.1
    simp only [LinearMap.sub_apply, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at this
    linarith
  have ib : ((piLin Φ M) * σ).trace.re ≤ G * ((piLin Λ M) * σ).trace.re := by
    have := pos_part _ up M σ hM.1 hσ.1
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul] at this
    linarith
  have ic : ((piLin Φ 1) * ρ).trace.re - ((piLin Φ M) * ρ).trace.re ≤
      G * (1 - ((piLin Λ M) * ρ).trace.re) := by
    have := pos_part _ up (1 - M) ρ hM.2 hρ.1
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, hone, Matrix.sub_mul,
      Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Complex.sub_re,
      Complex.re_ofReal_mul, trone ρ hρ] at this
    linarith
  have id' : ((piLin Φ M) * ρ).trace.re ≤ γ * ((piLin Φ M) * σ).trace.re +
      δ * ((piLin Φ 1) * ρ).trace.re ∧ ((piLin Φ 1) * ρ).trace.re = ((piLin Φ 1) * σ).trace.re := by
    have hτPSD : ∀ k : Kt i m, (kronK i m τ k).PosSemidef :=
      fun k => kronK_psd i m τ (fun j hj x => ((hT j hj).1 x).1) k
    have hτtr : ∀ k : Kt i m, (kronK i m τ k).trace = 1 := by
      intro k; rw [kronK_trace]
      exact Finset.prod_eq_one fun j _ => ((hT j.1 j.2).1 (k j)).2
    have hFPSD : ∀ k : Kt i m, (kronK i m F k).PosSemidef :=
      fun k => kronK_psd i m F (fun j hj x => (hT j hj).2.1 x) k
    have hNeff : ∀ k : Kt i m, IsEffect (contr i (kronK i m τ k) M) := by
      intro k
      refine ⟨contr_psd i _ (hτPSD k) M hM.1, ?_⟩
      have : 1 - contr i (kronK i m τ k) M = contr i (kronK i m τ k) (1 - M) := by
        rw [contr_sub, contr_one, hτtr k, one_smul]
      rw [this]; exact contr_psd i _ (hτPSD k) _ hM.2
    have e1 : ∀ Z : Mat n, ((piLin Φ M) * Z).trace.re =
        ∑ k : Kt i m, effectProb (contr i (kronK i m τ k) M) (A i (contr i (kronK i m F k) Z)) := by
      intro Z
      rw [trace_expand i Φ m τ F hΦ' M Z, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hΦi, pb_trace]; rfl
    have e2 : ∀ Z : Mat n, ((piLin Φ 1) * Z).trace.re =
        ∑ k : Kt i m, (contr i (kronK i m F k) Z).trace.re := by
      intro Z
      rw [trace_expand i Φ m τ F hΦ' 1 Z, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [contr_one, hτtr k, one_smul, hΦi]
      have : pb (A i) 1 = 1 := pb_unital _ (hA i).2
      rw [this, Matrix.one_mul]
    constructor
    · rw [e1 ρ, e1 σ, e2 ρ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      exact hpriv_scaled (A i) γ δ hpriv _ (hNeff k) _ _ (contr_psd i _ (hFPSD k) ρ hρ.1)
        (contr_psd i _ (hFPSD k) σ hσ.1) (contr_trace_eq i _ hm)
    · rw [e2, e2]
      exact Finset.sum_congr rfl fun k _ => by rw [contr_trace_eq i _ hm]
  have key := arith γ δ G _ _ _ _ _ hγ.le hδ hδ1 ia ib ic id'.1
  rw [hp ρ M, hp σ M]
  exact key


theorem exists_dens' (n : ℕ) (i : Fin n) : ∃ ρ : Mat n, IsDensityMatrix ρ := by
  classical
  refine ⟨Matrix.diagonal (fun x => if x = (fun _ => (0 : Qubit)) then 1 else 0), ?_, ?_⟩
  · refine Matrix.PosSemidef.diagonal ?_
    intro p
    show (0 : ℂ) ≤ (if p = (fun _ => (0 : Qubit)) then 1 else 0)
    split_ifs <;> simp
  · simp [Matrix.trace, Matrix.diag_diagonal]

theorem compCost_ge_one {n : ℕ} (A : Fin n → QMap) (i : Fin n) : 1 ≤ compCost A i := by
  unfold compCost
  have := Finset.prod_le_prod (s := Finset.univ.filter (fun j => j ≠ i)) (f := fun _ => (1 : ℝ))
    (g := fun j => gcost (pureFactor ⇑(A j))) (fun _ _ => zero_le_one)
    (fun j _ => le_max_left _ _)
  simpa using this

end GuanQinQDP.Dev.UnrestrictedComp

namespace GuanQinQDP.Restricted.Supplement

open GuanQinQDP.Dev.UnrestrictedComp

theorem chk_unrestricted_composition {n : ℕ}
    (A : Fin n → (Matrix Qubit Qubit ℂ →ₗ[ℂ] Matrix Qubit Qubit ℂ))
    (hA : ∀ j, IsQuantumChannel (A j)) (i : Fin n) (γ δ : ℝ) (hγ : 0 < γ)
    (hpriv : ∀ ρ σ M : Matrix Qubit Qubit ℂ, IsDensityMatrix ρ → IsDensityMatrix σ → IsEffect M →
      effectProb M (A i ρ) ≤ γ * effectProb M (A i σ) + δ)
    (hfin : ∀ j, j ≠ i → ∃ γ₀ : ℝ, 1 ≤ γ₀ ∧ standaloneProfile ⇑(A j) γ₀ = 0) :
    (∀ ρ σ : Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ,
      IsDensityMatrix ρ → IsDensityMatrix σ → traceLeft (splitAt i ρ) = traceLeft (splitAt i σ) →
        ∀ M : Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ, IsEffect M →
          effectProb M (tensorChannel A ρ) ≤
            γ * compCost A i / (1 + (compCost A i - 1) * δ) * effectProb M (tensorChannel A σ) +
              compCost A i * δ / (1 + (compCost A i - 1) * δ)) ∧
    profileAt (allEvents n 2) (tensorChannel A) i
        (γ * compCost A i / (1 + (compCost A i - 1) * δ)) ≤
      compCost A i * δ / (1 + (compCost A i - 1) * δ) := by
  have hδ0 : 0 ≤ δ := by
    obtain ⟨ρ0, hρ0⟩ := GuanQinQDP.Dev.Transport.exists_density
    have := hpriv ρ0 ρ0 0 hρ0 hρ0 ⟨Matrix.PosSemidef.zero, by simpa using Matrix.PosSemidef.one⟩
    simpa [effectProb] using this
  have hG1 := compCost_ge_one A i
  set G := compCost A i with hGdef
  have hD : 0 < 1 + (G - 1) * δ := by nlinarith
  have part1 : ∀ ρ σ : Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ,
      IsDensityMatrix ρ → IsDensityMatrix σ → traceLeft (splitAt i ρ) = traceLeft (splitAt i σ) →
        ∀ M : Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ, IsEffect M →
          effectProb M (tensorChannel A ρ) ≤
            γ * G / (1 + (G - 1) * δ) * effectProb M (tensorChannel A σ) +
              G * δ / (1 + (G - 1) * δ) := by
    intro ρ σ hρ hσ hm M hM
    by_cases hδ1 : δ ≤ 1
    · have := main_ineq A hA i γ δ hγ hδ0 hδ1 hpriv hfin ρ σ hρ hσ hm M hM
      rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ hD]
      linarith
    · push Not at hδ1
      have h1 : effectProb M (tensorChannel A ρ) ≤ 1 :=
        GuanQinQDP.Dev.Transport.effectProb_le_one M _ hM
          (GuanQinQDP.Dev.Transport.dens_chan (GuanQinQDP.Dev.Transport.PartA.piLin A)
            (GuanQinQDP.Dev.Transport.piLin_chan A hA) hρ)
      have h2 : 0 ≤ effectProb M (tensorChannel A σ) :=
        GuanQinQDP.Dev.Transport.effectProb_nonneg M _ hM
          (GuanQinQDP.Dev.Transport.dens_chan (GuanQinQDP.Dev.Transport.PartA.piLin A)
            (GuanQinQDP.Dev.Transport.piLin_chan A hA) hσ).1
      have h3 : 0 ≤ γ * G / (1 + (G - 1) * δ) * effectProb M (tensorChannel A σ) :=
        mul_nonneg (div_nonneg (by positivity) hD.le) h2
      have h4 : 1 ≤ G * δ / (1 + (G - 1) * δ) := by
        rw [le_div_iff₀ hD]; nlinarith
      linarith
  refine ⟨part1, ?_⟩
  unfold profileAt
  apply csSup_le
  · obtain ⟨ρ0, hρ0⟩ := exists_dens' n i
    exact ⟨_, ρ0, ρ0, 0, ⟨Matrix.PosSemidef.zero, by simpa using Matrix.PosSemidef.one⟩, hρ0, hρ0,
      GuanQinQDP.Dev.Transport.nb_refl i ρ0, rfl⟩
  · rintro x ⟨ρ, σ, M, hM, hρ, hσ, hnb, rfl⟩
    have := part1 ρ σ hρ hσ (GuanQinQDP.Dev.Transport.nb_tl i hnb) M hM
    unfold deficit
    linarith

end GuanQinQDP.Restricted.Supplement
end

theorem solution : type_of% @GuanQinQDP.Restricted.Supplement.chk_unrestricted_composition := @GuanQinQDP.Restricted.Supplement.chk_unrestricted_composition
