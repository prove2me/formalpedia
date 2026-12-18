-- Prove2me | solution 1 for RealQT.proposition_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:46:35.223483+00:00
-- url     : https://prove2.me/submissions/2bc403aa-39a8-470b-b9b6-7fe15d2b2972

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar
import Definitions.hex_68.hex_98.Def_RealQT_blockKron
import Definitions.hex_ee.hex_70.Def_RealQT_IsDensity
import Definitions.hex_12.hex_b8.Def_RealQT_stdMap
import Definitions.hex_f1.hex_83.Def_RealQT_nGamma
import Definitions.hex_3c.hex_ed.Def_RealQT_rprodBlocks
import Theorems.hex_97.hex_24.Thm_RealQT_corollary_A_12
import Theorems.hex_a9.hex_f7.Thm_RealQT_proposition_A_7
import Theorems.hex_8d.hex_db.Thm_RealQT_proposition_A_2
import Theorems.hex_7b.hex_cd.Thm_RealQT_proposition_B_3
import Theorems.hex_e1.hex_b2.Thm_RealQT_lemma_A_8

open scoped Kronecker Matrix ComplexOrder

open RealQT

namespace P6Aux

/-- `Re z · Ī⁽ᵐ⁾ + Im z · J̄⁽ᵐ⁾`. -/
noncomputable def rep (m : ℕ) (z : ℂ) : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℝ :=
  z.re • Ibar m + z.im • Jbar m

lemma rep_mul (m : ℕ) (hm : 1 ≤ m) (z w : ℂ) : rep m z * rep m w = rep m (z * w) := by
  have := (proposition_B_3 m hm).2.1 z w
  unfold rep; rw [this]

lemma Ibar_ne_zero (m : ℕ) (hm : 1 ≤ m) : Ibar m ≠ 0 := by
  intro h
  have hr := (proposition_B_3 m hm).2.2.1
  rw [h, map_zero, LinearMap.range_zero, finrank_bot] at hr
  norm_num at hr

/-- `z ↦ Re z · Ī⁽ᵐ⁾ + Im z · J̄⁽ᵐ⁾` is injective. -/
lemma rep_injective (m : ℕ) (hm : 1 ≤ m) {z w : ℂ} (h : rep m z = rep m w) : z = w := by
  have hsub : rep m (z - w) = 0 := by
    have : rep m (z - w) = rep m z - rep m w := by
      unfold rep; simp only [Complex.sub_re, Complex.sub_im, sub_smul]; abel
    rw [this, h, sub_self]
  have h2 : rep m ((z - w) * (starRingEnd ℂ) (z - w)) = 0 := by
    rw [← rep_mul m hm, hsub, Matrix.zero_mul]
  rw [Complex.mul_conj] at h2
  unfold rep at h2
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero] at h2
  have hn : Complex.normSq (z - w) = 0 := by
    by_contra hne
    exact Ibar_ne_zero m hm ((smul_eq_zero.mp h2).resolve_left hne)
  rw [Complex.normSq_eq_zero, sub_eq_zero] at hn
  exact hn

lemma nGamma_apply (m : ℕ) {ι : Type*} (A : Matrix ι ι ℂ) (a b : Fin m → Fin 2) (x y : ι) :
    nGamma m A (a, x) (b, y) = rep m (A x y) a b := by
  simp [nGamma, rep, Matrix.kroneckerMap_apply, mul_comm]

lemma nGamma_injective (m : ℕ) (hm : 1 ≤ m) {ι : Type*} {A B : Matrix ι ι ℂ}
    (h : nGamma m A = nGamma m B) : A = B := by
  ext x y
  apply rep_injective m hm
  ext a b
  have := congrFun (congrFun h (a, x)) (b, y)
  rwa [nGamma_apply, nGamma_apply] at this

/-- `Γ̄⁽ⁿ⁾` in the party-wise layout, as a real-linear map. -/
noncomputable def nGLin {n : ℕ} (κ : Fin n → Type) [∀ i, Fintype (κ i)] :
    Matrix (∀ i, κ i) (∀ i, κ i) ℂ →ₗ[ℝ] Matrix (∀ i, Fin 2 × κ i) (∀ i, Fin 2 × κ i) ℝ where
  toFun A := nGammaPW A
  map_add' A B := by
    ext p q
    simp [nGammaPW, nGamma, Matrix.kroneckerMap_apply]
    ring
  map_smul' c A := by
    ext p q
    simp [nGammaPW, nGamma, Matrix.kroneckerMap_apply]
    ring

/-- `Γ̄` as a real-linear map. -/
noncomputable def stdLin (ι : Type) :
    Matrix ι ι ℂ →ₗ[ℝ] Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ where
  toFun A := stdMap A
  map_add' A B := by
    ext p q
    simp [stdMap, Matrix.kroneckerMap_apply]
    ring
  map_smul' c A := by
    ext p q
    simp [stdMap, Matrix.kroneckerMap_apply]
    ring

lemma stdMap_apply {ι : Type*} (A : Matrix ι ι ℂ) (s t : Fin 2) (x y : ι) :
    stdMap A (s, x) (t, y) = I2 s t * (A x y).re + J2 s t * (A x y).im := by
  simp [stdMap, Matrix.kroneckerMap_apply]

lemma stdMap_injective {ι : Type*} {A B : Matrix ι ι ℂ} (h : stdMap A = stdMap B) : A = B := by
  ext x y
  apply Complex.ext
  · have := congrFun (congrFun h (0, x)) (0, y)
    simpa [stdMap_apply, I2, J2] using this
  · have := congrFun (congrFun h (1, x)) (0, y)
    simpa [stdMap_apply, I2, J2] using this

lemma trace_submatrix_equiv' {α β R : Type*} [Fintype α] [Fintype β] [AddCommMonoid R]
    (M : Matrix β β R) (e : α ≃ β) : (M.submatrix e e).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact e.sum_comp (fun i => M i i)

end P6Aux

open P6Aux in
theorem solution (n : ℕ) (hn : 1 ≤ n) (κ : Fin n → Type) [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] :
    ∃ (M : Matrix (∀ i, κ i) (∀ i, κ i) ℂ →ₗ[ℝ] Matrix (∀ i, Fin 2 × κ i) (∀ i, Fin 2 × κ i) ℝ)
      (E : ∀ i, Matrix (κ i) (κ i) ℂ →ₗ[ℝ] Matrix (Fin 2 × κ i) (Fin 2 × κ i) ℝ),
      Function.Injective M ∧ (∀ i, Function.Injective (E i)) ∧
      (∀ ρ, IsDensity ρ → IsDensity (M ρ)) ∧
      (∀ i (A : Matrix (κ i) (κ i) ℂ), IsEffect A → IsEffect (E i A)) ∧
      (∀ i (α : Type) [Fintype α] (F : α → Matrix (κ i) (κ i) ℂ),
        IsPOVM F → IsPOVM (fun a => E i (F a))) ∧
      ∀ (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) (A : ∀ i, Matrix (κ i) (κ i) ℂ),
        IsDensity ρ → (∀ i, (A i).IsHermitian) →
        (ρ * piKron A).trace.re = (M ρ * piKron (fun i => E i (A i))).trace := by
  have hm : 1 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact hn
  obtain ⟨hA12a, hA12b, hA12c, hA12d⟩ := corollary_A_12 n hn κ
  refine ⟨(1 / 2 : ℝ) • nGLin κ, fun i => stdLin (κ i), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- injectivity of `M`
    intro A B h
    have h' : nGammaPW A = nGammaPW B := by
      have := congrArg (fun X => (2 : ℝ) • X) h
      simpa [nGLin, smul_smul] using this
    unfold nGammaPW at h'
    have h'' := congrArg (fun X => X.submatrix (pwEquiv (Fin n) κ) (pwEquiv (Fin n) κ)) h'
    simp only [Matrix.reindex_apply, Matrix.submatrix_submatrix, Equiv.symm_comp_self,
      Matrix.submatrix_id_id] at h''
    exact nGamma_injective _ hm h''
  · -- injectivity of the local maps
    intro i A B h
    exact stdMap_injective h
  · -- states
    intro ρ hρ
    exact hA12a ρ hρ
  · -- effects
    intro i A hA
    obtain ⟨h1, _, _, h4, h5, _, _⟩ := proposition_A_2 (ι := κ i)
    refine ⟨h4 A hA.1, ?_⟩
    have : (1 : Matrix (Fin 2 × κ i) (Fin 2 × κ i) ℝ) - stdLin (κ i) A = stdMap (1 - A) := by
      have := h1 1 A 1 (-1)
      simp only [one_smul, neg_one_smul] at this
      show 1 - stdMap A = stdMap (1 - A)
      rw [sub_eq_add_neg, sub_eq_add_neg, this, h5]
    rw [this]
    exact h4 _ hA.2
  · -- POVMs
    intro i α _ F hF
    exact hA12b i α F hF
  · -- statistics
    intro ρ A hρ hA
    rw [hA12d ρ A hρ hA]
    obtain ⟨hA8, _⟩ := lemma_A_8 ρ (ι := ∀ i, κ i)
    obtain ⟨_, _, hsand⟩ := hA8 (Fintype.card (Fin n)) hm
    -- `Ī_d Γ̄⁽ⁿ⁾{ρ} Ī_d = Γ̄⁽ⁿ⁾{ρ}` in the party-wise layout
    have habs : IbarPW (Fin n) κ * nGammaPW ρ * IbarPW (Fin n) κ = nGammaPW ρ := by
      unfold IbarPW nGammaPW
      simp only [Matrix.reindex_apply]
      rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← hsand]
    show ((1 / 2 : ℝ) • nGammaPW ρ * rprodPi (fun i => stdMap (A i))).trace =
      (((1 / 2 : ℝ) • nGammaPW ρ) * piKron (fun i => stdMap (A i))).trace
    unfold rprodPi
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul]
    congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, habs]
