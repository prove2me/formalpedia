-- Prove2me | solution 1 for MittenQLDPC.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T07:37:51.462682+00:00
-- url     : https://prove2.me/submissions/d3d9f420-0454-4d43-92f7-c6dbee26b435

import Mathlib
import Definitions.hex_02.hex_05.Def_MittenQLDPC_CanonicalBasis

set_option autoImplicit false

open Matrix Kronecker

noncomputable section

open MittenQLDPC
open ZSZLPCodes

namespace P2M_4ca2ea11

set_option linter.unusedSectionVars false

/-- Coefficients of the involution: `(a*)_g = a_{g⁻¹}`. -/
lemma coeff_star {G : Type*} [Group G] (a : GA G) (g : G) :
    (MittenQLDPC.star a).coeff g = a.coeff g⁻¹ := by
  simp only [MittenQLDPC.star, antipode, MonoidAlgebra.coeff_mapDomain]
  conv_lhs => rw [← inv_inv g]
  exact Finsupp.mapDomain_apply inv_injective _ _

/-- `L(M*) = L(M)ᵀ`. -/
lemma matL_conjT {G : Type*} [Group G] {m n : Type*} (M : Matrix m n (GA G)) :
    matL (conjT M) = (matL M)ᵀ := by
  funext q p
  simp only [matL, conjT, transpose_apply, coeff_star, _root_.mul_inv_rev, inv_inv]

/-- `R(M*) = R(M)ᵀ`. -/
lemma matR_conjT {G : Type*} [Group G] {m n : Type*} (M : Matrix m n (GA G)) :
    matR (conjT M) = (matR M)ᵀ := by
  funext q p
  simp only [matR, conjT, transpose_apply, coeff_star, _root_.mul_inv_rev, inv_inv]

variable {K : Type*} [Field K] {G : Type*} [Fintype G] [DecidableEq G] {r c : ℕ}

/-- If `v` vanishes on the free columns, `M v = M_pivot (v ∘ e)`. -/
lemma mulVec_of_free_zero (M : Matrix (Fin r × G) (Fin c × G) K) (p : Fin r ↪ Fin c)
    (v : Fin c × G → K) (hv : ∀ k : Fin c × G, k.1 ∉ Set.range p → v k = 0) :
    M *ᵥ v = (M.submatrix id (fun q : Fin r × G => (p q.1, q.2))) *ᵥ
      (fun q : Fin r × G => v (p q.1, q.2)) := by
  funext i
  simp only [mulVec, dotProduct, submatrix_apply, id]
  symm
  refine Fintype.sum_of_injective (fun q : Fin r × G => (p q.1, q.2)) ?_ _ _ ?_ ?_
  · rintro ⟨a, g⟩ ⟨b, h⟩ hab
    simp only [Prod.mk.injEq] at hab
    rw [p.injective hab.1, hab.2]
  · rintro ⟨k, g⟩ hk
    have : k ∉ Set.range p := by
      rintro ⟨j, rfl⟩
      exact hk ⟨(j, g), rfl⟩
    rw [hv (k, g) this, mul_zero]
  · intro q
    rfl

theorem key (M : Matrix (Fin r × G) (Fin c × G) K) (p : Fin r ↪ Fin c)
    (hU : IsUnit (M.submatrix id (fun q : Fin r × G => (p q.1, q.2)))) :
    Function.Bijective (fun v : LinearMap.ker (Matrix.mulVecLin M) =>
      fun q : FreeCol p × G => (v : Fin c × G → K) (q.1.1, q.2)) ∧
    (∀ w : Fin c × G → K, ∃! w' : Fin c × G → K,
      (∀ q : Fin c × G, q.1 ∈ Set.range p → w' q = 0) ∧
      w - w' ∈ LinearMap.range (Matrix.mulVecLin Mᵀ)) := by
  set P := M.submatrix id (fun q : Fin r × G => (p q.1, q.2)) with hP
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hU
  have hPinj : Function.Injective P.mulVec := mulVec_injective_iff_isUnit.mpr hU
  have hPT : IsUnit Pᵀ := (isUnit_transpose P).mpr hU
  have hdetT : IsUnit Pᵀ.det := (Matrix.isUnit_iff_isUnit_det Pᵀ).mp hPT
  have hPTinj : Function.Injective Pᵀ.mulVec := mulVec_injective_iff_isUnit.mpr hPT
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- injectivity
    rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ h
    simp only at h
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv₁ hv₂
    have hfree : ∀ k : Fin c × G, k.1 ∉ Set.range p → (v₁ - v₂) k = 0 := by
      intro k hk
      have := congrFun h (⟨k.1, hk⟩, k.2)
      simp only at this
      rw [Pi.sub_apply, this, sub_self]
    have hM : M *ᵥ (v₁ - v₂) = 0 := by
      rw [Matrix.mulVec_sub, hv₁, hv₂, sub_self]
    rw [mulVec_of_free_zero M p _ hfree] at hM
    have hpiv : (fun q : Fin r × G => (v₁ - v₂) (p q.1, q.2)) = 0 := by
      apply hPinj
      rw [hM, Matrix.mulVec_zero]
    have hall : v₁ - v₂ = 0 := by
      funext ⟨k, g⟩
      by_cases hk : k ∈ Set.range p
      · obtain ⟨j, rfl⟩ := hk
        exact congrFun hpiv (j, g)
      · exact hfree (k, g) hk
    apply Subtype.ext
    exact sub_eq_zero.mp hall
  · -- surjectivity
    intro f
    let fx : Fin c × G → K := fun k =>
      if h : k.1 ∈ Set.range p then 0 else f (⟨k.1, h⟩, k.2)
    let y : Fin r × G → K := -(P⁻¹ *ᵥ (M *ᵥ fx))
    let pl : Fin c × G → K := fun k =>
      if h : k.1 ∈ Set.range p then y (pivotIdx p k.1 h, k.2) else 0
    have hpl_free : ∀ k : Fin c × G, k.1 ∉ Set.range p → pl k = 0 := by
      intro k hk
      simp only [pl, dif_neg hk]
    have hpl_piv : (fun q : Fin r × G => pl (p q.1, q.2)) = y := by
      funext ⟨j, g⟩
      have hj : p j ∈ Set.range p := ⟨j, rfl⟩
      simp only [pl, dif_pos hj]
      congr 2
      apply p.injective
      simp [pivotIdx]
    have hMv : M *ᵥ (fx + pl) = 0 := by
      rw [Matrix.mulVec_add, mulVec_of_free_zero M p pl hpl_free, hpl_piv]
      show M *ᵥ fx + P *ᵥ (-(P⁻¹ *ᵥ (M *ᵥ fx))) = 0
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hdet,
        Matrix.one_mulVec, add_neg_cancel]
    refine ⟨⟨fx + pl, ?_⟩, ?_⟩
    · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      exact hMv
    · funext ⟨⟨j, hj⟩, g⟩
      simp only [Pi.add_apply, fx, pl, dif_neg hj, add_zero]
  · -- part (b)
    intro w
    let y : Fin r × G → K := (Pᵀ)⁻¹ *ᵥ (fun q : Fin r × G => w (p q.1, q.2))
    have hTe : ∀ z : Fin r × G → K, ∀ q : Fin r × G,
        (Mᵀ *ᵥ z) (p q.1, q.2) = (Pᵀ *ᵥ z) q := by
      intro z q
      rfl
    refine ⟨w - Mᵀ *ᵥ y, ⟨?_, ?_⟩, ?_⟩
    · rintro ⟨k, g⟩ hk
      obtain ⟨j, rfl⟩ := hk
      rw [Pi.sub_apply, hTe y (j, g)]
      simp only [y, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetT, Matrix.one_mulVec,
        sub_self]
    · rw [sub_sub_cancel]
      exact ⟨y, rfl⟩
    · rintro w'' ⟨hz, ⟨z, hzw⟩⟩
      rw [Matrix.mulVecLin_apply] at hzw
      have hw'' : w'' = w - Mᵀ *ᵥ z := by
        rw [hzw, sub_sub_cancel]
      have hzy : z = y := by
        apply hPTinj
        simp only [y, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetT, Matrix.one_mulVec]
        funext q
        rw [← hTe z q, hzw]
        have := hz (p q.1, q.2) ⟨q.1, rfl⟩
        rw [Pi.sub_apply, this, sub_zero]
      rw [hw'', hzy]

end P2M_4ca2ea11

theorem solution {G : Type*} [Group G] [Fintype G] [DecidableEq G] {r₁ c₁ r₂ c₂ : ℕ} (hr₁ : r₁ < c₁) (hr₂ : r₂ < c₂)
    (A : Matrix (Fin r₁) (Fin c₁) (GA G)) (B : Matrix (Fin r₂) (Fin c₂) (GA G))
    (pA : Fin r₁ ↪ Fin c₁) (pB : Fin r₂ ↪ Fin c₂) (hA : SquareInvL A pA) (hB : SquareInvR B pB) :
    Function.Bijective (fun v : LinearMap.ker (Matrix.mulVecLin (matL A)) =>
      fun q : FreeCol pA × G => (v : Fin c₁ × G → ZMod 2) (q.1.1, q.2)) ∧
    Function.Bijective (fun v : LinearMap.ker (Matrix.mulVecLin (matR B)) =>
      fun q : FreeCol pB × G => (v : Fin c₂ × G → ZMod 2) (q.1.1, q.2)) ∧
    (∀ w : Fin c₁ × G → ZMod 2, ∃! w' : Fin c₁ × G → ZMod 2,
      (∀ q : Fin c₁ × G, q.1 ∈ Set.range pA → w' q = 0) ∧
      w - w' ∈ LinearMap.range (Matrix.mulVecLin (matL (conjT A)))) ∧
    (∀ w : Fin c₂ × G → ZMod 2, ∃! w' : Fin c₂ × G → ZMod 2,
      (∀ q : Fin c₂ × G, q.1 ∈ Set.range pB → w' q = 0) ∧
      w - w' ∈ LinearMap.range (Matrix.mulVecLin (matR (conjT B)))) := by
  have h1 := P2M_4ca2ea11.key (K := ZMod 2) (matL A) pA hA
  have h2 := P2M_4ca2ea11.key (K := ZMod 2) (matR B) pB hB
  rw [P2M_4ca2ea11.matL_conjT, P2M_4ca2ea11.matR_conjT]
  exact ⟨h1.1, h2.1, h1.2, h2.2⟩
