-- Prove2me | solution 1 for GlobalTheory.PrimAnnih.exists_primitive_annihilator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:31:32.00438+00:00
-- url     : https://prove2.me/submissions/76a9090a-1636-4d82-aa13-94503fc22b91

import Mathlib
import Definitions.hex_16.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimitiveAnnihilator
import Theorems.hex_38.hex_5e.Thm_GlobalTheory_PrimAnnih_exists_unit_coeff
import Theorems.hex_ac.hex_e3.Thm_GlobalTheory_PrimAnnih_exists_vecMul_eq_zero
import Theorems.hex_b6.hex_7f.Thm_GlobalTheory_PrimAnnih_exists_extend

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open GlobalTheory GlobalTheory.PrimAnnih
namespace GlobalTheory.PrimAnnih
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (W Ω : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (f : W →+* Ω), Function.Injective f → ∀ (n : ℕ) (M : 𝓞 F →+* Matrix (Fin n) (Fin n) W) (σ : 𝓞 F →+* Ω), (∀ c : Fin n → Ω, (∀ a, ((M a).map f).mulVec c = σ a • c) → c = 0) → ∀ (ι : Type) [Fintype ι] (b : Module.Basis ι ℤ (𝓞 F)), ∃ w : ι → W, (∃ i, IsUnit (w i)) ∧ ∑ i, w i • M (b i) = 0 := by
  intro F _ _ W Ω _ _ _ _ _ _ f hf n M σ hσ ι _ b
  classical
  let b' : Module.Basis ι ℚ F := Module.Basis.localizationLocalization ℚ (nonZeroDivisors ℤ) F b
  have hb' : ∀ i, b' i = algebraMap (𝓞 F) F (b i) := fun i =>
    Module.Basis.localizationLocalization_apply ℚ (nonZeroDivisors ℤ) F b i
  obtain ⟨σ', hσ'⟩ := exists_extend F Ω σ
  have hcard : Fintype.card ι = Fintype.card (F →ₐ[ℚ] Ω) := by
    rw [AlgHom.card, Module.finrank_eq_card_basis b']
  let q := Fintype.equivOfCardEq hcard
  let P := Algebra.embeddingsMatrixReindex ℚ Ω b' q
  have hPij : ∀ i j, P i j = q j (b' i) := fun i j => by
    simp [P, Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix]
  have hP : P.det ≠ 0 := by
    have hd := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ Ω b' q
    intro h0
    rw [h0, zero_pow two_ne_zero, map_eq_zero] at hd
    exact Algebra.discr_not_zero_of_basis ℚ b' hd
  have inj : ∀ z : ι → Ω, (∀ τ : F →ₐ[ℚ] Ω, ∑ i, z i * τ (b' i) = 0) → z = 0 := by
    intro z hz
    refine Matrix.eq_zero_of_vecMul_eq_zero hP (funext fun j => ?_)
    simpa [Matrix.vecMul, dotProduct, hPij] using hz (q j)
  let y : ι → Ω := fun j => if q j = σ' then 1 else 0
  let x : ι → Ω := y ᵥ* P⁻¹
  have hx : ∀ τ, ∑ i, x i * τ (b' i) = if τ = σ' then 1 else 0 := by
    intro τ
    have h1 : x ᵥ* P = y := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hP),
        Matrix.vecMul_one]
    have := congrFun h1 (q.symm τ)
    simpa [Matrix.vecMul, dotProduct, hPij, y] using this

  let Φ : 𝓞 F →+* Matrix (Fin n) (Fin n) Ω := f.mapMatrix.comp M
  have hΦ : ∀ a, Φ a = (M a).map f := fun a => rfl
  have hcoef : ∀ (a : 𝓞 F) j, ∑ i, x i * (b.repr (a * b i) j : Ω) = σ a * x j := by
    intro a
    have hrep : ∀ i (τ : F →ₐ[ℚ] Ω), ∑ j, (b.repr (a * b i) j : Ω) * τ (b' j) =
        τ (algebraMap (𝓞 F) F a) * τ (b' i) := by
      intro i τ
      have e := congrArg (fun t : 𝓞 F => τ (algebraMap (𝓞 F) F t)) (b.sum_repr (a * b i))
      simp only [map_sum, map_zsmul, map_mul, zsmul_eq_mul] at e
      simpa [hb'] using e
    have := inj (fun j => ∑ i, x i * (b.repr (a * b i) j : Ω) - σ a * x j) (fun τ => by
      have key : ∑ j, (∑ i, x i * (b.repr (a * b i) j : Ω)) * τ (b' j) =
          τ (algebraMap (𝓞 F) F a) * ∑ i, x i * τ (b' i) := by
        calc ∑ j, (∑ i, x i * (b.repr (a * b i) j : Ω)) * τ (b' j)
            = ∑ j, ∑ i, x i * ((b.repr (a * b i) j : Ω) * τ (b' j)) := by
              simp only [Finset.sum_mul, mul_assoc]
          _ = ∑ i, x i * ∑ j, (b.repr (a * b i) j : Ω) * τ (b' j) := by
              rw [Finset.sum_comm]; simp only [Finset.mul_sum]
          _ = ∑ i, x i * (τ (algebraMap (𝓞 F) F a) * τ (b' i)) := by simp only [hrep]
          _ = τ (algebraMap (𝓞 F) F a) * ∑ i, x i * τ (b' i) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      have e2 : ∑ j, (∑ i, x i * (b.repr (a * b i) j : Ω) - σ a * x j) * τ (b' j) =
          ∑ j, (∑ i, x i * (b.repr (a * b i) j : Ω)) * τ (b' j) -
            σ a * ∑ j, x j * τ (b' j) := by
        simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
      rw [e2, key, hx]
      split_ifs with hτ
      · subst hτ; rw [hσ']; ring
      · ring)
    intro j
    exact sub_eq_zero.1 (congrFun this j)
  let N : Matrix (Fin n) (Fin n) Ω := ∑ i, x i • Φ (b i)
  have hN : ∀ a, Φ a * N = σ a • N := by
    intro a
    calc Φ a * N = ∑ i, x i • Φ (a * b i) := by
          simp only [N, Finset.mul_sum, Matrix.mul_smul, map_mul]
      _ = ∑ i, x i • ∑ j, (b.repr (a * b i) j : Ω) • Φ (b j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          conv_lhs => rw [← b.sum_repr (a * b i)]
          simp only [map_sum, map_zsmul, Int.cast_smul_eq_zsmul]
      _ = ∑ j, (∑ i, x i * (b.repr (a * b i) j : Ω)) • Φ (b j) := by
          simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
          rw [Finset.sum_comm]
      _ = ∑ j, (σ a * x j) • Φ (b j) := by simp only [hcoef]
      _ = σ a • N := by simp only [N, Finset.smul_sum, smul_smul]
  have hN0 : N = 0 := by
    ext j k
    have := hσ (fun j => N j k) (fun a => by
      funext r
      have e := congrFun (congrFun (hN a) r) k
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, hΦ] using e)
    simpa using congrFun this j
  let A : Matrix ι (Fin n × Fin n) W := Matrix.of fun i p => M (b i) p.1 p.2
  have hx0 : x ≠ 0 := by
    intro h0
    have := hx σ'
    simp [h0] at this
  have hxA : x ᵥ* A.map f = 0 := by
    funext p
    have := congrFun (congrFun hN0 p.1) p.2
    simpa [Matrix.vecMul, dotProduct, A, N, hΦ, Matrix.sum_apply, mul_comm] using this
  obtain ⟨w, hw0, hwA⟩ := exists_vecMul_eq_zero f hf A x hx0 hxA
  haveI : NoZeroSMulDivisors W (Matrix (Fin n) (Fin n) W) :=
    inferInstanceAs (NoZeroSMulDivisors W (Fin n → Fin n → W))
  refine exists_unit_coeff (fun i => M (b i)) w hw0 ?_
  ext j k
  have := congrFun hwA (j, k)
  simpa [Matrix.vecMul, dotProduct, A, Matrix.sum_apply, mul_comm] using this
end GlobalTheory.PrimAnnih
