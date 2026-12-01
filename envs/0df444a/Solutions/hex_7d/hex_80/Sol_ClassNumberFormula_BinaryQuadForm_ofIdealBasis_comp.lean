-- Prove2me | solution 1 for ClassNumberFormula.BinaryQuadForm.ofIdealBasis_comp
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-30T19:07:43.319313+00:00
-- url     : https://prove2.me/submissions/13792565-03a9-42f4-9bad-6223f74da6a8

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace
open ClassNumberFormula

namespace HZNorm
open Polynomial

theorem hdeg (m : ℤ) : (X ^ 2 - C (m : ℚ)).natDegree = 2 := by compute_degree!

theorem hf0 (m : ℤ) : (X ^ 2 - C (m : ℚ)) ≠ 0 := by
  intro h; have := hdeg m; rw [h] at this; simp at this

theorem hdim (m : ℤ) : (AdjoinRoot.powerBasis (hf0 m)).dim = 2 := by
  rw [AdjoinRoot.powerBasis_dim, hdeg]

noncomputable def B (m : ℤ) : Module.Basis (Fin 2) ℚ (AdjoinRoot (X ^ 2 - C (m : ℚ))) :=
  (AdjoinRoot.powerBasis (hf0 m)).basis.reindex (finCongr (hdim m))

theorem hB0 (m : ℤ) : B m 0 = 1 := by simp [B]
theorem hB1 (m : ℤ) : B m 1 = AdjoinRoot.root (X ^ 2 - C (m : ℚ)) := by simp [B]

theorem hr2 (m : ℤ) : AdjoinRoot.root (X ^ 2 - C (m : ℚ)) ^ 2 = (m : AdjoinRoot (X ^ 2 - C (m : ℚ))) := by
  have h := AdjoinRoot.mk_self (f := X ^ 2 - C (m : ℚ))
  simp only [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
  rw [sub_eq_zero.mp h]; rfl

theorem decomp (m : ℤ) [Fact (Irreducible (X ^ 2 - C (m : ℚ)))] (z : AdjoinRoot (X ^ 2 - C (m : ℚ))) :
    z = (Rat.cast ((B m).repr z 0) : AdjoinRoot (X ^ 2 - C (m : ℚ))) +
      (Rat.cast ((B m).repr z 1) : AdjoinRoot (X ^ 2 - C (m : ℚ))) * AdjoinRoot.root (X ^ 2 - C (m : ℚ)) := by
  conv_lhs => rw [← (B m).sum_repr z]
  rw [Fin.sum_univ_two, hB0, hB1, Algebra.smul_def, Algebra.smul_def, mul_one,
    eq_ratCast (algebraMap ℚ _), eq_ratCast (algebraMap ℚ _)]

theorem normCoord (m : ℤ) [Fact (Irreducible (X ^ 2 - C (m : ℚ)))] (u v : ℚ) :
    Algebra.norm ℚ ((u : AdjoinRoot (X ^ 2 - C (m : ℚ))) + (v : AdjoinRoot (X ^ 2 - C (m : ℚ))) * AdjoinRoot.root (X ^ 2 - C (m : ℚ))) = u ^ 2 - m * v ^ 2 := by
  have e0 : ((u : AdjoinRoot (X ^ 2 - C (m : ℚ))) + (v : AdjoinRoot (X ^ 2 - C (m : ℚ))) * AdjoinRoot.root (X ^ 2 - C (m : ℚ))) * B m 0 = u • B m 0 + v • B m 1 := by
    rw [hB0, hB1, Algebra.smul_def, Algebra.smul_def]; simp
  have e1 : ((u : AdjoinRoot (X ^ 2 - C (m : ℚ))) + (v : AdjoinRoot (X ^ 2 - C (m : ℚ))) * AdjoinRoot.root (X ^ 2 - C (m : ℚ))) * B m 1 = ((m:ℚ) * v) • B m 0 + u • B m 1 := by
    rw [hB0, hB1, Algebra.smul_def, Algebra.smul_def]; simp
    linear_combination (v : AdjoinRoot (X ^ 2 - C (m : ℚ))) * hr2 m
  erw [Algebra.norm_eq_matrix_det (B m), Matrix.det_fin_two]
  simp only [Algebra.leftMulMatrix_eq_repr_mul, e0, e1, map_add, map_smul, Module.Basis.repr_self]
  simp
  ring

end HZNorm



theorem hz_conj_exists (m : ℤ) [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))] :
    ∃ σ : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)) ≃ₐ[ℚ] AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)), σ (AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) = -AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)) ∧
      ∀ z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)), (Algebra.norm ℚ z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) = z * σ z := by
  let r := AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))
  have hneg : Polynomial.aeval (-r) (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)) = 0 := by
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, neg_sq]
    rw [HZNorm.hr2]; simp
  let φ := AdjoinRoot.liftAlgHom (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)) (Algebra.ofId ℚ _) (-r)
    (by simpa [Polynomial.aeval_def] using hneg)
  have hφr : φ r = -r := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hφφ : φ.comp φ = AlgHom.id ℚ _ := by
    apply AdjoinRoot.algHom_ext
    show φ (φ r) = r
    rw [hφr, map_neg, hφr, neg_neg]
  let σ : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)) ≃ₐ[ℚ] AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)) :=
    AlgEquiv.ofAlgHom φ φ hφφ hφφ
  refine ⟨σ, hφr, ?_⟩
  intro z
  rw [HZNorm.decomp m z, HZNorm.normCoord]
  have hσ : ∀ y, σ y = φ y := fun _ => rfl
  rw [hσ]
  simp only [map_add, map_mul, AlgHom.commutes, hφr]
  have hc : ∀ q : ℚ, φ (q : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) = q := fun q => by
    exact map_ratCast φ q
  rw [hc, hc]
  have hφr' : φ (AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) = -AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)) := hφr
  rw [hφr']
  push_cast
  linear_combination ((HZNorm.B m).repr z 1 : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) ^ 2 * HZNorm.hr2 m


theorem hz_normQuad (m : ℤ) [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))]
    (z w : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) (x y : ℤ) :
    Algebra.norm ℤ (x • z + y • w) = x ^ 2 * Algebra.norm ℤ z
      + x * y * (Algebra.norm ℤ (z + w) - Algebra.norm ℤ z - Algebra.norm ℤ w)
      + y ^ 2 * Algebra.norm ℤ w := by
  obtain ⟨σ, -, hσ⟩ := hz_conj_exists m
  have hN : ∀ t : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))),
      ((Algebra.norm ℤ t : ℤ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) =
        (t : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) * σ (t : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) := by
    intro t
    rw [← hσ, ← Algebra.coe_norm_int t]
    push_cast; rfl
  have hc : ∀ t : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))),
      (t : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) = algebraMap _ _ t := fun _ => rfl
  apply Int.cast_injective (α := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))
  push_cast
  rw [hN, hN, hN, hN, hc, hc, hc, hc]
  simp only [map_add, map_zsmul, zsmul_eq_mul, map_mul, map_intCast]
  ring




theorem hz_div3 (n X Y Z α β δ E : ℤ) (hX : n ∣ X) (hY : n ∣ Y) (hZ : n ∣ Z)
    (hE : E = α * X + β * Y + δ * Z) : E / n = X / n * α + Y / n * β + Z / n * δ := by
  obtain ⟨x, rfl⟩ := hX; obtain ⟨y, rfl⟩ := hY; obtain ⟨z, rfl⟩ := hZ
  subst hE
  by_cases hn : n = 0
  · subst hn; simp
  · rw [show α * (n * x) + β * (n * y) + δ * (n * z) = n * (α * x + β * y + δ * z) by ring,
      Int.mul_ediv_cancel_left _ hn, Int.mul_ediv_cancel_left _ hn, Int.mul_ediv_cancel_left _ hn,
      Int.mul_ediv_cancel_left _ hn]
    ring

theorem solution (m : ℤ) [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))]
    (b : Module.Basis (Fin 2) ℤ (𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))))
    {I : Ideal (𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))))} (e e' : Module.Basis (Fin 2) ℤ I)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (h : ∀ i, (e' i : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) = ∑ j, ((γ : Matrix (Fin 2) (Fin 2) ℤ) j i) • (e j : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))))) :
    BinaryQuadForm.ProperlyEquivalent (BinaryQuadForm.ofIdealBasis m e')
      (BinaryQuadForm.ofIdealBasis m e) := by
  classical
  have hA : (I.absNorm : ℤ) ∣ Algebra.norm ℤ (e 0 : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) := Ideal.absNorm_dvd_norm_of_mem (e 0).2
  have hC : (I.absNorm : ℤ) ∣ Algebra.norm ℤ (e 1 : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) := Ideal.absNorm_dvd_norm_of_mem (e 1).2
  have hB : (I.absNorm : ℤ) ∣ (Algebra.norm ℤ ((e 0 : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) + (e 1 : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))))) - Algebra.norm ℤ (e 0 : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) - Algebra.norm ℤ (e 1 : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))))) :=
    ((Ideal.absNorm_dvd_norm_of_mem (I.add_mem (e 0).2 (e 1).2)).sub hA).sub hC
  have h0 : (e' 0 : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) = (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 • (e 0 : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 • (e 1 : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) := by
    rw [h 0, Fin.sum_univ_two]
  have h1 : (e' 1 : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) = (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 • (e 0 : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 • (e 1 : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) := by
    rw [h 1, Fin.sum_univ_two]
  have h01 : (e' 0 : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) + (e' 1 : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) = ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1) • (e 0 : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) + ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1) • (e 1 : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) := by
    rw [h0, h1, add_smul, add_smul]; abel
  have key : BinaryQuadForm.ofIdealBasis m e' = (BinaryQuadForm.ofIdealBasis m e).comp γ := by
    ext
    · show Algebra.norm ℤ (e' 0 : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) / (I.absNorm : ℤ) = _
      rw [h0, hz_normQuad]
      simp only [BinaryQuadForm.comp, BinaryQuadForm.ofIdealBasis]
      rw [hz_div3 _ _ _ _ ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 ^ 2) ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0) ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 ^ 2) _ hA hB hC (by ring)]
      ring
    · show (Algebra.norm ℤ ((e' 0 : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) + (e' 1 : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))))) - Algebra.norm ℤ (e' 0 : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) - Algebra.norm ℤ (e' 1 : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))))) / (I.absNorm : ℤ) = _
      rw [h01, h0, h1, hz_normQuad, hz_normQuad, hz_normQuad]
      simp only [BinaryQuadForm.comp, BinaryQuadForm.ofIdealBasis]
      rw [hz_div3 _ _ _ _ (2 * (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1) ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0) (2 * (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1) _ hA hB hC (by ring)]
      ring
    · show Algebra.norm ℤ (e' 1 : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) / (I.absNorm : ℤ) = _
      rw [h1, hz_normQuad]
      simp only [BinaryQuadForm.comp, BinaryQuadForm.ofIdealBasis]
      rw [hz_div3 _ _ _ _ ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 ^ 2) ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1) ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 ^ 2) _ hA hB hC (by ring)]
      ring
  refine ⟨γ⁻¹, ?_⟩
  rw [key]
  have hcm : ∀ (F : BinaryQuadForm) (g h : Matrix.SpecialLinearGroup (Fin 2) ℤ), (F.comp g).comp h = F.comp (g * h) := by
    intro F g h; ext <;> simp [BinaryQuadForm.comp, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [hcm, mul_inv_cancel]
  ext <;> simp [BinaryQuadForm.comp]
