-- Prove2me | solution 1 for GlobalTheory.UnipCocptForm.decomp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T14:35:22.512335+00:00
-- url     : https://prove2.me/submissions/82db57b0-81cb-4ad3-87cd-4582a4809bf7

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPurelyImaginaryElement
import Definitions.hex_2e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneComplementDet
import Theorems.hex_b1.hex_ad.Thm_GlobalTheory_UnipCocptForm_form_swap
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
namespace GlobalTheory.UnipCocptForm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem form_col (σ : E →ₐ[F] E) {n n₁ : ℕ} (J : Matrix (Fin n) (Fin n) E) (ι : Matrix (Fin n) (Fin n₁) E)
    (j l : Fin n₁) : form σ J (ι *ᵥ Pi.single j 1) (ι *ᵥ Pi.single l 1) = (ιᵀ * J * ι.map σ) j l := by
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one]
  simp only [form, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm
end GlobalTheory.UnipCocptForm
end
end
section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
namespace GlobalTheory.UnipCocptForm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem form_sum (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {ι : Type} [Fintype ι] (g : ι → E)
    (v : ι → Fin n → E) (u : Fin n → E) : form σ J (∑ k, g k • v k) u = ∑ k, g k * form σ J (v k) u := by
  simp only [form, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm
end GlobalTheory.UnipCocptForm
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.UnipCocptForm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution (σ : E →ₐ[F] E) {n n₁ : ℕ} (J : Matrix (Fin n) (Fin n) E) (J₁ : Matrix (Fin n₁) (Fin n₁) E)
    (x y : Fin n → E) (ι : Matrix (Fin n) (Fin n₁) E) (hskew : ∀ i j, σ (J j i) = -J i j) (hσ : ∀ x, σ (σ x) = x)
    (hn : n = n₁ + 2) (hxx : form σ J x x = 0) (hyy : form σ J y y = 0) (hxy : form σ J x y = 1)
    (horth : ∀ u, form σ J (ι *ᵥ u) x = 0 ∧ form σ J (ι *ᵥ u) y = 0) (hg : ιᵀ * J * ι.map σ = J₁) (hJ₁ : J₁.det ≠ 0)
    (v : Fin n → E) : ∃ (α β : E) (z : Fin n₁ → E), v = α • x + β • y + ι *ᵥ z := by
  let b : Fin 2 ⊕ Fin n₁ → Fin n → E := Sum.elim ![x, y] fun j => ι *ᵥ Pi.single j 1
  have hyx : form σ J y x = -1 := by rw [form_swap σ J hskew hσ, hxy, map_one]
  have hxι : ∀ l, form σ J x (ι *ᵥ Pi.single l 1) = 0 := fun l => by
    rw [form_swap σ J hskew hσ, (horth _).1, map_zero, neg_zero]
  have hyι : ∀ l, form σ J y (ι *ᵥ Pi.single l 1) = 0 := fun l => by
    rw [form_swap σ J hskew hσ, (horth _).2, map_zero, neg_zero]
  have hli : LinearIndependent E b := by
    rw [Fintype.linearIndependent_iff]
    intro g hs
    have pair : ∀ u, ∑ k, g k * form σ J (b k) u = 0 := fun u => by
      rw [← form_sum, hs]; simp [form]
    have h1 := pair y
    have h2 := pair x
    simp only [Fintype.sum_sum_type, Fin.sum_univ_two, b, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
      Matrix.cons_val_one, hxy, hyy, hxx, hyx, (horth _).1, (horth _).2, mul_zero, mul_one, Finset.sum_const_zero,
      add_zero, zero_add] at h1 h2
    have h0 : g (Sum.inl 0) = 0 := h1
    have h1' : g (Sum.inl 1) = 0 := by simpa using h2
    have h3 : (fun j => g (Sum.inr j)) ᵥ* J₁ = 0 := by
      funext l
      have := pair (ι *ᵥ Pi.single l 1)
      simp only [Fintype.sum_sum_type, Fin.sum_univ_two, b, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
        Matrix.cons_val_one, hxι, hyι, h0, h1', zero_mul, zero_add, form_col, hg] at this
      simpa [Matrix.vecMul, dotProduct] using this
    have h4 : (fun j => g (Sum.inr j)) = 0 := by
      by_contra hne
      exact hJ₁ (Matrix.exists_vecMul_eq_zero_iff.1 ⟨_, hne, h3⟩)
    rintro (k | k)
    · fin_cases k
      · exact h0
      · exact h1'
    · exact congrFun h4 k
  have hsp := hli.span_eq_top_of_card_eq_finrank (by simp [hn]; omega)
  have hv : v ∈ Submodule.span E (Set.range b) := hsp ▸ Submodule.mem_top
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 hv
  refine ⟨g (Sum.inl 0), g (Sum.inl 1), fun j => g (Sum.inr j), ?_⟩
  rw [← hg, Fintype.sum_sum_type, Fin.sum_univ_two]
  simp only [b, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1
  ext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.mulVec_single_one, mul_comm]
