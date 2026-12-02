-- Prove2me | solution 1 for UnitaryProducts.PaperProof.bandProj_finrank
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:35:23.669921+00:00
-- url     : https://prove2.me/submissions/fafd175b-5ec8-4eba-b81b-df7e7fa69dc7

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
public import Definitions.hex_1a.hex_06.Def_UnitaryProducts_PaperProof_ThmTransfer
public import Definitions.hex_7f.hex_f7.Def_UnitaryProducts_PaperProof_ExTruncationBits
public import Definitions.hex_3e.hex_ba.Def_UnitaryProducts_PaperProof_RemTruncatedEndpoints
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator InnerProductSpace BigOperators
open Set UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {A : 𝕄} (hA : A.IsHermitian) (S : Finset (Fin d)) :
    Module.finrank ℂ ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) (bandProj S
      A)).toLinearMap.range = S.card := by
  classical
  let b := hA.eigenvectorBasis
  have hr : ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) (bandProj S A)).toLinearMap.range =
      Submodule.span ℂ (Set.range (fun i : S ↦ b i)) := by
    have happ (x : EuclideanSpace ℂ (Fin d)) :
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) (bandProj S A) x = ∑ i ∈ S, ⟪b i, x⟫_ℂ • b i
          := by
      simp [bandProj, dif_pos hA, b, ContinuousLinearMap.sum_apply,
        InnerProductSpace.rankOne_apply]
    apply le_antisymm
    · rintro x ⟨y, rfl⟩
      rw [show ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) (bandProj S A)).toLinearMap y =
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) (bandProj S A) y from rfl, happ]
      refine Submodule.sum_mem _ fun i hi ↦ ?_
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    · apply Submodule.span_le.mpr
      rintro x ⟨i, rfl⟩
      refine ⟨b i, ?_⟩
      change (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) (bandProj S A) (b i) = b i
      rw [happ]
      simp [orthonormal_iff_ite.mp b.orthonormal, Finset.sum_ite_eq', i.property]
  rw [hr]
  have hi : LinearIndependent ℂ (fun i : S ↦ hA.eigenvectorBasis i) :=
    (hA.eigenvectorBasis.orthonormal.comp _ Subtype.val_injective).linearIndependent
  simpa only [Fintype.card_coe] using finrank_span_eq_card hi
end UnitaryProducts.PaperProof
