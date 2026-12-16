-- Prove2me | solution 2 for GlobalTheory.T.subspace_adapted_basis_change_exists
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T16:22:59.649926+00:00
-- url     : https://prove2.me/submissions/7fde244f-5115-4132-94d0-1527f20d404c

import Mathlib
import Definitions.hex_de.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubspaceAdaptedBasisChangeExists
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c3.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerGoodModels
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_8f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformRationalTranslateQuasiInvariant
import Definitions.hex_09.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterInvariantAdelicFormEqMulEvalZero
import Definitions.hex_f7.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationInvariantFunctionalRestrict
import Definitions.hex_8e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRealisedOnAdelicSchwartzLeviInverseTranspose
import Definitions.hex_fe.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubspaceAdaptedBasisChangeExistsStatement
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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
open GlobalTheory.Doubling (absE)
open scoped Classical
set_option maxHeartbeats 1000000
theorem _root_.solution : ∀ (F : Type) [Field F] (κ : Type) [Fintype κ] [DecidableEq κ] (Y₀ : Submodule F (κ → F)),
    ∃ P : Matrix κ κ F, IsUnit P.det ∧ ∃ s : Set κ, (∀ i ∈ s, P i ∈ Y₀) ∧
      ∀ y ∈ Y₀, ∃ c : κ → F, (∀ i ∉ s, c i = 0) ∧ y = Matrix.vecMul c P := by
  intro F _ κ _ _ Y₀
  classical
  obtain ⟨S0, hS0Y, hspan, hli⟩ := exists_linearIndependent F (Y₀ : Set (κ → F))
  rw [Submodule.span_eq] at hspan
  have hli' : LinearIndepOn F id S0 := hli
  let b := Module.Basis.extend hli'
  let e := b.indexEquiv (Pi.basisFun F κ)
  let bb := b.reindex e
  have hbb : ∀ i, bb i = ((e.symm i : _) : κ → F) := by
    intro i
    simp [bb, b, Module.Basis.reindex_apply]
  refine ⟨Matrix.of fun i j => bb i j, ?_, {i | ((e.symm i : _) : κ → F) ∈ S0}, ?_, ?_⟩
  · have h : (Matrix.of fun i j => bb i j) = ((Pi.basisFun F κ).toMatrix bb).transpose := by
      ext i j; simp [Module.Basis.toMatrix_apply]
    rw [h, Matrix.det_transpose]
    letI := (Pi.basisFun F κ).invertibleToMatrix bb
    exact Matrix.isUnit_det_of_invertible _
  · intro i hi
    show (fun j => bb i j) ∈ Y₀
    have : (fun j => bb i j) = bb i := rfl
    rw [this, hbb]
    exact hS0Y hi
  · intro y hy
    refine ⟨fun i => bb.repr y i, ?_, ?_⟩
    · intro i hi
      have hy' : y ∈ Submodule.span F (b '' {x | (x : κ → F) ∈ S0}) := by
        have himg : b '' {x | (x : κ → F) ∈ S0} = S0 := by
          ext v
          simp only [b, Module.Basis.coe_extend, Set.mem_image, Set.mem_setOf_eq]
          constructor
          · rintro ⟨x, hx, rfl⟩; exact hx
          · intro hv
            exact ⟨⟨v, hli'.subset_extend _ hv⟩, hv, rfl⟩
        rw [himg, hspan]; exact hy
      rw [Module.Basis.mem_span_image] at hy'
      have hnot : e.symm i ∉ (b.repr y).support := fun h => hi (hy' h)
      simp only [bb, Module.Basis.repr_reindex_apply]
      simpa using hnot
    · rw [Matrix.vecMul_eq_sum]
      conv_lhs => rw [← bb.sum_repr y]
      rfl
