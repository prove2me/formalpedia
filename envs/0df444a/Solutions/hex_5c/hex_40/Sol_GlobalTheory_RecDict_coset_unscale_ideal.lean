-- Prove2me | solution 1 for GlobalTheory.RecDict.coset_unscale_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:57:05.97208+00:00
-- url     : https://prove2.me/submissions/a305da43-a33a-42b8-93a3-fb3b851c29d5

import Mathlib
import Definitions.hex_7e.hex_50.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_MarkSpec
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_Hat1
import Definitions.hex_2d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ConjEquivApply
import Definitions.hex_4c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeRationalVectorsInAdelicTranslate
import Definitions.hex_6c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ComponentAttainedAtBaseFrame
import Definitions.hex_72.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryExistsWithPrescribedPartsStatement
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_60.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ComponentWModel
import Definitions.hex_2a.hex_85.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormLaws
import Definitions.hex_aa.hex_64.Def_Formalism_LocalToGlobal_ProjectiveLattices_VolProofs
import Definitions.hex_5c.hex_72.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatProofs
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_53.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Landherr__ExistsNormTensor_9eff20d6b37353d0
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameUniformEmbeddingThird
import Theorems.hex_f9.hex_6e.Thm_GlobalTheory_RecDict_coset_scale
import Theorems.hex_38.hex_bc.Thm_GlobalTheory_RecDict_coset_add
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi
open scoped TensorProduct Topology
open GlobalTheory.RecDict
open GlobalTheory GlobalTheory.RecDict
open scoped Matrix nonZeroDivisors
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.RecDict
theorem _root_.solution {E R : Type} [Field E] [NumberField E] [CommRing R] (ι : E →+* R)
    (I : FractionalIdeal (𝓞 E)⁰ E) (hA : I ≠ 0) (S : AddSubgroup (Fin n → R))
    (hS : ∀ b : 𝓞 E, ∀ w ∈ S, ι (b : E) • w ∈ S) (T : AddSubgroup (Fin n → R))
    (hT : T = AddSubgroup.closure {w | ∃ a : E, a ∈ I ∧ ∃ z ∈ (S : Set (Fin n → R)), w = ι a • z})
    (κ : Matrix (Fin n) (Fin n) R) (N : ℕ) (β : R)
    (h : ∀ z ∈ T, ∃ y ∈ T, κ *ᵥ (β • z) - β • z = N • y) (z : Fin n → R) (hz : z ∈ S) :
    ∃ y ∈ S, κ *ᵥ (β • z) - β • z = N • y := by
  subst hT
  have hc : ∀ c ∈ I⁻¹, ∀ y ∈ AddSubgroup.closure {w | ∃ a : E, a ∈ I ∧ ∃ z ∈ (S : Set (Fin n → R)), w = ι a • z},
      ι c • y ∈ S := by
    intro c hc y hy
    induction hy using AddSubgroup.closure_induction with
    | mem w hw =>
      obtain ⟨a, ha, w, hw, rfl⟩ := hw
      have h1 := FractionalIdeal.mul_mem_mul hc ha
      rw [inv_mul_cancel₀ hA] at h1
      obtain ⟨b, hb⟩ := (FractionalIdeal.mem_one_iff _).1 h1
      rw [smul_smul, ← map_mul, ← hb]
      exact hS b w hw
    | zero => rw [smul_zero]; exact zero_mem _
    | add w w' _ _ h h' => rw [smul_add]; exact add_mem h h'
    | neg w _ h => rw [smul_neg]; exact neg_mem h
  have key : ∀ s ∈ I⁻¹ * I, ∃ y ∈ S, ι s • (κ *ᵥ (β • z) - β • z) = N • y := by
    intro s hs
    refine FractionalIdeal.mul_induction_on (C := fun s => ∃ y ∈ S, ι s • (κ *ᵥ (β • z) - β • z) = N • y) hs
      (fun c hc' a ha => ?_) (fun s t hs ht => ?_)
    · obtain ⟨y, hy, e⟩ := h (ι a • z) (AddSubgroup.subset_closure ⟨a, ha, z, hz, rfl⟩)
      refine ⟨_, hc c hc' y hy, ?_⟩
      rw [map_mul]
      exact coset_scale κ N β _ _ z y e
    · obtain ⟨y, hy, e⟩ := hs
      obtain ⟨y', hy', e'⟩ := ht
      exact ⟨y + y', add_mem hy hy', by rw [map_add]; exact coset_add N _ _ _ y y' e e'⟩
  have := key 1 (by rw [inv_mul_cancel₀ hA]; exact FractionalIdeal.one_mem_one _)
  rwa [map_one, one_smul] at this
end GlobalTheory.RecDict
