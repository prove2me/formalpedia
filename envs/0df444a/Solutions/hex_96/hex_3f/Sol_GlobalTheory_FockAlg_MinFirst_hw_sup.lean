-- Prove2me | solution 1 for GlobalTheory.FockAlg.MinFirst.hw_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:05:04.126601+00:00
-- url     : https://prove2.me/submissions/e44c36ae-35f7-4c10-91cf-8a20822ad571

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_4a.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightDegreeLeOfHomogeneousFockWeightVector
import Definitions.hex_00.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicHomogeneousOfKType
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerDecompositionFockNoncompactParts
import Definitions.hex_57.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicsGradedCompactStableStatement
import Definitions.hex_b8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructureStatement
import Definitions.hex_fb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommuteStatement
import Definitions.hex_43.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmEFormAndDegree
import Definitions.hex_49.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeights
import Definitions.hex_d2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinFirst
import Theorems.hex_52.hex_42.Thm_GlobalTheory_FockAlg_MinFirst_mem_hwSub
import Theorems.hex_31.hex_45.Thm_GlobalTheory_FockAlg_MinFirst_isKC_diag
import Theorems.hex_e9.hex_0f.Thm_GlobalTheory_FockAlg_MinFirst_isKC_pos
import Theorems.hex_00.hex_02.Thm_GlobalTheory_FockAlg_MinFirst_kStable_inf
import Theorems.hex_f4.hex_5f.Thm_GlobalTheory_JointHarm_IsSide_mem_hwSub
import Theorems.hex_45.hex_06.Thm_GlobalTheory_T_glBlock_finiteDim_module_structure
import Theorems.hex_1c.hex_0a.Thm_GlobalTheory_TensorHW_isKC_diag


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.FockAlg GlobalTheory.FockAlg.MinFirst
variable {p q : ℕ} {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
variable {a : Mat p q →ₗ[ℂ] Module.End ℂ V} (ha : IsKLieAct a)
  (hwt : ∀ v, v ∈ ⨆ μ : Ix p q → ℚ, wtSub a μ)
include ha hwt
namespace GlobalTheory.FockAlg.MinFirst
theorem _root_.solution {μ : Ix p q → ℚ} {U W : Submodule ℂ V} (hW : FiniteDimensional ℂ W)
    (sU : KStable a U) (sW : KStable a W) {v : V} (hv : v ∈ U ⊔ W) (h : v ∈ hwSub a μ) :
    ∃ y ∈ U, ∃ z ∈ W, y ∈ hwSub a μ ∧ z ∈ hwSub a μ ∧ y + z = v := by
  obtain ⟨U', sU', h1, h2⟩ :=
    (GlobalTheory.T.glBlock_finiteDim_module_structure p q V a ha W hW sW fun v _ => hwt v).1 (W ⊓ U) inf_le_left (kStable_inf sW sU)
  have hle : U' ≤ W := h2 ▸ le_sup_right
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hv
  obtain ⟨z0, hz0, rfl⟩ : ∃ z0 ∈ W ⊓ U ⊔ U', z0 = z := ⟨z, by rw [h2]; exact hz, rfl⟩
  clear hz
  obtain ⟨y', hy', z, hz, rfl⟩ := Submodule.mem_sup.1 hz0
  have hyy : y + y' ∈ U := U.add_mem hy hy'.2
  have key : ∀ s ∈ U, ∀ t ∈ U', s + t = 0 → t = 0 := by
    intro s hs t ht e
    have : t ∈ W ⊓ U ⊓ U' := ⟨⟨hle ht, by
      rw [eq_neg_of_add_eq_zero_right e]; exact U.neg_mem hs⟩, ht⟩
    rwa [h1] at this
  have hzh : z ∈ hwSub a μ := by
    rw [← add_assoc, mem_hwSub] at h
    rw [mem_hwSub]
    refine ⟨fun i => key _ (U.sub_mem (sU _ (isKC_diag i) _ hyy) (U.smul_mem ((μ i : ℚ) : ℂ) hyy)) _
      (U'.sub_mem (sU' _ (isKC_diag i) _ hz) (U'.smul_mem _ hz)) ?_,
      fun i j hij => key _ (sU _ (isKC_pos hij) _ hyy) _ (sU' _ (isKC_pos hij) _ hz) ?_⟩
    · rw [← h.1 i, map_add (a _) (y + y'), smul_add _ (y + y')]; abel
    · rw [← map_add, h.2 i j hij]
  refine ⟨y + y', hyy, z, hle hz, ?_, hzh, add_assoc _ _ _⟩
  have := (hwSub a μ).sub_mem h hzh
  rwa [← add_assoc, add_sub_cancel_right] at this
end GlobalTheory.FockAlg.MinFirst
