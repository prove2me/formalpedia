-- Prove2me | solution 1 for GlobalTheory.FockAlg.MinFirst.hw_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:04:59.31487+00:00
-- url     : https://prove2.me/submissions/9f62ff05-c99d-42ca-b3a2-0c82c580277a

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
import Theorems.hex_fb.hex_95.Thm_GlobalTheory_FockAlg_MinFirst_hw_of_map
import Theorems.hex_00.hex_02.Thm_GlobalTheory_FockAlg_MinFirst_kStable_inf
import Theorems.hex_1a.hex_ad.Thm_GlobalTheory_FockAlg_MinFirst_kStable_ker
import Theorems.hex_45.hex_06.Thm_GlobalTheory_T_glBlock_finiteDim_module_structure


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
theorem _root_.solution {b : Mat p q →ₗ[ℂ] Module.End ℂ V'}
    (g : V →ₗ[ℂ] V') (hg : ∀ Z, IsKC Z → ∀ v, g (a Z v) = b Z (g v)) {μ : Ix p q → ℚ}
    {W : Submodule ℂ V} (hW : FiniteDimensional ℂ W) (sW : KStable a W) {w : V} (hw : w ∈ W)
    (h : g w ∈ hwSub b μ) : ∃ u ∈ W, u ∈ hwSub a μ ∧ g u = g w := by
  obtain ⟨U, sU, h1, h2⟩ :=
    (GlobalTheory.T.glBlock_finiteDim_module_structure p q V a ha W hW sW fun v _ => hwt v).1 (W ⊓ LinearMap.ker g) inf_le_left
      (kStable_inf sW (kStable_ker g hg))
  have hle : U ≤ W := h2 ▸ le_sup_right
  rw [← h2] at hw
  obtain ⟨y, hy, u, hu, rfl⟩ := Submodule.mem_sup.1 hw
  have e : g u = g (y + u) := by rw [map_add, LinearMap.mem_ker.1 hy.2, zero_add]
  refine ⟨u, hle hu, hw_of_map g hg sU (fun x hx h0 => ?_) hu (e ▸ h), e⟩
  have : x ∈ W ⊓ LinearMap.ker g ⊓ U := ⟨⟨hle hx, h0⟩, hx⟩
  rwa [h1] at this
end GlobalTheory.FockAlg.MinFirst
