-- Prove2me | solution 1 for GlobalTheory.LeviFrameH.isLevi_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:18:23.709598+00:00
-- url     : https://prove2.me/submissions/a291212f-e26b-437b-b6ce-ee44bf2a8ab5

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationLeviIntegralImports
import Definitions.hex_d0.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPlaneRestriction
import Definitions.hex_a4.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameDualGram
import Definitions.hex_66.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementSmallUnitary
import Definitions.hex_22.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviLiftOfAdaptedPlane
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviFrameH
namespace GlobalTheory.LeviFrameH
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    {n n₁ : ℕ} {X : Spc F E n} {X₁ : Spc F E n₁} (H : Plane E n n₁) (l : (AE F E)ˣ) (g₀ : UA σ X₁.J)
    (m₀ m₁ : UA σ X.J) (h₀ : IsLevi (W₁ := X₁) H l 1 m₀) (h₁ : IsLevi (W₁ := X₁) H 1 g₀ m₁) :
    IsLevi (W₁ := X₁) H l g₀ (m₀ * m₁) := by
  obtain ⟨a0, b0, c0⟩ := h₀
  obtain ⟨a1, b1, c1⟩ := h₁
  have hm : mat (m₀ * m₁) = mat m₀ * mat m₁ := rfl
  have h1 : mat (1 : UA σ X₁.J) = 1 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hm, ← Matrix.mulVec_mulVec, a1, Units.val_one, one_smul, a0]
  · rw [hm, ← Matrix.mulVec_mulVec, b1, inv_one, Units.val_one, map_one, one_smul, b0]
  · rw [hm, Matrix.mul_assoc, c1, ← Matrix.mul_assoc, c0, h1, Matrix.mul_one]
end GlobalTheory.LeviFrameH
