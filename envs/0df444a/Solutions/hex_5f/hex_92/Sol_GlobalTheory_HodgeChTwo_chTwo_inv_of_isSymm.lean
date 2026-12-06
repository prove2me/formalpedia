-- Prove2me | solution 1 for GlobalTheory.HodgeChTwo.chTwo_inv_of_isSymm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:02:21.734646+00:00
-- url     : https://prove2.me/submissions/17b520f3-1271-443b-8e41-413d19ede6fc

import Mathlib
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
import Definitions.hex_77.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcExtensionTraceChernForms
import Definitions.hex_ae.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChTwoInvOfIsSymm
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_c4.hex_f5.Thm_GlobalTheory_HermFrame_OneFormBound_mono
import Theorems.hex_8d.hex_8c.Thm_GlobalTheory_HermFrame_TwoFormBound_mono
import Theorems.hex_44.hex_af.Thm_GlobalTheory_HermFrame_curv_dual
import Theorems.hex_18.hex_a9.Thm_GlobalTheory_IsPshC2On_mono
import Theorems.hex_cf.hex_42.Thm_GlobalTheory_SubQuotChTwo_chTwo_eq_trace
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology GlobalTheory.HermFrame
noncomputable section
open GlobalTheory GlobalTheory.HodgeChTwo
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
namespace GlobalTheory.HodgeChTwo
theorem _root_.solution {g : ℕ} {Y : E → Matrix (Fin g) (Fin g) ℂ} {z : E} (h : MContDiffAt 2 Y z)
    (hu : IsUnit (Y z).det) (hs : ∀ᶠ x in 𝓝 z, (Y x).IsSymm) (ξ₁ η₁ ξ₂ η₂ : E) :
    chTwo (fun x => (Y x)⁻¹) z ξ₁ η₁ ξ₂ η₂ = chTwo Y z ξ₁ η₁ ξ₂ η₂ := by
  have he : (fun x => (Y x)⁻¹) =ᶠ[𝓝 z] fun x => GlobalTheory.HermFrame.dualGram (Y x) := hs.mono fun x hx => by
    show (Y x)⁻¹ = (Y x)⁻¹ᵀ
    rw [transpose_nonsing_inv, hx.eq]
  have hc : ∀ ξ η, curv (fun x => (Y x)⁻¹) z ξ η = -(curv Y z ξ η)ᵀ := fun ξ η => by
    rw [curv_congr he, curv_dual h hu]
  have ht : ∀ P Q : Matrix (Fin g) (Fin g) ℂ, (-Pᵀ * -Qᵀ).trace = (Q * P).trace := fun P Q => by
    rw [neg_mul_neg, ← Matrix.transpose_mul, Matrix.trace_transpose]
  rw [GlobalTheory.SubQuotChTwo.chTwo_eq_trace, GlobalTheory.SubQuotChTwo.chTwo_eq_trace, hc, hc, hc, hc, ht, ht, ht, ht]
  ring
end GlobalTheory.HodgeChTwo
