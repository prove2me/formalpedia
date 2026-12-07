-- Prove2me | solution 1 for GlobalTheory.LineStabLevi.gram_incM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:16:35.859754+00:00
-- url     : https://prove2.me/submissions/ccc8e1fb-addb-4457-ae4a-53e8d4ad2d98

import Mathlib
import Definitions.hex_b3.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLocalTorusFactorization
import Definitions.hex_92.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocOpInfMul
import Definitions.hex_15.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicLineScalarCharacter
import Theorems.hex_1c.hex_47.Thm_GlobalTheory_LineStabLevi_gram_frame_herm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_e1.hex_ec.Thm_GlobalTheory_PlaneLeviExt_cA_incM
import Theorems.hex_07.hex_f7.Thm_GlobalTheory_PlaneLeviExt_incM_mul
import Theorems.hex_1c.hex_ba.Thm_GlobalTheory_PlaneLeviExt_incM_transpose
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LineStabLevi
open GlobalTheory.PlaneLeviExt GlobalTheory.PlaneLeviAt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {d d₁ : ℕ} {hd : d = d₁ + 2} {H : Plane E d d₁}
namespace GlobalTheory.LineStabLevi
theorem _root_.solution (σ : E →ₐ[F] E) (hσ : ∀ z, σ (σ z) = z) (B : Base F E) {V : Spc F E d} {V₁ : Spc F E d₁}
    {i₀ i₁ r s : ℕ} (hV : V.IsHerm σ B r s) (hA : H.IsAdapted σ B V V₁ i₀ i₁) :
    (incM F (frame H))ᵀ * incM F V.J * (incM F (frame H)).map (cA σ) =
      incM F (Matrix.fromBlocks V₁.J 0 0 hypH) := by
  rw [← gram_frame_herm σ hσ B hV hA, incM_mul, incM_mul, incM_transpose, cA_incM]
end GlobalTheory.LineStabLevi
