-- Prove2me | solution 1 for GlobalTheory.GLHaar.muG_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T05:41:55.539105+00:00
-- url     : https://prove2.me/submissions/e212b25c-8b79-4fd5-a91f-eb5a547722aa

import Definitions.hex_cc.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlRes
import Definitions.hex_14.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsExpLieAlgebraComplexUnits
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarGLRealPointsDensityDetInv
import Theorems.hex_24.hex_d0.Thm_GlobalTheory_GLHaar_continuous_dL
import Theorems.hex_c4.hex_2c.Thm_GlobalTheory_GLHaar_isOpenEmbedding_jG
import Theorems.hex_f5.hex_6c.Thm_GlobalTheory_GLHaar_range_jG
import Theorems.hex_fb.hex_45.Thm_GlobalTheory_GLHaar_dL_ne_of_mem
import Theorems.hex_4f.hex_c9.Thm_GlobalTheory_GLHaar_mE
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_96.hex_dd.Thm_GlobalTheory_Grow_RapidDec_continuous
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_98.hex_41.Thm_UpperTheory_Reformulated_B_Gr23_abs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.HCA GroundTheory.Automorphic
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.GLHaar
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
open scoped ENNReal NNReal
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable [MeasurableSpace (glG E a)] [BorelSpace (glG E a)] (ν : Measure (Lie E a)) [hν : ν.IsAddHaarMeasure]
namespace GlobalTheory.GLHaar
theorem _root_.solution : IsFiniteMeasureOnCompacts (muG ν : Measure (glG E a)) := by
  refine ⟨fun K hK => ?_⟩
  rw [muG, mE.comap_apply]
  have hK' : IsCompact (jG '' K) := hK.image isOpenEmbedding_jG.continuous
  have hsub : jG '' K ⊆ invSet E a := by
    rw [← range_jG]
    exact Set.image_subset_range _ _
  rw [withDensity_apply _ hK'.measurableSet]
  have hc : ContinuousOn (fun x : Lie E a => |dL x|⁻¹) (jG '' K) :=
    continuous_dL.abs.continuousOn.inv₀ fun x hx => abs_ne_zero.2 (dL_ne_of_mem (hsub hx))
  exact (hc.integrableOn_compact hK').lintegral_lt_top
end GlobalTheory.GLHaar
