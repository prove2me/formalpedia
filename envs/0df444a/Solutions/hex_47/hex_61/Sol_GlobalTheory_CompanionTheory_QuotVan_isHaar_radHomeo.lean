-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QuotVan.isHaar_radHomeo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:15:25.369135+00:00
-- url     : https://prove2.me/submissions/0c7c4620-1314-4fda-8784-b80cb7bc77c5

import Mathlib
import Definitions.hex_e9.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMulRightInvariantOfCenter
import Definitions.hex_06.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulVecMemUniRad
import Theorems.hex_48.hex_28.Thm_GlobalTheory_CompanionTheory_QuotVan_map_nmul
import Theorems.hex_4f.hex_6a.Thm_GlobalTheory_CompanionTheory_QuotVan_radHomeo_nmul
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QuotVan
variable {n : ℕ} {W₁ W₂ : Submodule ℂ (Fin n → ℂ)}
namespace GlobalTheory.CompanionTheory.QuotVan
theorem _root_.solution [MeasurableSpace (GL (Fin n) ℂ)] [BorelSpace (GL (Fin n) ℂ)]
    [MeasurableSpace (nilrad W₁ W₂)] [BorelSpace (nilrad W₁ W₂)]
    (hW : W₁ ≤ W₂) (ν : Measure (nilrad W₁ W₂)) [ν.IsAddHaarMeasure] :
    (ν.map (radHomeo hW)).IsHaarMeasure := by
  have hm := (radHomeo hW).measurable
  haveI : IsFiniteMeasureOnCompacts (ν.map (radHomeo hW)) := ⟨fun K hK => by
    rw [(radHomeo hW).measurableEmbedding.map_apply]
    exact ((radHomeo hW).isCompact_preimage.2 hK).measure_lt_top⟩
  haveI : (ν.map (radHomeo hW)).IsOpenPosMeasure :=
    (radHomeo hW).continuous.isOpenPosMeasure_map (radHomeo hW).surjective
  haveI : (ν.map (radHomeo hW)).IsMulLeftInvariant := ⟨fun a => by
    obtain ⟨A, rfl⟩ := (radHomeo hW).surjective a
    have hc : (fun x => radHomeo hW A * x) ∘ (radHomeo hW) = (radHomeo hW) ∘ GlobalTheory.CompanionTheory.LocVan.nmul hW A :=
      funext fun X => (radHomeo_nmul hW A X).symm
    have hnm : Measurable (GlobalTheory.CompanionTheory.LocVan.nmul hW A) := by
      have : Continuous (GlobalTheory.CompanionTheory.LocVan.nmul hW A) := Continuous.subtype_mk
        ((continuous_const.add continuous_subtype_val).add
          (continuous_const.matrix_mul continuous_subtype_val)) _
      exact this.measurable
    rw [Measure.map_map (measurable_const_mul _) hm, hc, ← Measure.map_map hm hnm, map_nmul hW ν A]⟩
  exact ⟨⟩
end GlobalTheory.CompanionTheory.QuotVan
