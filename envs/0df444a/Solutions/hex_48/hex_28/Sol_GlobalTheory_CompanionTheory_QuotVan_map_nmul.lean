-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QuotVan.map_nmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:52:51.953132+00:00
-- url     : https://prove2.me/submissions/3c09e308-2ab0-4736-8070-93e1959bb412

import Mathlib
import Definitions.hex_e9.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMulRightInvariantOfCenter
import Definitions.hex_06.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulVecMemUniRad
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_bf.hex_54.Thm_GlobalTheory_CompanionTheory_NilChangeVar_map_shear
import Theorems.hex_a6.hex_73.Thm_GlobalTheory_CompanionTheory_NilChangeVar_nil_mul_mem
import Theorems.hex_3a.hex_df.Thm_GlobalTheory_CompanionTheory_NilChangeVar_nil_mul_two
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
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
theorem _root_.solution [MeasurableSpace (nilrad W₁ W₂)] [BorelSpace (nilrad W₁ W₂)]
    (hW : W₁ ≤ W₂) (ν : Measure (nilrad W₁ W₂)) [ν.IsAddHaarMeasure] (A : nilrad W₁ W₂) :
    Measure.map (GlobalTheory.CompanionTheory.LocVan.nmul hW A) ν = ν := by
  let P : nilrad W₁ W₂ → nilrad W₁ W₂ := fun X => ⟨A.1 * X.1, GlobalTheory.CompanionTheory.LocVan.nil_mul_mem hW A.2 X.2⟩
  have hPc : Continuous P :=
    Continuous.subtype_mk (continuous_const.matrix_mul continuous_subtype_val) _
  have hsh : Measure.map (fun X => X + P X) ν = ν :=
    GlobalTheory.CompanionTheory.NilChangeVar.map_shear ν (GlobalTheory.CompanionTheory.NilChangeVar.nilrad2 W₁ W₂) P hPc
      (fun X => GlobalTheory.CompanionTheory.NilChangeVar.nil_mul_mem A.2 X.2)
      (fun X Y hY => Subtype.ext (by
        change A.1 * (X.1 + Y.1) = A.1 * X.1
        rw [mul_add, GlobalTheory.CompanionTheory.NilChangeVar.nil_mul_two A.2 hY.1, add_zero]))
  have hf : GlobalTheory.CompanionTheory.LocVan.nmul hW A = (fun X => X + A) ∘ fun X => X + P X := by
    funext X
    refine Subtype.ext ?_
    change A.1 + X.1 + A.1 * X.1 = X.1 + A.1 * X.1 + A.1
    abel
  have hm : Measurable fun X : nilrad W₁ W₂ => X + P X := (continuous_id.add hPc).measurable
  rw [hf, ← Measure.map_map (measurable_add_const A) hm, hsh]
  exact map_add_right_eq_self ν A
end GlobalTheory.CompanionTheory.QuotVan
