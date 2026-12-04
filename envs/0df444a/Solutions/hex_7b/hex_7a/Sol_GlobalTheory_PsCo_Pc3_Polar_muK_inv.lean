-- Prove2me | solution 1 for GlobalTheory.PsCo.Pc3.Polar.muK_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:30:07.451142+00:00
-- url     : https://prove2.me/submissions/acc7d296-cbda-4442-b47e-91a7ebc50850

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_21.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PBConjTranspose
import Definitions.hex_ee.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarMirror
import Definitions.hex_3a.hex_dd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarInv
import Definitions.hex_65.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousDen
import Theorems.hex_71.hex_38.Thm_GlobalTheory_PsCo_Pc3_Polar_continuous_kap
import Theorems.hex_c8.hex_20.Thm_GlobalTheory_PsCo_Pc3_Polar_map_kap
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
import Theorems.hex_fb.hex_7c.Thm_ReciprocityTheory_ChartRestriction_DS_CompactHaarProbability_dk_inv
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
open MeasureTheory
open Formalism.REAL (UJ KG toM toMK muK)
open GlobalTheory.PsCo.Pc1
open ReciprocityTheory.ChartRestriction.DS (PCoord pmat Jac dk muCD cPQ polarM)
open scoped NNReal ENNReal
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc3 GlobalTheory.PsCo.Pc3.Polar
variable {n : ℕ}
namespace GlobalTheory.PsCo.Pc3.Polar
theorem _root_.solution (ε : Fin n → Bool) : (muK ε).IsInvInvariant := by
  rw [← map_kap ε]
  constructor
  show Measure.map Inv.inv (Measure.map (kap ε) (dk ε)) = Measure.map (kap ε) (dk ε)
  have hm : Measurable (kap ε) := (continuous_kap ε).measurable
  rw [Measure.map_map measurable_inv hm]
  have e1 : Measure.map (fun x => x⁻¹) (dk ε) = dk ε := by
    exact ReciprocityTheory.ChartRestriction.DS.CompactHaarProbability.dk_inv ε
  calc Measure.map (Inv.inv ∘ kap ε) (dk ε) = Measure.map (kap ε ∘ fun x => x⁻¹) (dk ε) := rfl
    _ = Measure.map (kap ε) (Measure.map (fun x => x⁻¹) (dk ε)) :=
        (Measure.map_map hm measurable_inv).symm
    _ = Measure.map (kap ε) (dk ε) := by rw [e1]
end GlobalTheory.PsCo.Pc3.Polar
