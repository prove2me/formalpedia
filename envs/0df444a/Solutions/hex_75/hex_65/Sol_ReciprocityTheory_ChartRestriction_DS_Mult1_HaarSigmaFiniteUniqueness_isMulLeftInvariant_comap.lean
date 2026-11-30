-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.HaarSigmaFiniteUniqueness.isMulLeftInvariant_comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:49:54.124409+00:00
-- url     : https://prove2.me/submissions/af244e4f-d286-4639-9e38-aa8456efea9e

import Definitions.hex_bc.hex_18.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StSchurW
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_fe.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JHaarSFA
import Theorems.hex_e8.hex_a5.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_HaarSigmaFiniteUniqueness_mEmb
import Theorems.hex_db.hex_06.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_HaarSigmaFiniteUniqueness_map_comap_val
import Theorems.hex_20.hex_01.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_HaarSigmaFiniteUniqueness_continuous_lmulM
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
open MeasureTheory
open scoped NNReal ENNReal
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.HaarSigmaFiniteUniqueness
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ} {U : Set (Mat k r)} [hU : Fact (IsClosedSubgroup U)]
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.HaarSigmaFiniteUniqueness
theorem _root_.solution (μ : Measure (Mt k r)) (hc : μ (Aset U)ᶜ = 0)
    (hl : ∀ a ∈ U, μ.map (lmulM a) = μ) :
    (μ.comap (Subtype.val : Aset U → Mt k r)).IsMulLeftInvariant := by
  constructor
  intro g
  have hm : Measurable (fun x : Aset U => g * x) := by
    refine Measurable.subtype_mk ?_
    exact (continuous_lmulM (toM g)).measurable.comp measurable_subtype_coe
  have hval : Subtype.val ∘ (fun x : Aset U => g * x) = lmulM (toM g) ∘ Subtype.val := rfl
  have hmap : ((μ.comap (Subtype.val : Aset U → Mt k r)).map (fun x : Aset U => g * x)).map Subtype.val
      = (μ.comap (Subtype.val : Aset U → Mt k r)).map Subtype.val := by
    rw [Measure.map_map (mEmb (U := U)).measurable hm, hval,
      ← Measure.map_map (continuous_lmulM (toM g)).measurable (mEmb (U := U)).measurable,
      map_comap_val μ hc, hl (toM g) g.2]
  ext s hs
  have h1 := congrArg (fun m : Measure (Mt k r) => m (Subtype.val '' s)) hmap
  rwa [(mEmb (U := U)).map_apply, (mEmb (U := U)).map_apply,
    Set.preimage_image_eq _ Subtype.val_injective] at h1
end ReciprocityTheory.ChartRestriction.DS.Mult1.HaarSigmaFiniteUniqueness
