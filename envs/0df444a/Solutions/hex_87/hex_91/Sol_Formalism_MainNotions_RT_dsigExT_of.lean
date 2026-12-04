-- Prove2me | solution 1 for Formalism.MainNotions.RT.dsigExT_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:17:22.597285+00:00
-- url     : https://prove2.me/submissions/638eea7b-c2ae-44a7-91f2-0917e6ffdbf3

import Definitions.hex_f8.hex_7d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkMin
import Definitions.hex_cf.hex_50.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_TheoremThreeAllUnitary
import Definitions.hex_93.hex_39.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_NonvanishingBesselPeriod
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_9c.hex_47.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeUnderScaleOfGeneral
import Theorems.hex_f1.hex_9f.Thm_Formalism_MainNotions_BridgeCSchur_fdeg_of_DS
import Theorems.hex_96.hex_36.Thm_Formalism_MainNotions_S_Inh_obj_isHCParam_lamSH
import Theorems.hex_16.hex_53.Thm_Formalism_MainNotions_StandardLattice_isFormalDegree_smul_measure


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RT
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S MeasureTheory Matrix
namespace Formalism.MainNotions.RT
theorem _root_.solution (D : D7) (hE : DiscreteSeriesWeylDimension.DiscreteSeriesExists) : DsigExT D := by
  intro hT
  unfold StandardLattice.DsigEx
  intro τ
  unfold dsigTie at hT
  obtain ⟨H, i1, i2, σ, hσ⟩ := hE _ (epsSH D.R) (lamSH D.R (D.hc τ))
    (Formalism.MainNotions.S.Inh.obj_isHCParam_lamSH D.R (D.hc τ))
  obtain ⟨hC, -⟩ := id hσ
  obtain ⟨d, hd⟩ := Formalism.MainNotions.BridgeCSchur.fdeg_of_DS _ σ hσ
  have hc := D.s.cdScale_pos (2 * D.R.rS + D.R.k + 1) (epsSH D.R)
  have h3 := Formalism.MainNotions.StandardLattice.isFormalDegree_smul_measure _ σ d _ hc hd
  have h4 := hT τ H σ _ hσ h3
  refine ⟨H, i1, i2, σ, hσ, ?_⟩
  rw [← h4]
  exact h3
end Formalism.MainNotions.RT
