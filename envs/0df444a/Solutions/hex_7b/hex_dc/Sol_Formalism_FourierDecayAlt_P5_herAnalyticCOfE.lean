-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.herAnalyticCOfE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:20:43.048146+00:00
-- url     : https://prove2.me/submissions/c05d5cef-b9ed-4e8d-9678-d98fd1f91172

import Definitions.hex_5d.hex_b1.Def_Formalism_HermitianCurvature_CompositeFormulaOfDensities
import Definitions.hex_7f.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateSplitAssocMeasurePreserving
import Definitions.hex_cf.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HerClassesOfPartsC
import Definitions.hex_b0.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SfiniteOfIsHaarOn
import Theorems.hex_f7.hex_a3.Thm_Formalism_FourierDecayAlt_P5_sfinite_of_isHaarOn
import Theorems.hex_59.hex_b4.Thm_Formalism_FourierDecayAlt_P5_herK_sliceIn
import Theorems.hex_ce.hex_36.Thm_Formalism_FourierDecayAlt_P5_integral_formula_of_steps
import Theorems.hex_6c.hex_a8.Thm_Formalism_FourierDecayAlt_P5_kappaFibrePos
import Theorems.hex_f2.hex_c8.Thm_Formalism_FourierDecayAlt_P5_ofWordRR
import Theorems.hex_97.hex_45.Thm_Formalism_FourierDecayAlt_P5_topDensNonnegOfKappa
import Theorems.hex_6b.hex_0f.Thm_Formalism_FourierDecayAlt_P5_topIdentFromParts
import Theorems.hex_9e.hex_71.Thm_Formalism_FourierDecayAlt_P5_xKappaOfNF
import Theorems.hex_07.hex_2d.Thm_Formalism_FourierDecayAlt_P_frame_of_admissible_word
import Theorems.hex_79.hex_8b.Thm_Formalism_FourierDecayAlt_P_normal_form_actual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd
namespace Formalism.FourierDecayAlt.P5
theorem _root_.solution : HerAnalyticCOfE := by
  intro hE Wp Wq _ _ _ _ _ _ S _ _ P z z' π π' X μ L st l0 D hD hl1 hl2 hz hz' hπ hπ'
  obtain ⟨hAdj, hSD, hFI, hMeas⟩ := hE Wp Wq S P z z' π π' X μ L st l0 D hD hl1 hl2 hz hz' hπ hπ'
  haveI : SFinite μ := sfinite_of_isHaarOn _ μ hD.2.1
  have hTI := topIdentFromParts (S := S) P z z' π π' X μ L st (herK S P z z' π π' L st l0 D) l0 hD
    Formalism.FourierDecayAlt.P.frame_of_admissible_word ofWordRR hAdj
  have hXK := xKappaOfNF Formalism.FourierDecayAlt.P.normal_form_actual kappaFibrePos Wp Wq P z z' π π' X μ L st l0 hD
  have hTD := topDensNonnegOfKappa Wp Wq S P z z' π π' X μ L st l0 (herK S P z z' π π' L st l0 D) hD hl1 hl2 hXK
  exact ⟨hAdj, hSD, hFI, integral_formula_of_steps Wp Wq S P z z' π π' μ L st l0 _ hTI hTD herK_sliceIn hSD hMeas⟩
end Formalism.FourierDecayAlt.P5
