-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.GermFibreKernels.germPartsC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:36:57.0754+00:00
-- url     : https://prove2.me/submissions/a24f44e6-941f-46c1-baa4-a95c1e7c4c67

import Definitions.hex_37.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermLocalOfFibres
import Definitions.hex_69.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FmSmulLeft
import Definitions.hex_ea.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveLocBOf
import Definitions.hex_cd.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBBLiftV
import Definitions.hex_64.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCLoc
import Definitions.hex_ec.hex_52.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PsiNegBetaL
import Definitions.hex_fe.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositivityBoundOfActual
import Definitions.hex_d7.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBJoint
import Definitions.hex_4e.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermPartsCompactSupport
import Theorems.hex_4e.hex_09.Thm_Formalism_FourierDecayAlt_P_GermFibreKernels_fibres_of
import Theorems.hex_36.hex_c0.Thm_Formalism_FourierDecayAlt_P_GermFibreKernels_cutSeq_cpt
import Theorems.hex_f8.hex_79.Thm_Formalism_FourierDecayAlt_P_GermFibreKernels_kolmogorov
import Theorems.hex_eb.hex_36.Thm_Formalism_FourierDecayAlt_P_PBJoint_built_setting_to_model_place
import Theorems.hex_cf.hex_f7.Thm_Formalism_FourierDecayAlt_P_positivity_bound
import Theorems.hex_e6.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_c1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.GermFibreKernels
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.PBK Formalism.FourierDecayAlt.P.GermRealisation Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open Classical
namespace Formalism.FourierDecayAlt.P.GermFibreKernels
theorem _root_.solution (hK : KerContB) (hR : GermRateB) : P5.ThmPActualCpt → PBASM.GermPartsC := by
  intro hA Cb
  have hKol : GramRealiseAll := fun α K hK => kolmogorov K hK
  obtain ⟨c1, h1⟩ := cutSeq_cpt Cb
  obtain ⟨c5, h5⟩ := positivity_bound hA Cb
  obtain ⟨c2, h2⟩ := hK Cb
  obtain ⟨c3, h3⟩ := hR hA Cb
  refine ⟨max (max c1 c5) (max c2 c3), ?_⟩
  intro E _ _ _ Wp Wq _ _ _ _ _ _ S p f χ A₀ hB n v
  have le1 : c1 ≤ max (max c1 c5) (max c2 c3) := le_max_of_le_left (le_max_left _ _)
  have le5 : c5 ≤ max (max c1 c5) (max c2 c3) := le_max_of_le_left (le_max_right _ _)
  have le2 : c2 ≤ max (max c1 c5) (max c2 c3) := le_max_of_le_right (le_max_left _ _)
  have le3 : c3 ≤ max (max c1 c5) (max c2 c3) := le_max_of_le_right (le_max_right _ _)
  have hcpt := h1 _ le1 E Wp Wq S p f χ A₀ hB n
  have hpos := h5 E Wp Wq S p f χ A₀ (PBJoint.built_setting_to_model_place le5 hB) _ (fun v ε hε => hcpt v ε hε)
  exact fibres_of hKol _ v hB.1 hB.2.1 hpos (h2 E Wp Wq S p f χ A₀ (PBJoint.built_setting_to_model_place le2 hB) n v)
    (h3 E Wp Wq S p f χ A₀ (PBJoint.built_setting_to_model_place le3 hB) n v)
end Formalism.FourierDecayAlt.P.GermFibreKernels
