-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.rests
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T12:12:08.489964+00:00
-- url     : https://prove2.me/submissions/bc665363-19c9-4c77-8aee-72361c80e019

import Definitions.hex_f0.hex_b6.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_LiftBoundOfIntegrality
import Definitions.hex_1d.hex_66.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_FormValuationGeNegDegree
import Definitions.hex_bf.hex_eb.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_HeckeValueEstimateOfRecordValue
import Definitions.hex_73.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_StabilizerCount
import Definitions.hex_d3.hex_79.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RestrictedHeckeIntegralOfEdges
import Definitions.hex_59.hex_b6.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TsumRatTail
import Definitions.hex_ca.hex_a0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_HeckeConditionOfAdm
import Definitions.hex_8d.hex_23.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SmulPsiGUp
import Definitions.hex_da.hex_79.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PositivityConditionHolds
import Definitions.hex_d6.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_CommonEigenvectorThird
import Definitions.hex_55.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RestEntOf
import Definitions.hex_63.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_FirstTheoremPlaceBound
import Definitions.hex_ab.hex_c3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EbBrJet
import Definitions.hex_ee.hex_d4.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PrvAndKernelCommutationUpToUnitsOfRests
import Theorems.hex_7d.hex_1f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_auxU_of_firstTheoremPlaceBound
import Theorems.hex_ff.hex_40.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_eb_brJet
import Theorems.hex_af.hex_39.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_expansions_multiply
import Theorems.hex_2a.hex_dc.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_first_theorem_place_bound
import Theorems.hex_97.hex_b4.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_hecke_place_bound
import Theorems.hex_c8.hex_68.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_restEnt_of
import Theorems.hex_64.hex_18.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_restGc
import Theorems.hex_0f.hex_00.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_second_lemma_place_bound
import Theorems.hex_df.hex_ee.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_theta_kernel_expansion
import Theorems.hex_29.hex_16.Thm_Formalism_MainNotions_G_LatticeSystems_theta_kernel_expansion


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime]
variable {X : Sys p}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (D : Formalism.BasicNotions.D7) (Y : Pend X) (hA : admitted D X Y) : Rests D X Y where
  S1 := theta_kernel_expansion D X Y hA
  allPlacesExpansion := expansions_multiply D X Y hA
  U2 := auxU_of_firstTheoremPlaceBound D (first_theorem_place_bound X Y D (restGc p) (eb_brJet X)) hA
  Ent := restEnt_of X Y D (second_lemma_place_bound X Y D (restGc p) (eb_brJet X))
    (hecke_place_bound X Y D (restGc p) (eb_brJet X)) hA
end Formalism.MainNotions.FormalGroupSystem.Pf
