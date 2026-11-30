-- Prove2me | solution 1 for GlobalTheory.St.Lat.latExists_of_forms0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:40:24.378924+00:00
-- url     : https://prove2.me/submissions/8a677afd-f766-4116-9fe2-9a37d8f999b1

import Mathlib
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_08.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LatExistsOfSteps
import Definitions.hex_f7.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsPrimitiveVectorNormNegHyperbolicPairStatement
import Definitions.hex_dd.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsotropicOrthHyp
import Definitions.hex_6d.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnramifiedDegreeOneOfNcardPlacesOver
import Definitions.hex_32.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatExistsOfForms0
import Theorems.hex_af.hex_44.Thm_GlobalTheory_IsoOrthHyp_exists_isotropic_orth_hyp
import Theorems.hex_16.hex_f3.Thm_GlobalTheory_St_Lat_latExists_of
import Theorems.hex_88.hex_bd.Thm_GlobalTheory_T_exists_primitive_vector_norm_neg_hyperbolicPair
import Theorems.hex_49.hex_10.Thm_GlobalTheory_unramified_degree_one_of_ncard_placesOver


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.SG.SplitPrimeNormLemmas
open GlobalTheory GlobalTheory.St GlobalTheory.St.Lat
namespace GlobalTheory.St.Lat
theorem _root_.solution : ∀ D : D7, Formalism.L2.Forms.Forms0 D D.u₀ → LatExists D := by
  intro D hF
  refine GlobalTheory.St.Lat.latExists_of ?_ ?_ D ?_
  · exact GlobalTheory.T.exists_primitive_vector_norm_neg_hyperbolicPair
  · exact GlobalTheory.unramified_degree_one_of_ncard_placesOver
  · exact GlobalTheory.IsoOrthHyp.exists_isotropic_orth_hyp D hF
end GlobalTheory.St.Lat
