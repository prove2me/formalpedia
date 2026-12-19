-- Prove2me | solution 1 for GlobalTheory.T.rec_product_speh_satake
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T08:30:17.358206+00:00
-- url     : https://prove2.me/submissions/941ea8ba-509a-40e9-8f63-d0b2d60effb7

import Mathlib
import Definitions.hex_80.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecProductSpehSatake
import Definitions.hex_b8.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinIso
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_74.hex_26.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RecT
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_12.hex_74.Def_Formalism_SharpRestriction_LevelLetterCocycles_SphericalInertData
import Definitions.hex_59.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecProductSpehSatakeStatement
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_88.hex_46.Thm_GlobalTheory_FormDict_RecTLaws_recLaws_recT
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host GlobalTheory.HeightCounting NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.FormDict GlobalTheory.DefiniteBC
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.GenericUnitaryDualGL → GlobalTheory.Published.StandardCosocleGL → ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N) (T : GlobalTheory.RowTie.WDTie N A), RecProd (recT T hL) ∧ RecSpeh (recT T hL) ∧ RecSatake (recT T hL) := by
  first | exact @GlobalTheory.FormDict.RecTLaws.recLaws_recT | exact GlobalTheory.FormDict.RecTLaws.recLaws_recT | (intros; apply GlobalTheory.FormDict.RecTLaws.recLaws_recT <;> assumption)
end _root_.GlobalTheory.T
