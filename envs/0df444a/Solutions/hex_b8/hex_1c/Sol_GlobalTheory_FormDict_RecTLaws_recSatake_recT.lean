-- Prove2me | solution 1 for GlobalTheory.FormDict.RecTLaws.recSatake_recT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:24:12.685499+00:00
-- url     : https://prove2.me/submissions/b5ebb57e-0da8-4257-bb08-e1319941de55

import Mathlib
import Definitions.hex_b8.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinIso
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_74.hex_26.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RecT
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_12.hex_74.Def_Formalism_SharpRestriction_LevelLetterCocycles_SphericalInertData
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_70.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrreducibleSecondFactorOfIrreducibleProductStatement
import Definitions.hex_8f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSatakeGLOfHasSatakeParametersPrincipalSeriesStatement
import Definitions.hex_7c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGenericOfIsLocComp
import Definitions.hex_1d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalLanglandsSpehProductStatement
import Definitions.hex_80.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecProductSpehSatake
import Theorems.hex_fc.hex_38.Thm_GlobalTheory_FormDict_RecTLaws_hasSatGL_rec
import Theorems.hex_c4.hex_c4.Thm_GlobalTheory_FormDict_RecTLaws_e_recT
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_74.hex_bf.Thm_GlobalTheory_CuspRep_ParLaws_isRec_locRec
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
open GlobalTheory GlobalTheory.FormDict GlobalTheory.FormDict.RecTLaws
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}
  (T : GlobalTheory.RowTie.WDTie N A) (hL : GlobalTheory.Published.LocalLanglandsGL)
namespace GlobalTheory.FormDict.RecTLaws
theorem _root_.solution : RecSatake (recT T hL) := by
  intro w n σ S hS
  obtain ⟨h1, h2⟩ := hasSatGL_rec (ParLaws.isRec_locRec hL (N.plOm.2 w)) σ S hS
  have hu : A.unr (recT T hL w n σ) := (T.unr w _).2 (by rw [e_recT]; exact h1)
  exact ⟨hu, (T.frobEig w _ hu).trans (by rw [e_recT]; exact h2)⟩
end GlobalTheory.FormDict.RecTLaws
