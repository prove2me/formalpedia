-- Prove2me | solution 1 for UpperTheory.TNZ.step_artinIne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T13:05:42.119492+00:00
-- url     : https://prove2.me/submissions/411560e0-d42c-4eb2-a411-012e161f3288

import Mathlib
import Definitions.hex_af.hex_44.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarOnInertiaProp
import Definitions.hex_62.hex_3f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PArtinIne
import Theorems.hex_be.hex_1b.Thm_UpperTheory_TNZ_P_artinIne_val_ine
import Theorems.hex_f2.hex_e4.Thm_UpperTheory_TNZ_P_artinIne_exists_ine
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_85.hex_2d.Thm_GlobalTheory_GalChar_exists_ine
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_80.hex_87.Thm_GlobalTheory_TwistChoice_exists_ine
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.TNZ
namespace UpperTheory.TNZ
theorem _root_.solution : ArtinInertiaProp := by
  intro E Ω _ _ _ _ _ A w h a ha
  exact ⟨P_artinIne.val_ine ha, P_artinIne.exists_ine ha⟩
end UpperTheory.TNZ
