-- Prove2me | solution 1 for GlobalTheory.AVGood.tameAtG_of_tameAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T12:55:33.58146+00:00
-- url     : https://prove2.me/submissions/9143ef92-6388-4ba9-a9c3-6374b8b26e7d

import Mathlib
import Definitions.hex_a2.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedNeBotOfMemSupport
import Definitions.hex_bc.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameHeckeCharacterSplitPlaceLocalComponentStatement
import Definitions.hex_56.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterSplitPlaceComponentUniqueStatement
import Definitions.hex_84.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompAtEqOneOfTameAt
import Theorems.hex_b9.hex_c4.Thm_GlobalTheory_AVGood_compAt_eq_one_of_tameAt
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.AVGood
namespace GlobalTheory.AVGood
theorem _root_.solution (D : D7) (tup : D.what₂.Tup → Fin D.R.m → HChar D.host.E)
    (h : ∀ (i : D.nd.Loc) (j : Fin D.R.m) (k : Fin 2) (v : D.nd.PlG k), (tup (D.nd.mu i) j).TameAt (D.naut.plGw k v)) :
    TameAtG D tup := by
  intro i j k v s ξ hw hξ u hu
  exact compAt_eq_one_of_tameAt s _ (hw ▸ h i j k v) ξ hξ u hu
end GlobalTheory.AVGood
