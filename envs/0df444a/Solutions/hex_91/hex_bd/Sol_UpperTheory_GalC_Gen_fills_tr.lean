-- Prove2me | solution 1 for UpperTheory.GalC.Gen.fills_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:55:45.443626+00:00
-- url     : https://prove2.me/submissions/0d0966e7-ca11-4273-825b-375194b739d0

import Definitions.hex_73.hex_75.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NStageTrivialCharacterCoeffEqAlt
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_ef.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_BuDefQEta
import Theorems.hex_f0.hex_58.Thm_UpperTheory_GalC_Gen_ioP_instTr
import Theorems.hex_30.hex_42.Thm_UpperTheory_GalC_Gen_gainP_instTr
import Theorems.hex_4c.hex_48.Thm_UpperTheory_GalC_Gen_TTP_tr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalC UpperTheory.GalC.Gen
open Formalism.BasicNotions Formalism.MainNotions NumberField
open GlobalTheory.HeightCounting
variable {D : D7} (Λ : Raw D)
set_option maxHeartbeats 1600000
variable {L : SizeData₂ D} (X : G.Inst D L) (K : G.Consts) (a b : G.HH D → ℤ) (p j : ℕ)
namespace UpperTheory.GalC.Gen
theorem _root_.solution (w : D.what₂.places.Pl) (H : G.ParametersFill X K w) : G.ParametersFill (instTr Λ X) K w :=
  ⟨H.1, H.2.1, H.2.2.1.trans (TTP_tr Λ X K _ _ _).symm,
    fun h1 h2 j hj => (H.2.2.2.1 h1 h2 j hj).trans (gainP_instTr Λ X K _ _ _ _).symm,
    H.2.2.2.2.1.trans (tau_translate Λ X K _ _ _).symm, H.2.2.2.2.2.1.trans (ioP_instTr Λ X K _ _ _).symm, H.2.2.2.2.2.2⟩
end UpperTheory.GalC.Gen
