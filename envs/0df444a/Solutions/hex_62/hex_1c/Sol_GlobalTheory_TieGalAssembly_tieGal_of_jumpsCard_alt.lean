-- Prove2me | solution 1 for GlobalTheory.TieGalAssembly.tieGal_of_jumpsCard_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:36:01.818187+00:00
-- url     : https://prove2.me/submissions/1c277fe3-bae2-4067-89cc-550134504eb9

import Definitions.hex_12.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GaloisCompatibilityOfJumps
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_ba.hex_50.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CharacterChoiceData
import Definitions.hex_59.hex_00.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_DecompAway
import Definitions.hex_a2.hex_0b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ImportsTerAlt
import Definitions.hex_53.hex_b3.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ImportsTerBisStatement
import Definitions.hex_dd.hex_ac.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_GaloisTwistStatement
import Definitions.hex_6f.hex_50.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_IsRecTOfIsRec
import Definitions.hex_0a.hex_2f.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_TieGalOfJumpsCard
import Theorems.hex_2e.hex_41.Thm_GlobalTheory_ConjGal_main_alt_alt
import Theorems.hex_6f.hex_7a.Thm_GlobalTheory_CrysWD_crysIffWD
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_b3.hex_e6.Thm_GlobalTheory_SumRepAdd_main_alt_alt
import Theorems.hex_89.hex_05.Thm_GlobalTheory_T_de_rham_weight_direct_sum_alt
import Theorems.hex_8b.hex_1a.Thm_GlobalTheory_T_de_rham_weight_twist_character_alt
import Theorems.hex_df.hex_c6.Thm_GlobalTheory_TieGalAssembly_potCrysIffWD
import Theorems.hex_39.hex_74.Thm_GlobalTheory_WeilDeligne_InertiaSplit_decomp_away_alt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.TieGalAssembly
namespace GlobalTheory.TieGalAssembly
theorem _root_.solution (hDR : GlobalTheory.Published.DeRhamPotSemistable) (hL : _root_.UpperTheory.Zero.LLC.RecTExists) (D : D7) (P : _root_.GlobalTheory.NPin.CharacterChoiceData hL D)
    (hJ : JumpsCard D.nd D.naut) : Formalism.MainNotions.SumRepresentations.At.TieGal D.nd D.naut :=
  ⟨GlobalTheory.CrysWD.crysIffWD D, potCrysIffWD D, hJ, fun i => ⟨_root_.GlobalTheory.WeilDeligne.InertiaSplit.decomp_away_alt hDR hL D P i, _root_.GlobalTheory.ConjGal.main_alt_alt hDR hL D P i,
    _root_.GlobalTheory.T.de_rham_weight_direct_sum_alt hDR hL D P i, _root_.GlobalTheory.T.de_rham_weight_twist_character_alt hDR hL D P i⟩⟩
end GlobalTheory.TieGalAssembly
