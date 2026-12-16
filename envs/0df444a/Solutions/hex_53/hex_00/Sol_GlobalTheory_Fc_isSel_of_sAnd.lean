-- Prove2me | solution 1 for GlobalTheory.Fc.isSel_of_sAnd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:02:39.501864+00:00
-- url     : https://prove2.me/submissions/5db7fd75-3bd1-488e-b4bd-dc1fcf9d5e3a

import Mathlib
import Definitions.hex_b5.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_EventuallyAllScaleContextsAndOfBoth
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_20.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LogCondLeThree
import Definitions.hex_e8.hex_50.Def_Development_AutomorphicArithmetic_CharacterBoxes_HostOfField
import Definitions.hex_39.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormPrimesAndLevelPrimeUnconditional
import Definitions.hex_79.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SmallPrimeOneOfPrimesRel
import Definitions.hex_90.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KitOfPoints
import Definitions.hex_da.hex_18.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeightWindowRequirementHostOfPoint
import Definitions.hex_a9.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WindowShareRequirementClosedFormProofStatement
import Definitions.hex_17.hex_53.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsObjectsOfAdmissibleTwistDatumStatement
import Definitions.hex_81.hex_59.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HasWithDutyWallAndChoices
import Definitions.hex_27.hex_60.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FixAndWinOfNumAt
import Definitions.hex_20.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VolumesEqMassesOfUnfold
import Definitions.hex_2d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLayerParametersAdmissible
import Definitions.hex_e1.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RecExGOfRecAtG
import Definitions.hex_85.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwGoodOneSetDiv
import Definitions.hex_f9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsClassSelOfRowL
import Theorems.hex_33.hex_0f.Thm_Formalism_HC_EvenData_exact
import Theorems.hex_bf.hex_b6.Thm_Formalism_HC_EvenGrp_exact
import Theorems.hex_bc.hex_b4.Thm_Formalism_HC_ModData_exact
import Theorems.hex_29.hex_7e.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_a2
import Theorems.hex_95.hex_80.Thm_ReciprocityTheory_PGsh_a0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.Fc
namespace GlobalTheory.Fc
theorem _root_.solution {Bd : BdT} {Q R : V4.Slot} {Lk : LkT Bd} {E : Par → BdP Bd} {𝒜 : FamClass} {σ : RawSel Bd 𝒜}
    (s : IsSel (sAnd Q R) Lk E 𝒜 σ) : IsSel Q Lk E 𝒜 σ := fun Fm hc => by
  obtain ⟨κ, h1, h2, h3⟩ := s Fm hc
  refine ⟨κ, h1, h2, fun x hx i => ⟨?_, (h3 x hx i).2⟩⟩
  obtain ⟨K, β, b, a0, a1, a2, a3⟩ := (h3 x hx i).1
  exact ⟨K, β, b, a0, a1.1, a2, a3⟩
end GlobalTheory.Fc
