-- Prove2me | solution 2 for GlobalTheory.FunObj.GivenAdm.givenStage_isAdmissible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T18:43:53.660502+00:00
-- url     : https://prove2.me/submissions/4033bbea-1621-4527-991a-8f49082f0910

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_b4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderMemAndPlaceAboveEqOfMem
import Theorems.hex_f6.hex_38.Thm_GlobalTheory_FunObj_GivenAdm_isPath_givenPath
import Theorems.hex_3f.hex_b6.Thm_GlobalTheory_FunObj_GivenAdm_isAdmissible_of_laws
import Theorems.hex_98.hex_bc.Thm_GlobalTheory_FunObj_GivenAdm_isNatDatum_givenDatum
import Theorems.hex_4a.hex_a0.Thm_GlobalTheory_FunObj_GivenAdm_givenLevel_open
import Theorems.hex_1a.hex_22.Thm_GlobalTheory_FunObj_GivenAdm_row_law
import Theorems.hex_f2.hex_a0.Thm_GlobalTheory_FunObj_GivenAdm_column_law
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_05.hex_56.Thm_GlobalTheory_SecRingIso_FnCorresp_one
import Theorems.hex_49.hex_31.Thm_GlobalTheory_SplitFlip_Grid_isTensor_pureTensor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.GivenAdm
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw
  GlobalTheory.FunObj.borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {μ₀ : T}
variable {G : GridData L sc} {t : T} {w : Pl D.host.E}
variable (B : Frames G) (Φ : G.Datum)
namespace GlobalTheory.FunObj.GivenAdm
theorem _root_.solution {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {μ₀ : T} (hL : L.Is μ₀)
    {G : GridData L sc} (B : Frames G) (t : T) (Φ : G.Datum) {w : Pl D.host.E} (hw : w ∈ locPl G t) :
    (givenStage t w B Φ).IsAdmissible .one (unifAt w) (depthAt G w) :=
  ⟨isPath_givenPath _, fun X _ => givenLevel_open hL hw X,
    Grid.isTensor_pureTensor _ _ _ _ _ fun _ hb => isNatDatum_givenDatum B Φ hL hb,
    isAdmissible_of_laws _ _ _ _ _ (column_law B Φ hL hw) (row_law B Φ hL hw)⟩
end GlobalTheory.FunObj.GivenAdm
