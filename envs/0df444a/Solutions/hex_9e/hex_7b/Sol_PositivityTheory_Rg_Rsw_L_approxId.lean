-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.approxId
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T18:34:18.629126+00:00
-- url     : https://prove2.me/submissions/eeda3c42-f3bb-40f3-a365-c39b3e59071e

import Definitions.hex_0a.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LApproxIdB
import Definitions.hex_de.hex_f9.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LApproxIdD
import Definitions.hex_39.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LApproxId
import Theorems.hex_35.hex_67.Thm_PositivityTheory_Rg_Rsw_L_LApproxId_approxId_of
import Theorems.hex_ed.hex_94.Thm_PositivityTheory_Rg_Rsw_L_LApproxId_oneD


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open IsDedekindDomain NumberField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
namespace PositivityTheory.Rg.Rsw.L
theorem _root_.solution : IdemEx → ApproxId := fun _ => LApproxId.approxId_of LApproxId.oneD
end PositivityTheory.Rg.Rsw.L
