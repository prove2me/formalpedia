-- Prove2me | solution 1 for Formalism.IndefR.Fin.svnSchurO_all_of_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:20:43.494219+00:00
-- url     : https://prove2.me/submissions/4aca1a2d-8656-4ce5-925d-b9676709ca04

import Definitions.hex_3f.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IntegrableOnOfPeriodic
import Definitions.hex_4d.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TwoSplitIdem
import Definitions.hex_92.hex_56.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisThC
import Definitions.hex_58.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_HeisSt
import Theorems.hex_d2.hex_b8.Thm_Formalism_IndefR_Fin_heisStable
import Theorems.hex_8c.hex_34.Thm_Formalism_IndefR_Fin_svnSchurO_all_of_heis
import Theorems.hex_ad.hex_ac.Thm_Formalism_IndefR_Fin_kernelId_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField Matrix Topology
open scoped TensorProduct ComplexConjugate ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (S T : HSp D)
namespace Formalism.IndefR.Fin
theorem _root_.solution (hC : CharComplete D) : SvNSchurOAll D :=
  svnSchurO_all_of_heis (kernelId_of hC) heisStable
end Formalism.IndefR.Fin
