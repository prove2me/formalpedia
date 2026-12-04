-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Link2_of_UJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:28:38.482722+00:00
-- url     : https://prove2.me/submissions/e9652255-7781-457b-bdf3-e63f0754b6bf

import Definitions.hex_e5.hex_ac.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UJClassFin
import Definitions.hex_f4.hex_01.Def_Formalism_PeriodIntegrals_UJClassMassAlt
import Definitions.hex_49.hex_ce.Def_Formalism_PeriodIntegrals_MassRankOne
import Definitions.hex_53.hex_38.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_FiniteDimensionalOfOrtho
import Definitions.hex_7a.hex_4e.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassZero
import Definitions.hex_9a.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassSteps
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassItems
import Theorems.hex_ad.hex_96.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_class_number_finite
import Theorems.hex_6e.hex_f1.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_class_mass_of_genus_classes
import Theorems.hex_dd.hex_87.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Link2_of_items


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
theorem _root_.solution (hM : PI.UJClassMass2.UJClassMass) : Link2 :=
  Link2_of_items (fun _ _ _ _ => class_number_finite _) (fun _ _ _ _ => class_mass_of_genus_classes hM _)
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
