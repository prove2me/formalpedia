-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.definite_volume_mass_of_tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T04:49:06.821175+00:00
-- url     : https://prove2.me/submissions/4a60403a-d3a8-4351-aa6b-77d69c1a7f89

import Definitions.hex_73.hex_e5.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PacketStatementOfGenusClasses
import Definitions.hex_b1.hex_6a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitaryClassMassHermitian
import Definitions.hex_82.hex_3f.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PacketStatementOfIndependence
import Theorems.hex_ba.hex_ea.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_definite_class_decomposition
import Theorems.hex_29.hex_b7.Thm_Formalism_MainNotions_RT_genus_mass_of_class_decomposition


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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
theorem _root_.solution (D : D7) (hG : GenusMassStd D) : Formalism.MainNotions.RT.GenusMassUnderVolume D :=
  Formalism.MainNotions.RT.genus_mass_of_class_decomposition D hG (definite_class_decomposition D)
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
