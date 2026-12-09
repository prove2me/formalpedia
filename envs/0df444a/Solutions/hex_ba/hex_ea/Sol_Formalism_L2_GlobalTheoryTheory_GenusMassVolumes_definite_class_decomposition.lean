-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.definite_class_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T18:42:02.330477+00:00
-- url     : https://prove2.me/submissions/b8f17ec2-7bb5-4980-8c19-38df840ba036

import Definitions.hex_73.hex_e5.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PacketStatementOfGenusClasses
import Definitions.hex_b1.hex_6a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitaryClassMassHermitian
import Definitions.hex_82.hex_3f.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PacketStatementOfIndependence
import Theorems.hex_8c.hex_57.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_genus_class_mass
import Theorems.hex_99.hex_d1.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_defClassDecomp_of_UJ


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
theorem _root_.solution (D : D7) : DefClassDecomp D := defClassDecomp_of_UJ genus_class_mass D
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
