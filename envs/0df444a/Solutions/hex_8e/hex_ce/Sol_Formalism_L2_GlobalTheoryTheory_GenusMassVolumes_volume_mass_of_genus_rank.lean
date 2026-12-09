-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.volume_mass_of_genus_rank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T20:37:55.160484+00:00
-- url     : https://prove2.me/submissions/0891de65-87bb-41bc-98e2-c49821ffbde2

import Definitions.hex_73.hex_e5.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PacketStatementOfGenusClasses
import Definitions.hex_b1.hex_6a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitaryClassMassHermitian
import Definitions.hex_82.hex_3f.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PacketStatementOfIndependence
import Theorems.hex_40.hex_30.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_classMass_of_D7
import Theorems.hex_3d.hex_05.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_classMassAt_of
import Theorems.hex_11.hex_15.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_class_number_finite_rank
import Theorems.hex_47.hex_cc.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_volume_mass_of_class_data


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
theorem _root_.solution (D : D7) (n : ℕ) (hT : VolTie D) (hG : GenusMassAt D n) : volumeAtLevelZero D n :=
  volume_mass_of_class_data D n hT hG (class_number_finite_rank D n) (classMassAt_of D (classMass_of_D7 D) n)
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
