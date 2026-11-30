-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ClassSteps.uJClassMass_of_genus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T10:08:24.79852+00:00
-- url     : https://prove2.me/submissions/6b99aca0-81e1-4d3d-afbe-5177d3a21076

import Definitions.hex_16.hex_79.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_UJClassMassOfOpen
import Definitions.hex_08.hex_dd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassFiniteness_AdelicBounds
import Definitions.hex_e4.hex_fb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassFiniteness_LatticeClassesFiniteRefinement
import Definitions.hex_8a.hex_ac.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassFiniteness_PosDefOfDefiniteSignatureHolds
import Definitions.hex_9a.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassSteps
import Theorems.hex_8b.hex_59.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_ClassSteps_latStep_of
import Theorems.hex_89.hex_9a.Thm_PI_UnitaryGroupMassFormula_UJClassMass_uJClassMass_of_open


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ClassSteps
open NumberField PI.UJClassFin PI.UJClassMass PI.UnitaryGroupMassFormula.UJClassMass Formalism.HermitianLatticesTheory
open scoped TensorProduct ComplexOrder
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ClassSteps
theorem _root_.solution (hG : LatGenus) (hS : SurjStep) : PI.UJClassMass2.UJClassMass :=
  uJClassMass_of_open (latStep_of hG) hS
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ClassSteps
