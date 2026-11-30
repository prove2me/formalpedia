-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ClassSteps.latStep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T09:13:54.119051+00:00
-- url     : https://prove2.me/submissions/004217f5-0f16-4d70-8c3a-4b1874bdd459

import Definitions.hex_16.hex_79.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_UJClassMassOfOpen
import Definitions.hex_08.hex_dd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassFiniteness_AdelicBounds
import Definitions.hex_e4.hex_fb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassFiniteness_LatticeClassesFiniteRefinement
import Definitions.hex_8a.hex_ac.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassFiniteness_PosDefOfDefiniteSignatureHolds
import Definitions.hex_9a.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassSteps
import Theorems.hex_56.hex_0d.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_ClassSteps_latLattice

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
theorem _root_.solution (hG : LatGenus) : LatStep := by
  intro F E _ _ _ _ _ _ σ V _ _ _ _ _ h M b L0 hσ hθ hτ hsymm hnd hL hsig g
  obtain ⟨N, hNs, hNl⟩ := latLattice F E σ V h M b L0 hσ hτ hL hsig g
  exact ⟨N, hNs, hNl, hG F E σ V h M b L0 hσ hθ hτ hsymm hnd hL hsig g N hNs hNl⟩
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ClassSteps
