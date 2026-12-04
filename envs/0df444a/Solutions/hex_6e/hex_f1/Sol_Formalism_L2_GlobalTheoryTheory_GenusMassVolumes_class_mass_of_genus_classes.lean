-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.class_mass_of_genus_classes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:22:44.23488+00:00
-- url     : https://prove2.me/submissions/7685bc51-4ce2-495d-8c5e-90b7767e9aca

import Definitions.hex_e5.hex_ac.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UJClassFin
import Definitions.hex_f4.hex_01.Def_Formalism_PeriodIntegrals_UJClassMassAlt
import Definitions.hex_49.hex_ce.Def_Formalism_PeriodIntegrals_MassRankOne
import Definitions.hex_53.hex_38.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_FiniteDimensionalOfOrtho
import Definitions.hex_7a.hex_4e.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassZero
import Definitions.hex_9a.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassSteps
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassItems
import Theorems.hex_51.hex_b5.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_exists_sig_ne
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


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
theorem _root_.solution (hM : PI.UJClassMass2.UJClassMass) (D : D7) : ClassMass D := by
  intro W hW hsig n g hcov hdisj
  exact hM D.host.F D.host.E D.sp.cm.sig W.V W.hT W.rank W.frame W.L0 (fun _ => rfl) (exists_sig_ne D)
    (fun τ => D.sp.cm.cmUnram.2.1 τ) W.herm W.nondeg W.standardTuple_isLattice
    (fun τ => by have h1 := hW τ; rw [hsig τ] at h1; exact h1) n g hcov hdisj
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
