-- Prove2me | solution 1 for PI.OrbJet.OrbW.hasSubst_orbX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:30:24.511159+00:00
-- url     : https://prove2.me/submissions/2c610886-a8f1-408d-bbcc-e45f3a9ea1ac

import Definitions.hex_e7.hex_53.Def_Formalism_PeriodIntegrals_OrbRestr
import Definitions.hex_b1.hex_3b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_KillSubst
import Definitions.hex_52.hex_e2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_OrbEmb
import Definitions.hex_50.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetRestriction_ConstantCoeffZeroOfVanishing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.OrbJet PI.OrbJet.OrbW
open Formalism.BasicNotions Formalism.MainNotions.G MvPowerSeries Finsupp PI.OrbJet PI.OrbShared
variable {σ τ υ R : Type*} [CommRing R]
namespace PI.OrbJet.OrbW
theorem _root_.solution (D : D7) (p : ℕ) [Fact p.Prime] {N0 N1 : ℕ} (r : Pl D) (a : Fin N0) (b : Fin N1) :
    HasSubst (fun s : ZMod (nP D p) =>
      (X (orbMap D p r s, a, b) : MvPowerSeries (Pl D × Fin N0 × Fin N1) ℂ_[p])) := hasSubst_of_constantCoeff_zero (fun s => constantCoeff_X _)
end PI.OrbJet.OrbW
