-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.th_subst_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:00:19.79371+00:00
-- url     : https://prove2.me/submissions/a6cf3369-a9b3-4619-a62d-a27ff9b4732a

import Definitions.hex_1f.hex_65.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ExpansionAllPlacesOfPlace
import Definitions.hex_04.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ExistsAtPiG1EqCPowMulIntegralSeries
import Theorems.hex_ee.hex_77.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_atPi_eq_rescale


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.InvariantFactorPaths.G7 (lgF lamF Gser Aser Aser' AA leadT G1)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution {κ τ R : Type} [Finite κ] [CommRing R] (vp : R) (s : κ → MvPowerSeries τ R)
    (hs : MvPowerSeries.HasSubst s) (f : MvPowerSeries κ R) :
    MvPowerSeries.subst (fun k => MvPowerSeries.C vp * s k) f = MvPowerSeries.subst s (atPi vp f) := by
  rw [atPi_eq_rescale, MvPowerSeries.rescale_eq_subst,
    MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.HasSubst.smul_X _) hs]
  congr 1
  funext k
  have : ((fun _ : κ => vp) • (MvPowerSeries.X : κ → MvPowerSeries κ R)) k =
      MvPowerSeries.C vp * MvPowerSeries.X k := by
    rw [Pi.smul_apply', MvPowerSeries.smul_eq_C_mul]
  rw [this, ← MvPowerSeries.coe_substAlgHom hs, map_mul, MvPowerSeries.substAlgHom_X]
  congr 1
  exact ((MvPowerSeries.substAlgHom hs).commutes vp).symm
end Formalism.MainNotions.FormalGroupSystem.Pf
