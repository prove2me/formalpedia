-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.sx_subst_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:39:14.392172+00:00
-- url     : https://prove2.me/submissions/3411c52f-3bdd-491b-ab87-456582a5e78e

import Definitions.hex_4c.hex_0f.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_BiadditiveFirstVariable
import Definitions.hex_bb.hex_3f.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_BiadditiveSecondVariable
import Theorems.hex_3d.hex_78.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_pair_hasSubst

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
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (lgF Gser IsLawOfLog cob at1 in3 d1 swap2 DivAB BetaHyp UnrOK)
attribute [local instance] Formalism.InvariantFactorPaths.G7.WModel.nf sx_charZero
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution {τ τ' : Type} {b : τ → MvPowerSeries τ' (K0 p)} (hb : MvPowerSeries.HasSubst b)
    {u v : MvPowerSeries τ (K0 p)} (hu : MvPowerSeries.constantCoeff u = 0) (hv : MvPowerSeries.constantCoeff v = 0)
    (H : MvPowerSeries (Fin 2) (K0 p)) :
    MvPowerSeries.subst b (MvPowerSeries.subst ![u, v] H) =
      MvPowerSeries.subst ![MvPowerSeries.subst b u, MvPowerSeries.subst b v] H := by
  rw [MvPowerSeries.subst_comp_subst_apply (sx_pair_hasSubst hu hv) hb]
  congr 1
  funext s
  fin_cases s <;> rfl
end Formalism.MainNotions.FormalGroupSystem.Pf
