-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.th_inParam_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:31:08.137289+00:00
-- url     : https://prove2.me/submissions/0e27afe8-99fb-4a06-9bb6-7beb343c56f7

import Definitions.hex_c6.hex_fd.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_IntegralExpRename
import Definitions.hex_56.hex_03.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SubstitutionOfVariables
import Theorems.hex_da.hex_73.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_hasSubst_lX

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
open Formalism.InvariantFactorPaths.G7 (lgF lamF Gser Aser Aser')
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable (p : ℕ) [hp : Fact p.Prime]
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution {σ : Type} [Finite σ] (f g : MvPowerSeries σ (K0 p)) :
    inParam p (f - g) = inParam p f - inParam p g := by
  have ha := th_hasSubst_lX p (σ := σ)
  unfold inParam
  rw [← MvPowerSeries.coe_substAlgHom ha, map_sub]
end Formalism.MainNotions.FormalGroupSystem.Pf
