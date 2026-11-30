-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VP.PhiAt_subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:46:01.983005+00:00
-- url     : https://prove2.me/submissions/dd1bccdc-3ecd-4b0a-9c30-1cb36cef8738

import Definitions.hex_18.hex_92.Def_Formalism_LocalToGlobal_CharacterGerms_LinearCoeffSubstChainRule
import Definitions.hex_a2.hex_d0.Def_Formalism_LocalToGlobal_CharacterGerms_LinearCoeffExponentialEqIte
import Theorems.hex_51.hex_2f.Thm_Formalism_L2_FormalSeriesBounds_VP_exAt_subst
import Theorems.hex_cc.hex_0b.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_exAt
import Theorems.hex_a0.hex_e9.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_mapAt
import Theorems.hex_9b.hex_2b.Thm_Formalism_L2_FormalSeriesBounds_VP_mapAt_subst
import Theorems.hex_f7.hex_23.Thm_Formalism_L2_FormalSeriesBounds_VP_subst_subst
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.VP
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {τ τ' : Type}
variable (Y : FBChart C V O dd)
variable {ε : Pt C 1 dd} (hε : ∀ i, MvPowerSeries.constantCoeff (ε i) = 0)
include hε
namespace Formalism.L2.FormalSeriesBounds.VP
theorem _root_.solution [Finite τ] {A : τ → MvPowerSeries τ' C} (hA : ∀ s, MvPowerSeries.constantCoeff (A s) = 0)
    {u : Fin dd → MvPowerSeries τ C} (hu : ∀ i, MvPowerSeries.constantCoeff (u i) = 0) (m : Fin dd) :
    MvPowerSeries.subst A (PhiAt Y ε u m) = PhiAt Y ε (fun i => MvPowerSeries.subst A (u i)) m := by
  unfold PhiAt
  rw [subst_subst (cc_mapAt hε (cc_exAt Y hu)) hA]
  congr 1
  funext k
  rw [mapAt_subst hA ε (cc_exAt Y hu)]
  congr 1
  funext i
  exact exAt_subst Y hA hu i
end Formalism.L2.FormalSeriesBounds.VP
