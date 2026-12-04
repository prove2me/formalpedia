-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.OActSelf.along_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:19:59.881478+00:00
-- url     : https://prove2.me/submissions/96ec0cbf-56b6-4a67-96e6-52277ce21774

import Definitions.hex_05.hex_aa.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOAct
import Definitions.hex_a9.hex_6f.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTSelf
import Definitions.hex_c2.hex_a8.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActSelf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.OActSelf
open PartialDerivEval LogEx OActLog OActSg OAct
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
variable (Y : FBChart C V O dd) (β : O) {γ : Fin dd → PowerSeries C} (hγ : IsCv V γ)
include hγ
namespace Formalism.L2.FormalSeriesBounds.OActSelf
theorem _root_.solution (f f' : MvPowerSeries (Fin dd) C) : alongCv γ (f - f') = alongCv γ f - alongCv γ f' := by
  have hSγ : HasSubst γ := hasSubst_of_constantCoeff_zero fun j => (hγ j).1
  unfold alongCv
  rw [← coe_substAlgHom hSγ, map_sub]
end Formalism.L2.FormalSeriesBounds.OActSelf
