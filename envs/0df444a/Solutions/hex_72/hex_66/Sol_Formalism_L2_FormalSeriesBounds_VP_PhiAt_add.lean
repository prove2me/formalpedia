-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VP.PhiAt_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:02:49.78109+00:00
-- url     : https://prove2.me/submissions/2b3904aa-2efd-486e-bcae-d2093c90e6fa

import Definitions.hex_18.hex_92.Def_Formalism_LocalToGlobal_CharacterGerms_LinearCoeffSubstChainRule
import Definitions.hex_a2.hex_d0.Def_Formalism_LocalToGlobal_CharacterGerms_LinearCoeffExponentialEqIte
import Theorems.hex_03.hex_7e.Thm_Formalism_L2_FormalSeriesBounds_VP_mapAt_addAt
import Theorems.hex_cc.hex_0b.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_exAt
import Theorems.hex_a0.hex_e9.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_mapAt
import Theorems.hex_0d.hex_c1.Thm_Formalism_L2_FormalSeriesBounds_VP_ex_add
import Theorems.hex_fa.hex_9d.Thm_Formalism_L2_FormalSeriesBounds_VP_l_add_at
import Theorems.hex_c0.hex_d9.Thm_Formalism_L2_Pj_ex_add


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
theorem _root_.solution (hadd : comp1 ε (addOf Y.B.G.F (pt C (n := 2) dd 0) (pt C (n := 2) dd 1)) =
      addOf Y.B.G.F (comp1 ε (pt C (n := 2) dd 0)) (comp1 ε (pt C (n := 2) dd 1)))
    {a b : Fin dd → MvPowerSeries τ C} (ha : ∀ i, MvPowerSeries.constantCoeff (a i) = 0)
    (hb : ∀ i, MvPowerSeries.constantCoeff (b i) = 0) (m : Fin dd) :
    PhiAt Y ε (fun i => a i + b i) m = PhiAt Y ε a m + PhiAt Y ε b m := by
  unfold PhiAt
  rw [ex_add Y ha hb, mapAt_addAt Y hε hadd (cc_exAt Y ha) (cc_exAt Y hb),
    l_add_at Y (cc_mapAt hε (cc_exAt Y ha)) (cc_mapAt hε (cc_exAt Y hb))]
end Formalism.L2.FormalSeriesBounds.VP
