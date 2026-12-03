-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw.mms_frobTw_sub
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:09:06.064485+00:00
-- url     : https://prove2.me/submissions/62116f57-52e2-412b-9b92-2a9bd59ac70b

import Theorems.hex_cb.hex_f1.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mms_frobTw_add
import Theorems.hex_0f.hex_f7.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_MMS_neg
import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Definitions.hex_c2.hex_56.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroFirstThenZero
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval MaximalIdealCongruence
variable {C : Type} [Field C] [CharZero C] {V : VF C} {dd : ℕ}
variable (G : FGLaw C dd) {A : PS C 1 dd} {c : PS C 2 dd}

theorem solution {σ : Type} {f g : MvPowerSeries σ C} (hf : IntS V f) (hg : IntS V g) :
    MMS V (frobTw V.l (f - g) - (frobTw V.l f - frobTw V.l g)) := by
  have hfg : IntS V (f - g) := by
    simpa only [sub_eq_add_neg] using intS_add hf (intS_neg hg)
  have hm : MMS V (frobTw V.l f - (frobTw V.l (f - g) + frobTw V.l g)) := by
    simpa only [sub_add_cancel] using mms_frobTw_add hfg hg
  have heq : frobTw V.l (f - g) - (frobTw V.l f - frobTw V.l g) =
      -(frobTw V.l f - (frobTw V.l (f - g) + frobTw V.l g)) := by ring
  rw [heq]
  exact MMS.neg hm

#print axioms solution
