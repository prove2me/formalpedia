-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.SelfConjDifferentials.lg_sumL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:46:08.167431+00:00
-- url     : https://prove2.me/submissions/e49eac93-567d-46a2-8a37-7d7c94cd8624

import Definitions.hex_5e.hex_38.Def_Formalism_SharpRestriction_GrowthBounds_MixedCoefficientClosed
import Definitions.hex_fa.hex_6c.Def_Formalism_LocalToGlobal_CharacterGerms_FirstPartialLawAtPoints
import Definitions.hex_b9.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_ConstantCoeffUnshiftLogarithm
import Theorems.hex_8d.hex_24.Thm_Formalism_L2_FormalSeriesBounds_SelfConjDifferentials_lg_zero
import Theorems.hex_9f.hex_6a.Thm_Formalism_L2_FormalSeriesBounds_SelfConjDifferentials_subst_add_logarithm_additive
import Theorems.hex_df.hex_bb.Thm_Formalism_BaseCaseIdentities_HasWt_sum
import Theorems.hex_fc.hex_59.Thm_Formalism_BaseCaseIdentities_OrdGE_sum
import Theorems.hex_82.hex_79.Thm_Formalism_L2_FormalSeriesBounds_InL_sum
import Theorems.hex_2c.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sum
import Theorems.hex_ce.hex_cf.Thm_Formalism_L2_FormalSeriesBounds_VP_good_sumL
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_a0.hex_94.Thm_ReciprocityTheory_PGsh_Up_MulStable_sum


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
open Formalism.L2.FormalSeriesBounds.SelfConjDifferentials
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.SelfConjDifferentials
theorem _root_.solution (Y : FBChart C V O dd) {τ : Type} (i : Fin dd) :
    ∀ l : List (Fin dd → MvPowerSeries τ C), (∀ a ∈ l, VP.GoodPt V a) →
      MvPowerSeries.subst (VP.sumL Y l) (un1 (Y.lg i)) = (l.map fun a => MvPowerSeries.subst a (un1 (Y.lg i))).sum
  | [], _ => by
    show MvPowerSeries.subst (fun _ : Fin dd => (0 : MvPowerSeries τ C)) (un1 (Y.lg i)) = _
    rw [lg_zero, List.map_nil, List.sum_nil]
  | a :: l, h => by
    have ha := h a List.mem_cons_self
    have hl : ∀ b ∈ l, VP.GoodPt V b := fun b hb => h b (List.mem_cons_of_mem _ hb)
    show MvPowerSeries.subst (VP.addAt Y a (VP.sumL Y l)) (un1 (Y.lg i)) = _
    rw [subst_add_logarithm_additive Y a _ ha.1 (VP.good_sumL Y l hl).1, solution Y i l hl, List.map_cons, List.sum_cons]
end Formalism.L2.FormalSeriesBounds.SelfConjDifferentials
