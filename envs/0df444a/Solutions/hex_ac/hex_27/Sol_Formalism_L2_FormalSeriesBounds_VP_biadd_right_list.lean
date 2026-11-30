-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VP.biadd_right_list
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T09:21:41.335293+00:00
-- url     : https://prove2.me/submissions/3746e889-bf34-4a4e-8f4e-44485286f7e1

import Definitions.hex_fa.hex_6c.Def_Formalism_LocalToGlobal_CharacterGerms_FirstPartialLawAtPoints
import Definitions.hex_05.hex_f6.Def_Formalism_LocalToGlobal_CharacterGerms_CoordinateChangeComp1IntertwinesAction
import Theorems.hex_d3.hex_e8.Thm_Formalism_BaseCaseIdentities_HasWtG_mul
import Theorems.hex_2b.hex_82.Thm_Formalism_BaseCaseIdentities_HasWtG_one
import Theorems.hex_48.hex_3f.Thm_Formalism_BaseCaseIdentities_HasWt_mul
import Theorems.hex_9a.hex_46.Thm_Formalism_BaseCaseIdentities_HasWt_one
import Theorems.hex_db.hex_a2.Thm_Formalism_BaseCaseIdentities_OrdGE_mul
import Theorems.hex_bb.hex_13.Thm_Formalism_L2_FormalSeriesBounds_EqOn_mul
import Theorems.hex_bb.hex_3a.Thm_Formalism_L2_FormalSeriesBounds_EqOn_mvExp
import Theorems.hex_e7.hex_a2.Thm_Formalism_L2_FormalSeriesBounds_EqOn_prod
import Theorems.hex_1b.hex_11.Thm_Formalism_L2_FormalSeriesBounds_IsIU_mul
import Theorems.hex_01.hex_b8.Thm_Formalism_L2_FormalSeriesBounds_IsIU_one
import Theorems.hex_5f.hex_fe.Thm_Formalism_L2_FormalSeriesBounds_IsIU_prod
import Theorems.hex_d3.hex_c3.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul
import Theorems.hex_45.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_one
import Theorems.hex_c2.hex_ac.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_prod
import Theorems.hex_47.hex_f8.Thm_Formalism_L2_FormalSeriesBounds_VP_biadd_right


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
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {τ : Type}
variable (Y : FBChart C V O dd)
namespace Formalism.L2.FormalSeriesBounds.VP
theorem _root_.solution (l2 : List (Fin dd → MvPowerSeries τ C)) (h2 : ∀ a ∈ l2, GoodPt V a) :
    ∀ l1 : List (Fin dd → MvPowerSeries τ C), (∀ a ∈ l1, GoodPt V a) →
      ∃ U : MvPowerSeries τ C, IsIU V U ∧ (l1.map fun a => mvExp (hAt Y a (sumL Y l2))).prod * U =
        (l1.map fun a => (l2.map fun b => mvExp (hAt Y a b)).prod).prod
  | [], _ => ⟨1, IsIU.one, by simp⟩
  | a :: l1, h => by
      obtain ⟨U, hU, e⟩ := solution l2 h2 l1 fun b hb => h b (List.mem_cons_of_mem _ hb)
      obtain ⟨U', hU', e'⟩ := biadd_right Y (h a List.mem_cons_self) l2 h2
      refine ⟨U' * U, hU'.mul hU, ?_⟩
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← e, ← e']
      ring
end Formalism.L2.FormalSeriesBounds.VP
