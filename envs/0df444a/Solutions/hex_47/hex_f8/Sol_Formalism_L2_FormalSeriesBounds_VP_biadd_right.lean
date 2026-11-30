-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VP.biadd_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T08:30:58.881772+00:00
-- url     : https://prove2.me/submissions/79a00b93-42bc-4d69-9d81-f2bba6d1d879

import Definitions.hex_14.hex_22.Def_Formalism_LocalToGlobal_CharacterGerms_ValuationEqPairOfBiadditiveCross
import Definitions.hex_fa.hex_6c.Def_Formalism_LocalToGlobal_CharacterGerms_FirstPartialLawAtPoints
import Theorems.hex_11.hex_92.Thm_Formalism_L2_FormalSeriesBounds_VP_hAt_zero_right
import Theorems.hex_ce.hex_cf.Thm_Formalism_L2_FormalSeriesBounds_VP_good_sumL
import Theorems.hex_ed.hex_90.Thm_Formalism_L2_FormalSeriesBounds_VP_isIU_of_exp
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
import Theorems.hex_e8.hex_fb.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_addAt
import Theorems.hex_d6.hex_e3.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_hAt
import Theorems.hex_32.hex_72.Thm_Formalism_L2_FormalSeriesBounds_VP_constantCoeff_triple_substitution
import Theorems.hex_35.hex_74.Thm_Formalism_L2_FormalSeriesBounds_VP_exp_add
import Theorems.hex_bc.hex_7a.Thm_Formalism_L2_FormalSeriesBounds_VP_integral_triple_substitution
import Theorems.hex_40.hex_c8.Thm_Formalism_L2_FormalSeriesBounds_VP_second_partial_law_at_points
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_b1.hex_79.Thm_Formalism_L2_FormalSeriesBounds_rtj_mvExp_zero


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
theorem _root_.solution {c : Fin dd → MvPowerSeries τ C} (hc : GoodPt V c) :
    ∀ l : List (Fin dd → MvPowerSeries τ C), (∀ a ∈ l, GoodPt V a) →
      ∃ U : MvPowerSeries τ C, IsIU V U ∧ mvExp (hAt Y c (sumL Y l)) * U = (l.map fun a => mvExp (hAt Y c a)).prod
  | [], _ => ⟨1, IsIU.one, by
      show mvExp (hAt Y c (fun _ => 0)) * 1 = 1
      rw [hAt_zero_right Y hc.1, rtj_mvExp_zero, one_mul]⟩
  | a :: l, h => by
      have ha := h a List.mem_cons_self
      have hl := good_sumL Y l fun b hb => h b (List.mem_cons_of_mem _ hb)
      obtain ⟨U, hU, e⟩ := solution hc l fun b hb => h b (List.mem_cons_of_mem _ hb)
      have hp := second_partial_law_at_points Y hc.1 ha.1 hl.1
      have hpi : IntS V (MvPowerSeries.subst (P3 c a (sumL Y l)) Y.B.ph2) :=
        IntS.subst (constantCoeff_triple_substitution hc.1 ha.1 hl.1) (integral_triple_substitution hc.2 ha.2 hl.2) Y.intPh2
      refine ⟨MvPowerSeries.subst (P3 c a (sumL Y l)) Y.B.ph2 * U, (isIU_of_exp hpi hp).mul hU, ?_⟩
      have c1 := cc_hAt Y hc.1 ha.1
      have c2 := cc_hAt Y hc.1 hl.1
      have c3 := cc_hAt Y hc.1 (cc_addAt Y ha.1 hl.1)
      have e2 : mvExp (hAt Y c (addAt Y a (sumL Y l))) * MvPowerSeries.subst (P3 c a (sumL Y l)) Y.B.ph2 =
          mvExp (hAt Y c a) * mvExp (hAt Y c (sumL Y l)) := by
        rw [hp, ← exp_add c3 (by rw [map_sub, map_add, c1, c2, c3]; simp), ← exp_add c1 c2]
        congr 1
        ring
      show mvExp (hAt Y c (addAt Y a (sumL Y l))) * _ = _
      rw [List.map_cons, List.prod_cons, ← e, ← mul_assoc, e2, mul_assoc]
end Formalism.L2.FormalSeriesBounds.VP
