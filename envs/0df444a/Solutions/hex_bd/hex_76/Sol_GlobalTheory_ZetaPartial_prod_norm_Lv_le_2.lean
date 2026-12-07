-- Prove2me | solution 2 for GlobalTheory.ZetaPartial.prod_norm_Lv_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:20:28.428243+00:00
-- url     : https://prove2.me/submissions/d2b267ca-3def-4711-ae93-fe2a9a2e7112

import Mathlib
import Definitions.hex_40.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormEulerPolySubOneLe
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_1a.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLFactorProductBounded
import Theorems.hex_d9.hex_82.Thm_GlobalTheory_ZetaPartial_invSq_nonneg
import Theorems.hex_29.hex_10.Thm_GlobalTheory_ZetaPartial_summable_invSq
import Theorems.hex_a0.hex_c6.Thm_GlobalTheory_ZetaPartial_norm_locL_le
import Theorems.hex_41.hex_9e.Thm_GlobalTheory_LFun_mem_aboveF
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.ZetaPartial
open Formalism.L2.Host (aboveF)
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.ZetaPartial
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (s : ℕ),
    2 ≤ s → ∃ C : ℝ, ∀ S : Finset (HeightOneSpectrum (𝓞 F)),
      ∏ v ∈ S, ‖Lv (fun _ : HeightOneSpectrum (𝓞 E) => ({1} : Multiset ℂˣ)) v (s : ℂ)‖ ≤ C := by
  intro F E _ _ _ _ _ s hs
  classical
  refine ⟨Real.exp (2 * ∑' w, invSq (E := E) w), fun S => ?_⟩
  have hdisj : (S : Set (HeightOneSpectrum (𝓞 F))).PairwiseDisjoint (fun v => aboveF (L := E) F v) :=
    fun v _ v' _ hne => Finset.disjoint_left.2 fun w h1 h2 =>
      hne ((mem_aboveF.1 h1).symm.trans (mem_aboveF.1 h2))
  calc ∏ v ∈ S, ‖Lv (fun _ : HeightOneSpectrum (𝓞 E) => ({1} : Multiset ℂˣ)) v (s : ℂ)‖
        ≤ ∏ v ∈ S, ∏ w ∈ aboveF (L := E) F v, Real.exp (2 * invSq w) := by
          refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun v _ => ?_
          unfold Lv
          exact (Finset.norm_prod_le _ _).trans
            (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun w _ => norm_locL_le w hs)
    _ = ∏ w ∈ S.biUnion (fun v => aboveF (L := E) F v), Real.exp (2 * invSq w) :=
          (Finset.prod_biUnion hdisj).symm
    _ = Real.exp (2 * ∑ w ∈ S.biUnion (fun v => aboveF (L := E) F v), invSq w) := by
          rw [← Real.exp_sum, Finset.mul_sum]
    _ ≤ Real.exp (2 * ∑' w, invSq (E := E) w) := by
          refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          exact summable_invSq.sum_le_tsum _ (fun w _ => invSq_nonneg w)
end GlobalTheory.ZetaPartial
