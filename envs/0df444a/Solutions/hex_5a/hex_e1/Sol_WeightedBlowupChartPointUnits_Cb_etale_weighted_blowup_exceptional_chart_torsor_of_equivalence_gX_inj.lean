-- Prove2me | solution 1 for WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence.gX_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:15:05.710738+00:00
-- url     : https://prove2.me/submissions/803a4970-afca-40f5-9d3b-5724fc8b1a7e

import Mathlib
import Definitions.hex_2a.hex_fb.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWEqvLPf
import Definitions.hex_56.hex_53.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWCechRec
import Definitions.hex_15.hex_86.Def_Development_EtaleCohomology_KummerExtensions_EtaleWeightedBlowupExceptionalChartTorsorOfEquiv
import Theorems.hex_5a.hex_63.Thm_WeightedBlowupChartPointUnits_Cb_etale_weighted_blowup_exceptional_chart_torsor_of_equivalence_wvec_ext
import Theorems.hex_42.hex_5b.Thm_WeightedBlowupChartPointUnits_Cb_etale_weighted_blowup_exceptional_chart_torsor_of_equivalence_ringG_inj
import Theorems.hex_fa.hex_69.Thm_P2M_WeightedBlowupChartPointUnits_Cb_etale_weighted_blowup_exceptional_chart_torsor_of_equivalence_rX___fe08a0f5e060
import Theorems.hex_8c.hex_01.Thm_WeightedBlowupChartPointUnits_Cb_etale_weighted_blowup_exceptional_chart_torsor_of_equivalence_W_ext
import Theorems.hex_67.hex_81.Thm_WeightedBlowupChartPointUnits_Cb_etale_weighted_blowup_exceptional_chart_torsor_of_equivalence_xa_inj
import Theorems.hex_d1.hex_13.Thm_WeightedBlowupChartPointUnits_Cb_etale_weighted_blowup_exceptional_chart_torsor_of_equivalence_rX_vtx
import Theorems.hex_c0.hex_92.Thm_WeightedBlowupChartPointUnits_Cb_etale_weighted_blowup_exceptional_chart_torsor_of_equivalence_tPt_vtx
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP.Chart
open WeightedBlowupChartPointUnits WeightedBlowupChartPointUnits.Cb WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence
variable {d : ℕ} {R : Type} [CommRing R]
namespace WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence
theorem _root_.solution (hm : Mono (pr d R).hom) (I : Ideal (MvPolynomial (Fin d) R))
    (hI : Ideal.span (Set.range MvPolynomial.X) = I) (n : ℕ) (T : Scheme.{0}ᵒᵖ)
    (x x' : ((Xs d R).obj (op (SimplexCategory.mk n))).obj T)
    (h : ∀ i, (gX I hI).app T (((Xs d R).map (vtx n i).op).app T x) =
      (gX I hI).app T (((Xs d R).map (vtx n i).op).app T x')) : x = x' := by
  have hl : ∀ i, (prod.lift (evS (rX I hI) _ T (((Xs d R).map (vtx n i).op).app T x))
        (tPt (xa (((Xs d R).map (vtx n i).op).app T x))) : T.unop ⟶ Uo d R I ⨯ Gm) =
      prod.lift (evS (rX I hI) _ T (((Xs d R).map (vtx n i).op).app T x'))
        (tPt (xa (((Xs d R).map (vtx n i).op).app T x'))) := h
  have hr : ∀ i, evS (rX I hI) _ T (((Xs d R).map (vtx n i).op).app T x) =
      evS (rX I hI) _ T (((Xs d R).map (vtx n i).op).app T x') := fun i =>
    (prod.lift_fst _ _).symm.trans ((congrArg (· ≫ (prod.fst : Uo d R I ⨯ Gm ⟶ _)) (hl i)).trans (prod.lift_fst _ _))
  have ht : ∀ i, tPt (xa (((Xs d R).map (vtx n i).op).app T x)) =
      tPt (xa (((Xs d R).map (vtx n i).op).app T x')) := fun i =>
    (prod.lift_snd _ _).symm.trans ((congrArg (· ≫ (prod.snd : Uo d R I ⨯ Gm ⟶ _)) (hl i)).trans (prod.lift_snd _ _))
  have h0 : evS (rX I hI) _ T x = evS (rX I hI) _ T x' := by
    have := hr 0
    rwa [rX_vtx, rX_vtx] at this
  have hp : ptW (xa x) = ptW (xa x') := by rw [← rX_ι I hI, ← rX_ι I hI, h0]
  have hring : ringA (bas (xa x)) ((chn (xa x)).obj 0) = ringA (bas (xa x')) ((chn (xa x')).obj 0) := by
    have := congrArg ringOf hp
    rwa [ptW, ptW, ringOf_ptOf, ringOf_ptOf] at this
  have hb : bas (xa x) = bas (xa x') := by
    apply point_ext
    ext r
    have := congrArg (fun F => F (MvPolynomial.C r)) hring
    simpa [ringA] using this
  have hratio : ratio ((chn (xa x)).obj 0) = ratio ((chn (xa x')).obj 0) := by
    funext k
    have := congrArg (fun F => F (MvPolynomial.X k)) hring
    simpa [ringA] using this
  have hobj : ∀ i, (chn (xa x)).obj i = (chn (xa x')).obj i := fun i => by
    apply wvec_ext
    · apply ringG_inj
      have := ht i
      rw [tPt_vtx, tPt_vtx] at this
      have := congrArg ringOf this
      rwa [ringOf_ptOf, ringOf_ptOf] at this
    · rw [ratio_chain _ i 0, ratio_chain _ i 0, hratio]
  apply xa_inj hm
  apply W_ext _ hb
  exact CategoryTheory.Functor.ext hobj (fun _ _ _ => wvec_hom_sub _ _)
end WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence
