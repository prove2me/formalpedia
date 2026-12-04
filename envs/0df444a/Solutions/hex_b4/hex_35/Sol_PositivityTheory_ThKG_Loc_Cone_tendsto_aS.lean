-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.tendsto_aS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:58:43.471262+00:00
-- url     : https://prove2.me/submissions/143f8069-0c32-4bfd-aa01-5663572c29e1

import Definitions.hex_f4.hex_e3.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ArchCone
import Definitions.hex_88.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqSumWeilComponentsAddTwoSmulLattice
import Definitions.hex_f1.hex_20.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_EvFinIdemSelf
import Theorems.hex_83.hex_65.Thm_PositivityTheory_ThKG_Loc_Cone_evI_add
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_3a.hex_34.Thm_Formalism_L2_Pj_evI_add
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_c7.hex_6a.Thm_GlobalTheory_PlaceTensor_CompDecomp_tendsto_one_sub_sum
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.ThKG.Loc.Cone
theorem _root_.solution : Tendsto (aS F) atTop (𝓝 1) := by
  have h := GlobalTheory.PlaceTensor.CompDecomp.tendsto_one_sub_sum F
  have h2 : Tendsto (fun Q : Finset (Pl F) => (((1 : Ainf F), (1 : Af F) - ((1 : Af F) - ∑ v ∈ Q, singleV F v 1)) : Ainf F × Af F)) atTop
      (𝓝 ((1 : Ainf F), (1 : Af F) - 0)) := tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.sub h)
  rw [sub_zero] at h2
  refine h2.congr fun Q => af_ext' ?_ fun u => ?_
  · rw [aS, evI_add, evI_real, show evI F (∑ v ∈ Q, idem F v) = 0 from
      Finset.sum_induction _ (fun a => evI F a = 0) (fun a b ha hb => by rw [evI_add, ha, hb, add_zero]) evI_zero
        fun v _ => evI_idem v, add_zero]
    exact map_one (InfiniteAdeleRing.ringEquiv_mixedSpace F)
  · rw [aS, map_add, evFin_real, zero_add, map_sum, sub_sub_cancel]
    exact map_sum (evalV F u) _ _
end PositivityTheory.ThKG.Loc.Cone
