-- Prove2me | solution 1 for GlobalTheory.LFun.InertChart.isInertChart_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:51:02.785619+00:00
-- url     : https://prove2.me/submissions/9c1510d2-c042-4e18-8243-2249a28543bb

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_5e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNormEqXModMonicOfAdicCompleteInvolution
import Definitions.hex_4b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryMemIntegralUnitaryDoubleCosetOfGLnDoubleC
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Theorems.hex_43.hex_44.Thm_GlobalTheory_LFun_InertChart_mem_latLoc_iff
import Theorems.hex_15.hex_df.Thm_GlobalTheory_LFun_InertChart_comp_mulVec
import Theorems.hex_fb.hex_fc.Thm_GlobalTheory_LFun_InertChart_exists_comp
import Theorems.hex_79.hex_9b.Thm_GlobalTheory_LFun_InertChart_isFrameAt_mul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_38.hex_0a.Thm_GlobalTheory_AdelicU_mem_stabLoc
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
open Formalism.MainNotions.SchurIrreducible (IsSplit IsUnram)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 E)}
open GlobalTheory.LFun.InertChart
variable {σ : E →ₐ[F] E}
variable {h : w.under (𝓞 F) = v} {c : w.adicCompletion E →+* w.adicCompletion E}
variable {n : ℕ}
variable {J : Matrix (Fin n) (Fin n) E} {L : Submodule (𝓞 E) (Fin n → E)}
namespace GlobalTheory.LFun.InertChart
theorem _root_.solution (hw : IsInertAt F E v w) (hc : IsConjAt σ h c) {a : GL (Fin n) (w.adicCompletion E)}
    (ha' : IsFrameAt w L a) (ha : cT c a.1 * J.map (algebraMap E _) * a.1 = antiJ _ n) :
    IsInertChart σ J L h c (chart hw hc ha) := by
  refine ⟨hc, ⟨a, ha', ha, fun _ => rfl⟩, fun g => ?_⟩
  refine Iff.trans ?_ (((isFrameAt_mul ha' (one_mem _)).2 (locMat σ J h g)).trans
    ⟨fun hg => ⟨(chart hw hc ha g).2, hg⟩, fun hg => hg.2⟩)
  rw [mem_stabLoc]
  refine ⟨fun hg z => ?_, fun hg y => ?_⟩
  · obtain ⟨y, rfl⟩ := exists_comp h z
    rw [← mem_latLoc_iff hw, hg, mem_latLoc_iff hw h, comp_mulVec]
    rfl
  · rw [mem_latLoc_iff hw h, hg, mem_latLoc_iff hw h, comp_mulVec]
    rfl
end GlobalTheory.LFun.InertChart
