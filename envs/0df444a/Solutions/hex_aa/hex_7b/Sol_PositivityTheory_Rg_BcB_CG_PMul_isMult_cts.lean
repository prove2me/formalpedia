-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.PMul.isMult_cts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:15:59.166829+00:00
-- url     : https://prove2.me/submissions/e644acaf-0444-46d7-9eba-c082194e6ab3

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_f7.hex_e4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_EntryLeOfLg
import Theorems.hex_82.hex_5a.Thm_PositivityTheory_Rg_BcB_CG_PMul_mem_GLs_val
import Theorems.hex_b6.hex_51.Thm_PositivityTheory_Rg_BcB_CG_PMul_isCompact_lg
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a1.hex_66.Thm_GlobalTheory_JHMult_Step_not_le
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf finH)
open scoped Classical
attribute [local instance] PositivityTheory.Rg.BcB.E.borelH
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.CG.PMul
variable {n : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace PositivityTheory.Rg.BcB.CG.PMul
theorem _root_.solution [MeasurableSpace (G n)] {μ : Measure (G n)} {M : KMod n} {k : Mat n → (M.V →L[ℂ] M.V)}
    {val : Inf n → ℂ} {T : ℝ} (h : IsMult μ M k val T) :
    Continuous (fun y : G n => k y.val) ∧ HasCompactSupport (fun y : G n => k y.val) := by
  obtain ⟨m, c, w, g, ks, hks, hk, -⟩ := h
  have hcont : ContinuousOn (fun x => ∑ i, c i • ks i x) (GLs n) :=
    continuousOn_finsetSum _ fun i _ => ((hks i).2.1.continuousOn).const_smul (c i)
  refine ⟨?_, ?_⟩
  · have e : (fun y : G n => k y.val) = fun y => ∑ i, c i • ks i y.val := funext fun y => hk _ (mem_GLs_val y)
    rw [e]
    exact hcont.comp_continuous Units.continuous_val mem_GLs_val
  · choose R hR using fun i => (hks i).2.2.1
    refine HasCompactSupport.intro (isCompact_lg (∑ i, |R i|)) fun y hy => ?_
    have hy' : ∑ i, |R i| < lg y.val := not_le.1 hy
    rw [hk _ (mem_GLs_val y)]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hle : R i ≤ ∑ i, |R i| := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |R i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))
    rw [hR i _ (mem_GLs_val y) (lt_of_le_of_lt hle hy'), smul_zero]
end PositivityTheory.Rg.BcB.CG.PMul
