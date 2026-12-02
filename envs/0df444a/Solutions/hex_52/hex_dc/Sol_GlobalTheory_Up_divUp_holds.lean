-- Prove2me | solution 1 for GlobalTheory.Up.divUp_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:13:32.42856+00:00
-- url     : https://prove2.me/submissions/16ee227c-ac28-421c-a66a-9c98250f3069

import Mathlib
import Definitions.hex_68.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_SumNormSqWPos
import Definitions.hex_7f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_IntegrandAemeasurable
import Definitions.hex_e2.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfB
import Definitions.hex_10.hex_67.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OmFConnPf
import Definitions.hex_b9.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustGPf
import Definitions.hex_b3.hex_b5.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_LogNormSq
import Definitions.hex_63.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_SmoothWtContDiffOn
import Theorems.hex_6b.hex_73.Thm_GlobalTheory_Up_DivUpPf_s_diffOn
import Theorems.hex_f7.hex_af.Thm_GlobalTheory_Up_DivUpPf_smoothWt_contDiffOn
import Theorems.hex_3e.hex_ce.Thm_GlobalTheory_Up_DivUpPf_smoothWt_levi
import Theorems.hex_22.hex_21.Thm_GlobalTheory_Up_DivUpPf_inAt_iff
import Theorems.hex_e8.hex_9f.Thm_GlobalTheory_SkodaIter_iterated_division
import Theorems.hex_54.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_isOpen_OmF
import Theorems.hex_43.hex_2b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_hgn_of
import Theorems.hex_02.hex_50.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_zeros_null
import Theorems.hex_45.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OmFConnStatement_holds
import Theorems.hex_86.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_isOpen_OmF
import Theorems.hex_a7.hex_08.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_exhaustG_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.Up
open DivUpPf
namespace GlobalTheory.Up
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] : DivUp (E := E) := by
  intro r X Xa Fl x0 ho bb hm ⟨k0, z0, hz0, hz0'⟩ F hF hI
  have hU := OntoB.isOpen_OmF X x0
  have hc := OmFConnStatement_holds r X x0 ho
  have hnull := HE.zeros_null hU (s_diffOn Fl x0 k0)
    (HE.hgn_of hU hc (s_diffOn Fl x0 k0) hz0 (fun h => hz0' h.self_of_nhds))
  obtain ⟨S, hS, -⟩ := exhaustG_holds r X x0 ho _ (s_diffOn Fl x0 k0)
  have hT : nd X ≤ Xa.T := by
    have h2 := Xa.n_ge
    have hT := Xa.T_ge
    nlinarith
  have hcast : ((Xa.T - nd X : ℕ) : ℝ) + (nd X : ℝ) = (Xa.T : ℝ) := by
    rw [Nat.cast_sub hT]; ring
  rw [inAt_iff Xa Fl x0 bb _ k0 hnull, ← hcast] at hI
  obtain ⟨H, hH, hFH⟩ := SkodaIter.iterated_division (nd X) Xa.n_ge (OmF X x0) hU hc
    (fun k z => Fl.s k (cpt X x0 z)) k0 (s_diffOn Fl x0) ⟨z0, hz0, hz0'⟩ ⟨S, hS⟩
    (smoothWt Xa x0 bb) (smoothWt_contDiffOn Xa x0 bb)
    (fun z hz ξ => smoothWt_levi Xa x0 bb hz ξ (hm z hz ξ)) (Xa.T - nd X) F hF hI
  exact ⟨H, fun α => ⟨(hH α).1, (inAt_iff Xa Fl x0 bb _ k0 hnull _).2 (hH α).2⟩, hFH⟩
end GlobalTheory.Up
