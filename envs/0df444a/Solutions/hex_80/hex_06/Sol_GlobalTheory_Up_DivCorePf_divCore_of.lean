-- Prove2me | solution 1 for GlobalTheory.Up.DivCorePf.divCore_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:17:35.477479+00:00
-- url     : https://prove2.me/submissions/45a882ac-cb42-415e-bd6f-b9cac605325b

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_7d.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_BoundedSectionAlgebra
import Definitions.hex_55.hex_18.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KronHolPsiStatementHolds
import Definitions.hex_2e.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfH
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_41.hex_cf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_RhGradFPf
import Definitions.hex_68.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_SumNormSqWPos
import Definitions.hex_84.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MulProd
import Definitions.hex_0e.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_OfRealRpowNegLe
import Definitions.hex_d1.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ContDiffAtCompCpt
import Definitions.hex_05.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasurablePhi
import Definitions.hex_63.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_SmoothWtContDiffOn
import Definitions.hex_36.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_PoinSumMul
import Theorems.hex_4a.hex_d5.Thm_GlobalTheory_LeadBound_main
import Theorems.hex_9b.hex_dd.Thm_GlobalTheory_Up_DivCorePf_exists_extension
import Theorems.hex_28.hex_be.Thm_GlobalTheory_Up_DivCorePf_isSec_monoM
import Theorems.hex_c6.hex_c0.Thm_GlobalTheory_Up_DivCorePf_poin_sum_mul
import Theorems.hex_b7.hex_aa.Thm_GlobalTheory_Up_DivInFFPf_divInFF_of
import Theorems.hex_a5.hex_4b.Thm_GlobalTheory_Up_DivMetricPf_divMetric_of
import Theorems.hex_91.hex_e2.Thm_GlobalTheory_Up_divLevi_holds
import Theorems.hex_52.hex_dc.Thm_GlobalTheory_Up_divUp_holds
import Theorems.hex_16.hex_1c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_hol_comp
import Theorems.hex_81.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_levi_rh_nonneg
import Theorems.hex_80.hex_66.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_RhGradFStatement_holds
import Theorems.hex_67.hex_c5.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_bigCellStatement_holds
import Theorems.hex_70.hex_ad.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_bchar_add
import Theorems.hex_d4.hex_dc.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_bdd_add
import Theorems.hex_25.hex_cc.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_bdd_smul
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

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
open GlobalTheory GlobalTheory.Up GlobalTheory.Up.DivCorePf
open ReciprocityTheory.ChartRestriction.G.FD.BoundedSectionAlgebra
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem solution :
    (NfacRmulStatement (E := E) ∧ NfacLactStatement (E := E) ∧ PnormInvStatement (E := E)) →
      PoinStatement (E := E) → OntoStatement (E := E) → ExtFStatement (E := E) →
      MeasInvStatement (E := E) → DivCoreStatement (E := E) := by
  intro hN hPo hOn hExt hMI r X Xa Fl hPD hfin ⟨bb, m, hbb, hbm, hmar⟩ _ _ _ hcusp ⟨K, gs, hgs⟩
    δ t ht _ x0 ho FF hFF f hf hfi cc hvan
  have h2 := Xa.n_ge
  have hT := Xa.T_ge
  have hnT : nd X ≤ Xa.T := by nlinarith
  have hbb0 : 0 ≤ bb := le_trans (by positivity) hbb.le
  have hbm' : bb ≤ m := by
    have : 0 ≤ bb ^ 2 * ((X.Ψ.card * min X.p0 (r - X.p0) : ℕ) : ℝ) := by positivity
    linarith
  have hs : ∀ k, X.IsSec Xa.L (Fl.s k) := fun k => (Fl.s_van k).1.1.1
  obtain ⟨hg, hgC⟩ := GlobalTheory.LeadBound.main r X Xa Fl Xa.Fp Xa.T (Xa.T - nd X) δ (by omega) t ht cc
  set g := leadM X Fl.s Fl.w0 t Xa.T (Xa.T - nd X) cc with hgdef
  have hf' : X.IsBddSec (Xa.Fp + Xa.T • Xa.L) (fun x => f x - g x) := by
    have h := bdd_add X hf.1 (bdd_smul X (-1) hg)
    have e : f + (-1 : ℂ) • g = fun x => f x - g x := by
      funext x
      simp [sub_eq_add_neg]
    rwa [e] at h
  have hIn := DivInFFPf.divInFF_of hN hMI r X Xa Fl hfin x0 ho FF hFF f g hf.1.1 hg.1 hfi hgC hvan
  obtain ⟨hMT, hLT, hET⟩ := DivMetricPf.divMetric_of hN r X Xa Fl Xa.T (by omega)
  obtain ⟨hMn, hLn, -⟩ := DivMetricPf.divMetric_of hN r X Xa Fl (nd X) (by omega)
  obtain ⟨⟨k0, z0, hz0, hz0'⟩, hLev⟩ := divLevi_holds r X Xa Fl Xa.T (by omega) x0 ho
  obtain ⟨F, P, hF, hFI, hP, hPF, hpo⟩ := hOn r X x0 ho hPD _ (Wdiv X Xa Fl Xa.T) (Psdiv X Xa Fl Xa.T)
    (fun z => Fl.s k0 (cpt X x0 z)) bb m hMT hLT hbb hbm (OntoB.hol_comp X x0 (hs k0).1)
    ⟨z0, hz0, hz0'⟩ (hLev k0).1 (fun z hz hz' => hET _ hz ⟨k0, hz'⟩)
    (fun z hz hz' ξ => (hmar x0 ho z hz ξ).trans ((hLev k0).2 z hz hz' ξ)) hcusp FF hFF
    ⟨K, gs, fun f hf _ => hgs f hf⟩ _ (hcusp _ hf') hIn
  obtain ⟨H, hH, hFH⟩ := divUp_holds r X Xa Fl x0 ho bb
    (fun z hz ξ => (mul_le_mul_of_nonneg_right hbm'
      (OntoB.levi_rh_nonneg RhGradFStatement_holds ho hz ξ)).trans (hmar x0 ho z hz ξ))
    ⟨k0, z0, hz0, hz0'⟩ F hF hFI
  choose Q hQ hQH using fun α => exists_extension hExt ho hLn hbb0 (hH α).1 (hH α).2
  have hPQ := fun α => hPo r X x0 ho hPD _ _ bb hMn hLn hbb (H α) (Q α) (hH α).1 (hH α).2 (hQ α) (hQH α)
  have hmono : ∀ α ∈ Finset.Nat.antidiagonalTuple (nd X) (Xa.T - nd X),
      X.IsSec ((Xa.T - nd X) • Xa.L) (monoM X Fl.s α) := by
    intro α hα
    have h := isSec_monoM hs α
    rwa [Finset.Nat.mem_antidiagonalTuple.1 hα] at h
  have hwt : Xa.Fp + Xa.T • Xa.L = Xa.Fp + nd X • Xa.L + (Xa.T - nd X) • Xa.L := by
    rw [add_assoc, ← add_nsmul, Nat.add_sub_cancel' hnT]
  have hsum : ∀ y ∈ X.dom, P y = ∑ α ∈ Finset.Nat.antidiagonalTuple (nd X) (Xa.T - nd X),
      monoM X Fl.s α y * Q α y := by
    intro y hy
    refine sub_eq_zero.1 (bigCellStatement_holds r X x0 ho (Xa.Fp + Xa.T • Xa.L)
      (fun y => P y - ∑ α ∈ Finset.Nat.antidiagonalTuple (nd X) (Xa.T - nd X),
        monoM X Fl.s α y * Q α y) ⟨?_, fun x hx b hb => ?_⟩ (fun z hz => ?_) y hy)
    · exact hP.1.sub (DifferentiableOn.fun_sum fun α hα => (hmono α hα).1.mul (hQ α).1)
    · beta_reduce
      rw [mul_sub, hP.2 x hx b hb, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun α hα => ?_
      rw [(hmono α hα).2.1 x hx b hb, (hQ α).2 x hx b hb, hwt,
        bchar_add X hb _ ((Xa.T - nd X) • Xa.L)]
      ring
    · beta_reduce
      rw [hPF z hz, hFH z hz, sub_eq_zero]
      exact Finset.sum_congr rfl fun α _ => by rw [hQH α z hz]
  refine ⟨fun α => poin X (Xa.Fp + nd X • Xa.L) (Q α), fun α _ => (hPQ α).2.1, fun x hx => ?_⟩
  rw [← hpo x hx, hwt]
  exact poin_sum_mul _ hmono hsum hx fun α _ => (hPQ α).1 x hx
