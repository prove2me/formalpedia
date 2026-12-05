-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.divCoreStatement_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:58:33.015022+00:00
-- url     : https://prove2.me/submissions/371533fd-5af9-4c64-b9ed-4577f80c1852

import Definitions.hex_55.hex_18.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KronHolPsiStatementHolds
import Definitions.hex_db.hex_00.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldStatementPf
import Definitions.hex_09.hex_9e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoWeightStatementPf
import Definitions.hex_9b.hex_12.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_UpDivStatementPf
import Definitions.hex_b6.hex_e2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_DivCoreUpPf
import Definitions.hex_5a.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_DivStatementPfLE
import Definitions.hex_37.hex_5e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetMeasPf
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Theorems.hex_53.hex_d6.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_DivStartStatement_holds
import Theorems.hex_f0.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_DivUpPf_bchar_add
import Theorems.hex_07.hex_f4.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_DivUpPf_metricW_exp
import Theorems.hex_81.hex_96.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_DivUpPf_mono_sec
import Theorems.hex_a8.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_DivUpPf_wLower_exp
import Theorems.hex_fc.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_rhF_nonneg
import Theorems.hex_91.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_ae_OmF
import Theorems.hex_ba.hex_1a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_lact_dom
import Theorems.hex_f4.hex_9e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_norm_chi
import Theorems.hex_41.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_extFStatement_holds
import Theorems.hex_16.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_lu_holds
import Theorems.hex_1a.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ontoWeightStatement_holds
import Theorems.hex_e1.hex_52.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_onto_of_poin_extF
import Theorems.hex_74.hex_a2.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_poin_holds
import Theorems.hex_58.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_upDiv_holds
import Theorems.hex_c6.hex_cf.Thm_ReciprocityTheory_ChartRestriction_G_FD_FourierCoefficientDomain_isOpen_dom
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
namespace ReciprocityTheory.ChartRestriction.G.AR.Up
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem ontoStatement_holds : OntoStatement (E := E) :=
  onto_of_poin_extF (poin_holds (E := E)) extFStatement_holds
end ReciprocityTheory.ChartRestriction.G.AR.Up
end
section
namespace ReciprocityTheory.ChartRestriction.G.AR.Up
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Metric
open scoped ENNReal
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
open DivUpPf
theorem divCore_up_of (hOW : OntoWeightStatement (E := E)) (hUD : UpDivStatement (E := E))
    (hStart : DivStartStatement (E := E)) : DivCoreStatement (E := E) := by
  intro r X Xa Fl hPD hFin hm hL hcF hcFp hcka hfd δ t ht hval x0 hx0 FF hFF f hf hint cc hv
  obtain ⟨hgb, hgi⟩ := hStart r X Xa Fl hPD hFin δ t ht x0 hx0 FF hFF f hf hint cc
  have hgSS := hcka _ hgb
  obtain ⟨bb, m', hbb, hm', hmarg⟩ := hm
  obtain ⟨Ps, g1, hWm, hWl, hg1d, hg1ne, hPs, hWPs, hlevi, hstart⟩ :=
    hOW r X Xa Fl hPD hFin bb m' hbb hm' hmarg hL x0 hx0 FF hFF
  have hIn := hstart _ hgSS hgi hv
  have hfd' : ∃ (K : ℕ) (g : Fin K → Frame X.Ψ r → ℂ), ∀ f' ∈ X.SS (Xa.Fp + Xa.T • Xa.L),
      InFF X x0 (WSk X Xa Fl) FF f' → ∃ c : Fin K → ℂ, ∀ x ∈ X.dom, f' x = ∑ i, c i * g i x := by
    obtain ⟨K, gg, hK⟩ := hfd
    exact ⟨K, gg, fun f' hf' _ => hK f' hf'⟩
  obtain ⟨F, P, hFd, hFA, hPeq, hPF, hpoin⟩ := ontoStatement_holds r X x0 hx0 hPD
    (Xa.Fp + Xa.T • Xa.L) (WSk X Xa Fl) Ps g1 bb m' hWm hWl hbb hm' hg1d hg1ne hPs hWPs hlevi hcka
    FF hFF hfd' _ hgSS hIn
  obtain ⟨H, hH, hFH⟩ := hUD r X Xa Fl hPD hFin bb m' hbb hm' hmarg hL x0 hx0 F hFd hFA
  have hbb0 : 0 < bb := lt_of_le_of_lt (by positivity) hbb

  have hL2 : ∀ α ∈ Finset.Nat.antidiagonalTuple (nd X) (Xa.T - nd X), ∀ C : Set (Frame X.Ψ r),
      IsCompact C → C ⊆ X.dom → ∫⁻ z in sat X x0 C, ENNReal.ofReal (‖H α z‖ ^ 2 *
        Real.exp (-phla X (Xa.Fp + nd X • Xa.L) (cpt X x0 z))) ∂muF X x0 < ⊤ := by
    intro α hα C _ _
    refine lt_of_le_of_lt (setLIntegral_le_lintegral _ _) (lt_of_le_of_lt ?_ (hH α hα).2)
    refine lintegral_mono_ae ?_
    filter_upwards [ExtFPf.ae_OmF (x0 := x0)] with z hz
    have hr := ExF.rhF_nonneg X x0 hx0 hz
    have hka : 0 < kaF X x0 bb z := Real.exp_pos _
    have hka1 : kaF X x0 bb z ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    rw [weightFunctionOnFrames, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    rw [le_div_iff₀ hka]
    nlinarith [sq_nonneg ‖H α z‖]
  have hext := fun α (hα : α ∈ Finset.Nat.antidiagonalTuple (nd X) (Xa.T - nd X)) =>
    extFStatement_holds r X x0 hx0 (Xa.Fp + nd X • Xa.L) (H α) (hH α hα).1 (hL2 α hα)
  choose! Pα hPαB hPαF using hext
  have hpo := fun α (hα : α ∈ Finset.Nat.antidiagonalTuple (nd X) (Xa.T - nd X)) =>
    poin_holds r X x0 hx0 hPD (Xa.Fp + nd X • Xa.L) (weightFunctionOnFrames X Xa) bb (metricW_exp X _) (wLower_exp X _) hbb
      (H α) (Pα α) (hH α hα).1 (hH α hα).2 (hPαB α hα) (hPαF α hα)
  have hnT : nd X ≤ Xa.T := by
    have h1 := Xa.T_ge
    have h2 := Xa.n_ge
    nlinarith
  have hw : Xa.Fp + Xa.T • Xa.L = (Xa.Fp + nd X • Xa.L) + (Xa.T - nd X) • Xa.L := by
    rw [add_assoc, ← add_nsmul, Nat.add_sub_cancel' hnT]
  have hmono : ∀ α ∈ Finset.Nat.antidiagonalTuple (nd X) (Xa.T - nd X),
      X.IsSec ((Xa.T - nd X) • Xa.L) (monoM X Fl.s α) := fun α hα => by
    have := mono_sec X Fl α
    rwa [Finset.Nat.mem_antidiagonalTuple.mp hα] at this
  obtain ⟨Q, hQ⟩ : ∃ Q : Frame X.Ψ r → ℂ, Q = fun x =>
      ∑ α ∈ Finset.Nat.antidiagonalTuple (nd X) (Xa.T - nd X), monoM X Fl.s α x * Pα α x := ⟨_, rfl⟩

  have hPQ : ∀ x ∈ X.dom, P x = Q x := by
    obtain ⟨Δ, zOf, bOf, hΔd, hdense, -, -, hsplit, -⟩ := lu_holds r X x0 hx0
    have hQd : DifferentiableOn ℂ Q X.dom := by
      rw [hQ]
      exact DifferentiableOn.fun_sum fun α hα => (hmono α hα).1.mul (hPαB α hα).1
    have heq : Set.EqOn P Q {x | x ∈ X.dom ∧ Δ x ≠ 0} := by
      intro x hx
      obtain ⟨hz, hb, hxe⟩ := hsplit x hx.1 hx.2
      rw [hxe, hPeq.2 _ hz _ hb, hPF _ hz, hFH _ hz, hQ]
      simp only
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α hα => ?_
      rw [(hmono α hα).2.1 _ hz _ hb, (hPαB α hα).2 _ hz _ hb, hPαF α hα _ hz, hw,
        bchar_add X _ _ hb]
      simp only [monoM]
      ring
    have hcl : X.dom ⊆ closure {x | x ∈ X.dom ∧ Δ x ≠ 0} := by
      intro x hx
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨ε0, hε0, hb0⟩ := Metric.isOpen_iff.mp (FourierCoefficientDomain.isOpen_dom X) x hx
      obtain ⟨y, hy, hΔy⟩ := hdense x hx (min ε ε0) (lt_min hε hε0)
      refine ⟨y, ⟨hb0 (Metric.ball_subset_ball (min_le_right _ _) hy), hΔy⟩, ?_⟩
      rw [dist_comm]
      exact lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_left _ _)
    intro x hx
    exact Set.EqOn.of_subset_closure heq hPeq.1.continuousOn hQd.continuousOn (fun y hy => hy.1) hcl hx
  refine ⟨fun α => poin X (Xa.Fp + nd X • Xa.L) (Pα α), fun α hα => (hpo α hα).2.1, fun x hx => ?_⟩
  rw [← hpoin x hx]
  have h2 : poin X (Xa.Fp + Xa.T • Xa.L) P x = poin X (Xa.Fp + Xa.T • Xa.L) Q x := by
    unfold poin
    exact tsum_congr fun γ => by rw [hPQ _ (KU.lact_dom X γ.2 hx)]
  rw [h2, hQ]
  unfold poin
  simp_rw [Finset.mul_sum]
  rw [Summable.tsum_finsetSum]
  · refine Finset.sum_congr rfl fun α hα => ?_
    have hprod := (hpo α hα).2.2.2.2 ((Xa.T - nd X) • Xa.L) (monoM X Fl.s α) (hmono α hα) x hx
    unfold poin at hprod
    rw [hw, ← hprod]
  · intro α hα
    have hs := (hpo α hα).1 x hx
    refine Summable.of_norm_bounded (hs.mul_left ‖monoM X Fl.s α x‖) fun γ => ?_
    rw [(hmono α hα).2.2 γ.1 γ.2 x hx, norm_mul, norm_mul, norm_mul, norm_mul, norm_inv, norm_inv,
      PoinPf.norm_chi X _ γ.2, PoinPf.norm_chi X _ γ.2, PoinPf.norm_chi X _ γ.2]
    simp
end
end ReciprocityTheory.ChartRestriction.G.AR.Up
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up
open NumberField
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem solution : DivCoreStatement (E := E) := by
  exact divCore_up_of ontoWeightStatement_holds upDiv_holds DivStartStatement_holds
