-- Prove2me | solution 1 for GlobalTheory.LinExactAt.chartAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T06:08:17.765078+00:00
-- url     : https://prove2.me/submissions/bbbf4bc7-e02a-4463-9f07-031cce4ff9ce

import Mathlib
import Definitions.hex_76.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValueDoubleUnif
import Definitions.hex_68.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLinearModelLatticeVacuumBase
import Definitions.hex_fb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryGroupCharacterOfHeckeChar
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlaceChartOfSplitIdempotent
import Definitions.hex_a0.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdicCompletionValuationMapUniformiserStatement
import Definitions.hex_6a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CardResidueFieldOfRingEquivAdicCompletionStatement
import Definitions.hex_81.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LinearModelSplitPlaceCharacterEquivariance
import Theorems.hex_15.hex_f0.Thm_GlobalTheory_LinExactAt_norm_idele_chart
import Theorems.hex_10.hex_d2.Thm_Formalism_FourierDecayAlt_P_A5x7_int_iff
import Theorems.hex_ac.hex_17.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_split
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_44.hex_bd.Thm_Formalism_L2_Pj_sec_mul
import Theorems.hex_ee.hex_f6.Thm_Formalism_MainNotions_BridgeLemma_int_iff
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_a5.hex_d3.Thm_GlobalTheory_FinPl_FrameLat_sec_one
import Theorems.hex_58.hex_37.Thm_GlobalTheory_FinPl_LatIndHalf_sec_mul
import Theorems.hex_40.hex_d7.Thm_GlobalTheory_FinPl_LatIndHalf_sec_one
import Theorems.hex_3c.hex_3d.Thm_GlobalTheory_FinPl_SplitPt_sec_one
import Theorems.hex_0e.hex_bd.Thm_GlobalTheory_FockCompare_RealChart_exists_chart
import Theorems.hex_5c.hex_21.Thm_GlobalTheory_FockCompare_exists_chart
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_aa.hex_c4.Thm_GlobalTheory_SplitChart_exists_chart
import Theorems.hex_b6.hex_76.Thm_GlobalTheory_SplitHecke_isInt_Ov
import Theorems.hex_93.hex_60.Thm_GlobalTheory_TorusNil_exists_chart
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10
import Theorems.hex_25.hex_85.Thm_PI_PoincareSeriesInner_W_split
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart
import Theorems.hex_f6.hex_32.Thm_ReciprocityTheory_L2DbarEstimates_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.SplitWeil ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LinExactAt
open GlobalTheory.SplitHecke
namespace GlobalTheory.LinExactAt
theorem _root_.solution : ∀ (D : D7) (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (p : SplitPt D k), ∃ φ : k ≃+* Fv D.host.F p.v, (∀ a, Valued.v (φ a) ≤ 1 ↔ a ∈ 𝒪[k]) ∧
      ∀ a : kˣ, ((GlobalTheory.IndefiniteRowSideFullHecke.SplitLinearModelNorm.normV D p.v (p.idele a) : (Fv D.host.F p.v)ˣ) : Fv D.host.F p.v) = φ a := by
  intro D k _ _ _ _ p
  obtain ⟨v', π, hsurj, hker, halg, hint⟩ := GlobalTheory.SplitChart.exists_chart p.e p.split
  have he : p.e * p.e = p.e := p.split.1
  have hce : p.e * cA D p.e = 0 := p.split.2.1
  have hs : ∀ a, p.e * p.sec a = p.sec a := fun a => by rw [← p.sec_pr, p.pr_sec]
  have πe : π p.e = 1 := by
    obtain ⟨c, hc⟩ := hsurj 1
    have h0 : π (p.e * c - c) = 0 := (hker _).2 (by rw [mul_sub, ← mul_assoc, he, sub_self])
    rw [map_sub, map_mul, hc, mul_one, sub_eq_zero] at h0
    exact h0
  have πce : π (cA D p.e) = 0 := (hker _).2 hce
  have hv : v' = p.v := by
    obtain ⟨ε, ⟨α, rfl, h1, hα⟩, hsum⟩ := p.above
    by_contra hne
    have h2 := halg (pairA D.host.F 0 α)
    rw [← hsum, map_add, πe, πce, add_zero] at h2
    have h3 : evalV D.host.F v' (sndA D.host.F (pairA D.host.F 0 α)) = 0 := hα v' hne
    rw [h3] at h2
    exact one_ne_zero h2
  subst hv
  let f : k →+* Fv D.host.F p.v :=
    { toFun := fun a => π (p.sec a)
      map_one' := by rw [SplitPt.sec_one, πe]
      map_mul' := fun a b => by rw [SplitPt.sec_mul, map_mul]
      map_zero' := by rw [map_zero, map_zero]
      map_add' := fun a b => by rw [map_add, map_add] }
  have hsurjf : Function.Surjective f := fun b => by
    obtain ⟨c, rfl⟩ := hsurj b
    refine ⟨p.pr c, ?_⟩
    show π (p.sec (p.pr c)) = π c
    rw [p.sec_pr, map_mul, πe, one_mul]
  refine ⟨RingEquiv.ofBijective f ⟨f.injective, hsurjf⟩, fun a => ?_, fun a => ?_⟩
  · show Valued.v (π (p.sec a)) ≤ 1 ↔ a ∈ 𝒪[k]
    rw [p.int_iff, ← IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, ← isInt_Ov, ← hint, hs]
  · exact norm_idele_chart p π halg πe πce a
end GlobalTheory.LinExactAt
