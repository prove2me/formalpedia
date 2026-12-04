-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cmp.FdPiece.bad_null
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:31:54.089779+00:00
-- url     : https://prove2.me/submissions/b6346943-6a22-4e5b-9952-82fa395a4279

import Mathlib
import Definitions.hex_f8.hex_03.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_SimilitudeFactorFormGroupBoundedOfTestSupport
import Definitions.hex_ba.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetMeasStatement
import Definitions.hex_de.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagDomainCellCoordinatesStatement
import Definitions.hex_82.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticSystemRegularityPropertiesStatement
import Definitions.hex_24.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LUStatementPf
import Definitions.hex_77.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OrthoStatementPf
import Definitions.hex_32.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_MeasInvStatementPf
import Definitions.hex_e6.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KaUnfoldPfC
import Definitions.hex_94.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfC
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_51.hex_e3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfF
import Definitions.hex_13.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegrableMonomialMulConjComplexGaussian
import Definitions.hex_b9.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CcPreserving
import Theorems.hex_09.hex_10.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_lact_rmul__da3d10a12e1f
import Theorems.hex_0d.hex_f6.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_lact_rmul__89f1ed0b782e
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_c2.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_cont_cpt
import Theorems.hex_b4.hex_ac.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_countable_GL
import Theorems.hex_8d.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_mul
import Theorems.hex_d3.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_one
import Theorems.hex_62.hex_7b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_cont_cpt
import Theorems.hex_d3.hex_2d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_cont_lact
import Theorems.hex_9a.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_lact_one
import Theorems.hex_0a.hex_bc.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_meas_S
import Theorems.hex_0a.hex_ce.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_rmul_mem_S
import Theorems.hex_84.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_densF_pos
import Theorems.hex_d0.hex_a6.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoC_measurable_densF
import Theorems.hex_b2.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_lact_one
import Theorems.hex_10.hex_54.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_measInv_holds
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open MeasureTheory Filter Topology Matrix NumberField ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.Cmp
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.FdPiece
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Cmp.FdPiece
theorem _root_.solution (X : Data E r) {x0 x : Frame X.Ψ r} (h0 : IsOrth X x0) (hx : IsOrth X x)
    {FF : Set (ReciprocityTheory.L2DbarEstimates.V (nd X))} (hF : IsFundSet X x0 FF) :
    volume {w | w ∈ OmF X x ∧ ∀ z' ∈ FF, ∀ γ ∈ X.Γ, ∀ b ∈ Bor X.Ψ r,
      cpt X x w ≠ lact γ (rmul (cpt X x0 z') b)} = 0 := by
  have := FundSetPf.countable_GL (E := E) (r := r)
  set Sat : Set (Frame X.Ψ r) := ⋃ γ : X.Γ, lact (γ : GL (Fin r) E)⁻¹ ⁻¹' KU.Sset X x0 FF with hSat
  have hSm : MeasurableSet Sat :=
    MeasurableSet.iUnion fun γ => (KU.cont_lact X _).measurable (KU.meas_S X h0 hF.1)
  have hB : ∀ y, ∀ b ∈ Bor X.Ψ r, rmul y b ∈ Sat ↔ y ∈ Sat := fun y b hb => by
    simp only [hSat, Set.mem_iUnion, Set.mem_preimage]
    refine exists_congr fun γ => ?_
    rw [KU.lact_rmul' X, KU.rmul_mem_S X hb]
  have hin : ∀ γ ∈ X.Γ, ∀ z' ∈ FF, ∀ b ∈ Bor X.Ψ r, lact γ (rmul (cpt X x0 z') b) ∈ Sat :=
    fun γ hγ z' hz' b hb => Set.mem_iUnion.2 ⟨⟨γ, hγ⟩, ⟨(z', b), ⟨hz', hb⟩, by
      show rmul (cpt X x0 z') b = lact γ⁻¹ (lact γ _)
      rw [← FundSetPf.lact_mul, inv_mul_cancel, FundSetPf.lact_one]⟩⟩
  have hout : ∀ y ∈ Sat, ∃ γ ∈ X.Γ, ∃ z' ∈ FF, ∃ b ∈ Bor X.Ψ r, y = lact γ (rmul (cpt X x0 z') b) := by
    intro y hy
    obtain ⟨γ, ⟨z', b⟩, ⟨hz', hb⟩, e⟩ := Set.mem_iUnion.1 hy
    refine ⟨γ, γ.2, z', hz', b, hb, ?_⟩
    have e' : rmul (cpt X x0 z') b = lact (γ : GL (Fin r) E)⁻¹ y := e
    rw [e', ← FundSetPf.lact_mul, mul_inv_cancel, FundSetPf.lact_one]
  have hφ : Measurable ((Satᶜ).indicator (1 : Frame X.Ψ r → ENNReal)) :=
    measurable_one.indicator hSm.compl
  have hinv := measInv_holds r X x0 x h0 hx _ hφ (fun y _ b hb => by
    by_cases hy : y ∈ Sat
    · rw [Set.indicator_of_notMem (by simpa using (hB y b hb).2 hy),
        Set.indicator_of_notMem (by simpa using hy)]
    · rw [Set.indicator_of_mem (by simpa using fun h => hy ((hB y b hb).1 h)),
        Set.indicator_of_mem (by simpa using hy)]
      rfl)
  have e : ∀ x' : Frame X.Ψ r, ∫⁻ z, (Satᶜ).indicator (1 : Frame X.Ψ r → ENNReal) (cpt X x' z) ∂muF X x' =
      muF X x' (cpt X x' ⁻¹' Satᶜ) := fun x' => by
    rw [← lintegral_indicator_one ((KU.cont_cpt X x').measurable hSm.compl)]
    rfl
  rw [e, e] at hinv
  have hl : muF X x0 (cpt X x0 ⁻¹' Satᶜ) = 0 := by
    refine measure_mono_null (fun z hz => ?_) (ae_iff.1 hF.2.2.2)
    exact fun ⟨z', hz', γ, hγ, b, hb, h⟩ => hz (h ▸ hin γ hγ z' hz' b hb)
  rw [hl] at hinv
  have hr := (withDensity_apply_eq_zero (OntoC.measurable_densF X x)).1 hinv.symm
  have hr2 := nonpos_iff_eq_zero.1 ((Measure.le_restrict_apply _ _).trans hr.le)
  refine measure_mono_null (fun w hw => ?_) hr2
  refine ⟨⟨?_, fun hs => ?_⟩, hw.1⟩
  · simpa using OntoB.densF_pos hw.1
  · obtain ⟨γ, hγ, z', hz', b, hb, h⟩ := hout _ hs
    exact hw.2 z' hz' γ hγ b hb h
end GlobalTheory.CompanionTheory.Ar.Cmp.FdPiece
