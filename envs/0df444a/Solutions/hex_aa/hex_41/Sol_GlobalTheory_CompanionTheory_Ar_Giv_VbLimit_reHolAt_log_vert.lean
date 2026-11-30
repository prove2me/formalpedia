-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.VbLimit.reHolAt_log_vert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:21:35.099549+00:00
-- url     : https://prove2.me/submissions/bfd93086-a1f8-4b3d-ac2d-28e2f8e6a662

import Mathlib
import Definitions.hex_45.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsStokesLimitTVb
import Definitions.hex_d8.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PNbarLeviChartReg
import Definitions.hex_60.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PNbarSmooth
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_30.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtLogNorm
import Definitions.hex_cf.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedIntegralTendstoOffDivisorStatement
import Definitions.hex_47.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsMeasurableDominatingFunctionStatement
import Definitions.hex_5c.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalSectionOfPotentialOnModelStatement
import Definitions.hex_4c.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularChartDataPropertiesStatement
import Definitions.hex_a2.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalHolomorphicSectionOfPotentialStatement
import Definitions.hex_c6.hex_59.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedIntegralModelFormulaStatement
import Definitions.hex_63.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightPshAndBoundsStatement
import Definitions.hex_5f.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightTendstoC2Statement
import Definitions.hex_81.hex_62.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_StokesLimitStatementHolds
import Theorems.hex_38.hex_db.Thm_GlobalTheory_CompanionTheory_Ar_Giv_VbLimit_holoOn_continuousOn
import Theorems.hex_4e.hex_9d.Thm_GlobalTheory_CompanionTheory_Ar_Giv_VbLimit_ReHolAt_congr
import Theorems.hex_53.hex_d3.Thm_GlobalTheory_CompanionTheory_Ar_Giv_VbLimit_reHolAt_log_norm
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_72.hex_1e.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Push_DCont_ReHolAt_congr
import Theorems.hex_5c.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Push_DCont_holoOn_continuousOn
import Theorems.hex_06.hex_00.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Push_DCont_reHolAt_log_norm
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_7a.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_NbarLeviChartReg_vertFactor_local_f447c4f60e19
import Theorems.hex_15.hex_29.Thm_ReciprocityTheory_AnForm_A_PshMean_isOpen_inter_preimage


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.VbLimit
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo
  GroundTheory.Heights₂.Heights.LowerBoundFree
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
namespace GlobalTheory.CompanionTheory.Ar.Giv.VbLimit
theorem _root_.solution (D : ComponentData II Ψ K ι Ω E) {p' : ℕ} (hp : p' ∈ D.S) {M : XModel D}
    {U : Set M.Xc} {s : M.Xc → (Σ k, ι k) → ℂ} (hU : IsOpen U) (hs : IsSecOn M U s) {y₀ : M.Xc}
    (hy : y₀ ∈ U) : ReHolAt M.atlas (fun y => Real.log (D.vertFactor p' (s y))) y₀ := by
  obtain ⟨T, hTa, hT0, hTe⟩ :=
    GroundTheory.Heights₂.Heights.NineStatements.NbarLeviChartReg.vertFactor_local D hp (hs.1 y₀ hy).1
  obtain ⟨O, hOs, hOo, hzO⟩ := mem_nhds_iff.1 (hTa.eventually_analyticAt.and hTe)
  have hsc : ContinuousOn s U := continuousOn_pi.2 fun p => holoOn_continuousOn (hs.2 p)
  have hW := hsc.isOpen_inter_preimage hU hOo
  have hf : M.atlas.HoloOn (U ∩ s ⁻¹' O) (fun y => T (s y)) := by
    intro j u hu
    have h1 : AnalyticAt ℂ (s ∘ (M.atlas.chart j).symm) u :=
      analyticAt_pi_iff.2 fun p => hs.2 p j u ⟨hu.1, hu.2.1⟩
    have h2 : AnalyticAt ℂ T ((s ∘ (M.atlas.chart j).symm) u) := (hOs hu.2.2).1
    exact h2.comp h1
  refine (reHolAt_log_norm hW hf ⟨hy, hzO⟩ hT0).congr ?_
  filter_upwards [hW.mem_nhds ⟨hy, hzO⟩] with y hy'
  rw [(hOs hy'.2).2 (hs.1 y hy'.1).1]
end GlobalTheory.CompanionTheory.Ar.Giv.VbLimit
