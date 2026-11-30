-- Prove2me | solution 1 for PositivityTheory.Xgp.per_int.dens_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:05:00.999998+00:00
-- url     : https://prove2.me/submissions/ac0249da-5b81-4aec-a81e-34fa9d759e79

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_74.hex_4d.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XPerPoint
import Definitions.hex_37.hex_1d.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XPolyDelta
import Definitions.hex_f4.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereIntegralMultilinearExpansion
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_67.hex_22.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XPerInt
import Theorems.hex_92.hex_68.Thm_PositivityTheory_Xgp_per_int_c2on
import Theorems.hex_e4.hex_2f.Thm_PositivityTheory_Xgp_per_int_c2at
import Theorems.hex_fd.hex_d7.Thm_PositivityTheory_Xgp_per_diag_PerDiag_PlurRe_congr
import Theorems.hex_9e.hex_5c.Thm_ReciprocityTheory_AnForm_A_hessC_add_re_analytic
import Theorems.hex_7e.hex_f2.Thm_ReciprocityTheory_AnForm_M_hessCGerm
import Theorems.hex_ce.hex_4e.Thm_ReciprocityTheory_AnForm_M_maDens_congr_hessC
import Theorems.hex_78.hex_91.Thm_ReciprocityTheory_AnForm_M_maDens_continuousOn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.per_int
namespace PositivityTheory.Xgp.per_int
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) (U : Set X) (hU : IsOpen U)
    (th : Fin e → LocPot X) (ph : Fin e → X → ℝ) (hth : ∀ i, IsPotential A (th i))
    (hph : ∀ i, A.SmoothOn U (ph i)) (j : Fin A.n) (y₀ : Fin e → ℂ) (hy₀ : y₀ ∈ (A.chart j).target)
    (hyU : (A.chart j).symm y₀ ∈ U) :
    ContinuousAt (locDens A (fun i => th i + LocPot.ofFun (ph i)) j) y₀ := by
  set x₀ := (A.chart j).symm y₀ with hx₀
  have hVo : IsOpen ((A.chart j).target ∩ (A.chart j).symm ⁻¹' ((⋂ i, (th i).U x₀) ∩ U)) :=
    (A.chart j).isOpen_inter_preimage_symm ((isOpen_iInter_of_finite fun i => (th i).isOpen_U _).inter hU)
  have hyV : y₀ ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' ((⋂ i, (th i).U x₀) ∩ U) :=
    ⟨hy₀, Set.mem_iInter.2 fun i => (th i).mem_U _, hyU⟩
  have heq : maDens (fun i => (th i + LocPot.ofFun (ph i)).φ x₀ ∘ (A.chart j).symm) =ᶠ[𝓝 y₀]
      locDens A (fun i => th i + LocPot.ofFun (ph i)) j := by
    filter_upwards [hVo.mem_nhds hyV] with y hy
    symm
    unfold locDens
    apply maDens_congr_hessC
    intro i
    have hx := Set.mem_iInter.1 hy.2.1 i
    obtain ⟨W, hWo, hyW, G, hG, hGeq⟩ := (hth i).2 ((A.chart j).symm y) x₀ _ ⟨(th i).mem_U _, hx⟩
    have hn : (A.chart j).target ∩ (A.chart j).symm ⁻¹' (W ∩ (th i).U ((A.chart j).symm y) ∩ (th i).U x₀) ∈ 𝓝 y :=
      ((A.chart j).isOpen_inter_preimage_symm
        ((hWo.inter ((th i).isOpen_U _)).inter ((th i).isOpen_U _))).mem_nhds ⟨hy.1, ⟨hyW, (th i).mem_U _⟩, hx⟩
    have h1 : (fun y' => (th i + LocPot.ofFun (ph i)).φ ((A.chart j).symm y) ((A.chart j).symm y')) =ᶠ[𝓝 y]
        fun w => ((th i + LocPot.ofFun (ph i)).φ x₀ ∘ (A.chart j).symm) w + ((G ∘ (A.chart j).symm) w).re := by
      filter_upwards [hn] with w hw
      have := hGeq _ hw.2
      show (th i).φ ((A.chart j).symm y) ((A.chart j).symm w) + ph i ((A.chart j).symm w) =
        (th i).φ x₀ ((A.chart j).symm w) + ph i ((A.chart j).symm w) + (G ((A.chart j).symm w)).re
      linarith
    rw [hessCGerm _ _ _ h1]
    exact ReciprocityTheory.AnForm.A.hessC_add_re_analytic _ _ _
      (c2at A U hU _ _ (hth i) (hph i) x₀ j ⟨hy.1, hx, hy.2.2⟩) (hG j y ⟨hy.1, hyW⟩)
  refine ContinuousAt.congr ?_ heq
  refine (maDens_continuousOn _ _ hVo fun i => ?_).continuousAt (hVo.mem_nhds hyV)
  exact (c2on A U _ _ (hth i) (hph i) x₀ j).mono fun y hy => ⟨hy.1, Set.mem_iInter.1 hy.2.1 i, hy.2.2⟩
end PositivityTheory.Xgp.per_int
