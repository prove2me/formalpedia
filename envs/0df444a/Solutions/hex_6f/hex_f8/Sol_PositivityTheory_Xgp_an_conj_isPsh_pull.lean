-- Prove2me | solution 1 for PositivityTheory.Xgp.an_conj.isPsh_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:50:09.026118+00:00
-- url     : https://prove2.me/submissions/a3b05493-c4eb-45c6-9731-84222aa23540

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_46.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PullbackStatementHolds
import Definitions.hex_c0.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicConjugatePullback
import Definitions.hex_70.hex_8d.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XAnConj
import Theorems.hex_22.hex_b5.Thm_PositivityTheory_Xgp_an_conj_cj_apply
import Theorems.hex_0c.hex_62.Thm_PositivityTheory_Xgp_an_conj_levi_cj
import Theorems.hex_0c.hex_18.Thm_PositivityTheory_Xgp_an_conj_ev_eq
import Theorems.hex_5f.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_pullback
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_d3.hex_19.Thm_ReciprocityTheory_AnForm_M_potential_contDiffAt_chart
import Theorems.hex_7e.hex_cd.Thm_ReciprocityTheory_AnForm_levi_comp
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr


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
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.an_conj
open scoped ContDiff
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace PositivityTheory.Xgp.an_conj
theorem _root_.solution {A : FinHolAtlas e X} {c : X → X} (hc : Continuous c) (ha : Anti A c)
    {P : LocPot X} (hP : IsPotential A P) (hpsh : IsPsh A P) : IsPsh A (P.pullback c hc) := by
  intro x j t ht w
  obtain ⟨k, hk⟩ := A.cover (c ((A.chart j).symm t))
  have hz := (A.chart k).map_source hk
  have hzU : (A.chart k).symm (A.chart k (c ((A.chart j).symm t))) ∈ P.U (c x) := by
    rw [(A.chart k).left_inv hk]; exact ht.2
  have h1 := potential_contDiffAt_chart hP (c x) k hz hzU
  have h1' : ContDiffAt ℝ 2 (P.φ (c x) ∘ (A.chart k).symm)
      (cj e (star (A.chart k (c ((A.chart j).symm t))))) := by rw [cj_apply, star_star]; exact h1
  have h3 : ContDiffAt ℝ 2 ((P.φ (c x) ∘ (A.chart k).symm) ∘ cj e) (star (A.chart k (c ((A.chart j).symm t)))) :=
    ContDiffAt.comp _ h1' (cj e).contDiff.contDiffAt
  show 0 ≤ levi (P.φ (c x) ∘ c ∘ (A.chart j).symm) t w
  rw [levi_congr (ev_eq hc _ j k ht.1 hk) w, levi_comp w (ha j k t ⟨ht.1, hk⟩) h3, levi_cj h1',
    cj_apply, star_star]
  exact hpsh (c x) k _ ⟨hz, hzU⟩ _
end PositivityTheory.Xgp.an_conj
