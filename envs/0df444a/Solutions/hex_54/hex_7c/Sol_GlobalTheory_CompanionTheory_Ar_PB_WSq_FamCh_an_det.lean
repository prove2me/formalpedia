-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WSq.FamCh.an_det
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T09:48:55.571932+00:00
-- url     : https://prove2.me/submissions/bc00d0ff-186b-4673-909c-e7d7d37e97aa

import Mathlib
import Definitions.hex_cb.hex_60.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BasePartFlagPt
import Definitions.hex_37.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseVectorProperties
import Definitions.hex_68.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LiftToLogResolutionAnalytic
import Definitions.hex_5d.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticSpaceNonempty
import Definitions.hex_e5.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticProjectionBijective
import Definitions.hex_af.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFunctorialHolomorphic
import Definitions.hex_05.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentPluckerOrbit
import Definitions.hex_f6.hex_29.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPointInMultiprojectivePoints
import Definitions.hex_28.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentTwistedResolutionThirdStatement
import Definitions.hex_9b.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseChartHolomorphicCompositionStatement
import Definitions.hex_c6.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentArithVarietyFirstStatement
import Definitions.hex_55.hex_48.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentTwistedResolutionFifth
import Theorems.hex_e7.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_An_LocAn_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.FamCh
variable {N : ℕ} {e : ℕ} {V : Set (Fin e → ℂ)}
theorem solution {m : ℕ} {A : (Fin e → ℂ) → Matrix (Fin m) (Fin m) ℂ}
    (hA : ∀ r s, AnalyticOnNhd ℂ (fun u => A u r s) V) : AnalyticOnNhd ℂ (fun u => (A u).det) V := by
  have hsum : ∀ {α : Type} {s : Finset α} {f : α → (Fin e → ℂ) → ℂ},
      (∀ i ∈ s, AnalyticOnNhd ℂ (f i) V) → AnalyticOnNhd ℂ (fun u => ∑ i ∈ s, f i u) V := by
    intro α s f h
    have := Finset.analyticOnNhd_sum s h
    have e : (fun u => ∑ i ∈ s, f i u) = ∑ i ∈ s, f i := by
      funext u; simp [Finset.sum_apply]
    rw [e]; exact this
  have hprod : ∀ {α : Type} {s : Finset α} {f : α → (Fin e → ℂ) → ℂ},
      (∀ i ∈ s, AnalyticOnNhd ℂ (f i) V) → AnalyticOnNhd ℂ (fun u => ∏ i ∈ s, f i u) V := by
    intro α s f h
    have := Finset.analyticOnNhd_prod s h
    have e : (fun u => ∏ i ∈ s, f i u) = ∏ i ∈ s, f i := by
      funext u; simp [Finset.prod_apply]
    rw [e]; exact this
  simp only [Matrix.det_apply]
  refine hsum fun σ _ => ?_
  have hp : AnalyticOnNhd ℂ (fun u => ∏ i, A u (σ i) i) V :=
    hprod fun i _ => hA (σ i) i
  have hs : AnalyticOnNhd ℂ (fun _ : Fin e → ℂ => ((Equiv.Perm.sign σ : ℤ) : ℂ)) V :=
    fun _ _ => analyticAt_const
  have h3 := hs.mul hp
  have e : (fun u => (Equiv.Perm.sign σ) • ∏ i, A u (σ i) i) =
      (fun u => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A u (σ i) i) := by
    funext u; simp [Units.smul_def, zsmul_eq_mul]
  rw [e]; exact h3
