-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.levi_diagonal_of_isPeriodChart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T14:26:26.746146+00:00
-- url     : https://prove2.me/submissions/86b58c54-916b-4e2e-91f3-8441907c5f0a

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_96.hex_e1.Def_ReciprocityTheory_AnalyticForms_LeviForms_HomDens
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_07.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsOpenFlagDomainNondegenerateMinorsStatement
import Definitions.hex_f8.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogDetComparableGramBoundStatement
import Definitions.hex_7a.hex_37.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramLogUnitaryTriangularInvarianceStatement
import Definitions.hex_56.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalBruhatCellAnalyticCoordinatesStatement
import Definitions.hex_bd.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPotentialLeviFormCellStatement
import Definitions.hex_9a.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PeriodChartPotentialLeviForm
import Theorems.hex_f0.hex_05.Thm_GlobalTheory_CompanionTheory_Ar_PB_PerDiag_PlurRe_congr
import Theorems.hex_3e.hex_da.Thm_GlobalTheory_CompanionTheory_Ar_PB_PerDiag_PlurRe_add
import Theorems.hex_0b.hex_cc.Thm_GlobalTheory_CompanionTheory_Ar_PB_PerDiag_exists_cell_coords
import Theorems.hex_5f.hex_eb.Thm_GlobalTheory_CompanionTheory_Ar_PB_PerDiag_levi_of_cell
import Theorems.hex_f8.hex_bb.Thm_GlobalTheory_CompanionTheory_Ar_PB_PerDiag_pairEquiv_fst_le
import Theorems.hex_18.hex_5b.Thm_GlobalTheory_CompanionTheory_Ar_PB_PerDiag_pairEquiv_lt_snd
import Theorems.hex_90.hex_be.Thm_PositivityTheory_Xgp_per_cell_key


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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open PerDiag
namespace GlobalTheory.CompanionTheory.Ar.PB
theorem _root_.solution :
    ∀ (e : ℕ) (X : Type) [TopologicalSpace X] (A : FinHolAtlas e X) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ), j ≤ N → ∀ (pot : Ψ × Fin N → LocPot X) (x : X) (V : Set X) (g : Ψ → X → Matrix (Fin N) (Fin N) ℂ), IsPeriodChart A j pot x V g → ∀ k, x ∈ (A.chart k).source → ∃ Lm : (Fin e → ℂ) →ₗ[ℂ] (Ψ × Pairs N → ℂ), (∀ p, ContDiffAt ℝ 2 ((pot p).φ x ∘ (A.chart k).symm) (A.chart k x)) ∧ (∀ (p : Ψ × Fin N) v, levi ((pot p).φ x ∘ (A.chart k).symm) (A.chart k x) v = ∑ q : Pairs N, if q.1.1 ≤ p.2 ∧ p.2 < q.1.2 then (1 / 2 : ℝ) * ‖Lm v (p.1, q)‖ ^ 2 else 0) ∧ (IsFlagImmersionAt A g x → Function.Injective Lm) := by
  intro e X _ A Ψ _ _ N j hj pot x V g hP k hx
  obtain ⟨hV, hxV, hhol, hdom, hpot⟩ := hP
  have hsx : (A.chart k).symm (A.chart k x) = x := (A.chart k).left_inv hx
  have hmem : A.chart k x ∈ (A.chart k).target ∩ (A.chart k).symm ⁻¹' V :=
    ⟨(A.chart k).map_source hx, by simpa [hsx] using hxV⟩
  have hnhds : (A.chart k).target ∩ (A.chart k).symm ⁻¹' V ∈ 𝓝 (A.chart k x) :=
    ((A.chart k).isOpen_inter_preimage_symm hV).mem_nhds hmem
  have hcell := fun τ => exists_cell_coords hj (fun w => g τ ((A.chart k).symm w)) (A.chart k x)
    (fun a b => hhol τ a b k _ hmem)
    (by filter_upwards [hnhds] with w hw using hdom τ _ hw.2)
  choose z hz hz0 hstep hiff using hcell
  have key := fun p : Ψ × Fin N => levi_of_cell (f := (pot p).φ x ∘ (A.chart k).symm) hj p.2 (hz p.1)
    (hz0 p.1) (by
      obtain ⟨G, hG, hφ⟩ := hpot p
      have h1 : PlurRe (A.chart k x) fun w => (pot p).φ x ((A.chart k).symm w) -
          stepPot N j p.2 (g p.1 ((A.chart k).symm w)) := by
        refine ⟨G ∘ (A.chart k).symm, hG k _ hmem, ?_⟩
        filter_upwards [hnhds] with w hw
        rw [hφ _ hw.2]
        simp
      refine (h1.add (hstep p.1 p.2)).congr (Eventually.of_forall fun w => ?_)
      simp)
  let ρ := pairEquiv (N := N) hj
  let Lm : (Fin e → ℂ) →ₗ[ℂ] (Ψ × Pairs N → ℂ) :=
    { toFun := fun v q => fderiv ℂ (z q.1) (A.chart k x) v (ρ.symm q.2)
      map_add' := fun v w => by ext q; simp
      map_smul' := fun c v => by ext q; simp }
  refine ⟨Lm, fun p => (key p).1, fun p v => ?_, fun hI => ?_⟩
  · rw [(key p).2 v]
    refine Eq.trans ?_ (Equiv.sum_comp ρ _)
    refine Finset.sum_congr rfl fun q _ => ?_
    have e3 : Lm v (p.1, ρ q) = fderiv ℂ (z p.1) (A.chart k x) v q := by simp [Lm]
    simp only [e3, pairEquiv_fst_le, ρ, pairEquiv_lt_snd]
  · refine (injective_iff_map_eq_zero Lm).2 fun v hv => ?_
    refine hI k hx v fun τ => ?_
    have h0 : fderiv ℂ (z τ) (A.chart k x) v = 0 := by
      funext q
      have := congrFun hv (τ, ρ q)
      simpa [Lm] using this
    have := (hiff τ v).1 h0
    rwa [hsx] at this
end GlobalTheory.CompanionTheory.Ar.PB
