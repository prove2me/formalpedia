-- Prove2me | solution 1 for PositivityTheory.Xgp.t_per_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T14:44:57.593575+00:00
-- url     : https://prove2.me/submissions/f55596c0-0ba2-43eb-b963-6b09c6545b60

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
import Theorems.hex_e4.hex_2f.Thm_PositivityTheory_Xgp_per_int_c2at
import Theorems.hex_78.hex_97.Thm_PositivityTheory_Xgp_per_int_dens_cont
import Theorems.hex_2b.hex_5b.Thm_PositivityTheory_Xgp_per_int_cont_chart
import Theorems.hex_22.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_PB_locDens_sumPot_expand
import Theorems.hex_51.hex_df.Thm_GlobalTheory_CompanionTheory_Ar_PB_mInt_sumPot_expand
import Theorems.hex_fd.hex_d7.Thm_PositivityTheory_Xgp_per_diag_PerDiag_PlurRe_congr
import Theorems.hex_ef.hex_4a.Thm_PositivityTheory_Xgp_t_per_point
import Theorems.hex_e4.hex_ea.Thm_PositivityTheory_Xgp_t_poly_delta
import Theorems.hex_0d.hex_02.Thm_ReciprocityTheory_AnForm_M_existsPartition
import Theorems.hex_8b.hex_94.Thm_ReciprocityTheory_AnForm_M_integrableOn_weight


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
open PositivityTheory.Xgp.per_int
namespace PositivityTheory.Xgp
theorem _root_.solution : ∀ (e : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (A : FinHolAtlas e X) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (U : Set X) (th : Ψ × Fin N → LocPot X) (ph : Ψ × Fin N → X → ℝ), j ≤ N → e = antisymDegree Ψ N → IsOpen U → IsNull A Uᶜ → (∀ p, IsPotential A (th p)) → (∀ p, A.SmoothOn U (ph p)) → IsUniformised A U j (fun p => th p + LocPot.ofFun (ph p)) → (∀ w : Fin e → Ψ × Fin N, MIntegrable A (fun i => th (w i) + LocPot.ofFun (ph (w i))) (fun _ => 1)) → ∃ v : ℝ, 0 < v ∧ toWt (formPoly e fun w => mInt A (fun i => th (w i) + LocPot.ofFun (ph (w i))) (fun _ => 1)) = C v * antisymDelta Ψ N := by
  intro e X _ _ _ A Ψ _ _ N j U th ph hj he hU hN hth hph hun hI
  let pot : Ψ × Fin N → LocPot X := fun p => th p + LocPot.ofFun (ph p)
  let Pc : (Ψ × Fin N → ℝ) → ℝ := fun c => ∏ τ : Ψ, ∏ i : Fin N, ∏ l ∈ Finset.Ioi i, ∑ m ∈ Finset.Ico i l, c (τ, m)
  have hP1 : 0 < Pc fun _ => 1 :=
    Finset.prod_pos fun τ _ => Finset.prod_pos fun i _ => Finset.prod_pos fun l hl =>
      Finset.sum_pos (fun _ _ => one_pos) ⟨i, Finset.mem_Ico.2 ⟨le_rfl, Finset.mem_Ioi.1 hl⟩⟩
  have hC : ∀ a, ∀ x ∈ U, IsTwiceDifferentiableAt A (pot a) x := fun a x hx k hk =>
    c2at A U hU _ _ (hth a) (hph a) x k
      ⟨(A.chart k).map_source hk, by simpa [(A.chart k).left_inv hk] using ⟨(th a).mem_U x, hx⟩⟩
  have hexp := fun c : Ψ × Fin N → ℝ => mInt_sumPot_expand e X A _ U pot (fun _ => c) (fun _ => 1) hN hC hI
  have hpt : ∀ k, ∀ᵐ y, y ∈ (A.chart k).target → ∃ ν : ℝ, 0 ≤ ν ∧
      ∀ c, locDens A (fun _ => sumPot c pot) k y = ν * Pc c := fun k => by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hN k)] with y hy hyt
    have hyU : (A.chart k).symm y ∈ U := by
      by_contra h
      exact hy ⟨hyt, h⟩
    obtain ⟨V, g, hg⟩ := hun.1 _ hyU
    obtain ⟨ν, h0, -, h⟩ := PositivityTheory.Xgp.t_per_point e X A Ψ N j hj pot _ V g hg he k ((A.chart k).map_target hyt)
    rw [(A.chart k).right_inv hyt] at h
    exact ⟨ν, h0, h⟩
  have hne : Nonempty (ChartPartition A) := existsPartition A
  have hprop : ∀ c, mInt A (fun _ => sumPot c pot) (fun _ => 1) =
      mInt A (fun _ => sumPot (fun _ => 1) pot) (fun _ => 1) / (Pc fun _ => 1) * Pc c := fun c => by
    simp only [mInt, dif_pos hne, integralWith]
    rw [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← integral_div, ← integral_mul_const]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (hpt k), ae_restrict_mem (A.chart k).open_target.measurableSet] with y hy hyt
    obtain ⟨ν, -, h⟩ := hy hyt
    rw [h, h]
    field_simp
  have hpos : 0 < mInt A (fun _ => sumPot (fun _ => 1) pot) (fun _ => 1) := by
    simp only [mInt, dif_pos hne, integralWith]
    have hnn : ∀ k, 0 ≤ᵐ[volume.restrict (A.chart k).target] fun y => hne.some.χ k ((A.chart k).symm y) * 1 *
        locDens A (fun _ => sumPot (fun _ => 1) pot) k y := fun k => by
      filter_upwards [ae_restrict_of_ae (hpt k), ae_restrict_mem (A.chart k).open_target.measurableSet] with y hy hyt
      obtain ⟨ν, h0, h⟩ := hy hyt
      have := hne.some.nonneg k ((A.chart k).symm y)
      rw [h]
      positivity
    obtain ⟨x, hx, V, g, hg, him⟩ := hun.2
    obtain ⟨k, hk⟩ : ∃ k, hne.some.χ k x ≠ 0 := by
      by_contra h
      push Not at h
      have := hne.some.sum_eq_one x
      simp [h] at this
    have hxk : x ∈ (A.chart k).source := hne.some.tsupport_subset k (subset_tsupport _ hk)
    have hyt := (A.chart k).map_source hxk
    have hsx := (A.chart k).left_inv hxk
    refine Finset.sum_pos' (fun k _ => integral_nonneg_of_ae (hnn k)) ⟨k, Finset.mem_univ _, ?_⟩
    refine (setIntegral_pos_iff_support_of_nonneg_ae (hnn k)
      (integrableOn_weight A hne.some _ (fun _ => 1) (hexp fun _ => 1).1 k)).2 ?_
    have hcd : ContinuousAt (locDens A (fun _ => sumPot (fun _ => 1) pot) k) (A.chart k x) := by
      have h1 : ContinuousAt (fun y => ∑ w : Fin e → Ψ × Fin N, (∏ _i : Fin e, (1 : ℝ)) *
          locDens A (fun i => pot (w i)) k y) (A.chart k x) :=
        tendsto_finset_sum _ fun w _ => continuousAt_const.mul
          (dens_cont A U hU _ _ (fun i => hth (w i)) (fun i => hph (w i)) k _ hyt (by rwa [hsx]))
      refine h1.congr ?_
      filter_upwards [((A.chart k).isOpen_inter_preimage_symm hU).mem_nhds ⟨hyt, show _ ∈ U by rwa [hsx]⟩] with y hy
      exact (locDens_sumPot_expand A pot (fun _ _ => 1) k hy.1 fun a => hC a _ hy.2).symm
    have hcf : ContinuousAt (fun y => hne.some.χ k ((A.chart k).symm y) * 1 *
        locDens A (fun _ => sumPot (fun _ => 1) pot) k y) (A.chart k x) :=
      ((cont_chart A _ (hne.some.smooth k) k _ hyt).mul continuousAt_const).mul hcd
    obtain ⟨ν, -, hν, h⟩ := PositivityTheory.Xgp.t_per_point e X A Ψ N j hj pot x V g hg he k hxk
    have hv : hne.some.χ k ((A.chart k).symm (A.chart k x)) * 1 *
        locDens A (fun _ => sumPot (fun _ => 1) pot) k (A.chart k x) ≠ 0 := by
      rw [h, hsx]
      exact mul_ne_zero (mul_ne_zero hk one_ne_zero) (mul_pos (hν him) hP1).ne'
    exact Measure.measure_pos_of_mem_nhds _ (inter_mem (hcf.eventually_ne hv) ((A.chart k).open_target.mem_nhds hyt))
  refine ⟨_, div_pos hpos hP1, (PositivityTheory.Xgp.t_poly_delta Ψ N _ _ fun c => ?_).1⟩
  rw [← hprop c, (hexp c).2]
  simp only [formPoly, map_sum, map_mul, eval_C, map_prod, eval_X]
  exact Finset.sum_congr rfl fun w _ => mul_comm _ _
end PositivityTheory.Xgp
