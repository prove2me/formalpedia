-- Prove2me | solution 1 for LevyStochCalc.Poisson.Compensated.martingale_simpleIntegral_sq_sub_compensator
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:56:27.054304+00:00
-- url     : https://prove2.me/submissions/6eada6a1-b4c8-4945-b746-0b0c5c4a2061

import Definitions.hex_3d.hex_85.Def_LevyStochCalc_Poisson_CompensatedMartingaleQuadratic_F000
import Theorems.hex_e0.hex_9f.Thm_LevyStochCalc_Poisson_Compensated_martingale_simpleIntegral_compensated
import Theorems.hex_55.hex_3a.Thm_LevyStochCalc_Poisson_Compensated_setIntegral_eval_sq_Icc_clamped
import Theorems.hex_8d.hex_fa.Thm_LevyStochCalc_Poisson_Compensated_simpleIntegral_memLp_at
import Theorems.hex_5c.hex_1e.Thm_LevyStochCalc_Poisson_Compensated_simpleIntegral_sub_sq_weighted
import Theorems.hex_96.hex_17.Thm_LevyStochCalc_Poisson_Compensated_simpleIntegral_zero
import Theorems.hex_7e.hex_9f.Thm_LevyStochCalc_Poisson_Compensated_timeRect_subset
open private condExp_sq_increment_of_martingale from Definitions.hex_3d.hex_85.Def_LevyStochCalc_Poisson_CompensatedMartingaleQuadratic_F000
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace LevyStochCalc.Poisson.Compensated
universe u v
variable {Ω : Type u} [MeasurableSpace Ω]
variable {E : Type v} [MeasurableSpace E]
theorem _root_.solution
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure E} [SigmaFinite ν]
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure P ν)
    (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (hℱ : IsPoissonFiltration N ℱ)
    {T : ℝ} (φ : SimplePredictable Ω E ν T)
    (h_adapt : ∀ i : Fin φ.N, @MeasureTheory.StronglyMeasurable Ω ℝ _
      (ℱ (φ.partition i.castSucc)) (φ.ξ i)) :
    MeasureTheory.Martingale
      (fun t ω => (simpleIntegral N φ t ω) ^ 2
        - ∫ s in Set.Icc (0 : ℝ) t, ∫ e, (φ.eval s e ω) ^ 2 ∂ν ∂volume)
      ℱ P := by
  have hImart : MeasureTheory.Martingale (fun u => simpleIntegral N φ u) ℱ P :=
    martingale_simpleIntegral_compensated N ℱ hℱ φ h_adapt
  have hIL2 : ∀ u, MeasureTheory.MemLp (fun ω => simpleIntegral N φ u ω) 2 P :=
    fun u => simpleIntegral_memLp_at N φ u
  set c : Fin φ.N → ℝ → ℝ :=
    fun i u => (LevyStochCalc.Poisson.referenceIntensity ν (φ.timeRect i u)).toReal with hc
  have hξ2int : ∀ i : Fin φ.N, MeasureTheory.Integrable (fun ω => (φ.ξ i ω) ^ 2) P := fun i => by
    obtain ⟨M, hM⟩ := φ.ξ_bounded i
    refine MeasureTheory.Integrable.mono' (MeasureTheory.integrable_const (M ^ 2))
      ((φ.ξ_measurable i).pow_const 2).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (neg_le_of_abs_le (hM ω)) (le_of_abs_le (hM ω))
  have hc_zero : ∀ i : Fin φ.N, ∀ u : ℝ, u < φ.partition i.castSucc → c i u = 0 := by
    intro i u hu
    have hps : φ.partition i.castSucc < φ.partition i.succ :=
      φ.partition_strictMono Fin.castSucc_lt_succ
    have hrect : φ.timeRect i u = ∅ := by
      rw [SimplePredictable.timeRect, min_eq_right hu.le,
        min_eq_right (hu.le.trans hps.le), Set.Ioc_self, Set.empty_prod]
    change (LevyStochCalc.Poisson.referenceIntensity ν (φ.timeRect i u)).toReal = 0
    rw [hrect]; simp
  have hA_clamped : ∀ u : ℝ, 0 ≤ u → ∀ ω,
      (∫ s in Set.Icc (0 : ℝ) u, ∫ e, (φ.eval s e ω) ^ 2 ∂ν ∂volume)
        = ∑ i : Fin φ.N, c i u * (φ.ξ i ω) ^ 2 :=
    fun u hu ω => setIntegral_eval_sq_Icc_clamped φ ω hu
  have hA_neg : ∀ u : ℝ, u < 0 → ∀ ω,
      (∫ s in Set.Icc (0 : ℝ) u, ∫ e, (φ.eval s e ω) ^ 2 ∂ν ∂volume) = 0 := by
    intro u hu ω; rw [Set.Icc_eq_empty (not_le.mpr hu)]; simp
  have hAint : ∀ u, MeasureTheory.Integrable
      (fun ω => ∫ s in Set.Icc (0 : ℝ) u, ∫ e, (φ.eval s e ω) ^ 2 ∂ν ∂volume) P := by
    intro u
    rcases le_or_gt 0 u with hu | hu
    · rw [show (fun ω => ∫ s in Set.Icc (0 : ℝ) u, ∫ e, (φ.eval s e ω) ^ 2 ∂ν ∂volume)
            = fun ω => ∑ i : Fin φ.N, c i u * (φ.ξ i ω) ^ 2 from funext (hA_clamped u hu)]
      exact MeasureTheory.integrable_finsetSum _ (fun i _ => (hξ2int i).const_mul _)
    · rw [show (fun ω => ∫ s in Set.Icc (0 : ℝ) u, ∫ e, (φ.eval s e ω) ^ 2 ∂ν ∂volume)
            = fun _ => (0 : ℝ) from funext (hA_neg u hu)]
      exact MeasureTheory.integrable_const 0
  have hA_adapt : ∀ u, @MeasureTheory.StronglyMeasurable Ω ℝ _ (ℱ.seq u)
      (fun ω => ∫ s in Set.Icc (0 : ℝ) u, ∫ e, (φ.eval s e ω) ^ 2 ∂ν ∂volume) := by
    intro u
    rcases le_or_gt 0 u with hu | hu
    · rw [show (fun ω => ∫ s in Set.Icc (0 : ℝ) u, ∫ e, (φ.eval s e ω) ^ 2 ∂ν ∂volume)
            = fun ω => ∑ i : Fin φ.N, c i u * (φ.ξ i ω) ^ 2 from funext (hA_clamped u hu)]
      refine Finset.stronglyMeasurable_fun_sum _ (fun i _ => ?_)
      by_cases hpc : φ.partition i.castSucc ≤ u
      · have hξ2 : @MeasureTheory.StronglyMeasurable Ω ℝ _ (ℱ.seq u)
            (fun ω => (φ.ξ i ω) ^ 2) := by
          simpa [pow_two, Pi.mul_def] using ((h_adapt i).mono (ℱ.mono hpc)).mul ((h_adapt i).mono
            (ℱ.mono hpc))
        exact hξ2.const_mul _
      · push Not at hpc
        rw [show (fun ω => c i u * (φ.ξ i ω) ^ 2) = fun _ => (0 : ℝ) from by
          funext ω; rw [hc_zero i u hpc, zero_mul]]
        exact stronglyMeasurable_const
    · rw [show (fun ω => ∫ s in Set.Icc (0 : ℝ) u, ∫ e, (φ.eval s e ω) ^ 2 ∂ν ∂volume)
            = fun _ => (0 : ℝ) from funext (hA_neg u hu)]
      exact stronglyMeasurable_const
  have hnu_sub : ∀ i : Fin φ.N, ∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
      c i t - c i s = (LevyStochCalc.Poisson.referenceIntensity ν
        (φ.timeRect i t \ φ.timeRect i s)).toReal := by
    intro i s t hs hst
    have hsub := timeRect_subset φ i hst
    have hmeas_s : MeasurableSet (φ.timeRect i s) := measurableSet_Ioc.prod (φ.A_measurable i)
    have hfin_s := referenceIntensity_timeRect_ne_top φ i s
    change (LevyStochCalc.Poisson.referenceIntensity ν (φ.timeRect i t)).toReal
        - (LevyStochCalc.Poisson.referenceIntensity ν (φ.timeRect i s)).toReal
      = (LevyStochCalc.Poisson.referenceIntensity ν (φ.timeRect i t \ φ.timeRect i s)).toReal
    rw [MeasureTheory.measure_sdiff hsub hmeas_s.nullMeasurableSet hfin_s,
      ENNReal.toReal_sub_of_le (measure_mono hsub) (referenceIntensity_timeRect_ne_top φ i t)]
  have hcond : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      P[(fun ω => (simpleIntegral N φ t ω) ^ 2
          - ∫ u in Set.Icc (0 : ℝ) t, ∫ e, (φ.eval u e ω) ^ 2 ∂ν ∂volume) | ℱ.seq s]
        =ᵐ[P] fun ω => (simpleIntegral N φ s ω) ^ 2
          - ∫ u in Set.Icc (0 : ℝ) s, ∫ e, (φ.eval u e ω) ^ 2 ∂ν ∂volume := by
    intro s t hs hst
    have hm : ℱ.seq s ≤ ‹MeasurableSpace Ω› := ℱ.le s
    have hIt2 : MeasureTheory.Integrable (fun ω => (simpleIntegral N φ t ω) ^ 2) P :=
      (MeasureTheory.memLp_two_iff_integrable_sq (hIL2 t).1).mp (hIL2 t)
    have hIs2 : MeasureTheory.Integrable (fun ω => (simpleIntegral N φ s ω) ^ 2) P :=
      (MeasureTheory.memLp_two_iff_integrable_sq (hIL2 s).1).mp (hIL2 s)
    have hIinc_int : MeasureTheory.Integrable
        (fun ω => (simpleIntegral N φ t ω - simpleIntegral N φ s ω) ^ 2) P := by
      have heq : (fun ω => (simpleIntegral N φ t ω - simpleIntegral N φ s ω) ^ 2)
          = fun ω => (simpleIntegral N φ t ω) ^ 2
            - 2 * (simpleIntegral N φ s ω * simpleIntegral N φ t ω)
            + (simpleIntegral N φ s ω) ^ 2 := by funext ω; ring
      rw [heq]
      exact (hIt2.sub (((hIL2 s).integrable_mul (hIL2 t)).const_mul 2)).add hIs2
    have hNs_meas : @MeasureTheory.StronglyMeasurable Ω ℝ _ (ℱ.seq s)
        (fun ω => (simpleIntegral N φ s ω) ^ 2
          - ∫ u in Set.Icc (0 : ℝ) s, ∫ e, (φ.eval u e ω) ^ 2 ∂ν ∂volume) := by
      have hIs2m : @MeasureTheory.StronglyMeasurable Ω ℝ _ (ℱ.seq s)
          (fun ω => (simpleIntegral N φ s ω) ^ 2) := by
        simpa [pow_two, Pi.mul_def] using (hImart.stronglyAdapted s).mul (hImart.stronglyAdapted s)
      exact hIs2m.sub (hA_adapt s)
    refine (MeasureTheory.ae_eq_condExp_of_forall_setIntegral_eq hm (hIt2.sub (hAint t))
      (fun B _ _ => (hIs2.sub (hAint s)).integrableOn) (fun B hB _ => ?_)
      hNs_meas.aestronglyMeasurable).symm
    simp only [Pi.sub_apply]
    have hsplitN_s : ∫ ω in B, ((simpleIntegral N φ s ω) ^ 2
          - ∫ u in Set.Icc (0 : ℝ) s, ∫ e, (φ.eval u e ω) ^ 2 ∂ν ∂volume) ∂P
        = (∫ ω in B, (simpleIntegral N φ s ω) ^ 2 ∂P)
          - ∫ ω in B, (∫ u in Set.Icc (0 : ℝ) s, ∫ e, (φ.eval u e ω) ^ 2 ∂ν ∂volume) ∂P :=
      MeasureTheory.integral_sub hIs2.integrableOn (hAint s).integrableOn
    have hsplitN_t : ∫ ω in B, ((simpleIntegral N φ t ω) ^ 2
          - ∫ u in Set.Icc (0 : ℝ) t, ∫ e, (φ.eval u e ω) ^ 2 ∂ν ∂volume) ∂P
        = (∫ ω in B, (simpleIntegral N φ t ω) ^ 2 ∂P)
          - ∫ ω in B, (∫ u in Set.Icc (0 : ℝ) t, ∫ e, (φ.eval u e ω) ^ 2 ∂ν ∂volume) ∂P :=
      MeasureTheory.integral_sub hIt2.integrableOn (hAint t).integrableOn
    have hsetpyth : ∫ ω in B, (simpleIntegral N φ t ω - simpleIntegral N φ s ω) ^ 2 ∂P
        = (∫ ω in B, (simpleIntegral N φ t ω) ^ 2 ∂P)
          - ∫ ω in B, (simpleIntegral N φ s ω) ^ 2 ∂P := by
      have hpyth := condExp_sq_increment_of_martingale hImart (hIL2 s) (hIL2 t) hst
      calc ∫ ω in B, (simpleIntegral N φ t ω - simpleIntegral N φ s ω) ^ 2 ∂P
          = ∫ ω in B, (P[(fun ω => (simpleIntegral N φ t ω - simpleIntegral N φ s ω) ^ 2)
              | ℱ.seq s]) ω ∂P := (MeasureTheory.setIntegral_condExp hm hIinc_int hB).symm
        _ = ∫ ω in B, ((P[(fun ω => (simpleIntegral N φ t ω) ^ 2) | ℱ.seq s]) ω
              - (simpleIntegral N φ s ω) ^ 2) ∂P :=
            MeasureTheory.setIntegral_congr_ae (hm B hB) (hpyth.mono (fun ω hω _ => hω))
        _ = (∫ ω in B, (P[(fun ω => (simpleIntegral N φ t ω) ^ 2) | ℱ.seq s]) ω ∂P)
              - ∫ ω in B, (simpleIntegral N φ s ω) ^ 2 ∂P :=
            MeasureTheory.integral_sub MeasureTheory.integrable_condExp.integrableOn
              hIs2.integrableOn
        _ = (∫ ω in B, (simpleIntegral N φ t ω) ^ 2 ∂P)
              - ∫ ω in B, (simpleIntegral N φ s ω) ^ 2 ∂P := by
            rw [MeasureTheory.setIntegral_condExp hm hIt2 hB]
    have hg : @MeasureTheory.StronglyMeasurable Ω ℝ _ (ℱ.seq s)
        (Set.indicator B (fun _ => (1 : ℝ))) := stronglyMeasurable_const.indicator hB
    have hg_bdd : ∀ ω, |Set.indicator B (fun _ => (1 : ℝ)) ω| ≤ 1 := fun ω => by
      by_cases hω : ω ∈ B
      · rw [Set.indicator_of_mem hω]; norm_num
      · rw [Set.indicator_of_notMem hω]; norm_num
    have hind : ∀ (F : Ω → ℝ), ∫ ω in B, F ω ∂P
        = ∫ ω, Set.indicator B (fun _ => (1 : ℝ)) ω * F ω ∂P := by
      intro F
      have heqf : (fun ω => Set.indicator B (fun _ => (1 : ℝ)) ω * F ω) = Set.indicator B F := by
        funext ω
        by_cases hω : ω ∈ B <;>
          simp [Set.indicator_of_mem, Set.indicator_of_notMem, hω]
      rw [heqf, MeasureTheory.integral_indicator (hm B hB)]
    have hiso_set : ∫ ω in B, (simpleIntegral N φ t ω - simpleIntegral N φ s ω) ^ 2 ∂P
        = ∑ i : Fin φ.N, (c i t - c i s) * ∫ ω in B, (φ.ξ i ω) ^ 2 ∂P := by
      rw [hind, simpleIntegral_sub_sq_weighted N ℱ hℱ φ h_adapt hs hst hg hg_bdd]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hnu_sub i hs hst, hind (fun ω => (φ.ξ i ω) ^ 2)]
    have hAdiff_set : (∫ ω in B, (∫ u in Set.Icc (0 : ℝ) t, ∫ e, (φ.eval u e ω) ^ 2 ∂ν ∂volume) ∂P)
          - ∫ ω in B, (∫ u in Set.Icc (0 : ℝ) s, ∫ e, (φ.eval u e ω) ^ 2 ∂ν ∂volume) ∂P
        = ∑ i : Fin φ.N, (c i t - c i s) * ∫ ω in B, (φ.ξ i ω) ^ 2 ∂P := by
      rw [MeasureTheory.setIntegral_congr_fun (hm B hB)
            (fun ω _ => hA_clamped t (hs.trans hst) ω),
          MeasureTheory.setIntegral_congr_fun (hm B hB) (fun ω _ => hA_clamped s hs ω)]
      rw [MeasureTheory.integral_finsetSum _
            (fun i _ => ((hξ2int i).const_mul (c i t)).integrableOn),
          MeasureTheory.integral_finsetSum _
            (fun i _ => ((hξ2int i).const_mul (c i s)).integrableOn),
          ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, ← sub_mul]
    rw [hsplitN_s, hsplitN_t]
    have hkey : (∫ ω in B, (simpleIntegral N φ t ω) ^ 2 ∂P)
          - ∫ ω in B, (simpleIntegral N φ s ω) ^ 2 ∂P
        = ∑ i : Fin φ.N, (c i t - c i s) * ∫ ω in B, (φ.ξ i ω) ^ 2 ∂P := hsetpyth ▸ hiso_set
    linarith [hkey, hAdiff_set]
  refine ⟨?_, fun s t hst => ?_⟩
  · intro u
    have hI2 : @MeasureTheory.StronglyMeasurable Ω ℝ _ (ℱ.seq u)
        (fun ω => (simpleIntegral N φ u ω) ^ 2) := by
      simpa [pow_two, Pi.mul_def] using (hImart.stronglyAdapted u).mul (hImart.stronglyAdapted u)
    exact hI2.sub (hA_adapt u)
  · rcases le_or_gt 0 s with hs | hs
    · exact hcond s t hs hst
    · have hc0 : ∀ i : Fin φ.N, c i 0 = 0 := by
        intro i
        have hpc_nn : 0 ≤ φ.partition i.castSucc := by
          have := φ.partition_strictMono.monotone (Fin.zero_le i.castSucc)
          rwa [φ.partition_zero] at this
        have hps_nn : 0 ≤ φ.partition i.succ := by
          have := φ.partition_strictMono.monotone (Fin.zero_le i.succ)
          rwa [φ.partition_zero] at this
        have hrect : φ.timeRect i 0 = ∅ := by
          rw [SimplePredictable.timeRect, min_eq_right hpc_nn, min_eq_right hps_nn,
            Set.Ioc_self, Set.empty_prod]
        change (LevyStochCalc.Poisson.referenceIntensity ν (φ.timeRect i 0)).toReal = 0
        rw [hrect]; simp
      have hN0 : (fun ω => (simpleIntegral N φ 0 ω) ^ 2
          - ∫ u in Set.Icc (0 : ℝ) (0 : ℝ), ∫ e, (φ.eval u e ω) ^ 2 ∂ν ∂volume) =ᵐ[P] 0 := by
        filter_upwards with ω
        rw [simpleIntegral_zero N φ ω, hA_clamped 0 (le_refl 0) ω,
          Finset.sum_eq_zero (fun i _ => by rw [hc0 i, zero_mul])]; simp
      have hle0 : ℱ.seq s ≤ ℱ.seq 0 := ℱ.mono (le_of_lt hs)
      rcases le_or_gt 0 t with ht | ht
      · have h0 := hcond 0 t (le_refl 0) ht
        calc P[(fun ω => (simpleIntegral N φ t ω) ^ 2
                - ∫ u in Set.Icc (0 : ℝ) t, ∫ e, (φ.eval u e ω) ^ 2 ∂ν ∂volume) | ℱ.seq s]
            =ᵐ[P] P[P[(fun ω => (simpleIntegral N φ t ω) ^ 2
                - ∫ u in Set.Icc (0 : ℝ) t, ∫ e, (φ.eval u e ω) ^ 2 ∂ν ∂volume)
                | ℱ.seq 0] | ℱ.seq s] :=
              (MeasureTheory.condExp_condExp_of_le hle0 (ℱ.le 0)).symm
          _ =ᵐ[P] P[(fun ω => (simpleIntegral N φ 0 ω) ^ 2
                - ∫ u in Set.Icc (0 : ℝ) (0 : ℝ), ∫ e, (φ.eval u e ω) ^ 2 ∂ν ∂volume) | ℱ.seq s] :=
              MeasureTheory.condExp_congr_ae h0
          _ =ᵐ[P] P[(0 : Ω → ℝ) | ℱ.seq s] := MeasureTheory.condExp_congr_ae hN0
          _ =ᵐ[P] fun ω => (simpleIntegral N φ s ω) ^ 2
                - ∫ u in Set.Icc (0 : ℝ) s, ∫ e, (φ.eval u e ω) ^ 2 ∂ν ∂volume := by
              rw [MeasureTheory.condExp_zero]
              filter_upwards with ω
              rw [simpleIntegral_eq_zero_of_nonpos N φ (le_of_lt hs) ω,
                hA_neg s hs ω]; simp
      · have hNt : (fun ω => (simpleIntegral N φ t ω) ^ 2
            - ∫ u in Set.Icc (0 : ℝ) t, ∫ e, (φ.eval u e ω) ^ 2 ∂ν ∂volume) =ᵐ[P] 0 := by
          filter_upwards with ω
          rw [simpleIntegral_eq_zero_of_nonpos N φ (le_of_lt ht) ω, hA_neg t ht ω]; simp
        calc P[(fun ω => (simpleIntegral N φ t ω) ^ 2
                - ∫ u in Set.Icc (0 : ℝ) t, ∫ e, (φ.eval u e ω) ^ 2 ∂ν ∂volume) | ℱ.seq s]
            =ᵐ[P] P[(0 : Ω → ℝ) | ℱ.seq s] := MeasureTheory.condExp_congr_ae hNt
          _ =ᵐ[P] fun ω => (simpleIntegral N φ s ω) ^ 2
                - ∫ u in Set.Icc (0 : ℝ) s, ∫ e, (φ.eval u e ω) ^ 2 ∂ν ∂volume := by
              rw [MeasureTheory.condExp_zero]
              filter_upwards with ω
              rw [simpleIntegral_eq_zero_of_nonpos N φ (le_of_lt hs) ω, hA_neg s hs ω]; simp
end LevyStochCalc.Poisson.Compensated
