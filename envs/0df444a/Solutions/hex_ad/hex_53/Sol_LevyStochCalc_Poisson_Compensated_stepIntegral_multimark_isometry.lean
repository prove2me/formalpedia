-- Prove2me | solution 1 for LevyStochCalc.Poisson.Compensated.stepIntegral_multimark_isometry
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:56:31.516573+00:00
-- url     : https://prove2.me/submissions/823eefed-ebbe-4780-a5ca-ca79ce5bf454

import Definitions.hex_10.hex_9e.Def_LevyStochCalc_Poisson_CompensatedDensityStepIntegral_F001
import Definitions.hex_dc.hex_a1.Def_LevyStochCalc_Poisson_CompensatedDensityStepIntegral_F002
import Definitions.hex_fb.hex_1b.Def_LevyStochCalc_Poisson_CompensatedIsometryL2_F001
import Theorems.hex_89.hex_b4.Thm_LevyStochCalc_Poisson_Compensated_crossSum_disjointMark_zero
import Theorems.hex_61.hex_ca.Thm_LevyStochCalc_Poisson_Compensated_simpleIntegral_memLp_compensated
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
    {N₀ K : ℕ} {T : ℝ} (hT : 0 < T)
    (p : Fin (N₀ + 1) → ℝ) (hp0 : p 0 = 0) (hpleT : p (Fin.last N₀) ≤ T) (hpmono : StrictMono p)
    (B : Fin K → Set E) (hBm : ∀ k, MeasurableSet (B k)) (hBf : ∀ k, ν (B k) ≠ ⊤)
    (hBdisj : Pairwise (fun k k' => Disjoint (B k) (B k')))
    (ξ : Fin N₀ → Fin K → Ω → ℝ)
    (hξb : ∀ i k, ∃ M, ∀ ω, |ξ i k ω| ≤ M) (hξm : ∀ i k, Measurable (ξ i k))
    (h_adapt : ∀ i k, @MeasureTheory.StronglyMeasurable Ω ℝ _
      (ℱ (p i.castSucc)) (ξ i k)) :
    ∫ ω, (∑ k : Fin K, ∑ i : Fin N₀,
        ξ i k ω * N.compensated (Set.Ioc (p i.castSucc) (p i.succ) ×ˢ B k) ω) ^ 2 ∂P
      = ∑ k : Fin K, ∑ i : Fin N₀,
        (LevyStochCalc.Poisson.referenceIntensity ν
          (Set.Ioc (p i.castSucc) (p i.succ) ×ˢ B k)).toReal * ∫ ω, (ξ i k ω) ^ 2 ∂P := by
  let φ : Fin K → SimplePredictable Ω E ν T := fun k =>
    { N := N₀, partition := p, partition_zero := hp0, partition_le_T := hpleT
      partition_strictMono := hpmono, A := fun _ => B k, A_measurable := fun _ => hBm k
      A_finite := fun _ => hBf k, ξ := fun i => ξ i k, ξ_bounded := fun i => hξb i k
      ξ_measurable := fun i => hξm i k }
  have hI_eq : ∀ k ω, simpleIntegral N (φ k) T ω
      = ∑ i : Fin N₀, ξ i k ω * N.compensated (Set.Ioc (p i.castSucc) (p i.succ) ×ˢ B k) ω := by
    intro k ω; rw [simpleIntegral_eq_sum_fullRect]; rfl
  have hmemLp : ∀ k, MeasureTheory.MemLp (fun ω => simpleIntegral N (φ k) T ω) 2 P :=
    fun k => simpleIntegral_memLp_compensated N ℱ hℱ hT (φ k) (fun i => h_adapt i k)
  have hII : ∀ k k', MeasureTheory.Integrable
      (fun ω => simpleIntegral N (φ k) T ω * simpleIntegral N (φ k') T ω) P :=
    fun k k' => (hmemLp k).integrable_mul (hmemLp k')
  have hrw : (fun ω => (∑ k : Fin K, ∑ i : Fin N₀,
        ξ i k ω * N.compensated (Set.Ioc (p i.castSucc) (p i.succ) ×ˢ B k) ω) ^ 2)
      = fun ω => (∑ k : Fin K, simpleIntegral N (φ k) T ω) ^ 2 := by
    funext ω; congr 1; exact Finset.sum_congr rfl (fun k _ => (hI_eq k ω).symm)
  rw [hrw, show (fun ω => (∑ k : Fin K, simpleIntegral N (φ k) T ω) ^ 2)
        = fun ω => ∑ k : Fin K, ∑ k' : Fin K,
            simpleIntegral N (φ k) T ω * simpleIntegral N (φ k') T ω from
      funext (fun ω => by rw [sq]; exact Finset.sum_mul_sum _ _ _ _),
    MeasureTheory.integral_finsetSum _ (fun k _ => MeasureTheory.integrable_finsetSum _
      (fun k' _ => hII k k'))]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [MeasureTheory.integral_finsetSum _ (fun k' _ => hII k k')]
  rw [Finset.sum_eq_single k]
  ·                                            
    rw [show (fun ω => simpleIntegral N (φ k) T ω * simpleIntegral N (φ k) T ω)
          = fun ω => (simpleIntegral N (φ k) T ω) ^ 2 from funext (fun ω => (sq _).symm)]
    exact simpleIntegral_L2_isometry_compensatedPoisson_sumForm N ℱ hℱ (φ k) (fun i => h_adapt i k)
  ·                                                        
    intro k' _ hk'
    simp_rw [hI_eq]
    exact crossSum_disjointMark_zero N ℱ hℱ p hp0 hpmono (fun _ => B k) (fun _ => B k')
      (fun _ => hBm k) (fun _ => hBm k') (fun _ => hBf k) (fun _ => hBf k')
      (fun _ => hBdisj (Ne.symm hk')) (fun i => ξ i k) (fun i => ξ i k')
      (fun i => hξb i k) (fun i => hξb i k') (fun i => hξm i k) (fun i => hξm i k')
      (fun i => h_adapt i k) (fun i => h_adapt i k')
  · intro h; exact absurd (Finset.mem_univ k) h
end LevyStochCalc.Poisson.Compensated
