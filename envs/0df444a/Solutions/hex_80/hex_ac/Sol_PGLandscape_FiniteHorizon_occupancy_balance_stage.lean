-- Prove2me | solution 1 for PGLandscape.FiniteHorizon.occupancy_balance_stage
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-12-14T16:50:40.985702+00:00
-- url     : https://prove2.me/submissions/f24bbb99-8a95-4635-a0f9-922dc85065fe

import Mathlib
import Definitions.hex_91.hex_9b.Def_PGLandscape_Closure_MDP
import Definitions.hex_f8.hex_db.Def_PGLandscape_Closure_Conditions
import Definitions.hex_52.hex_28.Def_PGLandscape_FiniteHorizon_Stages

set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false

open MeasureTheory ProbabilityTheory
namespace PGLandscape.FiniteHorizon

open PGLandscape.Closure

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- `iterKernel` is a Markov kernel. -/
lemma iterKernel_isMarkov (M : MDP S A) (π : MPolicy S A) (t : ℕ) :
    IsMarkovKernel (iterKernel M π t) := by
  induction t with
  | zero => rw [iterKernel]; infer_instance
  | succ n ih =>
    rw [iterKernel]
    haveI hstep : IsMarkovKernel (stepKernel M π) := by rw [stepKernel]; infer_instance
    haveI := ih
    infer_instance

/-- `ρ` pushed through `t` steps of the chain is a probability measure. -/
lemma bind_iterKernel_isProbability (M : MDP S A) (π : MPolicy S A) (t : ℕ) :
    IsProbabilityMeasure (M.ρ.bind (iterKernel M π t)) := by
  haveI h : IsMarkovKernel (iterKernel M π t) := iterKernel_isMarkov M π t
  exact isProbabilityMeasure_bind (Kernel.aemeasurable _)
    (Filter.Eventually.of_forall fun x => by infer_instance)

/-- The discount weights sum to one. -/
lemma tsum_discount_weights (M : MDP S A) :
    (∑' t : ℕ, ENNReal.ofReal ((1 - M.γ) * M.γ ^ t)) = 1 := by
  have hγ0 : 0 ≤ M.γ := M.γ_pos.le
  have h1γ : 0 < 1 - M.γ := by linarith [M.γ_lt_one]
  have hfac : ∀ t : ℕ, ENNReal.ofReal ((1 - M.γ) * M.γ ^ t)
      = ENNReal.ofReal (1 - M.γ) * ENNReal.ofReal (M.γ ^ t) := by
    intro t
    rw [ENNReal.ofReal_mul (le_of_lt h1γ)]
  calc (∑' t : ℕ, ENNReal.ofReal ((1 - M.γ) * M.γ ^ t))
      = ∑' t : ℕ, ENNReal.ofReal (1 - M.γ) * ENNReal.ofReal (M.γ ^ t) :=
        tsum_congr hfac
    _ = ENNReal.ofReal (1 - M.γ) * ∑' t : ℕ, ENNReal.ofReal (M.γ ^ t) :=
        ENNReal.tsum_mul_left
    _ = ENNReal.ofReal (1 - M.γ) * ENNReal.ofReal (1 - M.γ)⁻¹ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun t => pow_nonneg hγ0 t)
          (summable_geometric_of_lt_one hγ0 M.γ_lt_one),
          tsum_geometric_of_lt_one hγ0 M.γ_lt_one]
    _ = 1 := by
        rw [← ENNReal.ofReal_mul (le_of_lt h1γ), mul_inv_cancel₀ (ne_of_gt h1γ),
          ENNReal.ofReal_one]

/-- The stage-wise balance equation (App. D.2, proof of Theorem 3, p. 41). -/
theorem occupancy_balance_stage (M : MDP S A) (H : ℕ) (stage : S → ℕ) (τ : S)
    (hst : IsStaged M H stage τ) (π : MPolicy S A) (hπ : IsFeasible M π) (h : ℕ) (h1 : 1 ≤ h)
    (hH : h < H) (B : Set S) (hB : MeasurableSet B) (hBS : B ⊆ {s | stage s = h + 1}) :
    occupancy M π B = ENNReal.ofReal (1 - M.γ) * M.ρ B +
      ENNReal.ofReal M.γ * ∫⁻ s in {s | stage s = h},
        stepKernel M π s B ∂(occupancy M π) := by
  have hγ0 : 0 ≤ M.γ := M.γ_pos.le
  have h1γ : 0 < 1 - M.γ := by linarith [M.γ_lt_one]
  obtain ⟨hstage, hrange, hnext, htop, habs⟩ := hst
  have hmeas_sing : ∀ k : ℕ, MeasurableSet {s : S | stage s = k} := fun k =>
    hstage (MeasurableSet.singleton k)
  -- off stage `h` the one-step transition to `B` vanishes
  have hind : ∀ s, stage s ≠ h → stepKernel M π s B = 0 := by
    intro s hs
    haveI hprob : IsProbabilityMeasure (M.P (s, π.1 s)) := by
      haveI : IsMarkovKernel M.P := M.P_markov
      infer_instance
    change M.P (s, π.1 s) B = 0
    by_cases hle : stage s ≤ H
    · have hsupp : M.P (s, π.1 s) {s' | stage s' = stage s + 1} = 1 :=
        hnext s hle (π.1 s) (hπ s)
      have hA : MeasurableSet {s' : S | stage s' = stage s + 1} := hmeas_sing _
      have hcompl : M.P (s, π.1 s) ({s' : S | stage s' = stage s + 1})ᶜ = 0 := by
        rw [measure_compl hA (measure_ne_top _ _), measure_univ, hsupp]
        simp
      refine measure_mono_null ?_ hcompl
      intro x hx
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq]
      have hx2 : stage x = h + 1 := hBS hx
      intro hx3
      omega
    · have hEq : stage s = H + 1 := by
        have := (hrange s).2
        omega
      have hsτ : s = τ := (htop s).mp hEq
      rw [hsτ]
      have hA : MeasurableSet {s' : S | stage s' = H + 1} := hmeas_sing _
      have hsupp : M.P (τ, π.1 τ) {s' : S | stage s' = H + 1} = 1 := by
        rw [show {s' : S | stage s' = H + 1} = {τ} from by
          ext x
          simp [htop x]]
        exact (habs (π.1 τ)).1
      have hcompl : M.P (τ, π.1 τ) ({s' : S | stage s' = H + 1})ᶜ = 0 := by
        rw [measure_compl hA (measure_ne_top _ _), measure_univ, hsupp]
        simp
      refine measure_mono_null ?_ hcompl
      intro x hx
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq]
      have hx2 : stage x = h + 1 := hBS hx
      omega
  -- the restricted lintegral is the unrestricted one
  have hbridge : ∫⁻ s in {s | stage s = h}, stepKernel M π s B ∂(occupancy M π)
      = ∫⁻ s, stepKernel M π s B ∂(occupancy M π) := by
    rw [← lintegral_indicator (hmeas_sing h)]
    exact lintegral_congr fun s => by
      by_cases hs : s ∈ {s | stage s = h}
      · rw [Set.indicator_of_mem hs]
      · rw [Set.indicator_of_notMem hs]
        exact (hind s hs).symm
  -- abbreviations
  set c : ℕ → ENNReal := fun t => ENNReal.ofReal ((1 - M.γ) * M.γ ^ t) with hc
  set a : ℕ → ENNReal := fun t => (M.ρ.bind (iterKernel M π t)) B with ha
  have hLHS : occupancy M π B = ∑' t : ℕ, c t * a t := by
    rw [occupancy, Measure.sum_apply (fun t => c t • (M.ρ.bind (iterKernel M π t))) hB]
    exact tsum_congr fun t => by rw [Measure.smul_apply, smul_eq_mul]
  have hPm : Measurable fun s => stepKernel M π s B := Kernel.measurable_coe (stepKernel M π) hB
  have hInt : ∫⁻ s, stepKernel M π s B ∂(occupancy M π) = ∑' t : ℕ, c t * a (t+1) := by
    rw [occupancy,
      lintegral_sum_measure (fun s => stepKernel M π s B)
        (fun t => c t • (M.ρ.bind (iterKernel M π t)))]
    refine tsum_congr fun t => ?_
    rw [lintegral_smul_measure, smul_eq_mul]
    congr 1
    rw [ha]
    dsimp only
    rw [Measure.lintegral_bind (Kernel.aemeasurable _) hPm.aemeasurable,
      Measure.bind_apply hB (Kernel.aemeasurable _)]
    exact lintegral_congr fun x => by
      rw [show iterKernel M π (t+1) = stepKernel M π ∘ₖ iterKernel M π t from rfl]
      exact (Kernel.comp_apply' (stepKernel M π) (iterKernel M π t) x hB).symm
  have hγc : ∀ t : ℕ, c (t+1) = ENNReal.ofReal M.γ * c t := by
    intro t
    simp only [hc]
    rw [← ENNReal.ofReal_mul M.γ_pos.le]
    congr 1
    rw [pow_succ]
    ring
  have hshift : ∑' t : ℕ, c (t+1) * a (t+1) = ENNReal.ofReal M.γ * ∑' t : ℕ, c t * a (t+1) := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun t => by rw [hγc t, mul_assoc]
  have hsplit : ∑' t : ℕ, c t * a t = c 0 * a 0 + ∑' t : ℕ, c (t+1) * a (t+1) :=
    tsum_eq_zero_add' (f := fun t => c t * a t) ENNReal.summable
  have hc0 : c 0 = ENNReal.ofReal (1 - M.γ) := by simp [hc]
  have ha0 : a 0 = M.ρ B := by
    have hρ : M.ρ.bind (iterKernel M π 0) = M.ρ := by
      rw [show iterKernel M π 0 = Kernel.id from rfl,
        show (⇑Kernel.id : S → Measure S) = (fun x => Measure.dirac x) from
          funext fun x => Kernel.id_apply x,
        Measure.bind_dirac]
    simp only [ha]
    rw [hρ]
  calc occupancy M π B
      = ∑' t : ℕ, c t * a t := hLHS
    _ = c 0 * a 0 + ∑' t : ℕ, c (t+1) * a (t+1) := hsplit
    _ = ENNReal.ofReal (1 - M.γ) * M.ρ B
          + ENNReal.ofReal M.γ * ∫⁻ s, stepKernel M π s B ∂(occupancy M π) := by
        rw [hc0, ha0, hshift, ← hInt]
    _ = ENNReal.ofReal (1 - M.γ) * M.ρ B
          + ENNReal.ofReal M.γ * ∫⁻ s in {s | stage s = h},
              stepKernel M π s B ∂(occupancy M π) := by
        rw [hbridge]

end PGLandscape.FiniteHorizon

open MeasureTheory ProbabilityTheory

/-- The stage-wise balance equation, arXiv:1906.01786v3, App. D.2, proof of Theorem 3, p. 41: under
the stage structure of Condition 3, for every feasible measurable policy `π ∈ Π`, every stage
`h ∈ {1, …, H − 1}` and every measurable `M ⊆ S_{h+1}`,
`η_π(M) = (1 − γ) ρ(M) + γ ∫_{S_h} P(M | s, π(s)) η_π(ds)`. -/
theorem solution {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : PGLandscape.Closure.MDP S A) (H : ℕ) (stage : S → ℕ) (τ : S)
    (hst : PGLandscape.FiniteHorizon.IsStaged M H stage τ)
    (π : PGLandscape.Closure.MPolicy S A) (hπ : PGLandscape.Closure.IsFeasible M π) (h : ℕ) (h1 : 1 ≤ h)
    (hH : h < H) (B : Set S) (hB : MeasurableSet B) (hBS : B ⊆ {s | stage s = h + 1}) :
    PGLandscape.Closure.occupancy M π B = ENNReal.ofReal (1 - M.γ) * M.ρ B +
      ENNReal.ofReal M.γ * ∫⁻ s in {s | stage s = h},
        PGLandscape.Closure.stepKernel M π s B ∂(PGLandscape.Closure.occupancy M π) :=
  PGLandscape.FiniteHorizon.occupancy_balance_stage M H stage τ hst π hπ h h1 hH B hB hBS
