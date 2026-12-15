-- Prove2me | solution 1 for ParallelLpSCO.EpochDA.proposition_13
-- status  : ACCEPTED   (disprove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:59:54.874876+00:00
-- url     : https://prove2.me/submissions/1275f27c-c4ae-486d-8125-6b2ff0b45c5a

import Mathlib
import Definitions.hex_22.hex_e3.Def_ParallelLpSCO_EpochDA_Basics
import Definitions.hex_5f.hex_ed.Def_ParallelLpSCO_EpochDA_Algorithms

open MeasureTheory ParallelLpSCO.EpochDA

lemma lpNorm_vec0 (p : ℝ) (hp : 2 ≤ p) (x : Vec 0) : ParallelLpSCO.EpochDA.lpNorm p x = 0 := by
  unfold ParallelLpSCO.EpochDA.lpNorm
  simp only [Finset.univ_eq_empty, Finset.sum_empty]
  exact Real.zero_rpow (by have : 0 < p := by linarith
                           positivity)

lemma cpmin2_pos : 0 < alg9CpMin 2 := by
  unfold alg9CpMin; norm_num

theorem solution : ¬ (∀ (p : ℝ) (hp : 2 ≤ p) (Cp : ℝ) (hCp : alg9CpMin p ≤ Cp),
    ∃ C : ℝ, 0 < C ∧
      ∀ (d : ℕ) (f : Vec d → ℝ), ConvexOn ℝ Set.univ f → ∀ (L : ℝ), 0 < L →
      ∀ (g : Oracle d), Measurable (Function.uncurry g) → IsGradOracle p L f g →
      ∀ (xbar : Vec d) (r lam phi : ℝ), 0 < r → 0 < lam → 0 < phi →
      ∀ xstar : Vec d, IsBallProx p (fHat p r f) Set.univ r lam xbar xstar →
        (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (ξ : ℕ → Ω → Vec d) (U : ℕ → Ω → unitInterval), IsAlg9SampleLaw p r P ξ U →
          BallOracleGuarantee p (fHat p r f) lam phi xbar xstar P fun ω =>
            alg9Output p r lam phi L Cp xbar (fun i => ξ i ω)
              (fun i => g (xbar + ξ i ω) (U i ω))) ∧
        (alg9Queries p L lam phi Cp : ℝ) ≤ C * (L ^ p / (lam * phi ^ (p - 1))) ∧
        (alg9Updates p L lam phi Cp : ℝ) ≤ C * (L ^ p / (lam * phi ^ (p - 1)))) := by
  intro H
  obtain ⟨C, hC, h⟩ := H 2 le_rfl (alg9CpMin 2) le_rfl
  have hg : IsGradOracle 2 1 (fun _ : Vec 0 => (0:ℝ)) (fun _ _ => 0) := by
    intro x
    refine ⟨aestronglyMeasurable_const, ⟨Set.mem_univ _, fun b _ => ?_⟩, ?_⟩
    · simp
    · unfold qMoment
      simp only [lpNorm_vec0 (conjExp 2) (by unfold conjExp; norm_num)]
      unfold conjExp; norm_num
  have hprox : IsBallProx 2 (fHat 2 1 (fun _ : Vec 0 => (0:ℝ))) Set.univ 1 C 0 0 := by
    refine ⟨⟨Set.mem_univ _, ?_⟩, fun x _ => ?_⟩
    · show ParallelLpSCO.EpochDA.lpNorm 2 _ ≤ 1
      rw [lpNorm_vec0 2 le_rfl]; norm_num
    · rw [Subsingleton.elim x 0]
  have := (h 0 (fun _ => 0) (convexOn_const 0 convex_univ) 1 one_pos (fun _ _ => 0)
    measurable_const hg 0 1 C 1 one_pos hC one_pos 0 hprox).2.1
  have hq : (1:ℝ) ≤ (alg9T 2 1 C 1 (alg9CpMin 2) : ℝ) := by
    unfold alg9T
    have hp' : 0 < alg9CpMin 2 / C := div_pos cpmin2_pos hC
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by
      intro h0; rw [Nat.ceil_eq_zero] at h0; norm_num at h0; linarith)
  unfold alg9Queries at this
  push_cast at this
  simp at this
  rw [mul_inv_cancel₀ hC.ne'] at this
  linarith
