-- Prove2me | solution 1 for MayersUSQC.proposition_6
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T05:11:04.113631+00:00
-- url     : https://prove2.me/submissions/bc16090e-276c-408e-aca4-a1b46b9e6ac0

import Mathlib
import Definitions.hex_49.hex_d1.Def_MayersUSQC_ProbImp

open MeasureTheory ProbabilityTheory

open MayersUSQC

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ξ : ℕ+ → ℝ) (hξ : Antitone ξ) (Nev : ℕ+ → Set Ω) (hN : ∀ l l' : ℕ+, l ≤ l' → Nev l' ⊆ Nev l)
    (n : Ω → ℕ+) (hn : ∀ k : ℕ+, MeasurableSet {ω | n ω = k}) (nmin : ℕ+) (PT : Set Ω)
    (h : ∀ k : ℕ+, nmin ≤ k → CondProbImp μ (ξ k) {ω | n ω = k} PT (Nev k)) :
    ProbImp μ (ξ nmin) (PT ∩ {ω | nmin ≤ n ω}) (Nev nmin) := by
  let F := fun k : ℕ+ => {ω | n ω = k}
  let B := (PT ∩ {ω | nmin ≤ n ω}) ∩ (Nev nmin)ᶜ
  have hx : 0 ≤ ξ nmin := measureReal_nonneg.trans (h nmin le_rfl)
  have hf (k : ℕ+) : μ.real (F k ∩ B) ≤ ξ nmin * μ.real (F k) := by
    by_cases hk : nmin ≤ k
    · by_cases hp : 0 < μ.real (F k)
      · have hc := h k hk
        unfold CondProbImp at hc
        rw [measureReal_def, cond_apply (hn k), ENNReal.toReal_mul, ENNReal.toReal_inv,
          mul_comm, ← div_eq_mul_inv] at hc
        have hs : F k ∩ B ⊆ F k ∩ (PT ∩ (Nev k)ᶜ) :=
          fun _ hw => ⟨hw.1, hw.2.1.1, fun he => hw.2.2 (hN _ _ hk he)⟩
        exact (measureReal_mono hs).trans ((div_le_iff₀ hp).mp (hc.trans (hξ hk)))
      · exact (measureReal_mono Set.inter_subset_left).trans
          ((le_of_not_gt hp).trans (mul_nonneg hx measureReal_nonneg))
    · have he : F k ∩ B = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro w hw
        exact hk ((show n w = k from hw.1) ▸ (show nmin ≤ n w from hw.2.1.2))
      rw [he, measureReal_empty]
      exact mul_nonneg hx measureReal_nonneg
  have hd : Pairwise (Function.onFun Disjoint F) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun w hi hj =>
      hij ((show n w = i from hi).symm.trans (show n w = j from hj))
  have hu : (⋃ k, F k) = Set.univ :=
    Set.eq_univ_of_forall fun w => Set.mem_iUnion.mpr ⟨n w, rfl⟩
  have hs : (∑' k, μ (F k)) = 1 := by
    rw [← measure_iUnion hd hn, hu, measure_univ]
  change μ.real B ≤ ξ nmin
  apply (ENNReal.ofReal_le_ofReal_iff hx).mp
  rw [ofReal_measureReal]
  calc
    μ B ≤ μ (⋃ k, F k ∩ B) :=
      measure_mono fun w hw => Set.mem_iUnion.mpr ⟨n w, rfl, hw⟩
    _ ≤ ∑' k, μ (F k ∩ B) := measure_iUnion_le _
    _ ≤ ∑' k, ENNReal.ofReal (ξ nmin) * μ (F k) := by
      apply ENNReal.tsum_le_tsum
      intro k
      have hb := ENNReal.ofReal_le_ofReal (hf k)
      rwa [ENNReal.ofReal_mul hx, ofReal_measureReal, ofReal_measureReal] at hb
    _ = ENNReal.ofReal (ξ nmin) := by rw [ENNReal.tsum_mul_left, hs, mul_one]
