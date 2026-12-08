-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.zeroJumpDeterministicPath
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:13:37.98595+00:00
-- url     : https://prove2.me/submissions/a49a7d22-bf59-40b7-be5c-d29d76bfee93

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_4e.hex_a7.Thm_AvramDividend_Classical_avram_a21_original_zero_nu_zero_sigma_process_is_deterministic_drift_20261113

open Set Filter MeasureTheory AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    (L : SpectrallyNegativeLevy P 𝓕)
    (hν : L.ν = 0) (hσ : L.σ = 0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, L.X t ω = L.c * (t : ℝ) := by
  have hc : ∀ᵐ ω ∂P, ∀ a : ℚ, L.X (Real.toNNReal (a : ℝ)) ω =
      (Real.toNNReal (a : ℝ) : ℝ) * L.c := by
    exact ae_all_iff.2 (fun a =>
      avram_a21_original_zero_nu_zero_sigma_process_is_deterministic_drift_20261113
        L hν hσ (Real.toNNReal (a : ℝ)))
  filter_upwards [hc] with ω hw
  intro t
  obtain ⟨u, -, hu, hconv⟩ := Real.exists_seq_rat_strictAnti_tendsto (t : ℝ)
  let v : ℕ → ℝ≥0 := fun n => Real.toNNReal (u n : ℝ)
  have ht : Tendsto v atTop (𝓝 t) := by
    simpa [v] using
      (tendsto_real_toNNReal hconv)
  have ht' : Tendsto v atTop (𝓝[Ici t] t) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨ht, Filter.Eventually.of_forall ?_⟩
    intro n
    change t ≤ Real.toNNReal (u n : ℝ)
    exact_mod_cast (show (t : ℝ) ≤ (Real.toNNReal (u n : ℝ) : ℝ) by
      rw [Real.coe_toNNReal _ ((t.2.trans (hu n).le))]
      exact (hu n).le)
  have hf : Tendsto (fun n => L.X (v n) ω) atTop (𝓝 (L.X t ω)) :=
    (show Tendsto (fun s => L.X s ω) (𝓝[Ici t] t) (𝓝 (L.X t ω)) from
      L.rightCont ω t).comp ht'
  have hg : Tendsto (fun n => (v n : ℝ) * L.c) atTop (𝓝 ((t : ℝ) * L.c)) :=
    (NNReal.continuous_coe.continuousAt.tendsto.comp ht).mul_const L.c
  have he : (fun n => L.X (v n) ω) = (fun n => (v n : ℝ) * L.c) := funext (fun n => hw (u n))
  rw [he] at hf
  rw [mul_comm]
  exact tendsto_nhds_unique hf hg
