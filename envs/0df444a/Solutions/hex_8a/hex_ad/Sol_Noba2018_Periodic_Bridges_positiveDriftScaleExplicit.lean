-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.positiveDriftScaleExplicit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:05:45.754688+00:00
-- url     : https://prove2.me/submissions/ccc6f12c-ff0b-4010-b3db-c852ef922036

import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Theorems.hex_fd.hex_bf.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq

open MeasureTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hc : 0 < L.c) (hσ : L.σ = 0) (hν : L.ν = 0)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W) :
    ∀ x : ℝ, W x = if x < 0 then 0 else Real.exp (q*x/L.c)/L.c := by
  let G : ℝ → ℝ := fun x => Real.exp (q*x/L.c)/L.c
  have hψ (θ : ℝ) : L.ψ θ = L.c * θ := by
    simp [SpectrallyNegativeLevy.ψ, laplaceExponent, hσ, hν]
  have hG : Continuous G := by fun_prop
  have heq : ∀ x : ℝ, 0 < x → W x = G x :=
    continuousOn_Ioi_eq_of_laplace_eq W G (q / L.c)
      (hW.2.2.1.mono Ioi_subset_Ici_self) hG.continuousOn
      (fun x hx => hW.2.1 x hx.le)
      (fun x _ => div_nonneg (Real.exp_pos _).le hc.le) (by
        intro θ hθ
        have hθ0 : 0 ≤ θ := (lt_trans (div_pos hq hc) hθ).le
        have hθc : q < θ * L.c := (div_lt_iff₀ hc).mp hθ
        have hqψ : q < L.ψ θ := by rw [hψ, mul_comm]; exact hθc
        have hfun : (fun x : ℝ => Real.exp (-θ * x) * G x) =
            fun x : ℝ => Real.exp ((q / L.c - θ) * x) / L.c := by
          funext x
          dsimp [G]
          rw [← mul_div_assoc, ← Real.exp_add]
          congr 2
          ring
        refine ⟨?_, ?_, ?_⟩
        · simpa only [neg_mul] using (hW.2.2.2.2 θ hθ0 hqψ).1
        · rw [hfun]
          have hi := integrableOn_exp_mul_Ioi (sub_neg.mpr hθ) (0 : ℝ)
          change Integrable (fun x => Real.exp ((q / L.c - θ) * x) / L.c)
            (volume.restrict (Ioi 0))
          simpa only [div_eq_mul_inv] using hi.mul_const L.c⁻¹
        · rw [hfun, integral_div, integral_exp_mul_Ioi (sub_neg.mpr hθ)]
          rw [show (∫ x in Ioi (0 : ℝ), Real.exp (-θ * x) * W x) = (L.ψ θ - q)⁻¹ from
            by simpa only [neg_mul] using (hW.2.2.2.2 θ hθ0 hqψ).2]
          rw [hψ]
          simp only [mul_zero, Real.exp_zero]
          have hd : q / L.c - θ ≠ 0 := (sub_neg.mpr hθ).ne
          have hd' : L.c * θ - q ≠ 0 := by
            rw [mul_comm]; exact (sub_pos.mpr hθc).ne'
          have hk : q / L.c - θ = -(L.c * θ - q) / L.c := by
            field_simp [hc.ne']
            <;> ring
          rw [hk]
          field_simp [hc.ne', hd']
          <;> ring)
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simpa only [if_pos hx] using hW.1 x hx
  · simp only [lt_irrefl, if_false]
    have hW0 := (hW.2.2.1 (0 : ℝ) (show (0 : ℝ) ∈ Ici 0 from Set.mem_Ici.mpr (le_refl (0 : ℝ)))).mono Ioi_subset_Ici_self
    have hG0 : Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 (G 0)) :=
      hG.continuousAt.continuousWithinAt
    have hab : W =ᶠ[𝓝[>] (0 : ℝ)] G :=
      mem_of_superset self_mem_nhdsWithin (fun x hx => heq x hx)
    exact tendsto_nhds_unique_of_eventuallyEq hW0 hG0 hab
  · simpa only [if_neg hx.not_gt] using heq x hx
