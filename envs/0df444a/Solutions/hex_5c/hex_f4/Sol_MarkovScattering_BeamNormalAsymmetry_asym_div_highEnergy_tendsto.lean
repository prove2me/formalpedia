-- Prove2me | solution 1 for MarkovScattering.BeamNormalAsymmetry.asym_div_highEnergy_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T06:01:11.652215+00:00
-- url     : https://prove2.me/submissions/87b2f7d5-4e95-4dbb-bceb-37deb5fcaeda

import Theorems.hex_31.hex_6f.Thm_MarkovScattering_BeamNormalAsymmetry_G_zero
import Theorems.hex_ec.hex_76.Thm_MarkovScattering_BeamNormalAsymmetry_W_pos
import Definitions.hex_b1.hex_1d.Def_MarkovScattering_BeamNormal
open MarkovScattering.BeamNormalAsymmetry
open Real Filter Topology

private lemma beamSinePositive {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) : 0 < Real.sin θ :=
  Real.sin_pos_of_pos_of_lt_pi h0 hπ

private lemma G_continuous {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) : ContinuousAt (fun κ => G κ θ) 0 := by
  have hs := beamSinePositive h0 hπ
  have hW : W 0 θ ≠ 0 := (W_pos le_rfl h0 hπ).ne'
  unfold G numer W
  have hW' : (fun κ : ℝ => ((2 + κ) ^ 2 * retOdds θ * (retOdds θ - 3) + 4 * (1 + retOdds θ)) / 4) 0
      ≠ 0 := hW
  refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
  have : Real.sin θ ^ 3 ≠ 0 := by positivity
  simpa [W] using mul_ne_zero this hW

theorem solution {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) (hh : h θ ≠ 0) :
    Tendsto (fun κ => asym κ θ / highEnergy κ θ) (𝓝[>] 0) (𝓝 1) := by
  have hc : ContinuousAt (fun κ : ℝ => 2 * Real.sqrt (1 + κ) * G κ θ / h θ) 0 := by
    refine ContinuousAt.div_const (ContinuousAt.mul ?_ (G_continuous h0 hπ)) _
    exact (by fun_prop : Continuous fun κ : ℝ => 2 * Real.sqrt (1 + κ)).continuousAt
  have hlim : Tendsto (fun κ : ℝ => 2 * Real.sqrt (1 + κ) * G κ θ / h θ) (𝓝[>] 0) (𝓝 1) := by
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have e : 2 * Real.sqrt (1 + 0) * G 0 θ / h θ = 1 := by
      rw [G_zero h0 hπ]; simp; field_simp
    rwa [e] at this
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with κ hκ
  have hκ' : 0 < κ := hκ
  have h1 : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ'
  have h2 : 0 < Real.sqrt (1 + κ) := Real.sqrt_pos.mpr (by linarith)
  unfold asym highEnergy
  field_simp
