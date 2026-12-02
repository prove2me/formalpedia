-- Prove2me | solution 1 for Arxiv1706_02824.eq17_factorized_source_spectrum
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-02T16:40:06.083856+00:00
-- url     : https://prove2.me/submissions/1364d292-b398-41ea-be38-a8493a47d64f

import Mathlib
import Definitions.hex_d6.hex_df.Def_Arxiv1706_02824_Basic
import Theorems.hex_ea.hex_1e.Thm_Arxiv1706_02824_eq16_noise_power_spectrum

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped ComplexConjugate

open Arxiv1706_02824

theorem solution (c R T : ℝ) (hc : 0 < c) (hR : 0 < R) (hT : 0 < T)
    (S0 : ℝ → ℝ → ℝ) (g0 : ℝ → ℝ → ℂ) (hS0 : ∀ x ν, 0 ≤ S0 x ν) (hg0 : ∀ ν, g0 0 ν = 1)
    (hS0int : ∀ ν : ℝ, 0 < ν → Integrable (fun y => S0 y ν))
    (hS0L2 : ∀ ν : ℝ, 0 < ν → MemLp (fun y => S0 y ν) 2)
    (hH0 : ∀ ν : ℝ, 0 < ν → ft (fun y => (S0 y ν : ℂ)) 0 ≠ 0)
    (Pf : ℝ → ℝ) (hP : ∀ y, 0 ≤ Pf y) (hPint : Integrable Pf) (hP1 : ∫ y : ℝ, Pf y = 1)
    (x : ℝ)
    (hjoint : Integrable (fun q : ℝ × ℝ => noiseVariance c R S0 g0 x q.2 *
        conv (fun r => noiseCorrelation c R S0 r q.2) (autocorr Pf) q.1 /
          noiseCorrelation c R S0 0 q.2)
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Set.Ioi 0))))
    (ξ : ℝ)
    (I0 s : ℝ → ℝ) (hfac : ∀ y ν : ℝ, 0 < ν → S0 y ν = I0 y * s ν) :
    (∀ ν : ℝ, 0 < ν → ∀ x' : ℝ, autocorr (fun y => S0 y ν) x' = autocorr I0 x' * s ν ^ 2) ∧
    noisePowerSpectrum c R T S0 g0 Pf x ξ =
      ((‖ft (fun y => (Pf y : ℂ)) ξ‖ ^ 2 * T⁻¹ *
        ∫ ν in Set.Ioi (0 : ℝ), autocorr I0 (wavelength c ν * R * ξ) * (1 / (wavelength c ν * R)) *
          ‖ft (fun y => g0 y ν) (x / (wavelength c ν * R))‖ ^ 2 * s ν ^ 2 : ℝ) : ℂ) := by
  have hauto : ∀ ν : ℝ, 0 < ν → ∀ x' : ℝ,
      autocorr (fun y => S0 y ν) x' = autocorr I0 x' * s ν ^ 2 := by
    intro ν hν x'
    unfold autocorr
    have hrew : (fun y : ℝ => S0 y ν * S0 (x' + y) ν) =
        fun y : ℝ => (I0 y * I0 (x' + y)) * s ν ^ 2 := by
      ext y; rw [hfac y ν hν, hfac (x' + y) ν hν]; ring
    rw [hrew, integral_mul_const]
  refine ⟨hauto, ?_⟩
  rw [eq16_noise_power_spectrum c R T hc hR hT S0 g0 hS0 hg0 hS0int hS0L2 hH0 Pf hP hPint hP1 x hjoint ξ]
  congr 1
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun ν hν => ?_
  rw [hauto ν hν (wavelength c ν * R * ξ)]
  ring
