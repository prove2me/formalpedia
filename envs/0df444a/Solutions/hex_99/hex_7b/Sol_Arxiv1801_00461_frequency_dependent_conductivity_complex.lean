-- Prove2me | solution 1 for Arxiv1801_00461.frequency_dependent_conductivity_complex
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-02T22:04:41.681295+00:00
-- url     : https://prove2.me/submissions/0a13892e-e5c1-4c3b-bc02-72a1491e6463

import Mathlib
import Definitions.hex_02.hex_70.Def_Arxiv1801_00461_Basic
import Theorems.hex_e4.hex_4a.Thm_Arxiv1801_00461_permittivity_vacuum_limit_and_parity
import Theorems.hex_d2.hex_74.Thm_Arxiv1801_00461_kramers_kronig_conductivity
import Theorems.hex_15.hex_c5.Thm_Arxiv1801_00461_real_conductivity_resistive_limit_constant

open MeasureTheory Filter Topology Arxiv1801_00461

theorem solution (k : ℝ) (dsig : ℝ → ℝ)
    (hdsig : IntegrableOn dsig (Set.Ioi 0))
    (hdep : ∃ ω₁ ω₂ : ℝ, condFreq (fun _ => (k : ℂ)) dsig ω₁ ≠ condFreq (fun _ => (k : ℂ)) dsig ω₂) :
    (∃ ω : ℝ, (condFreq (fun _ => (k : ℂ)) dsig ω).re ≠ 0) ∧ (∃ ω : ℝ, (condFreq (fun _ => (k : ℂ)) dsig ω).im ≠ 0) := by
  rcases hdep with ⟨ω₁, ω₂, hne⟩
  constructor
  · by_contra hall
    push Not at hall
    have hre_dev : ∀ ω : ℝ, (condDev dsig ω).re = -k := by
      intro ω
      have h := hall ω
      unfold condFreq at h
      simp only [Complex.add_re, Complex.ofReal_re] at h
      linarith
    -- By Riemann-Lebesgue (from permittivity_vacuum_limit_and_parity with eps0 = 1), condDev dsig ω → 0
    have hrl : Tendsto (fun ω : ℝ => permDev 1 dsig ω) atTop (𝓝 0) :=
      (permittivity_vacuum_limit_and_parity 1 zero_lt_one dsig hdsig).2.1
    have hperm_eq : permDev 1 dsig = condDev dsig := by
      ext ω
      unfold permDev condDev causalFT
      simp
    rw [hperm_eq] at hrl
    have hre_tendsto : Tendsto (fun ω : ℝ => (condDev dsig ω).re) atTop (𝓝 0) := by
      have h := (Complex.continuous_re.tendsto 0).comp hrl
      rw [Complex.zero_re] at h
      exact h
    have hconst_tendsto : Tendsto (fun _ : ℝ => -k) atTop (𝓝 0) :=
      hre_tendsto.congr hre_dev
    have hk0 : k = 0 := by
      have hnk : -k = 0 := tendsto_nhds_unique tendsto_const_nhds hconst_tendsto
      linarith
    -- Now (condDev dsig a).re = 0 for all a, so by Kramers-Kronig uniqueness, (condDev dsig ω).im = 0
    have hdsig1 : IntegrableOn (fun t => dsig t * 1) (Set.Ioi 0) := by simpa using hdsig
    have hzero : IntegrableOn (fun t : ℝ => (0 : ℝ) * (0 : ℝ)) (Set.Ioi 0) := by
      simpa using (integrableOn_zero (s := Set.Ioi (0 : ℝ)) (μ := volume))
    have huniq := (kramers_kronig_conductivity (fun _ => 0) (fun _ => 0) hzero).2.2.2.2.2
      dsig (fun _ => 1) hdsig1
    have hfun1 : (fun t : ℝ => dsig t * (1 : ℝ)) = dsig := by ext t; ring
    have hfun0 : (fun t : ℝ => (0 : ℝ) * (0 : ℝ)) = (fun _ => 0) := by ext t; ring
    have hcond0 : ∀ a : ℝ, condDev (fun _ => 0) a = 0 := fun a => by
      unfold condDev causalFT; simp
    have hre_eq : ∀ a : ℝ, (condDev (fun t => dsig t * 1) a).re =
        (condDev (fun t => (0 : ℝ) * (0 : ℝ)) a).re := by
      intro a
      rw [hfun1, hfun0, hcond0 a, Complex.zero_re, hre_dev a, hk0, neg_zero]
    have hdev_zero : ∀ ω : ℝ, condDev dsig ω = 0 := by
      intro ω
      have him0 : (condDev dsig ω).im = 0 := by
        have h := huniq.1 hre_eq ω
        rw [hfun1, hfun0, hcond0 ω, Complex.zero_im] at h
        exact h
      apply Complex.ext
      · rw [hre_dev ω, hk0, neg_zero, Complex.zero_re]
      · rw [him0, Complex.zero_im]
    apply hne
    unfold condFreq
    rw [hdev_zero ω₁, hdev_zero ω₂]
  · by_contra hall
    push Not at hall
    have hconst := (real_conductivity_resistive_limit_constant k).1 dsig hdsig hall
    exact hne (by rw [hconst ω₁, hconst ω₂])
