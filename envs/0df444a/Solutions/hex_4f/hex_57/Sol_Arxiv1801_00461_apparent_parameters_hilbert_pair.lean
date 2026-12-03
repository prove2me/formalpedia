-- Prove2me | solution 1 for Arxiv1801_00461.apparent_parameters_hilbert_pair
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-02T22:05:59.095769+00:00
-- url     : https://prove2.me/submissions/ef720c4d-f7ac-43c4-a26e-c67a82819cd5

import Mathlib
import Definitions.hex_02.hex_70.Def_Arxiv1801_00461_Basic
import Theorems.hex_cf.hex_16.Thm_Arxiv1801_00461_kramers_kronig_admittance
import Theorems.hex_e4.hex_4a.Thm_Arxiv1801_00461_permittivity_vacuum_limit_and_parity
import Theorems.hex_d2.hex_74.Thm_Arxiv1801_00461_kramers_kronig_conductivity

open MeasureTheory Filter Topology Arxiv1801_00461

theorem solution (sigInf : ℝ → ℂ) (dsig : ℝ → ℝ) (hdsig : IntegrableOn dsig (Set.Ioi 0))
    (eps0 : ℝ) (heps0 : 0 < eps0) (chi : ℝ → ℝ) (hchi : IntegrableOn chi (Set.Ioi 0))
    (hdecay : Tendsto (fun a : ℝ => (a : ℂ) * permDev eps0 chi a) (cocompact ℝ) (𝓝 0))
    (hsigInf : ∀ ω : ℝ, sigInf (-ω) = (starRingEnd ℂ) (sigInf ω)) :
    (∀ ω : ℝ, HasHilbert (fun a => appCond sigInf dsig eps0 chi a - appCondInf sigInf eps0 a) ω
        (ω * (appPerm sigInf dsig eps0 chi ω - appPermInf sigInf eps0 ω))) ∧
    (∀ ω : ℝ, HasHilbert (fun a => a * (appPerm sigInf dsig eps0 chi a - appPermInf sigInf eps0 a)) ω
        (-(appCond sigInf dsig eps0 chi ω - appCondInf sigInf eps0 ω))) ∧
    (∀ ω : ℝ, appCond sigInf dsig eps0 chi (-ω) = appCond sigInf dsig eps0 chi ω) ∧
    (∀ ω : ℝ, appPerm sigInf dsig eps0 chi (-ω) = appPerm sigInf dsig eps0 chi ω) := by
  have hdsig1 : IntegrableOn (fun t => dsig t * 1) (Set.Ioi 0) := by simpa using hdsig
  have hcond_par : ∀ ω : ℝ,
      (condDev dsig ((-ω : ℝ) : ℂ)).re = (condDev dsig ω).re ∧
      (condDev dsig ((-ω : ℝ) : ℂ)).im = -(condDev dsig ω).im := by
    intro ω
    have h := (kramers_kronig_conductivity dsig (fun _ => 1) hdsig1).2.2.2.1 ω
    have hfun : (fun t : ℝ => dsig t * (1 : ℝ)) = dsig := by ext t; ring
    rwa [hfun] at h
  have hperm_all := permittivity_vacuum_limit_and_parity eps0 heps0 chi hchi
  have hre_eq : ∀ a : ℝ,
      appCond sigInf dsig eps0 chi a - appCondInf sigInf eps0 a =
        (admDev sigInf dsig eps0 chi a).re := by
    intro a
    unfold appCond appCondInf admDev
    simp
  have him_eq : ∀ a : ℝ,
      a * (appPerm sigInf dsig eps0 chi a - appPermInf sigInf eps0 a) =
        (admDev sigInf dsig eps0 chi a).im := by
    intro a
    unfold appPerm appPermInf admDev
    by_cases ha : a = 0
    · subst ha
      simp only [zero_mul, Complex.sub_im]
      unfold admittance admittanceInf condFreq
      have h0 : (condDev dsig 0).im = 0 := by
        have h := (hcond_par 0).2
        simp only [neg_zero, Complex.ofReal_zero] at h
        linarith
      simp [h0]
    · rw [← sub_div, mul_div_cancel₀ _ ha, Complex.sub_im]
  have hkk := (kramers_kronig_admittance sigInf dsig hdsig eps0 heps0 chi hchi hdecay).2
  have hadm_conj : ∀ ω : ℝ,
      admittance sigInf dsig eps0 chi (-ω) = starRingEnd ℂ (admittance sigInf dsig eps0 chi ω) := by
    intro ω
    unfold admittance condFreq
    have hcond_conj : condDev dsig ((-ω : ℝ) : ℂ) = starRingEnd ℂ (condDev dsig ω) := by
      apply Complex.ext
      · rw [Complex.conj_re]; exact (hcond_par ω).1
      · rw [Complex.conj_im]; exact (hcond_par ω).2
    have hperm_conj : permittivity eps0 chi ((-ω : ℝ) : ℂ) =
        starRingEnd ℂ (permittivity eps0 chi ω) := by
      have h1 : permittivity eps0 chi ((-ω : ℝ) : ℂ) = permDev eps0 chi ((-ω : ℝ) : ℂ) + eps0 := by
        have := hperm_all.1 (-ω); linear_combination this
      have h2 : permittivity eps0 chi ω = permDev eps0 chi ω + eps0 := by
        have := hperm_all.1 ω; linear_combination this
      rw [h1, h2]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.ofReal_re, Complex.conj_re]
        rw [hperm_all.2.2.2.1 ω]
      · simp only [Complex.add_im, Complex.ofReal_im, add_zero, Complex.conj_im]
        rw [hperm_all.2.2.2.2 ω]
    rw [hsigInf ω, hcond_conj, hperm_conj]
    simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ω
    have h := (hkk ω).1
    have hf : (fun a => appCond sigInf dsig eps0 chi a - appCondInf sigInf eps0 a) =
        (fun a => (admDev sigInf dsig eps0 chi a).re) := funext hre_eq
    rw [hf, him_eq ω]
    exact h
  · intro ω
    have h := (hkk ω).2
    have hf : (fun a => a * (appPerm sigInf dsig eps0 chi a - appPermInf sigInf eps0 a)) =
        (fun a => (admDev sigInf dsig eps0 chi a).im) := funext him_eq
    rw [hf, hre_eq ω]
    exact h
  · intro ω
    unfold appCond
    rw [hadm_conj ω, Complex.conj_re]
  · intro ω
    unfold appPerm
    rw [hadm_conj ω, Complex.conj_im, neg_div_neg_eq]
