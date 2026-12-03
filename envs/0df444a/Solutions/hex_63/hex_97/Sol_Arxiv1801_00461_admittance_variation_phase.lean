-- Prove2me | solution 1 for Arxiv1801_00461.admittance_variation_phase
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-02T22:05:54.77852+00:00
-- url     : https://prove2.me/submissions/ca8d361a-22cc-41f5-af25-61b907a17712

import Mathlib
import Definitions.hex_02.hex_70.Def_Arxiv1801_00461_Basic
import Theorems.hex_cf.hex_16.Thm_Arxiv1801_00461_kramers_kronig_admittance

open MeasureTheory Filter Topology Arxiv1801_00461

theorem solution (sigInf : ℝ → ℂ) (dsig : ℝ → ℝ) (hdsig : IntegrableOn dsig (Set.Ioi 0))
    (eps0 : ℝ) (heps0 : 0 < eps0) (chi : ℝ → ℝ) (hchi : IntegrableOn chi (Set.Ioi 0))
    (hdecay : Tendsto (fun a : ℝ => (a : ℂ) * permDev eps0 chi a) (cocompact ℝ) (𝓝 0)) :
    (∀ ω : ℝ, admDev sigInf dsig eps0 chi ω =
        ((admDev sigInf dsig eps0 chi ω).re : ℂ) + Complex.I * hilbert (fun a => (admDev sigInf dsig eps0 chi a).re) ω) ∧
    (∀ ω : ℝ, (admDev sigInf dsig eps0 chi ω).re ≠ 0 →
      Real.tan (Complex.arg (admDev sigInf dsig eps0 chi ω)) =
        hilbert (fun a => (admDev sigInf dsig eps0 chi a).re) ω / (admDev sigInf dsig eps0 chi ω).re) := by
  have hhilb : ∀ ω : ℝ,
      hilbert (fun a => (admDev sigInf dsig eps0 chi a).re) ω =
        (admDev sigInf dsig eps0 chi ω).im := fun ω =>
    ((kramers_kronig_admittance sigInf dsig hdsig eps0 heps0 chi hchi hdecay).2 ω).1.2.limUnder_eq
  constructor
  · intro ω
    rw [hhilb ω]
    apply Complex.ext <;> simp
  · intro ω _
    rw [hhilb ω, Complex.tan_arg]
