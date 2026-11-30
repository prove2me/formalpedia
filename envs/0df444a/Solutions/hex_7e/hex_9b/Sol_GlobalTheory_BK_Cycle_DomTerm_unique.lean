-- Prove2me | solution 1 for GlobalTheory.BK.Cycle.DomTerm.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:54:52.841803+00:00
-- url     : https://prove2.me/submissions/79b15a7b-f664-47e9-b52c-2fb39ff63320

import Mathlib
import Definitions.hex_32.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormPowLeNormFactorial
import Definitions.hex_6b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormConstantCoeffEqOneOfEisensteinFrobeniusCycle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.Cycle
open PowerSeries GlobalTheory.BK
variable {K : Type} [NormedField K] [IsUltrametricDist K]
omit [IsUltrametricDist K]
namespace GlobalTheory.BK.Cycle
namespace DomTerm
theorem _root_.solution {ρ : ℝ} {f : K⟦X⟧} {i j : ℕ} {c d : ℝ} (h : DomTerm ρ f i c)
    (h' : DomTerm ρ f j d) : i = j ∧ c = d := by
  obtain ⟨hc, hi, hle, hlt⟩ := h
  obtain ⟨hd, hj, hle', hlt'⟩ := h'
  have hcd : c = d := le_antisymm (by rw [← hi]; exact hle' i) (by rw [← hj]; exact hle j)
  refine ⟨?_, hcd⟩
  rcases lt_trichotomy i j with hij | hij | hij
  · have hx := hlt' i hij
    rw [hi, hcd] at hx
    exact absurd hx (lt_irrefl d)
  · exact hij
  · have hx := hlt j hij
    rw [hj, ← hcd] at hx
    exact absurd hx (lt_irrefl c)
end DomTerm
end GlobalTheory.BK.Cycle
