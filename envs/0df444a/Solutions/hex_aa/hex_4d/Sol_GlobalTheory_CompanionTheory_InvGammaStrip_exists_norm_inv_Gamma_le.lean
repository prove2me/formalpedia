-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.InvGammaStrip.exists_norm_inv_Gamma_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:58:58.897609+00:00
-- url     : https://prove2.me/submissions/b3550627-6e73-41a1-a329-1384f4fe0d31

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_LGrowthGamma
import Definitions.hex_f1.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DigammaBoundVerticalStrip
import Definitions.hex_c2.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormInvGammaLeReflect
import Theorems.hex_6a.hex_ac.Thm_GlobalTheory_CompanionTheory_InvGammaStrip_exists_bound_far

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Set
open scoped Real
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InvGammaStrip
namespace GlobalTheory.CompanionTheory.InvGammaStrip
theorem _root_.solution (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      ‖(Complex.Gamma z)⁻¹‖ ≤ C * Real.exp (π * |z.im|) := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_far a b
  have hcomp : IsCompact (Icc a b ×ℂ Icc (-1 : ℝ) 1) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨D, hD⟩ := hcomp.exists_bound_of_continuousOn
    Complex.differentiable_one_div_Gamma.continuous.continuousOn
  refine ⟨max K |D|, le_max_of_le_left hK0, fun z h1 h2 => ?_⟩
  have hexp : 1 ≤ Real.exp (π * |z.im|) := Real.one_le_exp (by positivity)
  by_cases hz : 1 ≤ |z.im|
  · exact (hK z h1 h2 hz).trans (by gcongr; exact le_max_left _ _)
  · push_neg at hz
    have hmem : z ∈ Icc a b ×ℂ Icc (-1 : ℝ) 1 :=
      Complex.mem_reProdIm.2 ⟨⟨h1, h2⟩, (abs_le.1 hz.le)⟩
    have h := hD z hmem
    calc ‖(Complex.Gamma z)⁻¹‖ ≤ |D| := h.trans (le_abs_self _)
      _ ≤ max K |D| := le_max_right _ _
      _ ≤ max K |D| * Real.exp (π * |z.im|) :=
        le_mul_of_one_le_right (le_max_of_le_left hK0) hexp
end GlobalTheory.CompanionTheory.InvGammaStrip
