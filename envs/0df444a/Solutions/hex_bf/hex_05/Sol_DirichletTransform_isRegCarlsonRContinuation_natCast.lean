-- Prove2me | solution 1 for DirichletTransform.isRegCarlsonRContinuation_natCast
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:16:43.78695+00:00
-- url     : https://prove2.me/submissions/04ce62f9-0e24-48b0-889f-1a6734d71af1

module
public import Definitions.hex_9b.hex_60.Def_Carlson_R_Integral
public import Definitions.hex_48.hex_ae.Def_Carlson_R_Continuation
public import Theorems.hex_fa.hex_41.Thm_DirichletTransform_analyticOnNhd_regCarlsonR
public import Theorems.hex_e4.hex_e8.Thm_DirichletTransform_regCarlsonRIntegral_natCast


set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (n : ℕ) (z : ι → ℂ) :
    IsRegCarlsonRContinuation (n : ℂ) z (regCarlsonR n z) := by
  refine ⟨analyticOnNhd_regCarlsonR n z, ?_⟩
  intro b hb
  exact (regCarlsonRIntegral_natCast n z hb).symm
end DirichletTransform
