-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TateR.tate_integral_eq_plane_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:12:39.418478+00:00
-- url     : https://prove2.me/submissions/d9ef5a4e-6e56-4a0c-a479-9e4ad6d82690

import Mathlib
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_3d.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanTateIntegralStatement
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_86.hex_26.Def_GroundTheory_GlobalFields_TateThesis_Gaussian
import Definitions.hex_de.hex_84.Def_GroundTheory_GlobalFields_TateThesis_GaussianSchwartz
import Definitions.hex_0d.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealTateLocalFactor
import Theorems.hex_bc.hex_3a.Thm_GlobalTheory_CompanionTheory_TateR_integral_mulR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex Ad3 Ad3.LR Ad3.LR.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TateR
namespace GlobalTheory.CompanionTheory.TateR
theorem _root_.solution (F : ℝ → ℂ) (e : Bool) (s : ℂ) : z1 F e s =
    ∫ x : ℝ, ((|x|⁻¹ : ℝ) : ℂ) * (F x * ((if e = true ∧ x < 0 then (-1 : ℂ) else 1) * ((|x| : ℝ) : ℂ) ^ s)) :=
  integral_mulR (fun x : ℝ => F x * ((if e = true ∧ x < 0 then (-1 : ℂ) else 1) * ((|x| : ℝ) : ℂ) ^ s))
end GlobalTheory.CompanionTheory.TateR
