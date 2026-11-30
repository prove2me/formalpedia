-- Prove2me | solution 1 for SYK.GaussianChaos.coordDeriv_eq_fderiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:57:19.474274+00:00
-- url     : https://prove2.me/submissions/5bdd91f4-ede0-4806-9a32-cbdc1d6296a6

module
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK SYK.GaussianChaos
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace SYK.GaussianChaos
theorem _root_.solution (i : ι)
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (g : ι → ℝ) :
    coordDeriv i f g = (fderiv ℝ f g) (Pi.single i 1) := by
  have hupdate : HasDerivAt (fun x => Function.update g i x) (Pi.single i 1) (g i) :=
    hasDerivAt_update g i (g i)
  have h := (hf.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
    (g i) hupdate
  simpa [coordDeriv, Function.comp_def] using h.deriv
end SYK.GaussianChaos
