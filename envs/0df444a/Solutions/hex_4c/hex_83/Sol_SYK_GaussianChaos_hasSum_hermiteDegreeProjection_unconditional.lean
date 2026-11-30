-- Prove2me | solution 1 for SYK.GaussianChaos.hasSum_hermiteDegreeProjection_unconditional
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:14:00.855146+00:00
-- url     : https://prove2.me/submissions/68aa743f-66ad-4e6d-9a61-ccc1b2a4773c

module
public import Definitions.hex_ef.hex_34.Def_SYK_Probability_GaussianChaos_HermiteDensity
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Definitions.hex_b3.hex_2f.Def_SYK_Probability_GaussianMomentDetermination
public import Definitions.hex_1e.hex_cf.Def_SYK_Probability_GaussianChaos_PolynomialDensity
public import Theorems.hex_ce.hex_58.Thm_SYK_GaussianChaos_hermiteOrthonormal_dense
public import Theorems.hex_c1.hex_a1.Thm_SYK_GaussianChaos_hasSum_hermiteDegreeProjection


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace
open SYK.Probability
open SYK SYK.GaussianChaos
namespace SYK.GaussianChaos
theorem _root_.solution {ι : Type*} [Fintype ι]
    (f : Lp ℝ 2 (gaussianCouplings ι)) :
    HasSum (fun r : ℕ => hermiteDegreeProjection r f) f :=
  hasSum_hermiteDegreeProjection hermiteOrthonormal_dense f
end SYK.GaussianChaos
