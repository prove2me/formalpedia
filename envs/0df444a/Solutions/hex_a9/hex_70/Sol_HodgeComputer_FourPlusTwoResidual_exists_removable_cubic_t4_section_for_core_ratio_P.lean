-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.exists_removable_cubic_t4_section_for_core_ratio_P
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T11:12:09.888152+00:00
-- url     : https://prove2.me/submissions/823994f9-df19-441c-9e7e-35de0aeb321a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_ee.hex_b7.Thm_HodgeComputer_FourPlusTwoResidual_exists_flat_moment_section_adapted_to_core_ratio_P
import Definitions.hex_04.hex_09.Def_HodgeComputerFourPlusTwoWormholeBridge
import Definitions.hex_76.hex_da.Def_HodgeComputerFourPlusTwoRatioChartFrame
import Mathlib.RingTheory.Localization.FractionRing

set_option autoImplicit false
noncomputable section

open HodgeComputer.FourPlusTwoResidual
open MvPolynomial

/-- Ignore `hSrc`; flat-moment section for core-$P$ supplies the $t^4$ current. -/
theorem solution
    {K : Type} [Field K] [CharZero K]
    [Algebra (MvPolynomial (Fin 4) ℂ) K]
    [IsFractionRing (MvPolynomial (Fin 4) ℂ) K]
    (δ : Fin 4 → Derivation ℤ K K)
    (Dr Ds Dt : Derivation ℤ K K)
    (a s t P : K)
    (ha : a ≠ 0) (ht : t ≠ 0)
    (hP : a ^ 6 * P = algebraMap (MvPolynomial (Fin 4) ℂ) K core)
    (_hSrc : a ^ 6 * t ^ 3 = algebraMap (MvPolynomial (Fin 4) ℂ) K coreSource)
    (hFrame : RatioChartDeltaFrame δ Dr Ds Dt a s t)
    (hDa : Dr a = 0) (hDsa : Ds a = 0) (hDta : Dt a = 0)
    (hDt : Dr t = 0) (hDst : Ds t = 0) (hDtt : Dt t = 1)
    (hDss : Ds s = 1) :
    ∃ (qr qs qt : K),
      -(P * (Dr qr + Ds qs + Dt qt) -
          (2 / 3 : K) * (qr * Dr P + qs * Ds P + qt * Dt P)) = t ^ 4 :=
  exists_flat_moment_section_adapted_to_core_ratio_P δ Dr Ds Dt a s t P
    ha ht hP hFrame hDa hDsa hDta hDt hDst hDtt hDss
