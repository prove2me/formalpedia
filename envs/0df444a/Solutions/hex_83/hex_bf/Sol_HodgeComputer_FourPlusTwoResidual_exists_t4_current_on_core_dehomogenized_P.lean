-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.exists_t4_current_on_core_dehomogenized_P
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T10:34:28.66557+00:00
-- url     : https://prove2.me/submissions/eb52fb70-5182-4b70-9c59-a008227289cb
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_a0.hex_3a.Thm_HodgeComputer_FourPlusTwoResidual_ratio_chart_t4_witness_of_source_and_normalizations
import Theorems.hex_00.hex_60.Thm_HodgeComputer_FourPlusTwoResidual_exists_ratio_chart_source_t4_for_core_P
import Theorems.hex_8a.hex_f4.Thm_HodgeComputer_FourPlusTwoResidual_exists_ratio_chart_normalizations_in_delta_frame
import Definitions.hex_04.hex_09.Def_HodgeComputerFourPlusTwoWormholeBridge
import Definitions.hex_76.hex_da.Def_HodgeComputerFourPlusTwoRatioChartFrame
import Mathlib.RingTheory.Localization.FractionRing

set_option autoImplicit false
noncomputable section

open HodgeComputer.FourPlusTwoResidual
open MvPolynomial

theorem solution
    {K : Type} [Field K] [CharZero K]
    [Algebra (MvPolynomial (Fin 4) ℂ) K]
    [IsFractionRing (MvPolynomial (Fin 4) ℂ) K]
    (δ : Fin 4 → Derivation ℤ K K)
    (Dr Ds Dt : Derivation ℤ K K)
    (a s t P : K)
    (ha : a ≠ 0) (ht : t ≠ 0)
    (hP : a ^ 6 * P = algebraMap (MvPolynomial (Fin 4) ℂ) K core)
    (hSrc : a ^ 6 * t ^ 3 = algebraMap (MvPolynomial (Fin 4) ℂ) K coreSource)
    (hFrame : RatioChartDeltaFrame δ Dr Ds Dt a s t) :
    ∃ (qr qs qt : K), RatioChartT4Witness Dr Ds Dt a s t P qr qs qt := by
  obtain ⟨hDa, hDsa, hDta, hDt, hDst, hDtt, hDss⟩ :=
    exists_ratio_chart_normalizations_in_delta_frame δ Dr Ds Dt a s t P ha ht hP hSrc hFrame
  obtain ⟨qr, qs, qt, hSrcT4⟩ :=
    exists_ratio_chart_source_t4_for_core_P δ Dr Ds Dt a s t P ha ht hP hSrc hFrame
      hDa hDsa hDta hDt hDst hDtt hDss
  exact ⟨qr, qs, qt,
    ratio_chart_t4_witness_of_source_and_normalizations
      Dr Ds Dt a s t P qr qs qt ha ht hDa hDsa hDta hDt hDst hDtt hDss hSrcT4⟩
