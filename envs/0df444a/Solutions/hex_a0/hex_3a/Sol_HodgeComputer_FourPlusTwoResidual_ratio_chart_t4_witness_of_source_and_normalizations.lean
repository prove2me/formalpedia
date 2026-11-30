-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.ratio_chart_t4_witness_of_source_and_normalizations
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T09:51:46.900555+00:00
-- url     : https://prove2.me/submissions/10d66e73-4e4f-4bc0-8097-c9bd5842bcae

import Definitions.hex_04.hex_09.Def_HodgeComputerFourPlusTwoWormholeBridge

set_option autoImplicit false
noncomputable section

open HodgeComputer.FourPlusTwoResidual

theorem solution
    {K : Type} [Field K] [CharZero K]
    (Dr Ds Dt : Derivation ℤ K K) (a s t P qr qs qt : K)
    (ha : a ≠ 0) (ht : t ≠ 0)
    (hDa : Dr a = 0) (hDsa : Ds a = 0) (hDta : Dt a = 0)
    (hDt : Dr t = 0) (hDst : Ds t = 0) (hDtt : Dt t = 1)
    (hDss : Ds s = 1)
    (hSrc : RatioChartSourceT4 Dr Ds Dt P qr qs qt t) :
    RatioChartT4Witness Dr Ds Dt a s t P qr qs qt :=
  ⟨ha, ht, hDa, hDsa, hDta, hDt, hDst, hDtt, hDss, hSrc⟩
