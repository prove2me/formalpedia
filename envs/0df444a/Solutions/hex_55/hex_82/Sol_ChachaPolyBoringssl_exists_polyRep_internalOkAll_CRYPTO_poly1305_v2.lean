-- Prove2me | solution 1 for ChachaPolyBoringssl.exists_polyRep_internalOkAll_CRYPTO_poly1305_v2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T16:28:14.30363+00:00
-- url     : https://prove2.me/submissions/0a3b2ce2-8d5e-4ab9-b7d7-a52e64845497

import Theorems.hex_05.hex_fb.Thm_ChachaPolyBoringssl_internalOkAll_CRYPTO_poly1305_init_bsslPolyRep_v2
import Theorems.hex_0a.hex_06.Thm_ChachaPolyBoringssl_internalOkAll_CRYPTO_poly1305_update_bsslPolyRep_v2
import Theorems.hex_65.hex_42.Thm_ChachaPolyBoringssl_internalOkAll_CRYPTO_poly1305_finish_bsslPolyRep_v2

open ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem solution :
    ∃ Rep : PolyRep,
      internalOkAll "CRYPTO_poly1305_init" (fun _ _ => polyInitSpec 0 Rep) ∧
      internalOkAll "CRYPTO_poly1305_update" (fun _ _ => polyUpdateSpec (fr "CRYPTO_poly1305_update") Rep) ∧
      internalOkAll "CRYPTO_poly1305_finish" (fun _ _ => polyFinishSpec (fr "CRYPTO_poly1305_finish") Rep) :=
  ⟨bsslPolyRep, internalOkAll_CRYPTO_poly1305_init_bsslPolyRep_v2,
    internalOkAll_CRYPTO_poly1305_update_bsslPolyRep_v2, internalOkAll_CRYPTO_poly1305_finish_bsslPolyRep_v2⟩
