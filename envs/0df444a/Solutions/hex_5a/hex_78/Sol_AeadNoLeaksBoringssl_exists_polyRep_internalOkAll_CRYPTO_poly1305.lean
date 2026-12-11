-- Prove2me | solution 1 for AeadNoLeaksBoringssl.exists_polyRep_internalOkAll_CRYPTO_poly1305
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-11T01:22:44.69792+00:00
-- url     : https://prove2.me/submissions/4be98db1-8929-42dc-8b21-5bf28f730681

import Theorems.hex_e5.hex_8c.Thm_AeadNoLeaksBoringssl_internalOkAll_CRYPTO_poly1305_init_bsslPolyRep
import Theorems.hex_41.hex_f7.Thm_AeadNoLeaksBoringssl_internalOkAll_CRYPTO_poly1305_update_bsslPolyRep
import Theorems.hex_31.hex_84.Thm_AeadNoLeaksBoringssl_internalOkAll_CRYPTO_poly1305_finish_bsslPolyRep

open AeadNoLeaksBoringssl
open ChachaPolyBoringsslV2 (PolyRep polyInitSpec polyUpdateSpec polyFinishSpec bsslPolyRep)

theorem solution :
    ∃ Rep : PolyRep,
      internalOkAll "CRYPTO_poly1305_init" (fun _ _ => (polyInitSpec 0 Rep).keepsTrace) ∧
      internalOkAll "CRYPTO_poly1305_update"
        (fun _ _ => (polyUpdateSpec (fr "CRYPTO_poly1305_update") Rep).keepsTrace) ∧
      internalOkAll "CRYPTO_poly1305_finish"
        (fun _ _ => (polyFinishSpec (fr "CRYPTO_poly1305_finish") Rep).keepsTrace) :=
  ⟨bsslPolyRep, internalOkAll_CRYPTO_poly1305_init_bsslPolyRep,
    internalOkAll_CRYPTO_poly1305_update_bsslPolyRep, internalOkAll_CRYPTO_poly1305_finish_bsslPolyRep⟩
