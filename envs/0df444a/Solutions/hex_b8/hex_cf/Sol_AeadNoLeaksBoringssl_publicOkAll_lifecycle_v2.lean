-- Prove2me | solution 1 for AeadNoLeaksBoringssl.publicOkAll_lifecycle_v2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-09T21:17:30.506578+00:00
-- url     : https://prove2.me/submissions/31c817db-d4ea-4cb9-84d5-c3e0aa3274a4

import Definitions.hex_01.hex_0c.Def_AeadNoLeaksBoringssl_SpecV2
import Theorems.hex_9c.hex_eb.Thm_AeadNoLeaksBoringssl_publicOkAllV2_lifecycle_rest
import Theorems.hex_8f.hex_8c.Thm_AeadNoLeaksBoringssl_publicOkAllV2_ctx_new

open AeadNoLeaksBoringssl

theorem solution :
    ∀ k : ChachaPolyBoringsslV2.Kind,
      publicOkAllV2 "EVP_AEAD_CTX_zero" (ctxZeroSpec (fr "EVP_AEAD_CTX_zero")) ∧
      publicOkAllV2 "EVP_AEAD_CTX_init" (ctxInitSpec (fr "EVP_AEAD_CTX_init") repC k) ∧
      publicOkAllV2 "EVP_AEAD_CTX_init_with_direction" (ctxInitSpec (fr "EVP_AEAD_CTX_init_with_direction") repC k) ∧
      publicOkAllV2 "EVP_AEAD_CTX_cleanup" (ctxCleanupSpec (fr "EVP_AEAD_CTX_cleanup")) ∧
      publicOkAllV2 "EVP_AEAD_CTX_new" (ctxNewSpec (fr "EVP_AEAD_CTX_new") repC k) ∧
      publicOkAllV2 "EVP_AEAD_CTX_free" (ctxFreeSpec (fr "EVP_AEAD_CTX_free") repC) := by
  intro k
  obtain ⟨hz, hi, hiw, hc, hf⟩ := AeadNoLeaksBoringssl.publicOkAllV2_lifecycle_rest k
  exact ⟨hz, hi, hiw, hc, AeadNoLeaksBoringssl.publicOkAllV2_ctx_new k, hf⟩
