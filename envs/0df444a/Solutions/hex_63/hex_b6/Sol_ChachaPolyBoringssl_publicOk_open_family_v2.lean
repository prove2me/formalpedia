-- Prove2me | solution 1 for ChachaPolyBoringssl.publicOk_open_family_v2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T16:54:28.758247+00:00
-- url     : https://prove2.me/submissions/b1a8207d-f08d-4107-b5a4-787f6c6f8031

import Definitions.hex_2e.hex_e4.Def_ChachaPolyBoringssl_AeadSpecV2
import Theorems.hex_e8.hex_8d.Thm_ChachaPolyBoringssl_publicOk_open_family_openv_v2
import Theorems.hex_b4.hex_27.Thm_ChachaPolyBoringssl_publicOk_open_family_detached_open_gather_v2

open ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem solution :
    ∀ k : Kind,
      publicOk "EVP_AEAD_CTX_openv_detached" (ctxOpenvDetachedSpec (fr "EVP_AEAD_CTX_openv_detached") repC k) ∧
      publicOk "EVP_AEAD_CTX_openv" (ctxOpenvSpec (fr "EVP_AEAD_CTX_openv") repC k) ∧
      publicOk "EVP_AEAD_CTX_open" (ctxOpenSpec (fr "EVP_AEAD_CTX_open") repC k) ∧
      publicOk "EVP_AEAD_CTX_open_gather" (ctxOpenGatherSpec (fr "EVP_AEAD_CTX_open_gather") repC k) := by
  intro k
  obtain ⟨h1, h3, h4⟩ := publicOk_open_family_detached_open_gather_v2 k
  exact ⟨h1, publicOk_open_family_openv_v2 k, h3, h4⟩
