-- Prove2me | solution 1 for AesGcmDebianCt.ctPublicCallOk_CRYPTO_gcm128_api
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T01:20:59.385237+00:00
-- url     : https://prove2.me/submissions/2c1aa85e-3bf5-42bf-b080-66416d7ea67f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_14.hex_30.Thm_AesGcmDebianCt_ctPublicCallOk_CRYPTO_gcm128_init
import Theorems.hex_17.hex_a9.Thm_AesGcmDebianCt_ctPublicCallOk_CRYPTO_gcm128_setiv
import Theorems.hex_d1.hex_1e.Thm_AesGcmDebianCt_ctPublicCallOk_CRYPTO_gcm128_aad
import Theorems.hex_f7.hex_ac.Thm_AesGcmDebianCt_ctPublicCallOk_CRYPTO_gcm128_encrypt
import Theorems.hex_a7.hex_93.Thm_AesGcmDebianCt_ctPublicCallOk_CRYPTO_gcm128_decrypt
import Theorems.hex_09.hex_cd.Thm_AesGcmDebianCt_ctPublicCallOk_CRYPTO_gcm128_encrypt_ctr32
import Theorems.hex_59.hex_98.Thm_AesGcmDebianCt_ctPublicCallOk_CRYPTO_gcm128_decrypt_ctr32
import Theorems.hex_a4.hex_ec.Thm_AesGcmDebianCt_ctPublicCallOk_CRYPTO_gcm128_finish
import Theorems.hex_f2.hex_36.Thm_AesGcmDebianCt_ctPublicCallOk_CRYPTO_gcm128_tag

open AesGcmDebianCt in
theorem solution :
    ctPublicCallOk "CRYPTO_gcm128_init" 3 gcmInitPre gcmInitPub gcmInitPost ∧
    ctPublicCallOk "CRYPTO_gcm128_setiv" 3 (gcmBytesPre 80) gcmBytesPub (gcmBytesPost 80) ∧
    ctPublicCallOk "CRYPTO_gcm128_aad" 3 (gcmBytesPre 64) gcmBytesPub gcmAadPost ∧
    ctPublicCallOk "CRYPTO_gcm128_encrypt" 4 (gcmCryptPre false 176) gcmCryptPub
      (gcmCryptPost 176) ∧
    ctPublicCallOk "CRYPTO_gcm128_decrypt" 4 (gcmCryptPre false 144) gcmCryptPub
      (gcmCryptPost 144) ∧
    ctPublicCallOk "CRYPTO_gcm128_encrypt_ctr32" 5 (gcmCryptPre true 304) gcmCryptPub
      (gcmCryptPost 304) ∧
    ctPublicCallOk "CRYPTO_gcm128_decrypt_ctr32" 5 (gcmCryptPre true 304) gcmCryptPub
      (gcmCryptPost 304) ∧
    ctPublicCallOk "CRYPTO_gcm128_finish" 3 gcmFinishPre gcmBytesPub gcmFinishPost ∧
    ctPublicCallOk "CRYPTO_gcm128_tag" 3 gcmTagPre gcmTagPub gcmTagPost :=
  ⟨AesGcmDebianCt.ctPublicCallOk_CRYPTO_gcm128_init, AesGcmDebianCt.ctPublicCallOk_CRYPTO_gcm128_setiv, AesGcmDebianCt.ctPublicCallOk_CRYPTO_gcm128_aad, AesGcmDebianCt.ctPublicCallOk_CRYPTO_gcm128_encrypt, AesGcmDebianCt.ctPublicCallOk_CRYPTO_gcm128_decrypt, AesGcmDebianCt.ctPublicCallOk_CRYPTO_gcm128_encrypt_ctr32, AesGcmDebianCt.ctPublicCallOk_CRYPTO_gcm128_decrypt_ctr32, AesGcmDebianCt.ctPublicCallOk_CRYPTO_gcm128_finish, AesGcmDebianCt.ctPublicCallOk_CRYPTO_gcm128_tag⟩
