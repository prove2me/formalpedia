-- Prove2me | solution 1 for AesGcmDebian.publicOk_ossl_prov_aes_hw_gcm_and_exists_provOk_v3
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-29T13:21:31.85913+00:00
-- url     : https://prove2.me/submissions/e4ef84d0-7f0d-43da-bf72-de7b8a1d8c78

import Definitions.hex_da.hex_f0.Def_AesGcmDebian_InputNoWrap
import Theorems.hex_d0.hex_f1.Thm_AesGcmDebian_publicOk_aes_v8_set_encrypt_key
import Theorems.hex_2d.hex_71.Thm_AesGcmDebian_exists_gcmOk
import Theorems.hex_ee.hex_ae.Thm_AesGcmDebian_internalOk_generic_aes_gcm_cipher_update_of_gcmOk_v2
import Theorems.hex_88.hex_51.Thm_AesGcmDebian_publicOk_ossl_prov_aes_hw_gcm
import Theorems.hex_72.hex_1d.Thm_AesGcmDebian_publicOk_ossl_gcm_setiv_of_gcm128_setiv
import Theorems.hex_3b.hex_8e.Thm_AesGcmDebian_publicOk_ossl_gcm_aad_update_of_gcm128_aad
import Theorems.hex_f7.hex_68.Thm_AesGcmDebian_publicOk_ossl_gcm_cipher_final_of_gcm128_finish_tag
import Theorems.hex_52.hex_5b.Thm_AesGcmDebian_publicOk_ossl_gcm_one_shot_noWrap_of_aad_update_cipher_update_final
import Theorems.hex_bf.hex_1e.Thm_AesGcmDebian_internalOk_armv8_aes_gcm_initkey_nonNull_of_set_encrypt_key_gcm128_init

open AesGcmDebian Arm64 Arm64.Obj in
theorem solution :
    publicOk "ossl_prov_aes_hw_gcm" hwGcmSpec ∧ ∃ PRep : ProvRep, ProvOkNoWrap PRep := by
  obtain ⟨Rep, hGcm⟩ := AesGcmDebian.exists_gcmOk
  have hupd := AesGcmDebian.internalOk_generic_aes_gcm_cipher_update_of_gcmOk_v2 Rep hGcm
  obtain ⟨_, _, hinit, hsetiv, haad, _, _, _, _, hfin, htag, _⟩ := hGcm
  have hA := AesGcmDebian.publicOk_ossl_gcm_aad_update_of_gcm128_aad Rep haad
  have hF := AesGcmDebian.publicOk_ossl_gcm_cipher_final_of_gcm128_finish_tag Rep hfin htag
  exact ⟨AesGcmDebian.publicOk_ossl_prov_aes_hw_gcm, provRepOf Rep,
    AesGcmDebian.internalOk_armv8_aes_gcm_initkey_nonNull_of_set_encrypt_key_gcm128_init Rep
      AesGcmDebian.publicOk_aes_v8_set_encrypt_key.1 hinit,
    AesGcmDebian.publicOk_ossl_gcm_setiv_of_gcm128_setiv Rep hsetiv, hA, hupd, hF,
    AesGcmDebian.publicOk_ossl_gcm_one_shot_noWrap_of_aad_update_cipher_update_final Rep hA hupd hF⟩
