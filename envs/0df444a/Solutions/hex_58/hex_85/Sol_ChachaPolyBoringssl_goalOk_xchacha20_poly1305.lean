-- Prove2me | solution 1 for ChachaPolyBoringssl.goalOk_xchacha20_poly1305
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T08:53:03.489265+00:00
-- url     : https://prove2.me/submissions/ace4c99f-d660-40d6-ba76-108d6d774dec
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_b8.hex_f4.Thm_ChachaPolyBoringssl_nonVacuous
import Theorems.hex_fa.hex_9f.Thm_ChachaPolyBoringssl_publicOkAll_ERR_get_error_clear_error_initOk
import Theorems.hex_6d.hex_f2.Thm_ChachaPolyBoringssl_publicOkAll_queries
import Theorems.hex_9e.hex_b4.Thm_ChachaPolyBoringssl_publicOkAll_lifecycle
import Theorems.hex_9d.hex_b7.Thm_ChachaPolyBoringssl_publicOk_seal_family
import Theorems.hex_e8.hex_01.Thm_ChachaPolyBoringssl_publicOk_open_family

open ChachaPolyBoringssl in
theorem solution : GoalOk .xchacha := by
  have herr := ChachaPolyBoringssl.publicOkAll_ERR_get_error_clear_error_initOk
  have hq := ChachaPolyBoringssl.publicOkAll_queries .xchacha
  have hl := ChachaPolyBoringssl.publicOkAll_lifecycle .xchacha
  have hs := ChachaPolyBoringssl.publicOk_seal_family .xchacha
  have ho := ChachaPolyBoringssl.publicOk_open_family .xchacha
  obtain ⟨hget, hklen, hnlen, hovh, htag, haead, hiv, htl⟩ := hq
  obtain ⟨hzero, hinit, hinitd, hclean, hnew, hfree⟩ := hl
  obtain ⟨hsealv, hscat, hseal⟩ := hs
  obtain ⟨hopdet, hopv, hopen, hgather⟩ := ho
  exact ⟨ChachaPolyBoringssl.nonVacuous, repC, herr.1,
    hget, hklen, hnlen, hovh, htag, hzero, hnew, hfree, hinit, hinitd, hclean,
    hseal, hopen, hscat, hgather, hsealv, hopv, hopdet, haead, hiv, htl, herr.2.1, herr.2.2⟩
