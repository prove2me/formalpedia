-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.AdT.atNL_sumE
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T23:47:48.164869+00:00
-- url     : https://prove2.me/submissions/fa4152f1-9440-4e01-a2a3-dcda3b61637e

import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv

set_option autoImplicit false

open Formalism.L2.Col GlobalTheory.TopStep

theorem solution {E : Type} [Field E] {N : ℕ} (hN : N = (N - 1) + 1)
    (g : Sp E (N - 1) ≃ₗ[E] Sp E (N - 1)) :
    atNL E N (N - 1) ∘ₗ (sumE hN g 1).toLinearMap = atNL E N (N - 1) := by
  apply LinearMap.ext
  intro x
  have hlast : N - 1 < N := by omega
  simp only [LinearMap.comp_apply, atNL, dif_pos hlast, LinearMap.proj_apply, LinearEquiv.coe_coe]
  change sumE hN g 1 x (Br.iL hN) = x (Br.iL hN)
  simpa only [Units.val_one, one_mul] using sumE_last hN g 1 x
