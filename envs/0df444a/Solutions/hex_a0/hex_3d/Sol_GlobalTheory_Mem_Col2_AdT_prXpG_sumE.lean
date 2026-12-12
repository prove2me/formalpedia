-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.AdT.prXpG_sumE
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T23:58:41.944402+00:00
-- url     : https://prove2.me/submissions/c171dd5e-cbc5-4b69-ba96-564a725caac4

import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_50.hex_f4.Def_Formalism_LocalToGlobal_Columns_ChainInstY

set_option autoImplicit false

open Formalism.L2.Col GlobalTheory.TopStep

variable {E : Type} [Field E] {N : ℕ}

theorem solution (hN : N = (N - 1) + 1) (g : Sp E (N - 1) ≃ₗ[E] Sp E (N - 1)) :
    prXpG E N ∘ₗ (sumE hN g 1).toLinearMap =
      (g.toLinearMap : Sp E ((N - 1) + 0) →ₗ[E] Sp E ((N - 1) + 0)) ∘ₗ prXpG E N := by
  apply LinearMap.ext
  intro x
  change prH E hN (sumE hN g 1 x) = g (prH E hN x)
  exact prH_sumE hN g 1 x
