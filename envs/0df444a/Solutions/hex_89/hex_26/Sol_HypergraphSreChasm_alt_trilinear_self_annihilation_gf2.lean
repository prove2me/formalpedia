-- Prove2me | solution 1 for HypergraphSreChasm.alt_trilinear_self_annihilation_gf2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:48:17.422733+00:00
-- url     : https://prove2.me/submissions/b6e88505-8974-4bf7-97ce-4d25d44bfece

import Definitions.hex_6b.hex_cd.Def_HypergraphSreChasm_8HBTXD
import Theorems.hex_49.hex_97.Thm_HypergraphSreChasm_alt_bilinear_self_annihilation_gf2

open HypergraphSreChasm

theorem solution
    {n : Nat} (T : Fin n → Fin n → Fin n → Bool)
    (hdiag : ∀ v u, T v u v = false)
    (hsym : ∀ w u v, T w u v = T v u w)
    (a : Fin n → Bool) (u : Fin n) :
    xorSum (fun v => xorSum (fun w => a v && a w && T w u v)) = false :=
  alt_bilinear_self_annihilation_gf2 (fun v w => T w u v) (fun v => hdiag v u)
    (fun v w => hsym w u v) a
