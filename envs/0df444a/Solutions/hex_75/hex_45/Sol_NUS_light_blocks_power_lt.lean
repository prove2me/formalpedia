-- Prove2me | solution 1 for NUS.light_blocks_power_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:13:03.574495+00:00
-- url     : https://prove2.me/submissions/d8e9d21b-ae12-4fa1-bfd5-65716b19605e

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply



set_option autoImplicit false
open NUS
open MinimalNUS
namespace NUS
theorem _root_.solution {n p : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] (B : LiveBlocks n V) (hp : 64 ≤ p)
    (hlight : ∀ v, (B.block v).card < Nat.log 2 p / 3) :
    ∀ e : OrderedDistinct V,
      2 ^ ((B.block e.1.1).card + (B.block e.1.2).card - 2) < p := by
  intro e
  let ell := Nat.log 2 p
  have hell : 6 ≤ ell := by
    have hmono := Nat.log_mono_right (b := 2) hp
    norm_num at hmono ⊢
    exact hmono
  have hexp : (B.block e.1.1).card + (B.block e.1.2).card - 2 < ell := by
    have h1 := hlight e.1.1
    have h2 := hlight e.1.2
    dsimp [ell] at h1 h2 ⊢
    omega
  have hpow : 2 ^ ((B.block e.1.1).card + (B.block e.1.2).card - 2) <
      2 ^ ell := Nat.pow_lt_pow_right (by norm_num) hexp
  exact hpow.trans_le (Nat.pow_log_le_self 2 (by omega))
end NUS
