-- Prove2me | solution 1 for Nikodym.LowerBound.card_compl_pow_mul_card_le_of_interface
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:18:01.393586+00:00
-- url     : https://prove2.me/submissions/15d6efe3-119b-4451-ac9f-9352bf079329

import Definitions.hex_71.hex_96.Def_Nikodym_Definition
import Definitions.hex_68.hex_fb.Def_Nikodym_LowerBound_CarrierBound
import Definitions.hex_98.hex_72.Def_Nikodym_LowerBound_Main
import Theorems.hex_db.hex_39.Thm_Nikodym_IsNikodym_exists_privateFamily
import Theorems.hex_bd.hex_cf.Thm_Nikodym_LowerBound_PrivateFamily_carrier_bound
import Theorems.hex_e9.hex_05.Thm_Nikodym_LowerBound_degree_bot
import Theorems.hex_f8.hex_40.Thm_Nikodym_LowerBound_quotDim_bot


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {F : Type*} [Field F] [Fintype F] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (H : AlgebraInterface F d) (hd : 2 ≤ d)
    (N : Finset (Fin d → F)) (hN : IsNikodym N) :
    (Fintype.card F ^ d - N.card) ^ 2 ^ (d - 1) * Fintype.card F ≤
      (8 * d ^ 2 + 1) ^ 2 ^ (d - 1) * Fintype.card F ^ (d * 2 ^ (d - 1)) := by
  classical
  obtain ⟨P⟩ := hN.exists_privateFamily
  have h := PrivateFamily.carrier_bound H hd (k := d) (by omega) P (I := ⊥) Ideal.isPrime_bot
    quotDim_bot fun _ ↦ bot_le
  rwa [degree_bot, mul_one, Fintype.card_coe, card_univ_sdiff, Fintype.card_fun,
    Fintype.card_fin] at h
end Nikodym.LowerBound
