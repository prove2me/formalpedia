-- Prove2me | solution 1 for Formalism.L2.SG.LemmaN.lemmaNb_of_lemmaNa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:01:19.623275+00:00
-- url     : https://prove2.me/submissions/36221aa5-f73c-48dd-803e-3ff5e7b1ee89

import Mathlib
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_e2.hex_b5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_LemmaN
import Theorems.hex_57.hex_ee.Thm_Formalism_L2_SG_LemmaN_natCast_mem_maximalIdeal
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LemmaN
open NumberField IsDedekindDomain Ideal
namespace Formalism.L2.SG.LemmaN
theorem _root_.solution (ha : LemmaNa) : LemmaNb := by
  intro E _ _ p hp h3 hun P hpP N β hfin hnil
  obtain ⟨r, hr⟩ := hnil
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    refine ⟨0, ?_⟩
    have : β = 1 := Subsingleton.elim _ _
    simp [this]
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have : Fact p.Prime := ⟨hp⟩
  have hpK : ((p : ℕ) : IsLocalRing.ResidueField (OP E P)) = 0 := by
    rw [← map_natCast (IsLocalRing.residue (OP E P))]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (natCast_mem_maximalIdeal P hpP)
  have : CharP (IsLocalRing.ResidueField (OP E P)) p := (CharP.charP_iff_prime_eq_zero hp).mpr hpK
  set u := red (β : Matrix (Fin N) (Fin N) (OP E P)) with hu
  have hpow : u ^ p ^ r = 1 := by
    have h1 : (u - 1) ^ p ^ r = u ^ p ^ r - 1 := by
      rw [sub_pow_char_pow_of_commute _ _ (Commute.one_right u), one_pow]
    have h2 : (u - 1) ^ p ^ r = 0 := by
      have hle : r ≤ p ^ r := (Nat.lt_pow_self hp.one_lt).le
      rw [← Nat.add_sub_cancel' hle, pow_add, hr, zero_mul]
    rw [h2] at h1
    exact (sub_eq_zero.mp h1.symm)
  have hred : red ((β ^ p ^ r : GL (Fin N) (OP E P)) : Matrix (Fin N) (Fin N) (OP E P)) = 1 := by
    rw [← hpow, hu, Units.val_pow_eq_pow_val]
    exact map_pow ((IsLocalRing.residue (OP E P)).mapMatrix) _ _
  have h1 := ha E p hp h3 hun P hpP N (β ^ p ^ r) hfin.pow hred
  obtain ⟨t, -, ht⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one h1)
  exact ⟨t, ht⟩
end Formalism.L2.SG.LemmaN
