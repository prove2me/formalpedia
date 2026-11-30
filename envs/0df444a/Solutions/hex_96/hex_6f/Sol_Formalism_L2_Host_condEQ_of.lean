-- Prove2me | solution 1 for Formalism.L2.Host.condEQ_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T08:09:33.542383+00:00
-- url     : https://prove2.me/submissions/6800e76f-05b0-4264-a337-4ec7cb0b9212

import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_a2.hex_20.Def_Formalism_LocalToGlobal_UnitaryNorms_PowValCast
import Definitions.hex_60.hex_89.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostRam
import Definitions.hex_d8.hex_ad.Def_Formalism_LocalToGlobal_UnitaryNorms_ExistsCycAct
import Theorems.hex_48.hex_5c.Thm_Formalism_L2_Host_exists_cyc_act
import Theorems.hex_f1.hex_0b.Thm_Formalism_HC_HostAx_exact_all
import Theorems.hex_ab.hex_5f.Thm_Formalism_HC_HostRaw_EQ_le_cycQ
import Theorems.hex_81.hex_5b.Thm_Formalism_HC_HostRaw_artin_apply
import Theorems.hex_06.hex_80.Thm_Formalism_HC_exists_unit_val
import Theorems.hex_80.hex_40.Thm_Formalism_L2_Host_EQ_le_cycQ
import Theorems.hex_9f.hex_50.Thm_Formalism_L2_Host_mus_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IntermediateField
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits
namespace Formalism.L2.Host
theorem _root_.solution {φ : Formalism.HC.Frame} (H : Formalism.HC.HostAx φ) (hP : H.PsQ) (hE : H.Exact) : H.CondEQ := by
  refine ⟨H.EQ_le_cycQ, fun M hM hle => ?_⟩
  by_contra hnd
  have hN := H.condN_ne_zero
  obtain ⟨c, hc⟩ := Nat.gcd_dvd_left H.condN M
  have hc1 : c ≠ 1 := by
    rintro rfl
    rw [mul_one] at hc
    exact hnd (hc ▸ Nat.gcd_dvd_right _ _)
  obtain ⟨l, hl, c', rfl⟩ := Nat.exists_prime_and_dvd hc1
  have hdiv : H.condN / l = Nat.gcd H.condN M * c' :=
    Nat.div_eq_of_eq_mul_right hl.pos (hc.trans (by ring))
  obtain ⟨u, hu, hne⟩ := H.exact_all hP hE l hl ⟨Nat.gcd H.condN M * c', hc.trans (by ring)⟩
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder' (hu.of_dvd (hdiv ▸ dvd_mul_right _ _))
  have : NeZero (H.condN * M) := ⟨mul_ne_zero hN hM.ne'⟩
  have hk : Nat.Coprime k (H.condN * M) :=
    Nat.Coprime.mul_right (by rw [Nat.Coprime, hk1.gcd_eq]; exact ZMod.val_coe_unit_coprime u)
      (by rw [Nat.Coprime, hk2.gcd_eq]; exact Nat.gcd_one_left _)
  obtain ⟨w, hw⟩ := Formalism.HC.exists_unit_val hk
  obtain ⟨s, hs⟩ := exists_cyc_act (H.condN * M) w
  have hs1 : ∀ z ∈ mus H.condN, s z = z ^ (u : ZMod H.condN).val := fun z hz => by
    rw [hs z (mus_mono (dvd_mul_right _ _) hz), pow_eq_pow_mod _ (show z ^ H.condN = 1 from hz),
      (hw.of_dvd (dvd_mul_right _ _)).trans hk1, ← pow_eq_pow_mod _ (show z ^ H.condN = 1 from hz)]
  have hs2 : ∀ z ∈ mus M, s z = z := fun z hz => by
    rw [hs z (mus_mono (dvd_mul_left _ _) hz), pow_eq_pow_mod _ (show z ^ M = 1 from hz),
      (hw.of_dvd (dvd_mul_left _ _)).trans hk2, ← pow_eq_pow_mod _ (show z ^ M = 1 from hz), pow_one]
  have hs3 : cycQ M ≤ fixedField (Subgroup.zpowers s) := by
    rw [cycQ, adjoin_le_iff]
    intro z hz
    refine (mem_fixedField_iff _ _).2 fun t ht => ?_
    exact (Subgroup.zpowers_le.2 (show s ∈ MulAction.stabilizer (Qb ≃ₐ[ℚ] Qb) z from hs2 z hz) ht : _)
  obtain ⟨j⟩ := H.nonempty_emb
  apply hne
  rw [← H.gal.symm.map_eq_one_iff]
  ext x
  apply j.toRingHom.injective
  have h1 := (mem_fixedField_iff _ _).1 (hs3 (hle (H.mem_EQ j x))) s (Subgroup.mem_zpowers s)
  exact (H.artin_apply s u hs1 j x).symm.trans h1
end Formalism.L2.Host
