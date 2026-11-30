-- Prove2me | solution 1 for UpperTheory.InertGen.art_eq_one_of_q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:29:15.80189+00:00
-- url     : https://prove2.me/submissions/ff757c1e-9d3d-466c-9eb3-3c8f6e682362

import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_e6.hex_f6.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_CycBasic
import Definitions.hex_c1.hex_62.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_InertGen
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_1b.hex_94.Thm_Formalism_HC_HostRaw_coprime_QSd_q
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



set_option autoImplicit false
open NumberField IntermediateField
noncomputable section
open UpperTheory UpperTheory.InertGen
open Formalism.HC Formalism.FrobeniusOrbits Formalism.BasicNotions
variable {R : Ranks} (H : Host R)
namespace UpperTheory.InertGen
theorem _root_.solution (u : (ZMod H.condN)ˣ) (hu : (u : ZMod H.condN).val ≡ 1 [MOD H.QS * H.d])
    (h : (H.art u).1.1 = 1) : H.art u = 1 := by
  have hq := H.q_prime
  haveI : Fact H.q.Prime := ⟨hq⟩
  have hjac : jacobiSym (((u : ZMod H.condN).val : ℕ) : ℤ) H.q = 1 := by
    rw [← H.flPS u, h]
    rfl
  obtain ⟨w, hw⟩ := ZMod.isSquare_of_jacobiSym_eq_one hjac
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder H.coprime_QSd_q 1 w.val
  have key : ∀ a : ℕ, a ≡ 1 [MOD H.QS * H.d] → a ≡ w.val * w.val [MOD H.q] →
      a ≡ k * k [MOD H.condN] := by
    intro a ha1 ha2
    show a ≡ k * k [MOD H.QS * H.q * H.d]
    have hc : H.QS * H.q * H.d = H.QS * H.d * H.q := by ring
    rw [hc]
    apply (Nat.modEq_and_modEq_iff_modEq_mul H.coprime_QSd_q).1
    constructor
    · exact ha1.trans (by simpa using (hk1.mul hk1).symm)
    · exact ha2.trans (hk2.mul hk2).symm
  have e1 : (u : ZMod H.condN).val ≡ w.val * w.val [MOD H.q] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).1
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    exact_mod_cast hw
  have hmod := key _ hu e1
  have hsq : (u : ZMod H.condN) = (k : ZMod H.condN) * (k : ZMod H.condN) := by
    rw [← ZMod.natCast_zmod_val (u : ZMod H.condN), ← Nat.cast_mul]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 hmod
  have hxu : IsUnit ((k : ZMod H.condN)) := isUnit_of_mul_isUnit_left (hsq ▸ u.isUnit)
  have hu2 : u = hxu.unit ^ 2 := by
    ext
    simp [pow_two, hsq]
  have hx1 : (hxu.unit : ZMod H.condN).val ≡ 1 [MOD H.QS * H.d] := by
    rw [IsUnit.unit_spec, ZMod.val_natCast]
    have hd : H.QS * H.d ∣ H.condN := ⟨H.q, by show H.QS * H.q * H.d = _; ring⟩
    exact ((Nat.mod_modEq k H.condN).of_dvd hd).trans hk1
  rw [hu2, map_pow, H.art_q _ hx1]
end UpperTheory.InertGen
