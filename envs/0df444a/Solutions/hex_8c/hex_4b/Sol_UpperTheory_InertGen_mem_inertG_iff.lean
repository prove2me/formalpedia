-- Prove2me | solution 1 for UpperTheory.InertGen.mem_inertG_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:25:13.825978+00:00
-- url     : https://prove2.me/submissions/508941be-6b76-4400-9e0f-d75eb3370296

import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_e6.hex_f6.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_CycBasic
import Definitions.hex_c1.hex_62.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_InertGen
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_26.hex_6c.Thm_Formalism_HC_Der_d_mod_four
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_e6.hex_50.Thm_Formalism_HC_HostRaw_d_mod_four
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
variable {φ : Frame} (H : HostRaw φ)
namespace UpperTheory.InertGen
theorem _root_.solution (l : ℕ) (σ : H.E ≃ₐ[ℚ] H.E) : σ ∈ inertG H l ↔
    ∃ u : (ZMod H.condN)ˣ, (u : ZMod H.condN).val ≡ 1 [MOD ordCompl[l] H.condN] ∧ H.gal σ = H.art u := by
  have hN : NeZero H.condN := by
    refine ⟨?_⟩
    have h1 := H.QS_pos
    have h2 := H.q_prime.pos
    have h3 : 0 < H.d := by
      have := H.d_mod_four
      omega
    exact (Nat.mul_pos (Nat.mul_pos h1 h2) h3).ne'
  simp only [inertG, Subgroup.mem_map, MonoidHom.mem_ker, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_eq]
  constructor
  · rintro ⟨x, hx, hxσ⟩
    refine ⟨x, ?_, hxσ.symm⟩
    have h := congrArg (fun y : (ZMod (ordCompl[l] H.condN))ˣ => (y : ZMod (ordCompl[l] H.condN))) hx
    simp only [ZMod.unitsMap_val, Units.val_one, ZMod.cast_eq_val] at h
    exact (ZMod.natCast_eq_natCast_iff _ _ _).1 (by rw [h, Nat.cast_one])
  · rintro ⟨x, hx, hxσ⟩
    refine ⟨x, ?_, hxσ.symm⟩
    ext
    simp only [ZMod.unitsMap_val, Units.val_one, ZMod.cast_eq_val]
    rw [← Nat.cast_one (R := ZMod (ordCompl[l] H.condN))]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 hx
end UpperTheory.InertGen
