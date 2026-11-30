-- Prove2me | solution 1 for UpperTheory.InertGen.adjoin_thetaAt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:54:22.655989+00:00
-- url     : https://prove2.me/submissions/93202ee7-5066-463a-9fbf-2c24abf3ae89

import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_e6.hex_f6.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_CycBasic
import Definitions.hex_c1.hex_62.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_InertGen
import Theorems.hex_8c.hex_4b.Thm_UpperTheory_InertGen_mem_inertG_iff
import Theorems.hex_ea.hex_47.Thm_UpperTheory_InertGen_adjoin_thetaAt
import Theorems.hex_b1.hex_b4.Thm_UpperTheory_InertGen_sqq_ne_zero
import Theorems.hex_7a.hex_7a.Thm_UpperTheory_InertGen_art_eq_one_of_q
import Theorems.hex_e1.hex_36.Thm_UpperTheory_InertGen_ordCompl_q
import Theorems.hex_48.hex_53.Thm_UpperTheory_InertGen_ordCompl_d
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_d9.hex_32.Thm_Formalism_HC_D7_ordCompl_d
import Theorems.hex_6a.hex_f2.Thm_Formalism_HC_D7_ordCompl_q
import Theorems.hex_db.hex_56.Thm_Formalism_HC_Der_sqd_ne_zero
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_63.hex_29.Thm_Formalism_HC_HostAx_sqd_ne_zero
import Theorems.hex_11.hex_d2.Thm_Formalism_HC_HostRaw_not_dvd_condN_iff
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


section
open NumberField IntermediateField
noncomputable section
namespace UpperTheory.InertGen
open Formalism.HC Formalism.FrobeniusOrbits Formalism.BasicNotions
section Raw
variable {φ : Frame} (H : HostRaw φ)
end Raw
variable {R : Ranks} (H : Host R)
private theorem sign_eq_one {E : Type} [Field E] [CharZero E] {s : ℤˣ} {a : E} (ha : a ≠ 0)
    (h : ((s : ℤ) : E) * a = a) : s = 1 := by
  have h1 : ((s : ℤ) : E) = 1 := mul_right_cancel₀ ha (by rw [h, one_mul])
  have h2 : (s : ℤ) = 1 := by exact_mod_cast h1
  exact Units.ext h2
end UpperTheory.InertGen
end
end

set_option autoImplicit false
open NumberField IntermediateField
noncomputable section
open UpperTheory UpperTheory.InertGen
open Formalism.HC Formalism.FrobeniusOrbits Formalism.BasicNotions
variable {R : Ranks} (H : Host R)
namespace UpperTheory.InertGen
theorem _root_.solution {l : ℕ} (hl : l.Prime) (hS : ¬ l ∣ H.QS) :
    IntermediateField.adjoin ℚ ({thetaAt H.toHostRaw l, H.sqq, H.sqd} : Set H.E) = ⊤ := by
  have hg := H.galois
  set M := IntermediateField.adjoin ℚ ({thetaAt H.toHostRaw l, H.sqq, H.sqd} : Set H.E) with hM
  have hbot : M.fixingSubgroup = ⊥ := by
    rw [eq_bot_iff]
    intro σ hσ
    have h1 : σ ∈ inertG H.toHostRaw l := by
      rw [← IntermediateField.fixingSubgroup_fixedField (inertG H.toHostRaw l)]
      refine IntermediateField.fixingSubgroup_antitone ?_ hσ
      show inertField H.toHostRaw l ≤ M
      rw [← adjoin_thetaAt]
      exact IntermediateField.adjoin.mono _ _ _ (by simp)
    rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
    have h2 := hσ H.sqq (IntermediateField.subset_adjoin _ _ (by simp))
    have h3 := hσ H.sqd (IntermediateField.subset_adjoin _ _ (by simp))
    rw [H.gal_sqq] at h2
    rw [H.gal_sqd] at h3
    have h2' := sign_eq_one (sqq_ne_zero H) h2
    have h3' := sign_eq_one H.sqd_ne_zero h3
    obtain ⟨u, hu, e⟩ := (mem_inertG_iff _ l σ).1 h1
    rw [Subgroup.mem_bot, ← H.gal.map_eq_one_iff, e]
    rw [e] at h2' h3'
    by_cases hq : l = H.q
    · subst hq
      rw [ordCompl_q] at hu
      exact art_eq_one_of_q H u hu h2'
    by_cases hd : l = H.d
    · subst hd
      rw [ordCompl_d] at hu
      rcases H.art_d u hu with h | h
      · exact h
      · rw [h] at h3'
        exact absurd h3' (by show (-1 : ℤˣ) ≠ 1; decide)
    have hN : ¬ l ∣ H.condN := (H.not_dvd_condN_iff hl).2 ⟨hS, hq, hd⟩
    rw [Nat.factorization_eq_zero_of_not_dvd hN, pow_zero, Nat.div_one] at hu
    have : u = 1 := by
      apply Units.ext
      have := (ZMod.natCast_eq_natCast_iff _ _ _).2 hu
      simpa using this
    rw [this, map_one]
  rw [← IsGalois.fixedField_fixingSubgroup M, hbot, IntermediateField.fixedField_bot]
end UpperTheory.InertGen
