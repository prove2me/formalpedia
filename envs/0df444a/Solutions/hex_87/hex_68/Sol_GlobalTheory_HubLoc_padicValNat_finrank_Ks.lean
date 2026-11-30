-- Prove2me | solution 1 for GlobalTheory.HubLoc.padicValNat_finrank_Ks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:09:50.044653+00:00
-- url     : https://prove2.me/submissions/ca0b8f4c-1fdf-4dbf-9c76-da5a5a3e11cc

import Mathlib
import Definitions.hex_81.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinrankMaxUnramifiedSubfieldPadicFinExtPos
import Definitions.hex_55.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankKsEq
import Definitions.hex_6c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicValNatFinrankKs
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_7d.hex_db.Thm_GlobalTheory_HubLoc_finrank_Ks_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.HubLoc Module
open GlobalTheory GlobalTheory.HubLoc
namespace GlobalTheory.HubLoc
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : Loc.FinExt l), (∀ m : ℕ, 0 < m → padicValNat l (finrank ℚ_[l] ↥(Loc.Ks K m)) - padicValNat l (finrank ℚ_[l] ↥(Loc.Ks K 1)) = m - 1) ∧ (K.1 ≤ Loc.MaximalUnramifiedExtension l → padicValNat l (finrank ℚ_[l] ↥(Loc.Ks K 1)) - padicValNat l (finrank ℚ_[l] ↥K.1) = 0) := by
  intro l _ K
  have hl2 : 2 ≤ l := (Fact.out : l.Prime).two_le
  have hl1 : l - 1 ≠ 0 := by omega
  have hpow : ∀ n : ℕ, l ^ n ≠ 0 := fun n => pow_ne_zero n (by omega)

  haveI : FiniteDimensional ℚ_[l] ↥K.1 := K.2
  have hle : Loc.K0 K ≤ K.1 := by unfold Loc.K0; exact inf_le_left
  haveI : FiniteDimensional ℚ_[l] ↥(Loc.K0 K) :=
    Module.Finite.of_injective (IntermediateField.inclusion hle).toLinearMap
      (IntermediateField.inclusion hle).injective
  have hk0 : finrank ℚ_[l] ↥(Loc.K0 K) ≠ 0 := Module.finrank_pos.ne'
  refine ⟨fun m hm => ?_, fun hK => ?_⟩
  ·
    rw [finrank_Ks_eq l K m hm, finrank_Ks_eq l K 1 one_pos,
      padicValNat.mul hk0 (Nat.mul_ne_zero (hpow _) hl1),
      padicValNat.mul hk0 (Nat.mul_ne_zero (hpow _) hl1),
      padicValNat.mul (hpow _) hl1, padicValNat.mul (hpow _) hl1,
      padicValNat.prime_pow, padicValNat.prime_pow]
    omega
  ·
    have heq : Loc.K0 K = K.1 := by unfold Loc.K0; exact inf_eq_left.mpr hK
    have hK1 : finrank ℚ_[l] ↥K.1 ≠ 0 := Module.finrank_pos.ne'
    have hv : padicValNat l (l - 1) = 0 :=
      padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    rw [finrank_Ks_eq l K 1 one_pos, heq, padicValNat.mul hK1 (Nat.mul_ne_zero (hpow _) hl1),
      padicValNat.mul (hpow _) hl1, padicValNat.prime_pow, hv]
    omega
end GlobalTheory.HubLoc
