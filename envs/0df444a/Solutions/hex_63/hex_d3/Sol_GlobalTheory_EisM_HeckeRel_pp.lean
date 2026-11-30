-- Prove2me | solution 1 for GlobalTheory.EisM.HeckeRel.pp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:32:33.868818+00:00
-- url     : https://prove2.me/submissions/bdd74baf-7ddc-4a6c-bdf5-496f82f205b4

import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_a9.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DepletedCuspEigenformHeckeRelations
import Theorems.hex_fd.hex_47.Thm_GlobalTheory_EisM_HeckeRel_depletedCuspEigenform_primePow_mul_shift
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
noncomputable section
open GlobalTheory GlobalTheory.EisM GlobalTheory.EisM.HeckeRel
variable {k N : ℕ} {χ : DirichletCharacter ℂ N} {g : ℕ → ℂ}
namespace GlobalTheory.EisM.HeckeRel
theorem _root_.solution (h : Prim k N χ g) : ∀ p a b : ℕ, p.Prime → g (p ^ a) * g (p ^ b) = ∑ i ∈ Finset.range (min a b + 1), χ ((p ^ i : ℕ) : ZMod N) * ((p ^ i : ℕ) : ℂ) ^ (k - 1) * g (p ^ (a + b - 2 * i)) := by
  intro p a b hp
  by_cases hpN : p ∣ N
  · have hz : ∀ e, e ≠ 0 → g (p ^ e) = 0 := fun e he =>
      h.zero _ (Nat.not_coprime_of_dvd_of_dvd hp.one_lt (dvd_pow_self p he) hpN)
    have hχ : ∀ i, i ≠ 0 → χ ((p ^ i : ℕ) : ZMod N) = 0 := by
      intro i hi
      apply MulChar.map_nonunit
      rw [ZMod.isUnit_iff_coprime]
      exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt (dvd_pow_self p hi) hpN
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [h.one]
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp [h.one]
    rw [hz a ha.ne', zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro i _
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [hz (a + b - 2 * 0) (by omega), mul_zero]
    · rw [hχ i hi.ne', zero_mul, zero_mul]
  · have hF : ∀ i, χ ((p ^ i : ℕ) : ZMod N) * ((p ^ i : ℕ) : ℂ) ^ (k - 1) = (χ p * (p : ℂ) ^ (k - 1)) ^ i := by
      intro i
      rw [Nat.cast_pow, Nat.cast_pow, map_pow, ← pow_mul, mul_comm i, pow_mul, mul_pow]
    simp only [hF]
    rcases le_total a b with hab | hab
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      rw [min_eq_left hab, depletedCuspEigenform_primePow_mul_shift h hp hpN a d]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show a + (a + d) - 2 * i = 2 * a + d - 2 * i by omega]
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      rw [min_eq_right hab, mul_comm, depletedCuspEigenform_primePow_mul_shift h hp hpN b d]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show b + d + b - 2 * i = 2 * b + d - 2 * i by omega]
end GlobalTheory.EisM.HeckeRel
