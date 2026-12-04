-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.not_exists_cpow_of_pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:07:34.898477+00:00
-- url     : https://prove2.me/submissions/e134b591-cbe7-4a76-a1a8-4bc09caa829c

import Mathlib
import Definitions.hex_72.hex_2f.Def_GroundTheory_GlobalFields_TateThesis_Nonvanishing
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Definitions.hex_5f.hex_dc.Def_GroundTheory_GlobalFields_TateThesis_PrimeSumBounded
import Theorems.hex_f8.hex_d1.Thm_GroundTheory_Global_HeckeCharacter_pow_toIdele
import Theorems.hex_fa.hex_9f.Thm_GroundTheory_Global_HeckeCharacter_toIdele_apply
import Theorems.hex_14.hex_da.Thm_GroundTheory_Global_IdeleClassGroup_mk_surjective
import Theorems.hex_fe.hex_6b.Thm_GroundTheory_Global_eq_zero_of_forall_ideleModule_cpow_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Complex Topology Filter Set
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution {n : ℕ} (hn : n ≠ 0) (hχn : χ ^ n = 1) (hχ : χ ≠ 1) :
    ¬ ∃ τ : ℝ, ∀ x : IdeleGroup K,
      (χ.toIdele x : ℂ) = ((ideleModule K x : ℝ) : ℂ) ^ ((τ : ℂ) * I) := by
  rintro ⟨τ, hτ⟩
  have h0 : τ * n = 0 := by
    refine eq_zero_of_forall_ideleModule_cpow_eq_one (K := K) fun x ↦ ?_
    have h1 : (((χ ^ n).toIdele x : Circle) : ℂ) = 1 := by
      rw [hχn, toIdele_apply]
      rfl
    rw [pow_toIdele, Circle.coe_pow, hτ x, ← cpow_nat_mul] at h1
    rw [← h1]
    push_cast
    ring_nf
  have hτ0 : τ = 0 := by
    rcases mul_eq_zero.1 h0 with h | h
    · exact h
    · exact absurd (by exact_mod_cast h) hn
  apply hχ
  ext c
  obtain ⟨x, rfl⟩ := IdeleClassGroup.mk_surjective K c
  have h := hτ x
  rw [hτ0, ofReal_zero, zero_mul, cpow_zero, toIdele_apply] at h
  rw [h]
  rfl
end GroundTheory.Global.HeckeCharacter
