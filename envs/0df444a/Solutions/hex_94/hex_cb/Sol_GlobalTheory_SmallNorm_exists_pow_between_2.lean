-- Prove2me | solution 2 for GlobalTheory.SmallNorm.exists_pow_between
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:40:41.426241+00:00
-- url     : https://prove2.me/submissions/692361ee-7146-435b-a8b0-7ed6e543f82e

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_d0.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_ExistsSmallMemIdeal
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmallCoprimeNorm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_65.hex_46.Thm_GlobalTheory_UT_SmallPoint_Ev_mul_pow
import Theorems.hex_59.hex_51.Thm_GlobalTheory_ZH_GlobalGen_IsSec_mul_pow
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SmallNorm
open Module
namespace GlobalTheory.SmallNorm
theorem _root_.solution (N f : ℕ) (hN : 1 ≤ N) (hf : 1 ≤ f) :
    ∃ r : ℕ, 1 ≤ r ∧ N ≤ r ^ f ∧ r ^ f ≤ 2 ^ f * N := by
  classical
  have hex : ∃ r : ℕ, N ≤ r ^ f := ⟨N, Nat.le_self_pow (by omega) N⟩
  have hP : N ≤ (Nat.find hex) ^ f := Nat.find_spec hex
  have hr0 : 1 ≤ Nat.find hex := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h, zero_pow (by omega)] at hP; omega
    · exact h
  refine ⟨Nat.find hex, hr0, hP, ?_⟩
  rcases Nat.eq_or_lt_of_le hr0 with h | h
  · rw [← h, one_pow]
    calc 1 ≤ 2 ^ f := Nat.one_le_two_pow
      _ ≤ 2 ^ f * N := Nat.le_mul_of_pos_right _ hN
  · have hlt : (Nat.find hex - 1) ^ f < N :=
      not_le.mp (Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega))
    calc (Nat.find hex) ^ f ≤ (2 * (Nat.find hex - 1)) ^ f := Nat.pow_le_pow_left (by omega) f
      _ = 2 ^ f * (Nat.find hex - 1) ^ f := by rw [mul_pow]
      _ ≤ 2 ^ f * N := Nat.mul_le_mul_left _ hlt.le
end GlobalTheory.SmallNorm
