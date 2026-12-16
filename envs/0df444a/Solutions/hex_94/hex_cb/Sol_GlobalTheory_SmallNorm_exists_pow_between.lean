-- Prove2me | solution 1 for GlobalTheory.SmallNorm.exists_pow_between
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T12:26:26.215487+00:00
-- url     : https://prove2.me/submissions/687afb6b-9948-477d-aae5-fd2faac21457

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_d0.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_ExistsSmallMemIdeal
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmallCoprimeNorm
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
theorem _root_.solution (N f : ℕ) (hN : 1 ≤ N) (hf : 1 ≤ f) :
    ∃ r : ℕ, 1 ≤ r ∧ N ≤ r ^ f ∧ r ^ f ≤ 2 ^ f * N := by
  classical
  have hex : ∃ r, N ≤ r ^ f := ⟨N, Nat.le_self_pow (by omega) N⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, ?_⟩
  · by_contra h0
    push_neg at h0
    have h00 : Nat.find hex = 0 := by omega
    have := Nat.find_spec hex
    rw [h00, zero_pow (by omega)] at this
    omega
  · have hr := Nat.find_spec hex
    set r := Nat.find hex with hrdef
    by_cases h2 : r ≤ 1
    · have h1 : r ^ f ≤ 1 := pow_le_one₀ (Nat.zero_le _) h2
      have h3 : 1 ≤ 2 ^ f := Nat.one_le_two_pow
      nlinarith
    · have hmin : ¬ N ≤ (r - 1) ^ f := Nat.find_min hex (by omega)
      have h4 : r ^ f ≤ (2 * (r - 1)) ^ f := Nat.pow_le_pow_left (by omega) f
      rw [mul_pow] at h4
      have h5 : (r - 1) ^ f ≤ N := by omega
      calc r ^ f ≤ 2 ^ f * (r - 1) ^ f := h4
        _ ≤ 2 ^ f * N := Nat.mul_le_mul_left _ h5
