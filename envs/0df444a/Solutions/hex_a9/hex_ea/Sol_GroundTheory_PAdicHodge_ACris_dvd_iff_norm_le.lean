-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.dvd_iff_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:08:52.401478+00:00
-- url     : https://prove2.me/submissions/50360307-6be0-4f07-9342-fa113cc96a86

import Mathlib
import Definitions.hex_1b.hex_e5.Def_GroundTheory_PAdicHodge_FundamentalSeqSurj
import Definitions.hex_49.hex_3c.Def_GroundTheory_PAdicHodge_FundamentalSeqFixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open _root_.WittVector Polynomial
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔭" => Ideal.span {(p : ACris ℂ_[p] p)}
local notation "θdR" => IsPerfectoidField.thetaBDeRhamPlusField (K := ℂ_[p]) p
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {a b : 𝒪} (hb : b ≠ 0) : b ∣ a ↔ ‖(a : ℂ_[p])‖ ≤ ‖(b : ℂ_[p])‖ := by
  have hb' : (b : ℂ_[p]) ≠ 0 := fun h => hb (Subtype.ext h)
  constructor
  · rintro ⟨c, rfl⟩
    rw [MulMemClass.coe_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (mem_normInteger.1 c.2)
  · intro h
    refine ⟨⟨(a : ℂ_[p]) / b, mem_normInteger.2 ?_⟩, Subtype.ext ?_⟩
    · rw [norm_div]
      exact div_le_one_of_le₀ h (norm_nonneg _)
    · rw [MulMemClass.coe_mul]
      field_simp
end GroundTheory.PAdicHodge.ACris
