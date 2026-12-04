-- Prove2me | solution 1 for Formalism.MainNotions.G.ChF.quot_calc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:30:23.255652+00:00
-- url     : https://prove2.me/submissions/e0f36e92-f771-4af8-a8d2-a11251db4419

import Definitions.hex_05.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_SelfDualCongr
import Definitions.hex_1f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypTwA
import Theorems.hex_d9.hex_d5.Thm_Formalism_GM_DimensionMonotonicity_GlW_pow_mem
import Theorems.hex_6a.hex_e5.Thm_Formalism_MainNotions_PlaneGram_TwistData_ChOK_dg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ChF
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG Formalism.L2.G.Cmp Formalism.L2.G Formalism.L2.G.RelativeIndexFlags
open scoped TensorProduct
namespace Formalism.MainNotions.G.ChF
theorem _root_.solution {Q : Type} [CommGroup Q] (U : Subgroup Q) (Y dB dB' dg dk : Q) (b k : ℕ)
    (h1 : dB'⁻¹ * Y * dB ∈ U) (h2 : dB'⁻¹ * (Y * dk) * dB ∈ U) (h : Y ^ (b + k) = dg * Y ^ b * dk) :
    (dB' * dB⁻¹) ^ k * dg⁻¹ ∈ U := by
  have hk : dk ∈ U := by
    have e0 : dB'⁻¹ * (Y * dk) * dB = dB'⁻¹ * Y * dB * dk := by ac_rfl
    have e : dk = (dB'⁻¹ * Y * dB)⁻¹ * (dB'⁻¹ * (Y * dk) * dB) := by
      rw [e0, inv_mul_cancel_left]
    rw [e]
    exact U.mul_mem (U.inv_mem h1) h2
  have hY : Y ^ k = dg * dk := by
    rw [pow_add, mul_comm dg, mul_assoc] at h
    exact mul_left_cancel h
  have e : (dB' * dB⁻¹) ^ k * dg⁻¹ = ((dB'⁻¹ * Y * dB) ^ k)⁻¹ * dk := by
    have e1 : dB'⁻¹ * Y * dB = (dB' * dB⁻¹)⁻¹ * Y := by
      rw [mul_inv, inv_inv]
      ac_rfl
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = dB' * dB⁻¹ := ⟨_, rfl⟩
    rw [← hZ] at e1 ⊢
    rw [e1, mul_pow, inv_pow, hY]
    generalize Z ^ k = z
    rw [mul_inv, inv_inv, mul_inv, mul_assoc, mul_assoc, inv_mul_cancel, mul_one]
  rw [e]
  exact U.mul_mem (U.inv_mem (U.pow_mem h1 k)) hk
end Formalism.MainNotions.G.ChF
