-- Prove2me | solution 1 for GlobalTheory.TensorHW.highestWeight_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:05:27.674003+00:00
-- url     : https://prove2.me/submissions/889aaeda-20a0-4c16-b28c-825a7d734b93

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_c2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightTensor
import Theorems.hex_53.hex_73.Thm_GlobalTheory_TensorHW_mem_wt
import Theorems.hex_a4.hex_6b.Thm_GlobalTheory_TensorHW_mem_hw
import Theorems.hex_10.hex_86.Thm_GlobalTheory_TensorHW_exists_dual
import Theorems.hex_64.hex_24.Thm_GlobalTheory_TensorHW_ker_bot
import Theorems.hex_39.hex_32.Thm_GlobalTheory_TensorHW_eq_zero_of_ctrR
import Theorems.hex_38.hex_e5.Thm_GlobalTheory_TensorHW_ctr_swap
import Theorems.hex_af.hex_c0.Thm_GlobalTheory_TensorHW_ctrR_act
import Theorems.hex_5b.hex_44.Thm_GlobalTheory_TensorHW_ctrL_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open GlobalTheory GlobalTheory.TensorHW
variable {p q : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.TensorHW
theorem _root_.solution : admQ7 := by
  intro p q V₁ V₂ _ _ _ _ a₁ a₂ hL₁ _ _ _ _ μ ⟨v, hv⟩ hirr ν u ⟨hu0, hu⟩
  obtain ⟨φ, hφ, h1, h2⟩ := exists_dual hL₁ hv hirr
  rw [mem_hw] at hu
  have hx0 : ctrL φ u ≠ 0 := by
    intro hx
    apply hu0
    have hbot := ker_bot hL₁ hirr φ hφ h1 h2 (LinearMap.range (ctrMap u)) ?_ ?_
    · refine eq_zero_of_ctrR u fun ψ => ?_
      have : ctrMap u ψ ∈ LinearMap.range (ctrMap u) := ⟨ψ, rfl⟩
      rw [hbot] at this
      exact this
    · rintro _ ⟨ψ, rfl⟩
      change φ (ctrR ψ u) = 0
      rw [ctr_swap, hx, map_zero]
    · rintro a b hab _ ⟨ψ, rfl⟩
      refine ⟨-(ψ ∘ₗ a₂ (Eab a b)), ?_⟩
      have := ctrR_act a₁ a₂ (Eab a b) ψ u
      rw [hu.2 a b hab, map_zero] at this
      rw [map_neg]
      change -ctrR _ u = a₁ _ (ctrR ψ u)
      exact neg_eq_of_add_eq_zero_left this.symm
  refine ⟨ν - μ, ?_, by abel⟩
  rw [Submodule.ne_bot_iff]
  refine ⟨ctrL φ u, mem_wt.2 fun a => ?_, hx0⟩
  have := ctrL_act a₁ a₂ (Eab a a) φ _ (h1 a) u
  rw [hu.1 a, map_smul] at this
  rw [Pi.sub_apply, Rat.cast_sub, sub_smul, this]
  abel
end GlobalTheory.TensorHW
