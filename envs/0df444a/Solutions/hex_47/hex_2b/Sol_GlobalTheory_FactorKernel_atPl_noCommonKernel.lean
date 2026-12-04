-- Prove2me | solution 1 for GlobalTheory.FactorKernel.atPl_noCommonKernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T04:05:17.956507+00:00
-- url     : https://prove2.me/submissions/8204d2f0-e5f9-411b-975d-1885083667b5

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_2c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemSpanTprodOfCommuteAtEachPlace
import Definitions.hex_3c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorPlaceActionInjective
import Theorems.hex_46.hex_7c.Thm_GlobalTheory_FactorKernel_dual_contr
import Theorems.hex_60.hex_84.Thm_GlobalTheory_FactorKernel_contr_atPl
import Theorems.hex_71.hex_54.Thm_GlobalTheory_PiTensorCommute_eq_zero_of_forall_dualDistrib


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.FactorKernel
variable {ι : Type} [Fintype ι] [hd : DecidableEq ι] {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.FactorKernel
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : Type) [AddCommGroup V] [Module ℂ V] (J : Type)
    (L : J → Module.End ℂ V) (w₀ : ι), (∀ v : V, (∀ j, L j v = 0) → v = 0) →
    ∀ T : ⨂[ℂ] _ : ι, V, (∀ j, GlobalTheory.RealLift.atPl (V := fun _ : ι => V) w₀ (L j) T = 0) → T = 0 := by
  intro ι _ _ V _ _ J L w₀ hL T hT
  apply GlobalTheory.PiTensorCommute.eq_zero_of_forall_dualDistrib (M := fun _ : ι => V)
  intro f
  have hv : contr w₀ f T = 0 := hL _ fun j => by rw [← contr_atPl, hT j, map_zero]
  have h := dual_contr w₀ f (f w₀) T
  rw [hv, map_zero, Function.update_eq_self] at h
  exact h.symm
end GlobalTheory.FactorKernel
