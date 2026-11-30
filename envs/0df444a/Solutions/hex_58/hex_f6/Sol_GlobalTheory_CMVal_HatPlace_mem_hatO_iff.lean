-- Prove2me | solution 1 for GlobalTheory.CMVal.HatPlace.mem_hatO_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:56:14.997974+00:00
-- url     : https://prove2.me/submissions/8173a74c-a12a-4359-9325-d48ee7d1e741

import Mathlib
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_ab.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedOrderOfLocalCongruenceSplit
import Definitions.hex_7b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedOrderIffPlacewise
import Theorems.hex_86.hex_bb.Thm_GlobalTheory_CMVal_HatPlace_exists_approx
import Theorems.hex_c0.hex_e6.Thm_GlobalTheory_CMVal_HatPlace_mem_iff_val
import Theorems.hex_27.hex_7c.Thm_GlobalTheory_CMVal_HatPlace_val_mul_le
import Theorems.hex_e4.hex_7a.Thm_GlobalTheory_CMVal_HatPlace_mem_hatO_of_val
import Theorems.hex_11.hex_cd.Thm_GlobalTheory_CMVal_HatPlace_exists_integer
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ca.hex_bc.Thm_GlobalTheory_CMVal_Euler_add_coord
import Theorems.hex_f2.hex_77.Thm_GlobalTheory_CMVal_Euler_mul_coord
import Theorems.hex_35.hex_2c.Thm_GlobalTheory_CMVal_Euler_sub_coord
import Theorems.hex_0d.hex_28.Thm_GlobalTheory_CMVal_Euler_val_iota_le_one
import Theorems.hex_ad.hex_48.Thm_GlobalTheory_CMVal_PicFin_mul_mem_hatO
import Theorems.hex_f7.hex_63.Thm_GlobalTheory_CMVal_algebraMap_mem_hatO
import Theorems.hex_13.hex_2c.Thm_GlobalTheory_CMVal_algebraMap_mem_orderC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.CMVal.Euler
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.HatPlace
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.CMVal.HatPlace
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (c : Ideal (OF E)), c ≠ ⊥ → ∀ z : Af E,
    z ∈ hatO c ↔ ∃ a ∈ hatF (E := E), (∀ w, Valued.v (a w) ≤ 1) ∧ ∀ (w : HeightOneSpectrum (𝓞 E)),
      Valued.v (z w - a w) ≤
        WithZero.exp (-(multiplicity w.asIdeal (Ideal.map (algebraMap (OF E) (𝓞 E)) c) : ℤ)) := by
  intro E _ _ _ c hc z
  obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc
  constructor
  · intro hz
    obtain ⟨_, ⟨x, hx, rfl⟩, y, hy, rfl⟩ := exists_approx hz hn0
    obtain ⟨a, b, hb, rfl⟩ := mem_orderC.1 hx
    refine ⟨iota a, Subring.le_topologicalClosure _ ⟨_, (a : maximalRealSubfield E).2, rfl⟩,
      fun w => val_iota_le_one w a, fun w => ?_⟩
    rw [← sub_coord, map_add, add_assoc]
    erw [add_sub_cancel_left]
    rw [add_coord]
    exact Valuation.map_add_le _ ((mem_iff_val (Ideal.map_ne_bot_of_ne_bot hc) _).1 hb w) (val_mul_le hc hn hy w)
  · rintro ⟨a, ha, hai, hz⟩
    obtain ⟨_, ⟨f, hf, rfl⟩, y, hy, rfl⟩ := exists_approx ha hn0
    obtain ⟨a, rfl⟩ := exists_integer hf fun w => by
      have h1 : Valued.v ((iota n * y) w) ≤ 1 := by
        rw [mul_coord, map_mul]; exact mul_le_one' (val_iota_le_one w n) (hy w)
      have h2 := Valuation.map_sub_le _ (hai w) h1
      rwa [add_coord, add_sub_cancel_right] at h2
    have h1 : z - (algebraMap E (Af E) (algebraMap (OF E) E a) + iota n * y) ∈ hatO c := mem_hatO_of_val hc hz
    have h2 := add_mem h1 (add_mem (algebraMap_mem_hatO (algebraMap_mem_orderC c a)) (PicFin.mul_mem_hatO hn hy))
    exact sub_add_cancel z _ ▸ h2
end GlobalTheory.CMVal.HatPlace
