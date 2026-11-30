-- Prove2me | solution 1 for GlobalTheory.coeff_eq_zero_of_sum_smul_eq_zero_of_separating
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T22:31:57.319869+00:00
-- url     : https://prove2.me/submissions/5dee66e1-5b9c-4749-beb9-d5d5c470904e

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_b7.hex_36.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CoeffEqZeroOfSumSmulEqZeroOfSeparating

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {Y A M : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] (P : (Y → A) → Prop) (h1 : P 1)
    (hmul : ∀ t t', P t → P t' → P (t * t')) (s : Finset Y)
    (hsep : ∀ y ∈ s, ∀ z ∈ s, y ≠ z → ∃ t, P t ∧ IsUnit (t y - t z))
    (a : Y → M) (h : ∀ t, P t → ∑ y ∈ s, t y • a y = 0) : ∀ y ∈ s, a y = 0 := by
  classical
  induction s using Finset.strongInduction generalizing a with
  | H s ih =>
    intro y₀ hy₀
    by_cases hz : ∃ z ∈ s, z ≠ y₀
    · obtain ⟨z, hzs, hzy⟩ := hz
      obtain ⟨u, hu, hunit⟩ := hsep y₀ hy₀ z hzs (Ne.symm hzy)

      set b : Y → M := fun y => (u y - u z) • a y with hb
      have hbrel : ∀ t, P t → ∑ y ∈ s.erase z, t y • b y = 0 := by
        intro t ht
        rw [Finset.sum_erase s (by simp [hb])]
        have e : ∀ y, t y • b y = (t * u) y • a y - u z • (t y • a y) := by
          intro y
          simp only [hb, Pi.mul_apply, smul_smul, ← sub_smul]
          congr 1
          ring
        simp only [e, Finset.sum_sub_distrib, ← Finset.smul_sum, h t ht, h (t * u) (hmul t u ht hu),
          smul_zero, sub_zero]
      have hsub : s.erase z ⊂ s := Finset.erase_ssubset hzs
      have key := ih (s.erase z) hsub
        (fun y hy w hw hne => hsep y (Finset.mem_of_mem_erase hy) w (Finset.mem_of_mem_erase hw) hne)
        b hbrel y₀ (Finset.mem_erase.mpr ⟨Ne.symm hzy, hy₀⟩)
      exact (hunit.smul_eq_zero).mp key
    · push Not at hz
      have := h 1 h1
      rw [Finset.sum_eq_single_of_mem y₀ hy₀ (fun z hz' hne => absurd (hz z hz') hne)] at this
      simpa using this
end GlobalTheory
