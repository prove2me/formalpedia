-- Prove2me | solution 1 for GlobalTheory.MinusculeCosetsProof.le_of_reduction_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:53:25.733138+00:00
-- url     : https://prove2.me/submissions/226d791a-81a6-4c0e-bc77-7e3bd559360a

import Mathlib
import Definitions.hex_a0.hex_7c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_LatticeCosetUniformizer
import Definitions.hex_65.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOfMemDoubleCosetK
import Theorems.hex_c0.hex_e4.Thm_GlobalTheory_MinusculeCosetsProof_mem_scaleBy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MinusculeCosetsProof
open Matrix IsLocalRing GlobalTheory.IndefiniteRowSideFullHecke.LatticeCosetUniformizer
variable {O F : Type} [CommRing O] [Field F] [Algebra O F] {n : ℕ}
variable [IsLocalRing O]
namespace GlobalTheory.MinusculeCosetsProof
theorem _root_.solution {ϖ : O} (hm : ∀ x ∈ maximalIdeal O, ϖ ∣ x)
    {L L' : Submodule O (Fin n → F)} (h1 : L ≤ stdLattice O F n)
    (h2 : scaleBy O ϖ (stdLattice O F n) ≤ L') (h : reduction O L ≤ reduction O L') : L ≤ L' := by
  intro x hx
  obtain ⟨v, rfl⟩ := h1 hx
  obtain ⟨v', hv', e⟩ := h (show (fun i => residue O (v i)) ∈ reduction O L from ⟨v, hx, rfl⟩)
  have : ∀ i, ∃ c, v i - v' i = ϖ * c := fun i => hm _ (by
    rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
    exact (congrFun e i).symm)
  choose c hc using this
  have hv : v = v' + ϖ • c := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hc i]
    ring
  rw [hv, map_add, map_smul]
  exact L'.add_mem hv' (h2 ((mem_scaleBy _ _ _).2 ⟨_, ⟨c, rfl⟩, rfl⟩))
end GlobalTheory.MinusculeCosetsProof
