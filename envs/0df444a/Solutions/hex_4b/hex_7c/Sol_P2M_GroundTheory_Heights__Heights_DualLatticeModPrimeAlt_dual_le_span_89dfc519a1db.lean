-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_DualLatticeModPrimeAlt_dual_le_span_89dfc519a1db
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:06:20.841635+00:00
-- url     : https://prove2.me/submissions/3af967ae-bbf2-4938-a132-555d7ba2abaf

import Mathlib
import Definitions.hex_d7.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualLatticeModPrime
import Definitions.hex_af.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualLatticeIndex
import Definitions.hex_c2.hex_3a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualLatticeModPrime
import Theorems.hex_d9.hex_54.Thm_UpperTheory_Reformulated_B_BoxBounds_exists_box_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open NumberField
open scoped nonZeroDivisors
noncomputable section
open GroundTheory.Heights₂.Heights.DualLatticeModPrimeAlt
variable {K : Type} [Field K] [NumberField K] {i : ℕ}
namespace GroundTheory.Heights₂.Heights.DualLatticeModPrimeAlt
theorem _root_.solution (F : HermLattice K i) :
    ∃ u : Fin i → Fin i → K, DualLatticeIndexAlt.dual F.lattice ≤ Submodule.span (𝓞 K) (Set.range u) := by
  obtain ⟨e, he0, hle⟩ := DualLatticeIndexAlt.exists_box_le F.lattice F.span_eq
  have heK : algebraMap (𝓞 K) K e ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr he0
  refine ⟨fun j => Pi.single j (algebraMap (𝓞 K) K e)⁻¹, fun x hx => ?_⟩
  have hx' := DualLatticeIndexAlt.dual_anti hle hx
  rw [DualLatticeIndexAlt.dual_box heK, DualLatticeIndexAlt.mem_box] at hx'
  choose a ha using hx'
  have e1 : x = ∑ j, a j • (Pi.single j (algebraMap (𝓞 K) K e)⁻¹ : Fin i → K) := by
    ext l
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact (ha l).symm
  rw [e1]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
end GroundTheory.Heights₂.Heights.DualLatticeModPrimeAlt
