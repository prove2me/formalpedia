-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_relIndex_ne_zero_ecb0ef6096a1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:15:51.243228+00:00
-- url     : https://prove2.me/submissions/bf183d28-b373-4081-af8b-a9421cfbaa71

import Mathlib
import Definitions.hex_4a.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNestedLattice
import Definitions.hex_ab.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChangeOfLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Asymptotics
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChangeOfLattice
variable {Ω : Type} [Field Ω] [CharZero Ω] {J : Type} [Fintype J]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ChangeOfLattice
theorem _root_.solution {H K : Submodule ℤ Ω} (hK : K.FG) {N : ℤ} (hN : N ≠ 0) (h : ∀ k ∈ K, N • k ∈ H) :
    H.toAddSubgroup.relIndex K.toAddSubgroup ≠ 0 := by
  rw [AddSubgroup.relIndex]
  have : AddGroup.FG K.toAddSubgroup :=
    (AddGroup.fg_iff_addSubgroup_fg _).2 ((Submodule.fg_iff_addSubgroup_fg K).1 hK)
  have : Module.Finite ℤ (K.toAddSubgroup ⧸ H.toAddSubgroup.addSubgroupOf K.toAddSubgroup) :=
    Module.Finite.iff_addGroup_fg.2 inferInstance
  have : Finite (K.toAddSubgroup ⧸ H.toAddSubgroup.addSubgroupOf K.toAddSubgroup) := by
    refine Module.finite_of_fg_torsion _ fun q => ?_
    induction q using QuotientAddGroup.induction_on with
    | H k =>
      refine ⟨⟨N, mem_nonZeroDivisors_of_ne_zero hN⟩, ?_⟩
      show N • (k : K.toAddSubgroup ⧸ H.toAddSubgroup.addSubgroupOf K.toAddSubgroup) = 0
      rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
      exact h k k.2
  exact AddSubgroup.index_ne_zero_of_finite
end GroundTheory.Heights₂.Heights.HilbertSamuel.ChangeOfLattice
