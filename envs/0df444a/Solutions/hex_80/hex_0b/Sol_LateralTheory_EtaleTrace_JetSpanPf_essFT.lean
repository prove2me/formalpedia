-- Prove2me | solution 1 for LateralTheory.EtaleTrace.JetSpanPf.essFT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:39:01.474144+00:00
-- url     : https://prove2.me/submissions/7d900d21-5a5c-4572-a8ef-ae12cee276e7

import Definitions.hex_94.hex_e0.Def_Development_EtaleCohomology_EtaleTrace_LCoverCut
import Definitions.hex_40.hex_f4.Def_Development_EtaleCohomology_EtaleTrace_JetSpanPf
import Theorems.hex_53.hex_e0.Thm_LateralTheory_EtaleTrace_JetSpanPf_aeval_mem_adj
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open MvPolynomial
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.JetSpanPf
variable {k K : Type} [Field k] [Field K] [Algebra k K]
namespace LateralTheory.EtaleTrace.JetSpanPf
theorem _root_.solution {n : ℕ} (v : Fin n → K)
    (hz : ∀ z : K, ∃ f g : MvPolynomial (Fin n) k, z = aeval v g / aeval v f) :
    Algebra.EssFiniteType k K := by
  classical
  rw [Algebra.essFiniteType_iff]
  refine ⟨Finset.univ.image v, fun z => ?_⟩
  have hs : ((Finset.univ.image v : Finset K) : Set K) = Set.range v := by simp
  rw [hs]
  obtain ⟨f, g, rfl⟩ := hz z
  by_cases h : aeval v f = 0
  · refine ⟨1, Subalgebra.one_mem _, isUnit_one, ?_⟩
    simp [h]
  · refine ⟨aeval v f, aeval_mem_adj v f, IsUnit.mk0 _ h, ?_⟩
    rw [div_mul_cancel₀ _ h]; exact aeval_mem_adj v g
end LateralTheory.EtaleTrace.JetSpanPf
