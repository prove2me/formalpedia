-- Prove2me | solution 1 for LateralTheory.EtaleTrace.Cov.JetSpan_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:00:00.634619+00:00
-- url     : https://prove2.me/submissions/1a8a8a07-f528-42fd-9df3-e153687c164f

import Definitions.hex_94.hex_e0.Def_Development_EtaleCohomology_EtaleTrace_LCoverCut
import Definitions.hex_40.hex_f4.Def_Development_EtaleCohomology_EtaleTrace_JetSpanPf
import Theorems.hex_80.hex_0b.Thm_LateralTheory_EtaleTrace_JetSpanPf_essFT
import Theorems.hex_80.hex_cf.Thm_LateralTheory_EtaleTrace_JetSpanPf_fst_mem
import Theorems.hex_60.hex_2a.Thm_LateralTheory_EtaleTrace_JetSpanPf_dall_mem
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
open LateralTheory.EtaleTrace.JetSpanPf
namespace LateralTheory.EtaleTrace.Cov
theorem _root_.solution : LateralTheory.EtaleTrace.Cov.JetSpan := by
  intro k K _ _ _ n v i hi hz
  refine ⟨?_, essFT v hz⟩
  rw [eq_top_iff]
  rintro ⟨x, ω⟩ -
  have hω : ω ∈ T (k := k) v := by
    have : (⊤ : Submodule K Ω[K⁄k]) ≤ T v := by
      rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
      rintro _ ⟨z, rfl⟩; exact dall_mem v i hi hz z
    exact this Submodule.mem_top
  have : ((x, ω) : K × Ω[K⁄k]) = (x, 0) + LinearMap.inr K K Ω[K⁄k] ω := by simp
  rw [this]
  exact Submodule.add_mem _ (fst_mem v i hi x) hω
end LateralTheory.EtaleTrace.Cov
