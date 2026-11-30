-- Prove2me | solution 1 for LateralTheory.E.ChartGeoPf.rangeKer_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:56:21.830864+00:00
-- url     : https://prove2.me/submissions/a28d37fc-447c-4837-be43-c5e93e87752d

import Definitions.hex_d5.hex_24.Def_Development_EtaleCohomology_EtaleSheaves_ChartGeoGlue
import Definitions.hex_65.hex_6f.Def_Development_EtaleCohomology_EtaleSheaves_ChartGeoPf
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
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.ChartGeoPf
namespace LateralTheory.E.ChartGeoPf
theorem _root_.solution : RangeKer := by
  intro X Z ι _ V hV y
  have hy : hV.fromSpec y ∈ V := by
    have h := hV.range_fromSpec
    exact (show hV.fromSpec y ∈ (V : Set X) from h ▸ Set.mem_range_self y)
  have hcl : closure (Set.range ι) = Set.range ι := ι.isClosedEmbedding.isClosed_range.closure_eq
  have key : ∀ f : Γ(X, V), hV.fromSpec y ∈ X.basicOpen f ↔ f ∉ (show PrimeSpectrum Γ(X, V) from y).asIdeal := by
    intro f
    show y ∈ hV.fromSpec ⁻¹ᵁ X.basicOpen f ↔ _
    rw [hV.fromSpec_preimage_basicOpen]
    rfl
  rw [← hcl, ← Scheme.Hom.support_ker, SetLike.mem_coe, Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨V, hV⟩) hy,
    Scheme.Hom.ker_apply, Scheme.mem_zeroLocus_iff]
  simp only [key, not_not]
  rfl
end LateralTheory.E.ChartGeoPf
