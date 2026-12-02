-- Prove2me | solution 1 for CrystallineSemistableComparison.connectedSpace_pullback_of_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:41:19.063985+00:00
-- url     : https://prove2.me/submissions/c72e9be6-3a8b-43c6-98c6-3eee451b00e7

import Mathlib
import Definitions.hex_1f.hex_2a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_IsOpenConnectedComponentOfNoetherianSpace
import Definitions.hex_3f.hex_c4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_RelDim
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_56.hex_28.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_ConnectedSpacePullbackOfIsIntegral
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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open CrystallineSemistableComparison
namespace CrystallineSemistableComparison
theorem _root_.solution {O : Type} [CommRing O] [IsDomain O] {X T : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of O)) (j : T ⟶ Spec (CommRingCat.of O)) [IsOpenImmersion j] [Nonempty T]
    [IsIntegral X] (hp : GeneralizingMap p) : ConnectedSpace ↥(pullback p j) := by
  have hne : Nonempty ↥(pullback p j) := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    have hη : genericPoint (Spec (CommRingCat.of O)) ⤳ p x := genericPoint_specializes _
    obtain ⟨x', -, hx'⟩ := hp hη
    have hmem : genericPoint (Spec (CommRingCat.of O)) ∈ Set.range j := by
      obtain ⟨t⟩ := (inferInstance : Nonempty T)
      exact ((genericPoint_spec (Spec (CommRingCat.of O))).mem_open_set_iff j.isOpenEmbedding.isOpen_range).mpr
        ⟨j t, trivial, t, rfl⟩
    obtain ⟨t, ht⟩ := hmem
    obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback x' t (hx'.trans ht.symm)
    exact ⟨z⟩
  have hirr : IsPreirreducible (Set.univ : Set ↥(pullback p j)) := by
    have h := (IrreducibleSpace.isIrreducible_univ X).2.preimage (pullback.fst p j).isOpenEmbedding
    simpa using h
  have : PreirreducibleSpace ↥(pullback p j) := ⟨hirr⟩
  have : IrreducibleSpace ↥(pullback p j) := ⟨hne⟩
  infer_instance
end CrystallineSemistableComparison
