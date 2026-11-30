-- Prove2me | solution 1 for MassDataIdxSteps.imA_kpp_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:29:07.932273+00:00
-- url     : https://prove2.me/submissions/c61b6403-36d6-48db-a0a1-ab74bf8bf66b

import Definitions.hex_94.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ReductionImageOfLocalMod
import Definitions.hex_ca.hex_d6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocIdxLift
import Definitions.hex_fe.hex_ec.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImAVecVMulVec
import Theorems.hex_bd.hex_cb.Thm_MassDataIdxSteps_imA_inMod_loc
import Theorems.hex_38.hex_17.Thm_MassDataIdxSteps_imA_vecV_mulVec
import Theorems.hex_df.hex_10.Thm_PI_MassDataKppVolLemmas_Bridge_mem_Kf_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge MassDataIdxStIm PI.MassDataKppVolLemmas
open scoped TensorProduct Matrix
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I)
namespace MassDataIdxSteps
theorem _root_.solution (p : TypX X) : KppX X hb p ⊆ {y | y ∈ KvX X p ∧ LocCong X p y} := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  have hx' : x ∈ X.B.I.Kset ∧ K2cong X.B.I X.B.g X.e0 X.z0 X.bw x := hx
  obtain ⟨hxK, h1, h2, h3⟩ := hx'
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hK := (Bridge_mem_Kf_iff X.B.I hb x).mpr hxK
    rw [Kf, Subgroup.mem_iInf] at hK
    exact hK p.1
  · intro a
    have h := imA_inMod_loc X p _ _ _ (h1 a)
    rw [imA_vecV_mulVec X hb, Set.image_image] at h
    exact h
  · have h := imA_inMod_loc X p _ _ _ h2
    rw [imA_vecV_mulVec X hb, ← Set.range_comp] at h
    exact h
  · intro i
    have h := imA_inMod_loc X p _ _ _ (h3 i)
    rw [imA_vecV_mulVec X hb, Set.image_union, Set.image_image, ← Set.range_comp] at h
    exact h
end MassDataIdxSteps
