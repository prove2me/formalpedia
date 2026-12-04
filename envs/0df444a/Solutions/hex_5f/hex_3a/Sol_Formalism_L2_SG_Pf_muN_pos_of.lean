-- Prove2me | solution 1 for Formalism.L2.SG.Pf.muN_pos_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:11:15.091976+00:00
-- url     : https://prove2.me/submissions/259ee3d4-ab35-4ec7-8e9a-2153380d4973

import Mathlib
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_72.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FullExists
import Theorems.hex_88.hex_9b.Thm_Formalism_L2_SG_Pf_no_sub_ninf
import Theorems.hex_b4.hex_ff.Thm_Formalism_L2_SG_Pf_muN_pre

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Matrix
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hc : NOCount X u) {FN : Set X.B.I.Ginf} (hF : IsSFund X.B.I (NOinf X u) FN) :
    0 < X.muN u FN := by
  have hne := (X.muN_haar u).2.1
  have hcompl : X.muN u (X.NinfU u)ᶜ = 0 := (X.muN_haar u).2.2.1
  rw [pos_iff_ne_zero]
  intro h0
  apply hne
  have hsub : X.NinfU u ⊆ ⋃ s ∈ NOinf X u, (fun x => s * x) ⁻¹' FN := by
    intro x _
    obtain ⟨s, hs, hsx⟩ := hF.2.1 x
    exact Set.mem_biUnion hs hsx
  have hN : X.muN u (X.NinfU u) = 0 := by
    refine measure_mono_null hsub ?_
    refine (measure_biUnion_null_iff hc).2 fun s hs => ?_
    rw [muN_pre X u s (no_sub_ninf X u hs) hF.1]
    exact h0
  rw [← Measure.measure_univ_eq_zero]
  exact measure_mono_null (fun x _ => em (x ∈ X.NinfU u)) (measure_union_null hN hcompl)
end Formalism.L2.SG.Pf
