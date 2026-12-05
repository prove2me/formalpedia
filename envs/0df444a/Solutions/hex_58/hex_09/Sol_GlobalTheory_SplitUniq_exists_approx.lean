-- Prove2me | solution 1 for GlobalTheory.SplitUniq.exists_approx
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:44:38.466481+00:00
-- url     : https://prove2.me/submissions/94bb3af0-d828-43ff-ab74-dce5d589b5d6

import Definitions.hex_a0.hex_52.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SerFixOne
import Definitions.hex_c0.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteLevelAdelicSubset
import Definitions.hex_ef.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsReductionActionChosenPlaces
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_e7.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictPf
import Definitions.hex_3b.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmFieldSplitPlaceEqOfPlaceEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.AutomorphicEvaluation Formalism.IndefR.principalLevelFrame Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField ReciprocityTheory.Aut Formalism.AUTREP GlobalTheory.Mem.SRe GlobalTheory.LabPin
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LabPin.instCM
noncomputable section
open GlobalTheory GlobalTheory.SplitUniq
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
local notation3 "Lp" => maximalRealSubfield L
theorem solution (v : HeightOneSpectrum (𝓞 Lp)) (y d : v.adicCompletion Lp) (hd : d ≠ 0) :
    ∃ a : Lp, Valued.v (y - algebraMap Lp (v.adicCompletion Lp) a) < Valued.v d := by
  have hU : IsOpen {z : v.adicCompletion Lp | Valued.v (z - y) < Valued.v d} := by
    have h := (Valued.isOpen_ball (v.adicCompletion Lp) (Valued.v.restrict d)).preimage (continuous_sub_right y)
    convert h using 2 with z
    simp [Valuation.restrict_lt_iff]
  have hy : y ∈ {z : v.adicCompletion Lp | Valued.v (z - y) < Valued.v d} := by
    simp only [Set.mem_setOf_eq, sub_self, map_zero]
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hd)
  obtain ⟨z, hz, a, rfl⟩ := mem_closure_iff_nhds.mp (denseRange_algebraMap Lp v y) _ (hU.mem_nhds hy)
  refine ⟨a, ?_⟩
  rw [← Valuation.map_neg, neg_sub]
  exact hz
