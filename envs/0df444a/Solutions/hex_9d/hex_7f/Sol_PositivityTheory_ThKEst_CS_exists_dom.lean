-- Prove2me | solution 1 for PositivityTheory.ThKEst.CS.exists_dom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T22:54:01.498232+00:00
-- url     : https://prove2.me/submissions/fbe817e0-fd47-4216-944b-9b460604a55c

import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_7e.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_CoefSumA
import Definitions.hex_67.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IndicatorMemSBOfIsClopen
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_d6.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscreteSubgroupCountableAndExistsStrictFundamen
import Definitions.hex_fc.hex_79.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsNhdsZeroPrincipalEqZero
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_31.hex_27.Def_Development_WeilBound_ThetaLifts_FrameEstimates_CoefSumB
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_81.hex_03.Thm_GlobalTheory_discreteSubgroup_countable_and_exists_strict_fundamentalDomain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory.ThKEst.CS
variable (F : Type) [Field F] [NumberField F] (κ : Type)
variable {F κ}
variable [Fintype κ]
namespace PositivityTheory.ThKEst.CS
theorem _root_.solution {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (Γ : AddSubgroup G) [hd : DiscreteTopology Γ]
    (m : Measure G) : ∃ D, IsAddFundamentalDomain Γ D m := by
  let : MeasurableSpace (Multiplicative G) := inferInstanceAs (MeasurableSpace G)
  have : BorelSpace (Multiplicative G) := inferInstanceAs (BorelSpace G)
  have : SecondCountableTopology (Multiplicative G) := inferInstanceAs (SecondCountableTopology G)
  have : DiscreteTopology (AddSubgroup.toSubgroup Γ) := hd
  obtain ⟨-, D, hDm, hD⟩ :=
    GlobalTheory.discreteSubgroup_countable_and_exists_strict_fundamentalDomain (AddSubgroup.toSubgroup Γ)
  have hDm' : MeasurableSet (Multiplicative.ofAdd ⁻¹' D : Set G) := hDm
  refine ⟨_, IsAddFundamentalDomain.mk' hDm'.nullMeasurableSet fun x => ?_⟩
  obtain ⟨γ, hγ, huniq⟩ := hD (Multiplicative.ofAdd x)
  refine ⟨⟨γ.1.toAdd, γ.2⟩, hγ, fun g hg => ?_⟩
  have := huniq ⟨Multiplicative.ofAdd g.1, g.2⟩ hg
  exact Subtype.ext (congrArg (fun s : AddSubgroup.toSubgroup Γ => Multiplicative.toAdd s.1) this)
end PositivityTheory.ThKEst.CS
