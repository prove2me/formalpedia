-- Prove2me | solution 1 for GlobalTheory.CuspFixed.one_le_of_isIsot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:19:27.59155+00:00
-- url     : https://prove2.me/submissions/d8e79353-3f93-466e-882c-c471b260b863

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_f1.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsAutIdemElementary
import Definitions.hex_82.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExtAeEqContRep
import Definitions.hex_02.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealUnipotentRadicalEmbedsAdelicRadical
import Definitions.hex_ee.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilIntegralVanishingOfFibreIntegrals
import Definitions.hex_0d.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TruncatedLeastLatticeSizeBoundedBelowUnipotentRa
import Definitions.hex_69.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ReproducingFormulaFixedVectorModerateGrowthStatement
import Definitions.hex_65.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CuspidalOfConvolutionFixedModerateGrowth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder ContDiff
open GlobalTheory GlobalTheory.CuspFixed
namespace GlobalTheory.CuspFixed
theorem _root_.solution (I : AutInst) (W : Submodule I.E (Fin I.n → I.E)) (hW : I.IsIsot W) : 1 ≤ I.n := by
  rcases Nat.eq_zero_or_pos I.n with h0 | hpos
  · exfalso
    apply hW.1
    rw [Submodule.eq_bot_iff]
    intro x _
    funext i
    exact absurd i.isLt (by omega)
  · exact hpos
end GlobalTheory.CuspFixed
