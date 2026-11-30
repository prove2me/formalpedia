-- Prove2me | solution 1 for GlobalTheory.CuspCore.continuous_phe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:39:49.83902+00:00
-- url     : https://prove2.me/submissions/95ef43b5-06ba-408e-88ea-c9537bcac70d

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_f1.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsAutIdemElementary
import Definitions.hex_82.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExtAeEqContRep
import Definitions.hex_18.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegrablePhStatement
import Definitions.hex_e9.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealUnipotentRadicalEmbedsAdelicRadicalStatement
import Definitions.hex_c0.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilIntegralVanishingOfFibreIntegralsStatement
import Definitions.hex_75.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ReproducingFormulaDiscreteSeriesTestGrowthStatement
import Definitions.hex_20.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TruncatedLeastLatticeSizeBoundedBelowUnipotentRaStatement
import Definitions.hex_05.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CuspidalOfUnipotentFibreIntegralsVanish
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_e0.hex_3f.Thm_GlobalTheory_RightRegFund_Good_mul
import Theorems.hex_a8.hex_fd.Thm_GlobalTheory_UnipApprox_Cond_mul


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
open GlobalTheory GlobalTheory.CuspCore
namespace GlobalTheory.CuspCore
theorem _root_.solution (B : RowsAut) (d : InfinitePlace B.I.F → ℝ) (hd : IsDSData B d) : Continuous (phe B d) := by
  have hcoef : ∀ v, Continuous (fun g : B.I.Ginf => ⟪B.w v, B.σ v (uMat (g v)) (B.w v)⟫_ℂ) := by
    intro v
    obtain ⟨-, ⟨-, -, ⟨-, -, hcont⟩, -⟩, -⟩ := hd v
    have hu : Continuous (fun g : UJ (B.I.ε v) => uMat g) :=
      Units.continuous_val.comp continuous_subtype_val
    have hin : ∀ g : UJ (B.I.ε v), uMat g ∈ UJset (B.I.ε v) := fun g => g.2
    have h1 : Continuous (fun g : UJ (B.I.ε v) => B.σ v (uMat g) (B.w v)) :=
      (hcont (B.w v)).comp_continuous hu hin
    exact continuous_const.inner (h1.comp (continuous_apply v))
  obtain ⟨hlc, -⟩ := B.e_adm
  have hph : Continuous (ph B d) := by
    unfold GlobalTheory.Count.ph
    exact continuous_const.mul ((continuous_finsetProd _ fun v _ => hcoef v).star)
  unfold GlobalTheory.Count.phe
  exact (hph.comp continuous_fst).mul (hlc.continuous.comp continuous_snd)
end GlobalTheory.CuspCore
