-- Prove2me | solution 1 for Formalism.IndefR.Fock.Final.fockNormO_lines
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:17:10.57926+00:00
-- url     : https://prove2.me/submissions/7a034f02-ff8f-43e5-b817-011558bc2063

import Definitions.hex_18.hex_40.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjInvOfReal
import Definitions.hex_44.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_TraceSingleMulSingle
import Definitions.hex_e1.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_IntegralTranslate
import Definitions.hex_57.hex_06.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_SquareNormIntegralNonneg
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_2d.hex_4c.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_DeltaPf
import Definitions.hex_c7.hex_59.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_NormDeltaLowOfFockDeltaLow
import Theorems.hex_b5.hex_bd.Thm_Formalism_IndefR_Fock_Final_fockNormO
import Theorems.hex_5e.hex_14.Thm_Formalism_IndefR_Eqv_lineAtExists_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.IndefR.Fock.Sk
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Final
open Formalism.IndefR.Datum
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.IndefR.Fock.Final
theorem _root_.solution (D : D7) :
    ∀ (ψ : AddChar (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF D.host.F) ℂ) (θ : Formalism.IndefR.Datum.InfFam D) (S T : Formalism.BasicNotions.TH.HSp D) sS sT BS BT
      (pS pT : D.what₂.Tau → ℕ), PairSetup ψ θ S T sS sT BS BT pS pT →
    ∀ (μ : MeasureTheory.Measure (Formalism.IndefR.Datum.WO S T)) (𝓕 : Set (Formalism.IndefR.Datum.WO S T)),
      Formalism.IndefR.Datum.IsCovolOne (Formalism.L2.Theta.ratL T S) μ 𝓕 →
      ∀ f : Formalism.IndefR.Datum.WO S T → ℂ, Formalism.IndefR.Datum.IsThetaFunO ψ S T f →
        (∀ τ, Formalism.IndefR.Datum.IsFockVacAt (Formalism.IndefR.Datum.heisO ψ S T) θ τ
          (Formalism.IndefR.Datum.cplxO (sS τ) (sT τ)) f) →
        ∀ P Q : MvPolynomial (Formalism.IndefR.Datum.FVar D T.rank S.rank) ℂ,
          ∫ w in 𝓕, Formalism.IndefR.Datum.pureTensorO ψ θ S T sS sT BS BT f P w *
              starRingEnd ℂ (Formalism.IndefR.Datum.pureTensorO ψ θ S T sS sT BS BT f Q w) ∂μ =
            Formalism.REAL.fockF P Q * ∫ w in 𝓕, f w * starRingEnd ℂ (f w) ∂μ :=
  fockNormO D (Formalism.IndefR.Eqv.lineAtExists_holds D)
end Formalism.IndefR.Fock.Final
