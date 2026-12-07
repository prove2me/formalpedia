-- Prove2me | solution 1 for GlobalTheory.FockAdjoint.dRho_dag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:52:21.078516+00:00
-- url     : https://prove2.me/submissions/ac332b31-97f9-43f3-ab9a-1bee446308dd

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_bd.hex_91.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianAdjointLawsStandardCharacterStatement
import Definitions.hex_04.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_APlusComm
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasDerivAtZeroAndIsTheta
import Definitions.hex_64.hex_05.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharacterHalfSymplecticFormRealPoint
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_68.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LieAlgebrasAtPlaceActFockVectorsByFockOperators
import Definitions.hex_46.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsConjAdjointPullbackBijection
import Theorems.hex_83.hex_51.Thm_GlobalTheory_FockAdjoint_lineAt_adjO
import Theorems.hex_96.hex_ae.Thm_P2M_GlobalTheory_FinWeilO_IsLatRep_Heisenberg__2f799c0405e1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.FockAdjoint
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {S T : HSp D}
namespace GlobalTheory.FockAdjoint
theorem _root_.solution (hθ : IsInfFam θ) (L : AdjLaw ψ S T) (τ : D.what₂.Tau) (w : Matrix (Fin S.rank) (Fin T.rank) ℂ)
    (g : WO S T → ℂ) :
    dRho (heisO ψ T S) θ τ w (dag S T g) = dag S T (dRho (heisO ψ S T) θ τ (cdag S T τ w) g) := by
  funext x
  show deriv (fun t : ℝ => heisO ψ T S (lineAt θ τ w t) (dag S T g) x) 0 =
    starRingEnd ℂ (deriv (fun t : ℝ => heisO ψ S T (lineAt θ τ (cdag S T τ w) t) g (adjO S T x)) 0)
  have e : (fun t : ℝ => heisO ψ T S (lineAt θ τ w t) (dag S T g) x) =
      fun t => star (heisO ψ S T (lineAt θ τ (cdag S T τ w) t) g (adjO S T x)) := by
    funext t
    rw [L.Heisenberg₂, dag, lineAt_adjO hθ L]
    rfl
  rw [e, deriv.star]
  rfl
end GlobalTheory.FockAdjoint
