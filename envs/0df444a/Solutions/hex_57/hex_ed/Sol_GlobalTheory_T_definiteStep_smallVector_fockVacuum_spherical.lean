-- Prove2me | solution 1 for GlobalTheory.T.definiteStep_smallVector_fockVacuum_spherical
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-11T05:02:13.391024+00:00
-- url     : https://prove2.me/submissions/1c5af299-7b13-44cd-b393-5d1e36ae3313

import Mathlib
import Definitions.hex_4f.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DefiniteStepSmallVectorFockVacuumSpherical
import Definitions.hex_eb.hex_49.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PrinInf
import Definitions.hex_c0.hex_60.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsThetaFam
import Definitions.hex_be.hex_8f.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SkewGramHalfModule
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLPartialContinuationHolds
import Definitions.hex_3b.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DefiniteStepSmallVectorFockVacuumSphericalStatement
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_9b.hex_5a.Thm_GlobalTheory_Core_Rk_SmallVac_smallVec_vac_sph


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec)
open GlobalTheory.Mem.Th (CptF)
open GlobalTheory.Core.Rk.IP
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.Exh GlobalTheory.RegSW
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (A H : HSp D) (χA : (AE D)ˣ →* Circle) (om : WRep A H) (sA : RealMat A) (sH : RealMat H), IsInfFam θ → (∃ η, GlobalTheory.WeilParts.IsEtaTilde D η) → IsWeilDatumO ψ A H χA 1 om → (∀ τ, IsCartanInv (gramAt D A τ) (sA τ)) → (∀ τ, IsCartanInv (gramAt D H τ) (sH τ)) → A.rank ≤ H.rank → ∀ (β : GL (Fin A.rank) (Formalism.IndefR.Lev.EAf D)) (Z : Finset (Formalism.L2.DIV.Pl D.host.E)), Places A β Z → ∀ (βH : GL (Fin H.rank) (Formalism.IndefR.Lev.EAf D)) (f₀ f : WO A H → ℂ), Formalism.L2.DIV.IsFrame βH (frameLat H) → IsStepVecOf ψ θ A H sA sH (frameLat A) (frameLat H) β βH (prinDat A Z) (fun _ => 1) ∅ (fun _ => 1) f₀ f → IsThetaFunO ψ A H f ∧ f ≠ 0 ∧ (∀ τ, IsFockVacAt (heisO ψ A H) θ τ (cplxO (sA τ) (sH τ)) f) ∧ IsSphOff ψ A H (frameLat A) (frameLat H) (under Z) f := by
  first | exact @GlobalTheory.Core.Rk.SmallVac.smallVec_vac_sph | exact GlobalTheory.Core.Rk.SmallVac.smallVec_vac_sph | (intros; apply GlobalTheory.Core.Rk.SmallVac.smallVec_vac_sph <;> assumption)
end _root_.GlobalTheory.T
