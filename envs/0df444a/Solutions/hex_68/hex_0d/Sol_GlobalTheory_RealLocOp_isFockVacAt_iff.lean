-- Prove2me | solution 1 for GlobalTheory.RealLocOp.isFockVacAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T11:57:56.133723+00:00
-- url     : https://prove2.me/submissions/73d61335-0fb0-4628-9ab7-3820408ed3d8

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_fa.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralEqOfNorms
import Definitions.hex_31.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FderivCompress
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_2f.hex_87.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VacuumProjectorRangeAnnihilatedStatement
import Definitions.hex_35.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEuclideanCoordsHermitianCartanInvolutionStatement
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CmTypeRestrictRealSubfieldInfinitePlaceBijective
import Definitions.hex_15.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_InfAdeleTensorBijective
import Definitions.hex_9e.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorVacuumEqSmulBasePointStatement
import Definitions.hex_bf.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergSmoothRapidSuperpositionTranslatesStatement
import Definitions.hex_6a.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalFactorRealPlaceEqHeisenbergIntegralBase
import Theorems.hex_11.hex_7a.Thm_GlobalTheory_RealLocOp_coe_dH_atPl
import Theorems.hex_fe.hex_a9.Thm_GlobalTheory_RealWeil_ev_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RealLocOp
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open GlobalTheory.RealWeil GlobalTheory.Mem.Lift GlobalTheory.FockCompare GlobalTheory.OrientedHeis
open scoped TensorProduct ComplexOrder Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
namespace GlobalTheory.RealLocOp
theorem _root_.solution (h : Chart θ σ) (hψ : IsStdChar D ψ (-1)) {G : BB ψ S T}
    (hG : GlobalTheory.RealWeil.Sm (rhoV hψ σ S T) G) (τ : D.what₂.Tau)
    (J : Matrix (Fin T.rank) (Fin S.rank) ℂ → Matrix (Fin T.rank) (Fin S.rank) ℂ) :
    IsFockVacAt (heisO ψ S T) θ τ J G.1 ↔ ∀ y,
      dH (rhoV hψ σ S T) (atPl τ y) G + Complex.I • dH (rhoV hψ σ S T) (atPl τ (J y)) G = 0 := by
  refine forall_congr' fun y => ?_
  have e : ∀ w, ev _ _ w (dH (rhoV hψ σ S T) (atPl τ y) G + Complex.I • dH (rhoV hψ σ S T) (atPl τ (J y)) G) =
      annih (heisO ψ S T) θ τ J y G.1 w := fun w => by
    rw [map_add, map_smul, coe_dH_atPl h hψ hG, coe_dH_atPl h hψ hG]
    rfl
  refine ⟨fun hv => QB_ext fun w => ?_, fun hv => funext fun w => ?_⟩
  · rw [← ev_apply, e, hv]
    rfl
  · rw [← e, hv, map_zero]
    rfl
end GlobalTheory.RealLocOp
