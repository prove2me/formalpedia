-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_WmSysEquiv_addEquivAddHaarChar_eq_absF_det_16728f0a45c5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:53:29.245421+00:00
-- url     : https://prove2.me/submissions/b8b982e2-693f-44a1-9035-2802d4d2d2f0

import Mathlib
import Definitions.hex_f5.hex_37.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_WeilPolarization_WmSysObjects
import Definitions.hex_99.hex_fa.Def_GroundTheory_HeightsAndTheta_Theta_SchroedingerTranslates_ExistsInverseFontaineElementMemFilNegOne
import Definitions.hex_9b.hex_6c.Def_GroundTheory_HeightsAndTheta_Theta_LocallyCompactField_Countability
import Definitions.hex_b2.hex_c4.Def_GroundTheory_HeightsAndTheta_Theta_SchroedingerTranslates_WmSysEquivDet
import Theorems.hex_51.hex_88.Thm_P2M_GroundTheory_Heights__Theta_WmSysEquiv_addEquivAddHaarChar_conj_47ce678835b2
import Theorems.hex_6f.hex_fe.Thm_P2M_GroundTheory_Heights__Theta_WmSysEquiv_piChar_eq_475e8e4d0fae
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_7b.hex_97.Thm_P2M_GroundTheory_Heights__Theta_locField_secondCountable_3caae9477f1d
import Theorems.hex_00.hex_65.Thm_P2M_GroundTheory_Heights__Theta_locField_sigmaCompactSpace_3d78a5bf45ec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Heights₂.Theta.WmSysEquiv
open MeasureTheory Measure Topology Filter Set
open scoped NNReal ENNReal Pointwise
set_option linter.unusedSectionVars false
namespace GroundTheory.Heights₂.Theta.WmSysEquiv
theorem _root_.solution {F : Type*} [Field F] [TopologicalSpace F]
    [IsTopologicalRing F] [LocallyCompactSpace F] [T2Space F] (hF : ¬ DiscreteTopology F)
    {X : Type*} [AddCommGroup X] [Module F X] [FiniteDimensional F X] [TopologicalSpace X]
    [IsModuleTopology F X] [MeasurableSpace X] [BorelSpace X] [IsTopologicalAddGroup X]
    [LocallyCompactSpace X] (L : X ≃ₗ[F] X) (H : X ≃ₜ+ X) (hH : ∀ x, H x = L x) :
    addEquivAddHaarChar H = IndefiniteRowSideFullHecke.WmSys.absF (LinearMap.det (L : X →ₗ[F] X)) := by
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  have := locField_sigmaCompactSpace hF
  have := locField_secondCountable hF
  have := IsModuleTopology.toContinuousAdd F X
  let b₀ : X ≃ₗ[F] (Fin (Module.finrank F X) → F) := (Module.finBasis F X).equivFun
  let b : X ≃ₜ+ (Fin (Module.finrank F X) → F) :=
    { b₀.toAddEquiv with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap b₀.toLinearMap
      continuous_invFun := b₀.symm.toLinearMap.continuous_on_pi }
  let L' : (Fin (Module.finrank F X) → F) ≃ₗ[F] (Fin (Module.finrank F X) → F) :=
    b₀.symm.trans (L.trans b₀)
  have hconj : (b.symm.trans H).trans b = piHomeo L' := ContinuousAddEquiv.ext fun y => by
    change b₀ (H (b₀.symm y)) = b₀ (L (b₀.symm y))
    rw [hH]
  have hdet : LinearMap.det (L' : (Fin (Module.finrank F X) → F) →ₗ[F] _) =
      LinearMap.det (L : X →ₗ[F] X) := LinearMap.det_conj (L : X →ₗ[F] X) b₀
  rw [← addEquivAddHaarChar_conj b H, hconj, ← hdet]
  exact piChar_eq L'
end GroundTheory.Heights₂.Theta.WmSysEquiv
