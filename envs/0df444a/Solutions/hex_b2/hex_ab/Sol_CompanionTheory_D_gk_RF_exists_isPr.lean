-- Prove2me | solution 1 for CompanionTheory.D.gk.RF.exists_isPr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:32:14.834332+00:00
-- url     : https://prove2.me/submissions/ea45a43c-d36c-4db3-92c3-07a8794ae9ae

import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_f2.hex_73.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_RealParabolicDecomposition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology Filter
open scoped ComplexOrder
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF
open Formalism.MainNotions.S Formalism.REAL
variable {n : ℕ} {J : Matrix (Fin n) (Fin n) ℂ} {W : Submodule ℂ (Fin n → ℂ)}
namespace CompanionTheory.D.gk.RF
theorem _root_.solution (W : Submodule ℂ (Fin n → ℂ)) : ∃ p, IsPr W p := by
  let e := WithLp.linearEquiv 2 ℂ (Fin n → ℂ)
  let K : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := W.comap (e : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] (Fin n → ℂ))
  let P : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) := K.starProjection
  have hP : ∀ z, Matrix.toEuclideanLin.symm P *ᵥ z = (P (WithLp.toLp 2 z)).ofLp := fun z => by
    conv_rhs => rw [← Matrix.toEuclideanLin.apply_symm_apply P]
    rfl
  refine ⟨Matrix.toEuclideanLin.symm P, ?_, fun z => ?_, fun w hw => ?_⟩
  · refine Matrix.isHermitian_iff_isSymmetric.2 ?_
    rw [LinearEquiv.apply_symm_apply]
    exact K.starProjection_isSymmetric
  · rw [hP]; exact K.starProjection_apply_mem _
  · rw [hP]
    exact congrArg WithLp.ofLp (Submodule.starProjection_eq_self_iff.2 (show WithLp.toLp 2 w ∈ K from hw))
end CompanionTheory.D.gk.RF
