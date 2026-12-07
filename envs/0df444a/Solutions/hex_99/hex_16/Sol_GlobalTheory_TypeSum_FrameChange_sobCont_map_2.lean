-- Prove2me | solution 2 for GlobalTheory.TypeSum.FrameChange.sobCont_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:23:49.673708+00:00
-- url     : https://prove2.me/submissions/b19088f5-cff7-48ab-a6d3-03d0cf8b2b5a

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_1e.hex_b7.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FinitePartTypes
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
import Definitions.hex_40.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqUniqueOfClassification_2cc76c1c64bb9e36
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_8d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasTypeAllAddOfEquiv
import Definitions.hex_c0.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddHsConjLe
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_fc.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MatrixCoefficientFrameChangeDiscreteSeries
import Theorems.hex_89.hex_f5.Thm_GlobalTheory_TypeSum_FrameChange_symm_intertwines
import Theorems.hex_dd.hex_bc.Thm_GlobalTheory_TypeSum_FrameChange_smooth_map
import Theorems.hex_29.hex_01.Thm_GlobalTheory_TypeSum_FrameChange_sobNorm_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open MeasureTheory Matrix Formalism.REAL GlobalTheory.SmoothGlob GlobalTheory.TypeSum
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.FrameChange
variable {n : ℕ} {ε : Fin n → Bool} {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {σ : Mx n → (H →L[ℂ] H)} {σ' : Mx n → (H' →L[ℂ] H')}
namespace GlobalTheory.TypeSum.FrameChange
theorem _root_.solution (U : H' ≃ₗᵢ[ℂ] H) (hU : ∀ g ∈ UJset ε, ∀ w, U (σ' g w) = σ g (U w)) {ℓ : H' →ₗ[ℂ] ℂ}
    (hℓ : Sobolev₂ (lieSet ε) σ' ℓ) :
    Sobolev₂ (lieSet ε) σ (ℓ ∘ₗ (U.symm.toLinearEquiv : H →ₗ[ℂ] H')) := by
  obtain ⟨S, C, hS, hb⟩ := hℓ
  refine ⟨S, C, hS, fun w hw => ?_⟩
  have hw' : SmoothVec (lieSet ε) σ' (U.symm w) := smooth_map U.symm (symm_intertwines U hU) hw
  have h1 := hb (U.symm w) hw'
  have e := sobNorm_map U hU hS (U.symm w)
  rw [LinearIsometryEquiv.apply_symm_apply] at e
  show ‖ℓ (U.symm w)‖ ≤ _
  rw [e]
  exact h1
end GlobalTheory.TypeSum.FrameChange
