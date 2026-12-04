-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_FourPieces_adelicPairing__tmul_16030b8ea9d2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:59:53.087995+00:00
-- url     : https://prove2.me/submissions/0fb8f566-8ae8-45c8-a9d3-f821a2e11b25

import Mathlib
import Definitions.hex_70.hex_06.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_WeilPolarization_StdFormOneNondegenerate
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Definitions.hex_59.hex_16.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierTheta
import Theorems.hex_a6.hex_35.Thm_P2M_GroundTheory_Heights__Theta_FourPieces_form_incP__incQ__a7042d7c8ba2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Global NumberField MeasureTheory TensorProduct
open scoped NumberField.AdeleRing ComplexOrder
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
variable {K}
variable {W P₁ P₂ Q₁ Q₂ : Type*} [AddCommGroup W] [Module K W]
  [AddCommGroup P₁] [Module K P₁] [AddCommGroup P₂] [Module K P₂]
  [AddCommGroup Q₁] [Module K Q₁] [AddCommGroup Q₂] [Module K Q₂]
open GroundTheory.Heights₂.Theta.FourPieces
variable {ω : LinearMap.BilinForm K W}
namespace GroundTheory.Heights₂.Theta.FourPieces
theorem _root_.solution (F : FourPieces ω P₁ P₂ Q₁ Q₂) (a a' : 𝔸[K]) (p : P₂) (q : Q₂) :
    F.adelicPairing₂ (a ⊗ₜ p) (a' ⊗ₜ q) = algebraMap K 𝔸[K] (F.a₂ p q) * (a * a') := by
  rw [adelicPairing₂, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
    LinearMap.BilinForm.baseChange_tmul, form_incP₂_incQ₂, Algebra.smul_def]
end GroundTheory.Heights₂.Theta.FourPieces
