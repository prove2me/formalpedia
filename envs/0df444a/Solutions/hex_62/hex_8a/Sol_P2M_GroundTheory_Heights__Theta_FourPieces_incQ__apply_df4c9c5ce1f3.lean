-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_FourPieces_incQ__apply_df4c9c5ce1f3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:31:31.329477+00:00
-- url     : https://prove2.me/submissions/00e479bd-f17a-4df2-a529-e4952face503

import Mathlib
import Definitions.hex_70.hex_06.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_WeilPolarization_StdFormOneNondegenerate
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Definitions.hex_59.hex_16.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierTheta
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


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
variable {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
variable {P₁ P₂ Q₁ Q₂ : Type*} [AddCommGroup P₁] [Module R P₁] [AddCommGroup P₂] [Module R P₂]
  [AddCommGroup Q₁] [Module R Q₁] [AddCommGroup Q₂] [Module R Q₂]
open GroundTheory.Heights₂.Theta.FourPieces
variable {ω : LinearMap.BilinForm R W}
namespace GroundTheory.Heights₂.Theta.FourPieces
theorem _root_.solution (F : FourPieces ω P₁ P₂ Q₁ Q₂) (q : Q₂) :
    F.incQ₂ q = F.e.symm ((0, 0), (0, q)) := rfl
end GroundTheory.Heights₂.Theta.FourPieces
