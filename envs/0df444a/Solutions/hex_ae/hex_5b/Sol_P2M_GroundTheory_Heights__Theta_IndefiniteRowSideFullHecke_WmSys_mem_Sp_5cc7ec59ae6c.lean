-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_IndefiniteRowSideFullHecke_WmSys_mem_Sp_5cc7ec59ae6c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:32:58.252678+00:00
-- url     : https://prove2.me/submissions/38dca3ec-4b4b-4fc1-bb38-f64f510f4f43

import Mathlib
import Definitions.hex_0d.hex_1f.Def_GroundTheory_AutomorphicForms_HermitianSpaces
import Definitions.hex_f0.hex_40.Def_GroundTheory_HeightsAndTheta_Theta_GaussianExample
import Definitions.hex_89.hex_18.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourier
import Definitions.hex_de.hex_84.Def_GroundTheory_GlobalFields_TateThesis_GaussianSchwartz
import Definitions.hex_99.hex_fa.Def_GroundTheory_HeightsAndTheta_Theta_SchroedingerTranslates_ExistsInverseFontaineElementMemFilNegOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta GroundTheory.Heights₂.Theta.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Theta.IndefiniteRowSideFullHecke.WmSys
open GroundTheory.Automorphic GroundTheory.Heights₂.Theta MeasureTheory TensorProduct NumberField
open scoped NNReal ENNReal SchwartzMap NumberField.AdeleRing
noncomputable section
variable {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
namespace GroundTheory.Heights₂.Theta.IndefiniteRowSideFullHecke.WmSys
theorem _root_.solution {ω : LinearMap.BilinForm R W} {g : W ≃ₗ[R] W} :
    g ∈ Sp ω ↔ ∀ w w', ω (g w) (g w') = ω w w' := Iff.rfl
end GroundTheory.Heights₂.Theta.IndefiniteRowSideFullHecke.WmSys
