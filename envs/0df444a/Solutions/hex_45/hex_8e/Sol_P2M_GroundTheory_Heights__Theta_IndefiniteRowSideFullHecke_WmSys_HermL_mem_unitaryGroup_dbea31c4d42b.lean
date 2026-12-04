-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_IndefiniteRowSideFullHecke_WmSys_HermL_mem_unitaryGroup_dbea31c4d42b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:32:36.527886+00:00
-- url     : https://prove2.me/submissions/3290f0d5-8978-4d51-9fbe-01a27207f1cb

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
variable (F E : Type*) [Field F] [CommRing E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
variable (A : Type*) [AddCommGroup A] [Module E A]
variable {F E A}
open GroundTheory.Heights₂.Theta.IndefiniteRowSideFullHecke.WmSys.HermL
namespace GroundTheory.Heights₂.Theta.IndefiniteRowSideFullHecke.WmSys.HermL
theorem _root_.solution {h : HermL F E A} {g : A ≃ₗ[E] A} :
    g ∈ h.unitaryGroup ↔ ∀ x y, h.form (g x) (g y) = h.form x y := Iff.rfl
end GroundTheory.Heights₂.Theta.IndefiniteRowSideFullHecke.WmSys.HermL
