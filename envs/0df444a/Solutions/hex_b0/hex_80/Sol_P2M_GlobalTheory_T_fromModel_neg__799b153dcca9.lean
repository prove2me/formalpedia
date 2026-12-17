-- Prove2me | solution 1 for P2M_GlobalTheory_T_fromModel_neg__799b153dcca9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:13:50.844217+00:00
-- url     : https://prove2.me/submissions/6a67289e-6f10-4a22-98ad-c39d6cc5347f

import Mathlib
import Definitions.hex_2c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelNeg
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagFrame
import Definitions.hex_a7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelNegStatement
import Theorems.hex_62.hex_86.Thm_GlobalTheory_LineNorm_Neg_fromModel_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.LineNorm MonObj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (Δ : Y.Dv) (t : Y.X → Y.Fnˣ) (φ : PtFn Y), (∀ y, Δ.IsEqn y (t y)) → FromModel Y Δ t φ → FromModel Y (-Δ) (fun y => (t y)⁻¹) (fun v e y => -φ v e y) := by
  first | exact @GlobalTheory.LineNorm.Neg.fromModel_neg | exact GlobalTheory.LineNorm.Neg.fromModel_neg | (intros; apply GlobalTheory.LineNorm.Neg.fromModel_neg <;> assumption)
end _root_.GlobalTheory.T
