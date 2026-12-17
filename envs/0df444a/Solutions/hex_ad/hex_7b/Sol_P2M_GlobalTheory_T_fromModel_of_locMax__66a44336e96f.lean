-- Prove2me | solution 1 for P2M_GlobalTheory_T_fromModel_of_locMax__66a44336e96f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:13:55.699471+00:00
-- url     : https://prove2.me/submissions/bd58c261-8760-4905-ae7f-4df9e7b7e741

import Mathlib
import Definitions.hex_5c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelOfLocMax
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagFrame
import Definitions.hex_e9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelOfLocMaxStatement
import Theorems.hex_d6.hex_1e.Thm_GlobalTheory_LineNorm_Glue_fromModel_of_locMax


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
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (M : GlobalTheory.TrueGeo.Model Y) (Δ : Y.Dv) (t : Y.X → Y.Fnˣ) (φ : PtFn Y), (∀ y, Δ.IsEqn y (t y)) → (∀ z, LocMax M t φ z) → FromModel Y Δ t φ := by
  first | exact @GlobalTheory.LineNorm.Glue.fromModel_of_locMax | exact GlobalTheory.LineNorm.Glue.fromModel_of_locMax | (intros; apply GlobalTheory.LineNorm.Glue.fromModel_of_locMax <;> assumption)
end _root_.GlobalTheory.T
