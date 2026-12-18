-- Prove2me | solution 1 for GlobalTheory.T.lineModel_true_of_false
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T06:35:14.313364+00:00
-- url     : https://prove2.me/submissions/0c860182-73f8-44e0-bbb4-823c2bfe85bc

import Mathlib
import Definitions.hex_ca.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LineModelTrueOfFalse
import Definitions.hex_4c.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasPRatio
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_40.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LineModelTrueOfFalseStatement
import Theorems.hex_a0.hex_3c.Thm_GlobalTheory_HTLine_Twist_lineModel_true


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.HTLine
open Formalism.MainNotions.DIV.Cons (intO SCF)
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (Xo : ∀ l : Level H, Moduli Dw l) (p : ℕ) (W : ValuationSubring ℂ) (Y : LocalSystem Xo p W) (i₀ : Idx H p), p.Prime → (p : ℂ) ∈ W.nonunits → ∀ (Z : Mdl Y i₀) st (x : Letter Dw), HasPRatio Z st → Nonempty (LineModel Z false st x) → Nonempty (LineModel Z true st x) := by
  first | exact @GlobalTheory.HTLine.Twist.lineModel_true | exact GlobalTheory.HTLine.Twist.lineModel_true | (intros; apply GlobalTheory.HTLine.Twist.lineModel_true <;> assumption)
end _root_.GlobalTheory.T
