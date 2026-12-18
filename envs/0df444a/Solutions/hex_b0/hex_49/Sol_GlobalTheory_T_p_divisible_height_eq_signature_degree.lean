-- Prove2me | solution 1 for GlobalTheory.T.p_divisible_height_eq_signature_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-17T22:51:36.628353+00:00
-- url     : https://prove2.me/submissions/8a6d4632-f6f1-4c13-aac5-f654d07ac135

import Mathlib
import Definitions.hex_e9.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleHeightEqSignatureDegree
import Mathlib
import Definitions.hex_33.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSuccPow
import Definitions.hex_38.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleHeightEqSignatureDegreeStatement
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_07.hex_3c.Thm_GlobalTheory_GroupBplus_Closed_height_eq_lattice_rank
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PDiv GlobalTheory.PDivGroup WithConv
open GlobalTheory.DeRham (spOver spOver_comp)
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Closed
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {t : SAB H (Sp k)} {p : ℕ} [Fact p.Prime] {GG : PDivGroup p k} (tw : GG.TorsionTower t.G) (I : GeomTate Dw t), GG.height = 2 * (Module.finrank ℚ E / 2 * (Dw.p + Dw.q)) := by
  first | exact @GlobalTheory.GroupBplus.Closed.height_eq_lattice_rank | exact GlobalTheory.GroupBplus.Closed.height_eq_lattice_rank | (intros; apply GlobalTheory.GroupBplus.Closed.height_eq_lattice_rank <;> assumption)
end _root_.GlobalTheory.T
