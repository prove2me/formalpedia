-- Prove2me | solution 1 for GlobalTheory.T.nontrivial_degeneration_outside_abelian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T10:48:30.910042+00:00
-- url     : https://prove2.me/submissions/7e60ec07-5060-4443-b25d-92fc5c7fe1b0

import Mathlib
import Definitions.hex_eb.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NontrivialDegenerationOutsideAbelian
import Mathlib
import Definitions.hex_7e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelReps
import Definitions.hex_c3.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NontrivialDegenerationOutsideAbelianStatement
import Theorems.hex_ee.hex_86.Thm_GlobalTheory_TraitLattice_nontrivial_of_closed_not_mem_abLocus


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.TorRef
open ReciprocityTheory.ChartRestriction.G.DVR
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (T : CDVR) (y : Sp T.V ⟶ Y.X) (t : SAB H (Sp T.V)) (_ : SABMap t Y.t y) (P : PELUnif (maximalIdeal T.V) t), y (closedPoint T.V) ∉ abLocus Y.t.G → Nontrivial P.D.toPre.X := by
  first | exact @GlobalTheory.TraitLattice.nontrivial_of_closed_not_mem_abLocus | exact GlobalTheory.TraitLattice.nontrivial_of_closed_not_mem_abLocus | (intros; apply GlobalTheory.TraitLattice.nontrivial_of_closed_not_mem_abLocus <;> assumption)
end _root_.GlobalTheory.T
