-- Prove2me | solution 1 for GlobalTheory.T.connectedPDivGroupHom_coordinates_existsUnique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T02:40:36.672026+00:00
-- url     : https://prove2.me/submissions/81d84400-a4a8-4e1e-8b62-c1efe5ab84b6

import Mathlib
import Definitions.hex_e0.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectedPDivGroupHomCoordinatesExistsUnique
import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_bc.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectedPDivGroupHomCoordinatesExistsUniqueStatement
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_6b.hex_7d.Thm_GlobalTheory_Katz_isMapOf_existsUnique_and
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) (k : Type) [CommRing k] (d e : ℕ) (G H : PDivGroup p k) (c : Chart G d) (c' : Chart H e), ∀ f : G ⟶ H, (∃! φ, c.IsMapOf c' f φ) ∧ ∀ (φ : Fin e → MvPowerSeries (Fin d) k), c.IsMapOf c' f φ → (∀ j, constantCoeff (φ j) = 0) ∧ ∀ n, (∀ g, c.ev n (subst φ g) = f.app n (c'.ev n g)) ∧ ∀ s, c.ev₂ n (pull2 φ s) = pullbackTwo (f.app n) (c'.ev₂ n s) := by
  first | exact @GlobalTheory.Katz.isMapOf_existsUnique_and | exact GlobalTheory.Katz.isMapOf_existsUnique_and | (intros; apply GlobalTheory.Katz.isMapOf_existsUnique_and <;> assumption)
end _root_.GlobalTheory.T
