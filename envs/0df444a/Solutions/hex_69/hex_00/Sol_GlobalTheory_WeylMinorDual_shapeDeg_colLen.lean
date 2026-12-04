-- Prove2me | solution 1 for GlobalTheory.WeylMinorDual.shapeDeg_colLen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:50:49.661563+00:00
-- url     : https://prove2.me/submissions/7ed61f8b-da64-4e8c-b735-a2c7b11786fa

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_04.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardWeylLatticesFockDual
import Definitions.hex_42.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualWeylEqSpanColProd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.WeylMinorDual
open Formalism.GradedWeylDivisibility
namespace GlobalTheory.WeylMinorDual
theorem _root_.solution (n : ℕ) (Y : YoungDiagram) :
    shapeDeg (n := n) (fun c : Fin (Y.rowLen 0) => Y.colLen c) = fun r : Fin n => Y.rowLen r := by
  funext r
  unfold shapeDeg
  rw [Finset.filter_congr (q := fun c : Fin (Y.rowLen 0) => c.val < Y.rowLen r) fun c _ => by
    rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen], Fin.card_filter_val_lt]
  exact min_eq_right (Y.rowLen_anti 0 r (Nat.zero_le _))
end GlobalTheory.WeylMinorDual
