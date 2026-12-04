-- Prove2me | solution 2 for Formalism.L2.PT.eSer_eq_hasLabel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:32:49.06055+00:00
-- url     : https://prove2.me/submissions/fd1ca210-15d4-48ab-8305-30578b9738b0

import Definitions.hex_2c.hex_96.Def_Formalism_SharpRestriction_LevelLetterCocycles_FourthHypothesisOfLifting
import Definitions.hex_b3.hex_b7.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_GlobalDatumRegularityOfTypesCompatibility
import Definitions.hex_33.hex_9b.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_IntertwiningIsomorphisms_IsoIffIntertwiningHolds
import Definitions.hex_1c.hex_57.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_PendTie
import Theorems.hex_64.hex_a9.Thm_Formalism_L2_PT_sum_lab_eq_hasLabel
import Theorems.hex_77.hex_51.Thm_Formalism_L2_PT_one_le_r
import Theorems.hex_9a.hex_7e.Thm_ReciprocityTheory_Ty_Fin_HCLabelO_mirror


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial CategoryTheory
open Formalism Formalism.L2 Formalism.L2.PT
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.PairedCharacterCondition Formalism.MainNotions.PairedCharacterCondition.RT Formalism.IrreducibleCountingLemmas.TYPES
variable {g : ℕ} [Fact g.Prime] {C : LabelConv (ZMod g)} {O : LabelMap (ZMod g) C} {L : LzData g}
variable {D : D7} {jE : D.host.E →+* Formalism.L2.Host.Qb}
namespace Formalism.L2.PT
theorem _root_.solution (T : Formalism.L2.NormalizedTypesCompatibility D jE) (P : Pend D) (k : Fin 2)
    [Fact (D.host.g k).Prime] (t : LzTieC (T.O k) (P.lz k)) (f : (ZMod (D.host.g k))[X]) :
    D.ntypes.eSer k f =
      ∑ τ : (P.lz k).Irr D.R.r, (open Classical in if HasLabelO (T.O k) (t.rep τ) f then zIdem (t.rep τ) else 0) := by
  rw [P.eSer_eq]
  exact sum_lab_eq_hasLabel t (ReciprocityTheory.Ty.Fin.HCLabelO_mirror _ _ _) (one_le_r D) f
end Formalism.L2.PT
