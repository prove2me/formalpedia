-- Prove2me | solution 1 for GlobalTheory.T.exists_unitVacuum_standardLattices_definitePair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:50:03.368233+00:00
-- url     : https://prove2.me/submissions/71187de4-6a5f-4c51-a6b1-ef943a6eaacd

import Mathlib
import Definitions.hex_23.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitVacuumStandardLatticesDefinitePair
import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_d1.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitVacuumStandardLatticesDefinitePairStatement
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_f1.hex_82.Thm_GlobalTheory_FunObj_vac_exists_of_defPair


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GlobalTheory.ChiGrid.GridData L sc} (W : G.Weil) {U : Set T} (N : GlobalTheory.FunObj.Std G U) (p : Pair T), GlobalTheory.FunObj.DefPair D.R.m p → ∃ f, IsVacO W.ψ W.θ _ _ (G.cartS W.cart p) (G.onT W.cart p) (N.latS p : Set _) (N.latT p : Set _) f := by
  first | exact @GlobalTheory.FunObj.vac_exists_of_defPair | exact GlobalTheory.FunObj.vac_exists_of_defPair | (intros; apply GlobalTheory.FunObj.vac_exists_of_defPair <;> assumption)
end _root_.GlobalTheory.T
