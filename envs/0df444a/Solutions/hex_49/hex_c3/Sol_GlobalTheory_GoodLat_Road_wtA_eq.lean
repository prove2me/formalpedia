-- Prove2me | solution 1 for GlobalTheory.GoodLat.Road.wtA_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T04:40:27.716269+00:00
-- url     : https://prove2.me/submissions/e3e1b460-cc32-4e7e-963b-b2985a66a61d

import Mathlib
import Definitions.hex_7d.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspLatticeAnyLevel
import Definitions.hex_8e.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SupremumLattice
import Definitions.hex_45.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LMLatOfLIntegral
import Definitions.hex_dd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MLatAnyLevelOfFullLattice
import Theorems.hex_cb.hex_48.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GoodBasisCentralIdempotents_isKappa_kaWt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodLat GlobalTheory.GoodLat.Road
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.IndefR.Arith Formalism.IndefR.FWT
open GlobalTheory.IndefiniteRowSideFullHecke.GoodBasisCentralIdempotents GlobalTheory.IndefiniteRowSideFullHecke.SupremumLattice
namespace GlobalTheory.GoodLat.Road
theorem _root_.solution {D : D7} {j : ℕ} (hj : InR D j) {w : WeightFamilies.Wt D j} (hw : IsKappa D j w) (hn : Even D.R.nV) :
    kappaExp (kapRec D) (kapDef_kapRec D) hn j = wtA w := by
  obtain ⟨-, h⟩ := isKappa_kaWt (D := kapRec D) (kapDef_kapRec D) hn hj
  have hP : (DIV.Cons.kaWt (kapRec D) (kapDef_kapRec D) hn j).aP = w.aP := by
    funext τ i
    exact_mod_cast ((h τ).1 i).trans ((hw.2 τ).1 i).symm
  have hM : (DIV.Cons.kaWt (kapRec D) (kapDef_kapRec D) hn j).aM = w.aM := by
    funext τ c
    obtain ⟨c, rfl⟩ := Fin.rev_surjective c
    exact_mod_cast ((h τ).2 c).trans ((hw.2 τ).2 c).symm
  funext x
  unfold kappaExp wtA
  rw [hP, hM]
  rfl
end GlobalTheory.GoodLat.Road
