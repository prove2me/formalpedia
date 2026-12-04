-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OneSurjC.colEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:42:55.266372+00:00
-- url     : https://prove2.me/submissions/f2665703-eed5-4ee3-9884-732abc5a0305

import Mathlib
import Definitions.hex_5c.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveRes
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_27.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SglMem
import Theorems.hex_9a.hex_cc.Thm_GlobalTheory_CompanionTheory_OneSurjC_piB
import Theorems.hex_7c.hex_9f.Thm_CrystallineSemistableComparison_P_cls_surj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OneSurjC
universe w w'
variable {R : Type} [CommRing R]
variable {ι : Type} [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.OneSurjC
theorem _root_.solution (A : Sy.{w} R ι) {a : ℕ} (oA : A.One a) (s : ℕ) (hs : s ≠ a) (p : ℕ) (y : (cc A).dcx.X p s)
    (hy : (cc A).dcx.dv p s y = 0) : y ∈ ((cc A).dcx.col p).B s := by
  refine (piB A p s y).2 fun i => ?_
  have hi : (A.K (ent i)).d s (y i) = 0 := congrFun hy i
  have := oA (ent i) (ent_ne i) s hs
  exact ((P.cls_surj (A.K (ent i)) s).2.1 _ hi).1 (Subsingleton.elim _ _)
end GlobalTheory.CompanionTheory.OneSurjC
