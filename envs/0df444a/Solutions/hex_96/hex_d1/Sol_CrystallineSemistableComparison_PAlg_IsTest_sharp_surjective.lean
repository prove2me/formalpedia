-- Prove2me | solution 1 for CrystallineSemistableComparison.PAlg.IsTest.sharp_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:20:39.030002+00:00
-- url     : https://prove2.me/submissions/b9541b24-df31-48bb-a613-8a99a63ad7b4

import Mathlib
import Definitions.hex_c9.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_TwistAcrisZeroPreservesFiltration
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Theorems.hex_b4.hex_52.Thm_CrystallineSemistableComparison_PAlg_IsTest_val_aic
import Theorems.hex_37.hex_6b.Thm_CrystallineSemistableComparison_RL_tilt_ex
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
variable {l : ℕ} [Fact l.Prime] (A : PAlg l)
variable {A}
namespace CrystallineSemistableComparison.PAlg
namespace IsTest
theorem _root_.solution (h : A.IsTest) : Function.Surjective A.sharp := fun f => by
  have hl := (Fact.out : l.Prime).pos
  have hr : ∀ x : A.U, ∃ y, y ^ l = x := fun x => by
    rcases subsingleton_or_nontrivial A.U with h' | h'
    · exact ⟨0, Subsingleton.elim _ _⟩
    obtain ⟨y, hy⟩ := h.val_aic.2 (Polynomial.X ^ l - Polynomial.C x) (Polynomial.monic_X_pow_sub_C x hl.ne')
      (by rw [Polynomial.natDegree_X_pow_sub_C]; exact hl)
    exact ⟨y, by simpa [sub_eq_zero] using hy⟩
  choose r hr using hr
  obtain ⟨a, -, ha⟩ := RL.tilt_ex A (fun i => r^[i] f) fun i => by rw [Function.iterate_succ_apply', hr]
  exact ⟨a 0, ha 0⟩
end IsTest
end CrystallineSemistableComparison.PAlg
