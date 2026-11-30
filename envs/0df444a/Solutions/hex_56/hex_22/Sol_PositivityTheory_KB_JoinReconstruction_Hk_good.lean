-- Prove2me | solution 1 for PositivityTheory.KB.JoinReconstruction.Hk_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:59:45.629672+00:00
-- url     : https://prove2.me/submissions/b9bcc590-c2e0-47bd-8f07-cbe07f6ddbe9

import Definitions.hex_09.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBridgeAlt
import Definitions.hex_ca.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_NormSqLeSum
import Definitions.hex_ba.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_HkIterContOn
import Theorems.hex_ac.hex_49.Thm_PositivityTheory_KB_JoinReconstruction_dC_mn
import Theorems.hex_20.hex_a4.Thm_PositivityTheory_KB_JoinReconstruction_intP_pb
import Theorems.hex_64.hex_b6.Thm_PositivityTheory_KB_JoinReconstruction_Hk_contOn
import Theorems.hex_4c.hex_cb.Thm_PositivityTheory_KB_JoinReconstruction_intP_Hk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.JoinReconstruction
open PositivityTheory.KB
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
set_option maxHeartbeats 1000000
namespace PositivityTheory.KB.JoinReconstruction
theorem _root_.solution {k : ℕ} (q : GK L N) {ω : Form (HS L N) (k + 1)} (hω : Good ω) : Good (Hk q ω) := by
  refine ⟨Hk_contOn q hω.1, ?_⟩
  have h1 : intP (Hk q ω) = fun y => mn (Sg q) fun c => intP (pb (toP L N (q * toK L N (Quotient.out c))) ω) y :=
    funext fun y => intP_Hk q hω.1 y
  rw [h1, dC_mn]
  funext y
  have h0 : ∀ c : Quotient (QuotientGroup.rightRel (Sg q)),
      dC (intP (pb (toP L N (q * toK L N (Quotient.out c))) ω)) y = 0 := fun c => by
    have e2 : intP (pb (toP L N (q * toK L N (Quotient.out c))) ω) =
        fun z => intP ω fun j => toP L N (q * toK L N (Quotient.out c)) • z j :=
      funext fun z => intP_pb _ ω z
    rw [e2]
    exact congrFun hω.2 (fun j => toP L N (q * toK L N (Quotient.out c)) • y j)
  simp only [h0]
  simp [mn]
end PositivityTheory.KB.JoinReconstruction
