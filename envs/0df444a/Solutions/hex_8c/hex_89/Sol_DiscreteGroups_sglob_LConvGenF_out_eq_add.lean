-- Prove2me | solution 1 for DiscreteGroups.sglob.LConvGenF.out_eq_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:30:05.656283+00:00
-- url     : https://prove2.me/submissions/be6094e8-b3ad-4099-99df-7cf05a0e5f73

import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_6e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WhittakerFunctionalTorusValuationBound
import Definitions.hex_f8.hex_02.Def_Development_DiscreteGroups_GlobalIrreducibility_MulMemBall
import Theorems.hex_07.hex_20.Thm_GlobalTheory_LocDict_Lifts_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
open GlobalTheory.SplitWeil ValuativeRel
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvGenF
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace DiscreteGroups.sglob.LConvGenF
theorem _root_.solution {s t : kˣ} (x : ↥(ball t)) (q : Q s t) (hq : q = QuotientAddGroup.mk x) :
    ∃ h ∈ ball s, ((Quotient.out q : ↥(ball t)) : k) = (x : k) + h := by
  have h1 : (QuotientAddGroup.mk (Quotient.out q) : Q s t) = QuotientAddGroup.mk x := by
    rw [← hq]; exact QuotientAddGroup.out_eq' q
  rw [QuotientAddGroup.eq] at h1
  refine ⟨((Quotient.out q : ↥(ball t)) : k) - x, ?_, by ring⟩
  have h2 := AddSubgroup.mem_addSubgroupOf.1 (neg_mem h1)
  convert h2 using 1
  push_cast
  ring
end DiscreteGroups.sglob.LConvGenF
