-- Prove2me | solution 1 for GlobalTheory.ThetaShift.qH_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T13:09:52.230185+00:00
-- url     : https://prove2.me/submissions/e3e7c7d1-9aab-4274-9b58-e2ed5012bee3

import Mathlib
import Definitions.hex_4d.hex_96.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomTA
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_53.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ParabolicPointMembership
import Definitions.hex_7c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTraceNorm
import Definitions.hex_ec.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaOddPrimePhaseConjInvariant
import Definitions.hex_69.hex_79.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WopAddLattice
import Theorems.hex_7b.hex_3b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_self_int
import Theorems.hex_ac.hex_70.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_sqrt_d_pos
import Theorems.hex_78.hex_6d.Thm_Formalism_MainNotions_UnusedSlot33_HK_sqrt_d_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.ParabolicPointMembership
open GlobalTheory GlobalTheory.ThetaShift
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO
variable {D : D7} {N N' : ℕ}
namespace GlobalTheory.ThetaShift
theorem _root_.solution (T : Tor D) {Λ : AddSubgroup (VC D N N')} (hI : HfInt T Λ) {w : VC D N N'} (hw : w ∈ Λ) :
    ∃ m : ℤ, qH D T w = m ∧ al D T w = (-1 : ℂ) ^ m := by
  obtain ⟨m, h1, h2⟩ := self_int T hI hw
  have hs := sqrt_d_pos D
  refine ⟨m, ?_, ?_⟩
  · unfold qH
    rw [h1]
    field_simp
  · unfold al
    rw [h2]
end GlobalTheory.ThetaShift
