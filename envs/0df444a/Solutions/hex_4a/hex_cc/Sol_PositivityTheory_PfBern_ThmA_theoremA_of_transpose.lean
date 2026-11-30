-- Prove2me | solution 1 for PositivityTheory.PfBern.ThmA.theoremA_of_transpose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:58:30.573135+00:00
-- url     : https://prove2.me/submissions/a4e02adf-9f86-49e5-b7f8-0eef73c30d30

import Mathlib
import Definitions.hex_d5.hex_91.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipApplyCastSuccLast
import Definitions.hex_d2.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TransposeInvariantOfConjInvariantDistributionGL
import Definitions.hex_0c.hex_20.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_TheoremAFromLeviTranspose_TheoremAOfLeviTranspose
import Theorems.hex_e5.hex_24.Thm_PositivityTheory_PfBern_ThmA_closure_mir_mirT
import Theorems.hex_84.hex_ed.Thm_PositivityTheory_PfBern_ThmA_conjInv_trGL
import Theorems.hex_bf.hex_f8.Thm_PositivityTheory_PfBern_ThmA_conjInv_one_by_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.BZMir GlobalTheory.GelfandKazhdan
open PositivityTheory PositivityTheory.PfBern PositivityTheory.PfBern.ThmA
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.PfBern.ThmA
theorem _root_.solution (hB : MirTransposeInv k) : TheoremA k := by
  unfold MirTransposeInv at hB
  unfold TheoremA
  intro n T hP g
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact conjInv_one_by_one T g
  have hT := hB n hn T hP
  have hle : Subgroup.closure ((Mir k n : Set (GL (Fin (n + 1)) k)) ∪ MirT k n) ≤ conjInvSubgroup T := by
    rw [Subgroup.closure_le]
    rintro x (hx | hx)
    · exact hP x hx
    · have hx' : (trGL x)⁻¹ ∈ Mir k n := inv_mem hx
      have := conjInv_trGL T hT (trGL x) (hP _ hx')
      rwa [trGL_trGL] at this
  rw [closure_mir_mirT hn] at hle
  exact hle (Subgroup.mem_top g)
end PositivityTheory.PfBern.ThmA
