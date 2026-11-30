-- Prove2me | solution 1 for PositivityTheory.PfBern.ThmA.vecMul_trGL_unip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:17:17.649276+00:00
-- url     : https://prove2.me/submissions/663bc54f-2767-4252-a1c7-ff51cd5906c2

import Mathlib
import Definitions.hex_d5.hex_91.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipApplyCastSuccLast
import Definitions.hex_d2.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TransposeInvariantOfConjInvariantDistributionGL
import Definitions.hex_0c.hex_20.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_TheoremAFromLeviTranspose_TheoremAOfLeviTranspose
import Theorems.hex_2a.hex_bb.Thm_PositivityTheory_PfBern_ThmA_unip_val
import Theorems.hex_b1.hex_40.Thm_PositivityTheory_PfBern_ThmA_colMat_mulVec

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
variable (k : Type) [Field k]
variable {k}
namespace PositivityTheory.PfBern.ThmA
theorem _root_.solution {n : ℕ} (r : Fin (n + 1) → k) (c : Multiplicative (Fin n → k)) :
    vecMul r ((trGL (unip k n c) : GL (Fin (n + 1)) k) : Matrix (Fin (n + 1)) (Fin (n + 1)) k) =
      r + r (Fin.last n) • colVec c.toAdd := by
  show vecMul r ((unip k n c : GL (Fin (n + 1)) k) : Matrix (Fin (n + 1)) (Fin (n + 1)) k)ᵀ = _
  rw [vecMul_transpose, unip_val, add_mulVec, one_mulVec, colMat_mulVec]
end PositivityTheory.PfBern.ThmA
