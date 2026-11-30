-- Prove2me | solution 1 for PositivityTheory.PfBern.ThmA.vecMul_unip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:19:12.588481+00:00
-- url     : https://prove2.me/submissions/916c216b-3ad0-410b-bff2-19a32ef10f01

import Mathlib
import Definitions.hex_d5.hex_91.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipApplyCastSuccLast
import Definitions.hex_d2.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TransposeInvariantOfConjInvariantDistributionGL
import Definitions.hex_0c.hex_20.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_TheoremAFromLeviTranspose_TheoremAOfLeviTranspose
import Theorems.hex_2a.hex_bb.Thm_PositivityTheory_PfBern_ThmA_unip_val
import Theorems.hex_44.hex_c2.Thm_PositivityTheory_PfBern_ThmA_vecMul_colMat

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
theorem _root_.solution {n : ℕ} (r : Fin (n + 1) → k) (w : Multiplicative (Fin n → k)) :
    vecMul r ((unip k n w : GL (Fin (n + 1)) k) : Matrix (Fin (n + 1)) (Fin (n + 1)) k) =
      r + Pi.single (Fin.last n) (∑ i : Fin n, r (Fin.castSucc i) * w.toAdd i) := by
  rw [unip_val, vecMul_add, vecMul_one, vecMul_colMat]
end PositivityTheory.PfBern.ThmA
