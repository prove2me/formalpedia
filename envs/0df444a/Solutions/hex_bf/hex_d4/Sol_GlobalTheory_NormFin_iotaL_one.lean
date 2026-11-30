-- Prove2me | solution 1 for GlobalTheory.NormFin.iotaL_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:05:30.329559+00:00
-- url     : https://prove2.me/submissions/bd4589e3-7af9-48a6-bbc1-f5ce88943f2e

import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_88.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentAdelicNormEqOfLocalNormEq
import Theorems.hex_36.hex_28.Thm_GlobalTheory_Published_StrongApprox_evalV_single_ne
import Theorems.hex_fe.hex_7d.Thm_GlobalTheory_Published_StrongApprox_evalV_single_same


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published
open GlobalTheory.Published.StrongApprox
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NormFin
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.NormFin
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (ε : AF F) (hε : IsPlacesIdem ∅ {v} ε) :
    iotaL v 1 = ε := by
  refine Prod.ext ?_ ?_
  · funext w
    exact (hε.2.1 w (Finset.notMem_empty w)).symm
  · change singleV F v 1 = sndA F ε
    refine af_ext fun w => ?_
    by_cases hw : w = v
    · subst hw; rw [evalV_single_same, hε.2.2.1 w (Finset.mem_singleton_self w)]
    · rw [evalV_single_ne hw, hε.2.2.2 w (fun h => hw (Finset.mem_singleton.1 h))]
end GlobalTheory.NormFin
