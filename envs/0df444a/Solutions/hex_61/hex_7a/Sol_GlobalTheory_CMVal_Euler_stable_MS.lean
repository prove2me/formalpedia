-- Prove2me | solution 1 for GlobalTheory.CMVal.Euler.stable_MS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-24T14:02:48.307031+00:00
-- url     : https://prove2.me/submissions/59c63aea-249e-4e34-b1b2-24efeae28afa

import Mathlib
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_fc.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValIotaLeOfMem
import Definitions.hex_0a.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ForallLocInShift
import Theorems.hex_53.hex_00.Thm_GlobalTheory_CMVal_Euler_mul_mem_MS_iff
import Theorems.hex_8d.hex_2d.Thm_GlobalTheory_CMVal_Euler_LocIn_mono
import Theorems.hex_bf.hex_09.Thm_GlobalTheory_CMVal_Euler_locIn_of_mem_hatO
import Theorems.hex_56.hex_a2.Thm_GlobalTheory_CMVal_OrderUnits_val_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal Filter Topology
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.Euler
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.CMVal.Euler
theorem _root_.solution {c : Ideal (OF E)} {m : HeightOneSpectrum (OF E) → ℕ} (hm : ∀ v, m v ≤ expIn c v)
    (T : Finset (HeightOneSpectrum (𝓞 E))) : Stable (hatOUnits c) (MS m T) := fun _ hu =>
  mul_mem_MS_iff (fun v => (locIn_of_mem_hatO hu.1 v).mono (hm v)) (OrderUnits.val_eq_one hu)
end GlobalTheory.CMVal.Euler
