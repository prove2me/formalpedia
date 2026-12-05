-- Prove2me | solution 1 for P2M_GlobalTheory_LastStepParam_sub_mono__1d189ce074e3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:49:26.535713+00:00
-- url     : https://prove2.me/submissions/3082eeb2-7bcc-48ba-b05a-069b74766953

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_63.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcParameterEAddHalfShiftLeBSucc
import Definitions.hex_42.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LastStepParametersPartitionExtendedByZeros
import Theorems.hex_b1.hex_4b.Thm_GlobalTheory_LastStepParam_sub_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.Chain GlobalTheory.CompactHowe Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LastStepParam
namespace GlobalTheory.LastStepParam
theorem _root_.solution {n : ℕ} {z : Fin n → ℤ} (hz : StrictMono z) {a b : Fin n} (h : (a : ℕ) ≤ b) :
    z a - (a : ℕ) ≤ z b - (b : ℕ) := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ b from h)
  have := sub_mono hz a d hb
  push_cast
  omega
end GlobalTheory.LastStepParam
