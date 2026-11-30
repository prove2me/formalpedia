-- Prove2me | solution 1 for GlobalTheory.SUWt.KS_sub_SUset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:10:56.657807+00:00
-- url     : https://prove2.me/submissions/2cb6129f-dfd7-49f4-93c7-2574228d8647

import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_21.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeightsOfExtension
import Theorems.hex_e1.hex_cc.Thm_GlobalTheory_SUWt_Kset_sub_UJset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SUWt
variable {n : ℕ}
namespace GlobalTheory.SUWt
theorem _root_.solution (ε : Fin n → Bool) {k : Matrix (Fin n) (Fin n) ℂ} (hk : k ∈ KS ε) : k ∈ SUset ε :=
  ⟨Kset_sub_UJset ε hk.1, hk.2⟩
end GlobalTheory.SUWt
