-- Prove2me | solution 1 for GlobalTheory.BiextInhab.exists_isBe_and_bridge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:51:40.886131+00:00
-- url     : https://prove2.me/submissions/f0f42621-f72b-465a-88ff-1c1f0fa5effc

import Mathlib
import Definitions.hex_e5.hex_9b.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_SolveV
import Definitions.hex_9f.hex_8d.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_EqSingleOfDegreeEqOne
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_b1.hex_12.Def_Formalism_LocalRingCardinality_DataJet
import Definitions.hex_c3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormPowDivFactorialLe
import Theorems.hex_b5.hex_7f.Thm_GlobalTheory_BiextInhab_exists_isBe
import Theorems.hex_29.hex_fc.Thm_GlobalTheory_BiextInhab_bridge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BiextInhab
open MvPowerSeries Formalism.FG.SolveVAux
open GlobalTheory.ThStr Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta
variable {l : ℕ} [hl : Fact l.Prime] {d : ℕ}
variable [NeZero d]
namespace GlobalTheory.BiextInhab
theorem _root_.solution :
    (∀ (l : ℕ) [Fact l.Prime] (d : ℕ) [NeZero d], 5 ≤ l → Even d →
      ∃ be : MvPowerSeries (ZMod d) ℂ_[l], be ≠ 0 ∧ IsBe d be) ∧
    ∀ (l : ℕ) [Fact l.Prime] (d : ℕ) [NeZero d] {β : Type} (b : β) (s : ZMod d),
      laAt (l := l) (fun r : ZMod d => (r, b)) s = jetLogG l d (s, b) :=
  ⟨exists_isBe, bridge⟩
end GlobalTheory.BiextInhab
