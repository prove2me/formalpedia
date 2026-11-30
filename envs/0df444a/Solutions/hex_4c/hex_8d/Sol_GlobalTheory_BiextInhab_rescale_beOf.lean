-- Prove2me | solution 1 for GlobalTheory.BiextInhab.rescale_beOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:25:04.104551+00:00
-- url     : https://prove2.me/submissions/5c2e5fb2-3bc7-43b4-9a4a-b051f58ae7e6

import Mathlib
import Definitions.hex_e5.hex_9b.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_SolveV
import Definitions.hex_9f.hex_8d.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_EqSingleOfDegreeEqOne
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_b1.hex_12.Def_Formalism_LocalRingCardinality_DataJet
import Definitions.hex_c3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormPowDivFactorialLe
import Theorems.hex_07.hex_6c.Thm_GlobalTheory_BiextInhab_IsInv_rescale_eq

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
theorem _root_.solution {h : ZMod d → MvPowerSeries (ZMod d) ℂ_[l]} (hh : IsInv l h) (M : ℕ) (w : ZMod d → ℂ_[l])
    (hw : ∀ s, w (s - 2) ^ (l ^ 2) = w s) : rescale w (beOf M h) = (w 0 ^ M * w 1 ^ M) • beOf M h := by
  rw [beOf, map_mul, map_pow, map_mul, map_natCast, hh.rescale_eq hl.out w hw, hh.rescale_eq hl.out w hw,
    smul_mul_smul_comm, smul_pow, mul_smul_comm, mul_pow]
end GlobalTheory.BiextInhab
