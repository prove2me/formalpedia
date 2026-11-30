-- Prove2me | solution 1 for GlobalTheory.BiextInhab.coeff_laK_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T09:50:46.816561+00:00
-- url     : https://prove2.me/submissions/249da1c1-d7b5-4c72-b8a4-5476b4fb091c

import Mathlib
import Definitions.hex_e5.hex_9b.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_SolveV
import Definitions.hex_9f.hex_8d.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_EqSingleOfDegreeEqOne
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_b1.hex_12.Def_Formalism_LocalRingCardinality_DataJet
import Definitions.hex_c3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormPowDivFactorialLe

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
variable {K : Type} [Field K] {l d : ℕ}
namespace GlobalTheory.BiextInhab
theorem _root_.solution (j : ZMod d) (n : ZMod d →₀ ℕ)
    (h : ∀ e : ℕ, n ≠ Finsupp.single (j - ((2 * e : ℕ) : ZMod d)) (l ^ (2 * e))) :
    coeff n (laK K l d j) = 0 := by
  rw [coeff_apply]
  unfold laK
  exact Finset.sum_eq_zero fun e _ => if_neg (h e)
end GlobalTheory.BiextInhab
