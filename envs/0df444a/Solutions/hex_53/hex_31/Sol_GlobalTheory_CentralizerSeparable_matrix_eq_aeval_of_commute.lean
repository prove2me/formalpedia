-- Prove2me | solution 1 for GlobalTheory.CentralizerSeparable.matrix_eq_aeval_of_commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:21:24.728215+00:00
-- url     : https://prove2.me/submissions/562c2573-1392-426b-b43c-d3c7b0c0d499

import Mathlib
import Definitions.hex_83.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqAevalOfCommuteOfSeparable
import Definitions.hex_cc.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixEqAevalOfCommute
import Theorems.hex_83.hex_d2.Thm_GlobalTheory_SepCentralizer_eq_aeval_of_commute_of_separable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CentralizerSeparable
namespace GlobalTheory.CentralizerSeparable
theorem _root_.solution :
    ∀ {k : Type} [Field k] (n : ℕ) (N X : Matrix (Fin n) (Fin n) k), N.charpoly.Separable →
      Commute X N → ∃ q : Polynomial k, X = Polynomial.aeval N q := by
  intro k _ n N X hs hc
  obtain ⟨u, r, h⟩ := hs
  exact GlobalTheory.SepCentralizer.eq_aeval_of_commute_of_separable k n N X u r h hc.eq
end GlobalTheory.CentralizerSeparable
