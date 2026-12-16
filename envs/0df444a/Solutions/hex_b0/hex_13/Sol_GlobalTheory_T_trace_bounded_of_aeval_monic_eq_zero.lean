-- Prove2me | solution 1 for GlobalTheory.T.trace_bounded_of_aeval_monic_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:25:40.266677+00:00
-- url     : https://prove2.me/submissions/d57cf0e8-51ae-4279-95c3-26f1bd058c9b

import Mathlib
import Definitions.hex_4e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraceBoundedOfAevalMonicEqZero
import Definitions.hex_c6.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegelZeroFront
import Definitions.hex_bd.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraceBoundedOfAevalMonicEqZeroStatement
import Theorems.hex_7a.hex_43.Thm_GlobalTheory_RedTh_trace_le_of_aeval_monic_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.RedTh NumberField GlobalTheory.PolFan ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : Polynomial ℤ), p.Monic → ∀ n : ℕ, ∃ K : ℝ, ∀ M : Matrix (Fin n) (Fin n) ℤ, Polynomial.aeval M p = 0 → ((M.trace : ℤ) : ℝ) ≤ K := by
  first | exact @GlobalTheory.RedTh.trace_le_of_aeval_monic_eq_zero | exact GlobalTheory.RedTh.trace_le_of_aeval_monic_eq_zero | (intros; apply GlobalTheory.RedTh.trace_le_of_aeval_monic_eq_zero <;> assumption)
end _root_.GlobalTheory.T
