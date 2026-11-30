-- Prove2me | solution 1 for CompanionTheory.WaveGrid.qw_re_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T08:07:09.495984+00:00
-- url     : https://prove2.me/submissions/81f8c127-87a6-402a-9e06-35e0e36f8582

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_63.hex_8c.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_QwBound
import Theorems.hex_0a.hex_f7.Thm_CompanionTheory_WaveGrid_qw_indexed_ofReal
import Theorems.hex_e3.hex_d0.Thm_CompanionTheory_WaveGrid_prod_fac_ge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.WaveGrid
open Formalism.FourierDecayAlt
namespace CompanionTheory.WaveGrid
theorem _root_.solution (P : M.Par) (w : List C.Letter) (y : ℝ) (hq : 0 ≤ I.qpoly P.k P.T P.T' P.u P.u' y)
    (h : ∀ l ∈ w, 4 ≤ |y - l.2|) :
    (3 / 4 : ℝ) ^ w.length * I.qpoly P.k P.T P.T' P.u P.u' y ≤ (Wd.qw (M.qC P) (D.positionted w) (y : ℂ)).re := by
  rw [qw_indexed_ofReal, Complex.ofReal_re, mul_comm]
  exact mul_le_mul_of_nonneg_left (prod_fac_ge w y h) hq
end CompanionTheory.WaveGrid
