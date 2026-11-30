-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_CP_fsVolumeDensity_eq_c18037e5db90
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:43:32.479439+00:00
-- url     : https://prove2.me/submissions/81bf8fae-e218-46cb-8ddf-5c0480ef716d

import Mathlib
import Definitions.hex_14.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyMetric
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
import Theorems.hex_82.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_one_add_normSqSum_pos_b0879a88371d
import Theorems.hex_13.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_CP_det_chernCoeff_f44ae5180feb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open scoped ContDiff ComplexConjugate Matrix ComplexOrder
open Topology Set
noncomputable section
variable {N : ℕ}
open GroundTheory.Heights₂.Heights.CP
namespace GroundTheory.Heights₂.Heights.CP
theorem _root_.solution (i : Fin (N + 1)) (z : Fin N → ℂ) :
    fsVolumeDensity i z = N.factorial / (Real.pi ^ N * (1 + normSqSum z) ^ (N + 1)) := by
  rw [fsVolumeDensity, det_chernCoeff, Complex.ofReal_re, div_pow, one_pow, mul_pow]
  have hS := one_add_normSqSum_pos z
  have hpi := Real.pi_pos
  field_simp
end GroundTheory.Heights₂.Heights.CP
