-- Prove2me | solution 1 for FourierJacobi.Analysis.i1r3b_value_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:28:17.018657+00:00
-- url     : https://prove2.me/submissions/cfd230fc-d45c-46e8-b521-034bd1fed23d

import Definitions.hex_2c.hex_a4.Def_FourierJacobi_Analysis_I1Partition
import Definitions.hex_49.hex_0c.Def_FourierJacobi_Analysis_CoreParameters
import Definitions.hex_34.hex_e5.Def_FourierJacobi_Analysis_I1Assembly
import Theorems.hex_7b.hex_9a.Thm_FourierJacobi_Analysis_i1_prob0_eq
import Theorems.hex_0f.hex_3b.Thm_FourierJacobi_Analysis_i0NegativeRowEquiv_val
import Theorems.hex_45.hex_61.Thm_FourierJacobi_Analysis_i1r10DepthEquiv_val
import Theorems.hex_90.hex_87.Thm_FourierJacobi_Analysis_i1r10Equiv_val
import Theorems.hex_7d.hex_f5.Thm_FourierJacobi_Analysis_masterTerm_zero
import Theorems.hex_09.hex_21.Thm_FourierJacobi_Analysis_norm_one_sub_ne_zero
import Theorems.hex_0d.hex_00.Thm_FourierJacobi_Analysis_shellMonomial_zero
attribute [local simp] FourierJacobi.Analysis.i0NegativeRowEquiv_val
attribute [local simp] FourierJacobi.Analysis.i1r10DepthEquiv_val
attribute [local simp] FourierJacobi.Analysis.i1r10Equiv_val
attribute [local simp] FourierJacobi.Analysis.masterTerm_zero
attribute [local simp] FourierJacobi.Analysis.shellMonomial_zero



set_option autoImplicit false
noncomputable section
open FourierJacobi FourierJacobi.Analysis
open FourierJacobi.Valuations
open FourierJacobi.Algebra
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
namespace FourierJacobi.Analysis
theorem _root_.solution (q t d U V T : ℂ)
    (ht : t ≠ 0) (hd : d ≠ 0) (hqt : q*t^2=1)
    (h : GeometricRange t d U V T) :
    (((1 - t ^ 2) ^ 3 * d * (T * U) * (T * V) * t) * (1 - d * T * V * t)⁻¹ * (1 - (T * V) ^ 2 * t ^ 2)⁻¹ * (collisionProbability q 0)) = (regionTerm13 t d (T*U) (T*V) (1 - d * (T * V) * t) (1 - (T * V) * t / d) (1 - (T * V)^2 * t^2) (1 - (T * U) * t^2) (1 - (T * U) * t^4)) := by
  have hz := norm_one_sub_ne_zero h.t2
  have hp := norm_one_sub_ne_zero h.p
  have hn := norm_one_sub_ne_zero h.n
  have he := norm_one_sub_ne_zero h.e
  have hf := norm_one_sub_ne_zero h.f
  have hg := norm_one_sub_ne_zero h.g
  rw [i1_prob0_eq q t ht hqt hz]
  unfold regionTerm13
  simp only [pow_one, mul_assoc] at *
  field_simp [hz,hp,hn,he,hf,hg,ht,hd]
  <;> ring
end FourierJacobi.Analysis
