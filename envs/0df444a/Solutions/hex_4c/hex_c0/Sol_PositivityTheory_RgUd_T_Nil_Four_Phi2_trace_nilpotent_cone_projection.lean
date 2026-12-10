-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Nil.Four.Phi2.trace_nilpotent_cone_projection
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T04:49:31.238028+00:00
-- url     : https://prove2.me/submissions/36940a8d-b7b9-493a-a0d2-4056a08b504d

import Definitions.hex_b9.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_FourierTransforms_EInjective
import Definitions.hex_83.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_FourierTransforms_ContinuousQZ
import Definitions.hex_ed.hex_04.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_FourierTransforms_TraceNilpotentConeProjection
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_56.hex_e5.Thm_GlobalTheory_OpTrace_trace_sum
import Theorems.hex_3f.hex_5b.Thm_PositivityTheory_RgUd_T_Nil_Four_Phi2_D_sub_Pr
import Theorems.hex_3a.hex_c0.Thm_PositivityTheory_RgUd_T_Nil_Four_Phi2_E_apply
import Theorems.hex_ca.hex_a1.Thm_PositivityTheory_RgUd_T_Nil_Four_Phi2_exists_E


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Four PositivityTheory.RgUd.T.Nil.Four.Phi2
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
  {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)}
variable (hZ : CR Z) (h : Hyp Z)
include hZ h
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.T.Nil.Four.Phi2
theorem _root_.solution {w : Matrix (Fin n) (Fin n) k} (hw : w ∈ B0 Z) (x : Matrix (Fin n) (Fin n) k) :
    trace (w * x) = trace (w * Pr Z x) := by
  obtain ⟨u, rfl⟩ := exists_E Z hw
  have h0 := D_sub_Pr hZ h x
  have hz : trace (E Z u * (x - Pr Z x)) = 0 := by
    rw [E_apply, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul]
    have hj : D Z (x - Pr Z x) j = 0 := by rw [h0]; rfl
    have hj' : trace (ee Z j * (x - Pr Z x)) = 0 := hj
    rw [hj', smul_zero]
  rw [Matrix.mul_sub, Matrix.trace_sub, sub_eq_zero] at hz
  exact hz
end PositivityTheory.RgUd.T.Nil.Four.Phi2
