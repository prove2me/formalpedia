-- Prove2me | solution 1 for DeGiorgi.memW01p_of_contDiff_hasCompactSupport
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:40:29.321148+00:00
-- url     : https://prove2.me/submissions/5a6a029b-5bed-4398-98e8-139b606aa0f4

import Definitions.hex_0e.hex_8c.Def_DeGiorgi_SobolevSpace_WeakDerivatives
import Definitions.hex_e0.hex_bd.Def_DeGiorgi_SobolevSpace_Witnesses
import Theorems.hex_30.hex_c9.Thm_DeGiorgi_MemW1pWitness_memW1p
import Theorems.hex_12.hex_f6.Thm_DeGiorgi_MemW01p_memW1p

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal Convolution Pointwise
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution
    {p : ℝ≥0∞} {f : E → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hf_supp : HasCompactSupport f) :
    MemW01p p f Set.univ := by
  let _ := (inferInstance : NeZero d)
  let hw : MemW1pWitness p f Set.univ :=
    MemW1pWitness.of_contDiff_hasCompactSupport (p := p) hf hf_supp
  refine ⟨hw.memW1p, hw, fun _ => f, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact hf
  · intro n
    exact hf_supp
  · intro n
    simp
  · simp
  · intro i
    simp [hw, MemW1pWitness.of_contDiff_hasCompactSupport]
end DeGiorgi
