-- Prove2me | solution 1 for RMT.matrixOperatorNorm_le_two_mul_of_quarter_centered_bilinear_net
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:54:54.182197+00:00
-- url     : https://prove2.me/submissions/d98db850-faf1-4333-90b1-082734e34306

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_32.hex_d5.Thm_RMT_matrixOperatorNorm_le_of_centered_bilinear_net

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {m n : ℕ} {u : ℝ}
    (A : Matrix (Fin m) (Fin n) ℝ) (N : CenteredMatrixBilinearNet m n (1 / 4))
    (hu : 0 ≤ u)
    (hnet : ∀ x ∈ N.domainNet, ∀ y ∈ N.codomainNet,
      |inner ℝ (A.toEuclideanLin x) y| ≤ u) :
    matrixOperatorNorm A ≤ 2 * u := by
  have h :=
    matrixOperatorNorm_le_of_centered_bilinear_net (A := A) (N := N)
      (by norm_num : 0 ≤ (1 / 4 : ℝ)) (by norm_num : 2 * (1 / 4 : ℝ) < 1) hu hnet
  calc
    matrixOperatorNorm A ≤ u / (1 - 2 * (1 / 4 : ℝ)) := h
    _ = 2 * u := by ring
end RMT
