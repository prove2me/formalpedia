-- Prove2me | solution 1 for CVQKD.Purification.canonicalMatrix_unitary_invariant
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:32.172554+00:00
-- url     : https://prove2.me/submissions/6c1f6084-cc03-446e-a06e-dbe210cbb85e

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_89.hex_a1.Def_CVQKD_Purification_Vectorization

noncomputable section

/-! Literal occupation-basis vectorization. These finite algebraic identities
do not identify a mixed invariant state with an invariant vector. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
open CVQKD
open CVQKD.Purification
open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem solution {r : Matrix I I ℂ} (hr : r.PosSemidef)
    (W : Matrix.unitaryGroup I ℂ) (hW : W.val * r * W.valᴴ = r) :
    W.val * canonicalMatrix r * W.valᴴ = canonicalMatrix r := by
  have hpos : (W.val * canonicalMatrix r * W.valᴴ).PosSemidef :=
    (canonicalMatrix_posSemidef r).mul_mul_conjTranspose_same W.val
  have hWW : W.valᴴ * W.val = 1 := W.property.1
  have hs : (W.val * canonicalMatrix r * W.valᴴ) *
      (W.val * canonicalMatrix r * W.valᴴ) = r := by
    calc
      _ = W.val * (canonicalMatrix r * canonicalMatrix r) * W.valᴴ := by
        calc
          _ = W.val * canonicalMatrix r * (W.valᴴ * W.val) *
              canonicalMatrix r * W.valᴴ := by noncomm_ring
          _ = _ := by rw [hWW]; simp only [Matrix.mul_one];
                      noncomm_ring
      _ = r := by rw [canonicalMatrix_sq hr, hW]
  exact (CFC.sqrt_eq_iff _ _ hr.nonneg hpos.nonneg).mpr hs |>.symm
