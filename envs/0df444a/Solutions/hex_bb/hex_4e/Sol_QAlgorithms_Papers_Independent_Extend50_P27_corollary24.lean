-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P27.corollary24
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:58:35.245488+00:00
-- url     : https://prove2.me/submissions/2f019689-4cf5-475a-919a-6b62868110e0

import Definitions.hex_02.hex_85.Def_QAlgorithms_Papers_Independent_Extend50_P27
import Theorems.hex_7d.hex_be.Thm_QAlgorithms_Papers_Independent_Extend50_P27_theorem23

noncomputable section
open scoped Matrix ComplexConjugate ComplexOrder
open Filter Topology QAlgorithms.Schur
open QAlgorithms.Papers.Independent.Extend50.P27
open QAlgorithms.Papers.Independent.Renew46.P26 (deleteLast)
open QAlgorithms.Papers.Independent.Gap20.P01 (spechtMatrix)
open QAlgorithms.Papers.Independent.Claimed50.P28 (traceInput)
attribute [local instance] Classical.propDecidable

theorem solution {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N) :
    (teleportMatrix d N).PosSemidef := by
  rw [← theorem23 hd hN]
  simpa only [columnGram, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.posSemidef_conjTranspose_mul_self (incidence d N))
end
