-- Prove2me | solution 2 for KerrBL.ricci_flat_Kerr
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T02:21:29.2964+00:00
-- url     : https://prove2.me/submissions/6a7db1e5-993a-4e42-8f19-bcaa32a3cde0
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_6d.hex_21.Thm_KerrBL_ricciOf_eq_physlib_boyer_lindquist_ricci
import Theorems.hex_e1.hex_b2.Thm_GeneralRelativity_Kerr_KerrSpacetime_ricciTensor_eq_zero

open KerrBL GeneralRelativity GeneralRelativity.Kerr

theorem solution (M a : ℝ) (x : Pt) (hx : RegKerr M a x) (b d : Fin 4) :
    ricciOf (gKerr M a) (giKerr M a) b d x = 0 := by
  let K : KerrSpacetime := ⟨M, a⟩
  have hSigma : K.sigma (x 1) (x 2) ≠ 0 := hx.1
  have sameDelta : K.delta (x 1) = Del M a (x 1) := by
    simp only [K, KerrSpacetime.delta, Del]
    ring
  have hDelta : K.delta (x 1) ≠ 0 := by rw [sameDelta]; exact hx.2.1
  calc
    _ = K.toCoordinateMetric.ricciTensor x b d :=
      KerrBL.ricciOf_eq_physlib_boyer_lindquist_ricci M a x hx b d
    _ = 0 := K.ricciTensor_eq_zero x hSigma hDelta hx.2.2 b d
