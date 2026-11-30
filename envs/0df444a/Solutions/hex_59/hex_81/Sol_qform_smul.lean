-- Prove2me | solution 1 for qform_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:21:08.131319+00:00
-- url     : https://prove2.me/submissions/86451848-06ce-48be-9db5-84c01202c8a2

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {m : ℕ} (A : Fin m → Fin m → ℂ) (c : Fin m → ℂ) (t : ℝ) :
    qform A ((t : ℂ) • c) = t ^ 2 * qform A c := by
  unfold qform
  have : ∑ i, ∑ j, conj (((t : ℂ) • c) i) * A i j * ((t : ℂ) • c) j =
      ((t ^ 2 : ℝ) : ℂ) * ∑ i, ∑ j, conj (c i) * A i j * c j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
    push_cast; ring
  rw [this, Complex.re_ofReal_mul]
