-- Prove2me | solution 1 for norm_one_sub_conj_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:06:50.473545+00:00
-- url     : https://prove2.me/submissions/6390e215-33b9-4be9-ae8e-83e988734d4b

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate
variable {F : ℂ → ℝ} {M ρ : ℝ}
theorem _root_.solution {w : ℂ} (hw : w ≠ 0) (η : ℂ) :
    ‖1 - conj η * w‖ = ‖w‖ * ‖(conj w)⁻¹ - η‖ := by
  have hc : conj w ≠ 0 := by simpa using hw
  calc ‖1 - conj η * w‖ = ‖conj (1 - conj η * w)‖ := (Complex.norm_conj _).symm
    _ = ‖conj w * ((conj w)⁻¹ - η)‖ := by
        congr 1; simp only [map_sub, map_one, map_mul, Complex.conj_conj]
        field_simp
    _ = ‖w‖ * ‖(conj w)⁻¹ - η‖ := by rw [norm_mul, Complex.norm_conj]
