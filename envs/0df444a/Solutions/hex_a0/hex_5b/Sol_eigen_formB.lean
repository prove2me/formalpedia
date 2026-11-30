-- Prove2me | solution 1 for eigen_formB
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:18:32.192319+00:00
-- url     : https://prove2.me/submissions/3bd6fd1d-d610-4e00-825d-dedd5c1de291

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_e5.hex_fa.Thm_greenOp_apply
public import Theorems.hex_d0.hex_be.Thm_inner_greenOp


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}
theorem _root_.solution (hw : WeightOK a A) {m : ℕ} {e : ℕ → Lp ℝ 2 (volume.restrict (ball (0 : ℂ) 1))} {μ : ℕ → ℝ}
    (horth : ∀ i < m, ∀ l < m, ⟪e i, e l⟫_ℝ = if i = l then 1 else 0)
    (heig : ∀ i < m, greenOp hw.meas hw.bound (e i) = μ i • e i ∧ 0 < μ i)
    {i l : ℕ} (hi : i < m) (hl : l < m) :
    formB (fun x => a x * e l x) (fun x => a x * e i x) = (if i = l then μ i else 0) ∧
    ∫ x in ball (0 : ℂ) 1, (a x * greenPotD (fun y => a y * e i y) x) *
      (a x * greenPotD (fun y => a y * e l y) x) = if i = l then μ i ^ 2 else 0 := by
  constructor
  · have h := inner_greenOp hw.meas hw.bound (e i) (e l)
    rw [(heig i hi).1, real_inner_smul_left, horth i hi l hl] at h
    rw [formB, ← h]
    split_ifs <;> simp
  · have h := inner_Lp_eq (greenOp hw.meas hw.bound (e i)) (greenOp hw.meas hw.bound (e l))
    have h2 : ∫ x, (greenOp hw.meas hw.bound (e i)) x * (greenOp hw.meas hw.bound (e l)) x ∂(volume.restrict (ball (0 : ℂ) 1)) =
        ∫ x in ball (0 : ℂ) 1, (a x * greenPotD (fun y => a y * e i y) x) *
          (a x * greenPotD (fun y => a y * e l y) x) := by
      refine integral_congr_ae ?_
      filter_upwards [greenOp_apply hw.meas hw.bound (e i), greenOp_apply hw.meas hw.bound (e l)]
        with x h1 h2
      rw [h1, h2]; rfl
    rw [← h2, ← h, (heig i hi).1, (heig l hl).1, real_inner_smul_left, real_inner_smul_right,
      horth i hi l hl]
    split_ifs with h
    · subst h; ring
    · simp
