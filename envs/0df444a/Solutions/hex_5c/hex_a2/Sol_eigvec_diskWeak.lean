-- Prove2me | solution 1 for eigvec_diskWeak
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:19:16.116738+00:00
-- url     : https://prove2.me/submissions/5cb67998-802d-4643-b8b4-6907be3ba6b3

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_4a.hex_13.Thm_memLp_greenPotD
public import Theorems.hex_bc.hex_91.Thm_memLp_of_continuousOn_closedBall
public import Theorems.hex_ae.hex_eb.Thm_integral_greenPotD_laplacian
public import Theorems.hex_ae.hex_ef.Thm_DiskNice_continuousOn
public import Theorems.hex_ce.hex_53.Thm_DiskNice_laplacian_continuousOn
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn
public import Theorems.hex_e5.hex_fa.Thm_greenOp_apply


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}
theorem _root_.solution (hw : WeightOK a A) {f : Lp ℝ 2 (volume.restrict (ball (0 : ℂ) 1))} {μ k : ℝ}
    (hT : greenOp hw.meas hw.bound f = μ • f) (hμk : μ * k ^ 2 = 1) :
    DiskWeak (fun η => a η ^ 2) k (greenPotD (fun η => a η * f η)) := by
  intro W w hWo hWsub hws hw0
  have hn : DiskNice w := ⟨W, hWo, hWsub, hws.of_le (by norm_cast), hw0⟩
  set af := fun η => a η * f η
  have haf : MemLp af 2 (volume.restrict (ball (0 : ℂ) 1)) := memLp_mul_weight hw.meas hw.bound (Lp.memLp f)
  have hafm : StronglyMeasurable af := hw.meas.stronglyMeasurable.mul (Lp.stronglyMeasurable f)
  have hu := memLp_greenPotD haf hafm
  have hL2 := memLp_of_continuousOn_closedBall hn.laplacian_continuousOn
  have hw2 := memLp_of_continuousOn_closedBall hn.continuousOn
  have i1 : Integrable (fun z => greenPotD af z * Laplacian.laplacian w z) (volume.restrict (ball (0 : ℂ) 1)) :=
    hu.integrable_mul hL2
  -- `a · G(a f) = T f = μ f` a.e.
  have hTf : ∀ᵐ z ∂(volume.restrict (ball (0 : ℂ) 1)), a z * greenPotD af z = μ * f z := by
    filter_upwards [greenOp_apply hw.meas hw.bound f, Lp.coeFn_smul μ f] with z h1 h2
    rw [← hT] at h2
    have : greenOpFun a f z = (μ • ⇑f) z := h1.symm.trans h2
    simpa [greenOpFun] using this
  have i2 : Integrable (fun z => af z * w z) (volume.restrict (ball (0 : ℂ) 1)) := haf.integrable_mul hw2
  have e2 : ∫ z in ball (0 : ℂ) 1, greenPotD af z * (k ^ 2 * a z ^ 2 * w z) =
      ∫ z in ball (0 : ℂ) 1, af z * w z := by
    refine integral_congr_ae ?_
    filter_upwards [hTf] with z hz
    have : greenPotD af z * (k ^ 2 * a z ^ 2 * w z) = k ^ 2 * (a z * greenPotD af z) * a z * w z :=
      by ring
    rw [this, hz]
    simp only [af]
    linear_combination (a z * f z * w z) * hμk
  have i3 : Integrable (fun z => greenPotD af z * (k ^ 2 * a z ^ 2 * w z)) (volume.restrict (ball (0 : ℂ) 1)) :=
    i2.congr (by
      filter_upwards [hTf] with z hz
      have : greenPotD af z * (k ^ 2 * a z ^ 2 * w z) =
          k ^ 2 * (a z * greenPotD af z) * a z * w z := by ring
      rw [this, hz]
      simp only [af]
      linear_combination -(a z * f z * w z) * hμk)
  have e : (fun z => greenPotD af z * (Laplacian.laplacian w z + k ^ 2 * a z ^ 2 * w z)) =
      fun z => greenPotD af z * Laplacian.laplacian w z +
        greenPotD af z * (k ^ 2 * a z ^ 2 * w z) := by
    funext z; ring
  show ∫ z in ball (0 : ℂ) 1, greenPotD af z * (Laplacian.laplacian w z + k ^ 2 * a z ^ 2 * w z)
    = 0
  rw [e, integral_add i1 i3, e2, integral_greenPotD_laplacian haf hafm hn]
  ring
