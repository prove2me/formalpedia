-- Prove2me | solution 1 for diskWeak_to_weak
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:19:18.995709+00:00
-- url     : https://prove2.me/submissions/7e0372b2-9994-403e-8377-c836358c9f5f

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_6c.hex_d6.Thm_DiskNice_contDiffAt
public import Theorems.hex_ae.hex_ef.Thm_DiskNice_continuousOn
public import Theorems.hex_ee.hex_b7.Thm_IsBesselSol_mono
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn
public import Theorems.hex_b6.hex_aa.Thm_IsHelmholtzOn_mono
public import Theorems.hex_1b.hex_b4.Thm_integral_image_holomorphic
public import Theorems.hex_19.hex_84.Thm_laplacian_comp_holomorphic


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}
variable {R0 : ℝ} {G : ℂ → ℂ}
theorem _root_.solution (hR0 : 1 < R0) (hG : DifferentiableOn ℂ G (ball 0 R0))
    (hinj : InjOn G (ball 0 R0)) {k : ℝ} {v : ℂ → ℝ} (hv : DiskWeak (confWeight G) k v)
    {g : ℂ → ℂ} (hgG : ∀ z ∈ ball (0 : ℂ) R0, g (G z) = z) :
    WeakDirichletHelmholtz G 1 k (fun z => v (g z)) := by
  intro W' w hW'o hW'sub hws hw0
  have hD1 : ball (0 : ℂ) 1 ⊆ ball 0 R0 := ball_subset_ball hR0.le
  have hcl1 : closedBall (0 : ℂ) 1 ⊆ ball 0 R0 := closedBall_subset_ball hR0
  rw [integral_image_holomorphic isOpen_ball (hG.mono hD1) (hinj.mono hD1)]
  set O := ball (0 : ℂ) R0 ∩ G ⁻¹' W'
  have hOo : IsOpen O := hG.continuousOn.isOpen_inter_preimage isOpen_ball hW'o
  have hDO : closedBall (0 : ℂ) 1 ⊆ O := fun η hη =>
    ⟨hcl1 hη, hW'sub (mem_image_of_mem G hη)⟩
  have hGs : ContDiffOn ℝ (⊤ : ℕ∞) G (ball 0 R0) :=
    (hG.contDiffOn isOpen_ball).restrict_scalars ℝ
  have hwG : ContDiffOn ℝ (⊤ : ℕ∞) (w ∘ G) O :=
    hws.comp (hGs.mono inter_subset_left) fun η hη => hη.2
  have h := hv O (w ∘ G) hOo hDO hwG fun η hη => hw0 (G η)
    (mem_image_of_mem G hη)
  rw [← h]
  refine setIntegral_congr_fun measurableSet_ball fun η hη => ?_
  have hηO : η ∈ O := hDO (ball_subset_closedBall hη)
  have hC2 : ContDiffAt ℝ 2 w (G η) :=
    (hws.contDiffAt (hW'o.mem_nhds hηO.2)).of_le (by norm_cast)
  rw [laplacian_comp_holomorphic isOpen_ball (hD1 hη) hG hC2]
  simp only [Function.comp_apply, hgG η (hD1 hη), confWeight]
  ring
