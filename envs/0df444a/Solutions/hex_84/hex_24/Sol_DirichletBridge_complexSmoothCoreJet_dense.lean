-- Prove2me | solution 1 for DirichletBridge.complexSmoothCoreJet_dense
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:50:45.655598+00:00
-- url     : https://prove2.me/submissions/356c12f7-a05c-4989-b4be-d406898e4247

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_13.hex_f1.Thm_DirichletBridge_assembleComplexH01_parts
public import Theorems.hex_00.hex_b4.Thm_DirichletBridge_continuous_assembleComplexH01

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open DirichletBridge
open MeasureTheory Set Topology
open scoped InnerProductSpace
set_option maxHeartbeats 800000
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (hΩ : MeasurableSet Ω) :
    DenseRange (complexSmoothCoreJet Ω) := by
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  let u : H01 Ω := realH01Part Ω hΩ x
  let v : H01 Ω := imagH01Part Ω hΩ x
  let A : H01 Ω × H01 Ω → ComplexH01 Ω :=
    fun p => assembleComplexH01 Ω p.1 p.2
  have hcont : ContinuousAt A (u, v) :=
    (continuous_assembleComplexH01 Ω).continuousAt
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hcont ε hε
  obtain ⟨ur, hur, hdu⟩ := Metric.mem_closure_iff.mp (coreToH01_dense Ω u) δ hδ
  obtain ⟨vi, hvi, hdv⟩ := Metric.mem_closure_iff.mp (coreToH01_dense Ω v) δ hδ
  obtain ⟨p, rfl⟩ := hur
  obtain ⟨q, rfl⟩ := hvi
  rw [dist_comm] at hdu hdv
  have hpq : dist (coreToH01 Ω p, coreToH01 Ω q) (u, v) < δ := by
    rw [Prod.dist_eq]
    exact max_lt_iff.mpr ⟨hdu, hdv⟩
  have hnear := hclose hpq
  have hA : A (u, v) = x := assembleComplexH01_parts Ω hΩ x
  have hApq : A (coreToH01 Ω p, coreToH01 Ω q) = complexSmoothCoreJet Ω (p, q) := rfl
  rw [hA, hApq] at hnear
  refine ⟨complexSmoothCoreJet Ω (p, q), ⟨(p, q), rfl⟩, ?_⟩
  simpa only [dist_comm] using hnear
end DirichletBridge
