-- Prove2me | solution 1 for RMT.concaveOn_integral_le_of_continuousWithinAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:01:04.916163+00:00
-- url     : https://prove2.me/submissions/04e5f472-9f80-4695-97e8-a424a910186e

import Definitions.hex_36.hex_b1.Def_SLT_MatrixInfra_MatCalc
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Theorems.hex_f4.hex_c3.Thm_Matrix_matrixEntryContinuousLinearMap_apply
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
import Theorems.hex_94.hex_cb.Thm_Matrix_traceRightMulLinearMap_apply
attribute [local simp] Matrix.matrixEntryContinuousLinearMap_apply
attribute [local simp] Matrix.singularValues_toEuclideanLin
attribute [local simp] Matrix.traceRightMulLinearMap_apply


section
set_option autoImplicit false
open MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator
open scoped Topology
open NormedSpace
noncomputable section
namespace RMT
variable {Ω : Type*} [MeasurableSpace Ω]
variable {n : Type*}
@[simp] private theorem matrixEntryLinearMap_apply (i j : n) (M : Matrix n n ℝ) :
    matrixEntryLinearMap i j M = M i j := rfl
variable [Fintype n]
variable [DecidableEq n]
end RMT
end
end

set_option autoImplicit false
open MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator
open scoped Topology
open NormedSpace
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
variable {n : Type*}
variable [Fintype n]
namespace RMT
theorem _root_.solution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Set E} {g : E → ℝ} {f : Ω → E}
    (hg : ConcaveOn ℝ s g)
    (hgc : ContinuousWithinAt g s (∫ x, f x ∂μ))
    (hfs : ∀ᵐ x ∂μ, f x ∈ s)
    (hfi : Integrable f μ)
    (hgi : Integrable (g ∘ f) μ) :
    (∫ x, g (f x) ∂μ) ≤ g (∫ x, f x ∂μ) := by
  let hypograph : Set (E × ℝ) := {p | p.1 ∈ s ∧ p.2 ≤ g p.1}
  have hhyp_conv : Convex ℝ hypograph := by
    simpa [hypograph] using hg.convex_hypograph
  have hpair_ae : ∀ᵐ x ∂μ, (f x, g (f x)) ∈ hypograph := by
    filter_upwards [hfs] with x hx
    exact ⟨hx, le_rfl⟩
  have hpair_int : Integrable (fun x => (f x, g (f x))) μ :=
    hfi.prodMk hgi
  have hclosure :
      (∫ x, (f x, g (f x)) ∂μ) ∈ closure hypograph := by
    exact hhyp_conv.closure.integral_mem isClosed_closure
      (hpair_ae.mono fun _ hx => subset_closure hx) hpair_int
  have hpair_eq :
      (∫ x, (f x, g (f x)) ∂μ) =
        (∫ x, f x ∂μ, ∫ x, g (f x) ∂μ) :=
    integral_pair hfi hgi
  rw [hpair_eq] at hclosure
  by_contra hnot
  have hlt : g (∫ x, f x ∂μ) < ∫ x, g (f x) ∂μ :=
    lt_of_not_ge hnot
  let m : ℝ := (g (∫ x, f x ∂μ) + ∫ x, g (f x) ∂μ) / 2
  have hgxm : g (∫ x, f x ∂μ) < m := by
    dsimp [m]
    linarith
  have hmy : m < ∫ x, g (f x) ∂μ := by
    dsimp [m]
    linarith
  have hcont_eventually :
      {z : E | g z < m} ∈ 𝓝[s] (∫ x, f x ∂μ) :=
    hgc (isOpen_Iio.mem_nhds hgxm)
  rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hcont_eventually with
    ⟨U, hU, hUs⟩
  let V : Set (E × ℝ) := U ×ˢ Set.Ioi m
  have hV_nhds : V ∈ 𝓝 (∫ x, f x ∂μ, ∫ x, g (f x) ∂μ) :=
    prod_mem_nhds hU (isOpen_Ioi.mem_nhds hmy)
  have hV_disjoint : Disjoint V hypograph := by
    rw [Set.disjoint_left]
    intro p hpV hph
    have hgm : g p.1 < m := hUs ⟨hpV.1, hph.1⟩
    have hmp : m < p.2 := hpV.2
    have hple : p.2 ≤ g p.1 := hph.2
    linarith
  have hV_inter_nonempty : (V ∩ hypograph).Nonempty :=
    mem_closure_iff_nhds.mp hclosure V hV_nhds
  rcases hV_inter_nonempty with ⟨p, hpV, hph⟩
  exact hV_disjoint.le_bot ⟨hpV, hph⟩
end RMT
