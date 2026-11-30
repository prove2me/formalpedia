-- Prove2me | solution 1 for Auto.aux_phiJ_q_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:24:10.163181+00:00
-- url     : https://prove2.me/submissions/02695c15-cef1-4c0e-9fdc-0fc802d3f299

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_83.hex_78.Thm_Auto_aux_phiJ_q_eq_inner
public import Theorems.hex_c2.hex_32.Thm_Auto_aux_phiJ_q_eq_outer

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (A B : Set ℝ) (theta p : ℝ → ℝ)
    (htheta : ContDiff ℝ (⊤ : ℕ∞) theta)
    (hp : ContDiff ℝ (⊤ : ℕ∞) p)
    (hAclosed : IsClosed A)
    (hAB : A ⊆ interior B)
    (htheta_one : ∀ x ∈ B, theta x = 1)
    (htheta_nonneg : ∀ x, 0 ≤ theta x)
    (hp_off : ∀ x ∉ A, p x = 0)
    (hp_le_one : ∀ x, p x ≤ 1) :
    ContDiff ℝ (⊤ : ℕ∞) (aux_phiJ_q theta p) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ A
  · have hxB : x ∈ interior B := hAB hx
    have hBnhds : B ∈ nhds x := mem_interior_iff_mem_nhds.mp hxB
    have heq : aux_phiJ_q theta p =ᶠ[nhds x] (fun y => √(2 - p y)) := by
      filter_upwards [hBnhds] with y hy
      exact aux_phiJ_q_eq_inner theta p B htheta_one hy
    have hinside : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : ℝ => 2 - p y) x :=
      (contDiff_const.sub hp).contDiffAt
    apply (hinside.sqrt (by linarith [hp_le_one x])).congr_of_eventuallyEq heq
  · have hAn : Aᶜ ∈ nhds x := hAclosed.isOpen_compl.mem_nhds hx
    have heq : aux_phiJ_q theta p =ᶠ[nhds x] (fun y => √2 * theta y) := by
      filter_upwards [hAn] with y hy
      exact aux_phiJ_q_eq_outer theta p A htheta_nonneg hp_off hy
    exact (contDiff_const.mul htheta).contDiffAt.congr_of_eventuallyEq heq
end Auto
