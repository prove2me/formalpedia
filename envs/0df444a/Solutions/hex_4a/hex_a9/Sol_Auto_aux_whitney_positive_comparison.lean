-- Prove2me | solution 1 for Auto.aux_whitney_positive_comparison
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:18:59.988987+00:00
-- url     : https://prove2.me/submissions/039d1991-7eea-4414-86b9-2712c8e0bfee

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_9b.hex_bd.Thm_Auto_liftPlaneKernel_memW0
public import Theorems.hex_b8.hex_5b.Thm_Auto_aux_whitney_lift_positive
public import Theorems.hex_f7.hex_06.Thm_Auto_aux_whitney_seminorm_le_of_positive_difference
public import Theorems.hex_79.hex_16.Thm_Auto_aux_formPos_tensorSquare
public import Theorems.hex_81.hex_aa.Thm_Auto_aux_memW0_add
public import Theorems.hex_77.hex_d2.Thm_Auto_aux_memW0_tensorSquare
public import Theorems.hex_bf.hex_3c.Thm_Auto_formPos


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (K : ℤ → RealPlane → ℝ) (p : ℤ → ℝ → ℝ)
    (hKmem : ∀ j, MemW0 (K j))
    (hpmem : ∀ j, MemW0 (p j))
    (hKpos : ∀ j g, aux_bounded g → 0 ≤ ∫ v : RealPlane,
      g v.1 * g v.2 * K j v) :
    kernelSequenceSeminorm n 1 (by omega) (by omega)
      (fun j => aux_liftPlaneKernel (K j)) ≤
    kernelSequenceSeminorm n 1 (by omega) (by omega)
      (fun j => aux_liftPlaneKernel (fun v => K j v + tensorSquare (p j) v)) := by
  let M0 : KernelSequence 1 := fun j =>
    aux_liftPlaneKernel (fun v => K j v + tensorSquare (p j) v)
  let M1 : KernelSequence 1 := fun j => aux_liftPlaneKernel (tensorSquare (p j))
  have hM0 : ∀ j : ℤ, MemW0 (M0 j) := by
    intro j
    dsimp [M0]
    apply liftPlaneKernel_memW0
    exact aux_memW0_add (hKmem j) (aux_memW0_tensorSquare _ (hpmem j))
  have hM1 : ∀ j : ℤ, MemW0 (M1 j) := by
    intro j
    dsimp [M1]
    exact liftPlaneKernel_memW0 _ (aux_memW0_tensorSquare _ (hpmem j))
  have hpos : ∀ (j : ℤ) (F : Fin n → SchwartzMap (RealVector n) ℝ),
      0 ≤ prismForm n 1 (by omega) (by omega)
        (fun y => M0 j y - M1 j y) (fun i => F i) := by
    intro j F
    have hquad := aux_whitney_lift_positive (K j) (hKpos j)
    have hform := formPos (show 1 ≤ n by omega) (aux_liftPlaneKernel (K j))
      (liftPlaneKernel_memW0 _ (hKmem j)) hquad F
    convert hform using 1
    congr 2
    funext y
    simp [M0, M1, aux_liftPlaneKernel, tensorSquare]
  have hpos1 : ∀ (j : ℤ) (F : Fin n → SchwartzMap (RealVector n) ℝ),
      0 ≤ prismForm n 1 (by omega) (by omega) (M1 j) (fun i => F i) := by
    intro j F
    change 0 ≤ prismForm n 1 (by omega) (by omega)
      (fun u => p j (u.1 0) * p j (u.2 0)) (fun i => F i)
    exact aux_formPos_tensorSquare (show 1 ≤ n by omega) (p j) (hpmem j) F
  have hEq : (fun j y => M0 j y - M1 j y) =
      (fun j => aux_liftPlaneKernel (K j)) := by
    ext j y
    simp [M0, M1, aux_liftPlaneKernel, tensorSquare]
  rw [← hEq]
  exact aux_whitney_seminorm_le_of_positive_difference hn M0 M1 hM0 hM1 hpos hpos1
end Auto
