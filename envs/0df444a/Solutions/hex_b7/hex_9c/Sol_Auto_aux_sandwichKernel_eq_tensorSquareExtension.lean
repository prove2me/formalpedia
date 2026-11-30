-- Prove2me | solution 1 for Auto.aux_sandwichKernel_eq_tensorSquareExtension
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:39:09.331851+00:00
-- url     : https://prove2.me/submissions/fd93531f-28a2-48b9-9f44-481c685b6995

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Definitions.hex_86.hex_00.Def_LeanNct_Auto_Preliminaries_MultiplicativelySpacedMonotoneSequences
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Theorems.hex_02.hex_e0.Thm_Auto_aux_sandwich_factor
public import Theorems.hex_01.hex_b9.Thm_Auto_aux_prod_univ_succAbove_cast

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (X : DoubleSequence γ.k) (i : Fin γ.k)
    (j : ℤ) (f : ℝ → ℝ) (hX : X i j = tensorSquare f) :
    sandwichKernel γ X i j =
      tensorSquareExtension γ.k γ.one_le_k i (aux_positiveTermsOutside γ i j) f := by
  classical
  funext y
  let hK : γ.k - 1 + 1 = γ.k := Nat.sub_add_cancel γ.one_le_k
  let i' : Fin (γ.k - 1 + 1) := Fin.cast hK.symm i
  let e : Fin (γ.k - 1) → Fin γ.k := fun r => Fin.cast hK (i'.succAbove r)
  let a : Fin γ.k → ℝ := fun m => gammaGaussian γ m j (y.1 m, y.2 m)
  let b : Fin γ.k → ℝ := fun m => gammaGaussian γ m (j - 1) (y.1 m, y.2 m)
  let c : Fin γ.k → ℝ := fun m => tensorSquare f (y.1 m, y.2 m)
  let B : Fin γ.k → ℝ := fun m => if m < i then a m else if i < m then b m else c m
  have hcenter : X i j (y.1 i, y.2 i) = c i := by
    simpa [c] using congrFun hX (y.1 i, y.2 i)
  have hsandwich : sandwichKernel γ X i j y = ∏ m, B m := by
    calc
      sandwichKernel γ X i j y =
          (∏ m ∈ Finset.univ.filter (fun m => m < i), a m) *
            X i j (y.1 i, y.2 i) *
          ∏ m ∈ Finset.univ.filter (fun m => i < m), b m := by rfl
      _ = (∏ m ∈ Finset.univ.filter (fun m => m < i), a m) * c i *
          ∏ m ∈ Finset.univ.filter (fun m => i < m), b m := by rw [hcenter]
      _ = ∏ m, B m := (aux_sandwich_factor i a b c).symm
  have hsplit : (∏ m, B m) = B i * ∏ r : Fin (γ.k - 1), B (e r) := by
    exact aux_prod_univ_succAbove_cast γ i B
  have houtside : aux_positiveTermsOutside γ i j
      (aux_eraseVector γ.k γ.one_le_k i y.1,
        aux_eraseVector γ.k γ.one_le_k i y.2) =
      ∏ r : Fin (γ.k - 1), B (e r) := by
    apply Finset.prod_congr rfl
    intro r hr
    have hne : e r ≠ i := by
      intro heq
      have hcast := congrArg (Fin.cast hK.symm) heq
      have hs : i'.succAbove r = i' := by simp [e, i'] at hcast
      exact Fin.succAbove_ne i' r hs
    by_cases hlt : e r < i
    · simp [aux_eraseVector, B, a, b, c, e, i', hlt]
    · have hgt : i < e r := (lt_or_gt_of_ne hne).resolve_left hlt
      simp [aux_eraseVector, B, a, b, c, e, i', hlt, hgt]
  have htensor : tensorSquareExtension γ.k γ.one_le_k i
      (aux_positiveTermsOutside γ i j) f y =
      (∏ r : Fin (γ.k - 1), B (e r)) * c i := by
    change aux_positiveTermsOutside γ i j
        (aux_eraseVector γ.k γ.one_le_k i y.1,
          aux_eraseVector γ.k γ.one_le_k i y.2) *
        tensorSquare f (y.1 i, y.2 i) =
      (∏ r : Fin (γ.k - 1), B (e r)) * c i
    rw [houtside]
  calc
    sandwichKernel γ X i j y = ∏ m, B m := hsandwich
    _ = B i * ∏ r : Fin (γ.k - 1), B (e r) := hsplit
    _ = c i * ∏ r : Fin (γ.k - 1), B (e r) := by simp [B]
    _ = (∏ r : Fin (γ.k - 1), B (e r)) * c i := mul_comm _ _
    _ = tensorSquareExtension γ.k γ.one_le_k i (aux_positiveTermsOutside γ i j) f y :=
      htensor.symm
end Auto
