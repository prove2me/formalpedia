-- Prove2me | solution 1 for Auto.aux_doublyCancellativeLift_prism_nonnegative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:09:42.921678+00:00
-- url     : https://prove2.me/submissions/880ff2af-7d59-4a3b-930b-88110c8ced7a

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_4d.hex_65.Thm_Auto_aux_prismBrascampLiebForm_finset_sum
public import Theorems.hex_54.hex_54.Thm_Auto_aux_doublyCancellativeLift_eq_sum_monotonicity
public import Theorems.hex_64.hex_b1.Thm_Auto_aux_memW0_abs
public import Theorems.hex_43.hex_4d.Thm_Auto_aux_memW0_positivityKernel
public import Theorems.hex_bf.hex_86.Thm_Auto_positivityKernel_nonnegative


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    (n J : ℕ) (hn : 2 ≤ n) (rho : Fin J → KKernel (n - 1))
    (phi : Fin J → ℝ → ℝ) (hrho : ∀ j, MemW0 (rho j))
    (hphi : ∀ j, MemW0 (phi j))
    (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (hF : F ∈ normalizedFunctionTuples n) :
    0 ≤ prismBrascampLiebForm n n (by omega) le_rfl
      (doublyCancellativeLift n J (by omega) rho phi) (fun i x => F i x) := by
  cases n with
  | zero => omega
  | succ k =>
    simp only [Nat.succ_sub_one] at rho hrho ⊢
    let A : Fin J → KKernel (k + 1) := fun j =>
      monotonicityKernel k (fun u => |rho j u|) (phi j)
    have hA (j : Fin J) : MemW0 (A j) := by
      simpa [A, monotonicityKernel] using aux_memW0_positivityKernel k
        (fun u => |rho j u|) (aux_memW0_abs (hrho j)) (phi j) (hphi j) (Fin.last k)
    have hPos (j : Fin J) : 0 ≤
        prismBrascampLiebForm (k + 1) (k + 1) (by omega) le_rfl
          (A j) (fun i x => F i x) := by
      simpa [A, monotonicityKernel] using positivityKernel_nonnegative
        (k + 1) k (by omega) (by omega) (fun u => |rho j u|)
          (aux_memW0_abs (hrho j)) (fun u => abs_nonneg _) (phi j) (hphi j)
          (Fin.last k) F hF
    rw [aux_doublyCancellativeLift_eq_sum_monotonicity k J rho phi]
    change 0 ≤ prismBrascampLiebForm (k + 1) (k + 1) (by omega) le_rfl
      (fun u => ∑ j, A j u) (fun i x => F i x)
    rw [aux_prismBrascampLiebForm_finset_sum (k + 1) (k + 1) J
      (by omega) le_rfl A hA F]
    exact Finset.sum_nonneg fun j _ => hPos j
end Auto
