-- Prove2me | solution 1 for Auto.cauchySchwarzAtNMinusOne_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:12:30.388358+00:00
-- url     : https://prove2.me/submissions/eccb9a3f-64c4-4b2e-8254-1e368f1726bf

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_cc.hex_0c.Thm_Auto_mToK_memW0
public import Theorems.hex_42.hex_44.Thm_Auto_aux_abs_mToK_le_mToK_abs
public import Theorems.hex_f5.hex_1b.Thm_Auto_aux_mToK_abs_nonnegative
public import Theorems.hex_ff.hex_e0.Thm_Auto_aux_mToK_doublyCauchySchwarzKernel
public import Theorems.hex_96.hex_da.Thm_Auto_aux_mToK_cauchySchwarzLift_eq_doublyCancellativeLift
public import Theorems.hex_e0.hex_a9.Thm_Auto_aux_doublyCancellativeLift_sSup_le
public import Theorems.hex_64.hex_b1.Thm_Auto_aux_memW0_abs
public import Theorems.hex_1c.hex_0f.Thm_Auto_doublyCancellativeCauchySchwarz_bound


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    (k J : ℕ) (hk : 1 ≤ k) (hJ : 1 ≤ J)
    (rho : Fin J → MKernel k) (phi : Fin J → ℝ → ℝ)
    (hrho : ∀ j, MemW0 (rho j)) (hphi : ∀ j, MemW0 (phi j))
    (i : Fin k) (F : Fin (k + 1) → SchwartzMap (RealVector (k + 1)) ℝ)
    (hF : F ∈ normalizedFunctionTuples (k + 1)) :
    |prismForm (k + 1) k hk (by omega)
      (doublyCauchySchwarzKernel rho phi i) (fun a x => F a x)| ≤
      sSup (Set.range (fun G : NormalizedFunctionTuple (k + 1) =>
        |prismForm (k + 1) (k + 1) (by omega) le_rfl
          (cauchySchwarzLift rho phi) (fun a x => G.1 a x)|)) := by
  let Krho : Fin J → KKernel k := fun j => mToK k hk (rho j)
  let Kabs : Fin J → KKernel k := fun j => mToK k hk (fun y => |rho j y|)
  have hKrho (j : Fin J) : MemW0 (Krho j) := by
    dsimp [Krho]
    exact mToK_memW0 (k + 1) k hk (by omega) (rho j) (hrho j)
  have hKabs (j : Fin J) : MemW0 (Kabs j) := by
    dsimp [Kabs]
    exact mToK_memW0 (k + 1) k hk (by omega) (fun y => |rho j y|)
      (aux_memW0_abs (hrho j))
  have hKabs_nonneg (j : Fin J) (u : RealVector k × ℝ) : 0 ≤ Kabs j u := by
    dsimp [Kabs]
    exact aux_mToK_abs_nonnegative k hk (rho j) u
  have hle (j : Fin J) (u : RealVector k × ℝ) :
      |Krho j u| ≤ |Kabs j u| := by
    calc
      |Krho j u| ≤ Kabs j u := by
        dsimp [Krho, Kabs]
        exact aux_abs_mToK_le_mToK_abs k hk (rho j) u
      _ = |Kabs j u| := (abs_of_nonneg (hKabs_nonneg j u)).symm
  have hKernelTransport := aux_mToK_doublyCauchySchwarzKernel k J hk rho phi hrho hphi i
  have hLiftTransport :=
    aux_mToK_cauchySchwarzLift_eq_doublyCancellativeLift k J hk rho phi hrho hphi
  have hKbound := doublyCancellativeCauchySchwarz_bound (k + 1) J (by omega) hJ
    Krho phi hKrho hphi F hF
  have hSup := aux_doublyCancellativeLift_sSup_le (k + 1) J (by omega) hJ
    Krho Kabs phi hKrho hKabs hphi hle F hF
  calc
    |prismForm (k + 1) k hk (by omega)
        (doublyCauchySchwarzKernel rho phi i) (fun a x => F a x)| =
        |prismBrascampLiebForm (k + 1) k hk (by omega)
          (doublyCancellativeKernel (k + 1) J Krho phi) (fun a x => F a x)| := by
      unfold prismForm
      rw [hKernelTransport]
    _ ≤ sSup (Set.range (fun G : NormalizedFunctionTuple (k + 1) =>
        |prismBrascampLiebForm (k + 1) (k + 1) (by omega) le_rfl
          (doublyCancellativeLift (k + 1) J (by omega) Krho phi)
          (fun a x => G.1 a x)|)) := hKbound
    _ ≤ sSup (Set.range (fun G : NormalizedFunctionTuple (k + 1) =>
        |prismBrascampLiebForm (k + 1) (k + 1) (by omega) le_rfl
          (doublyCancellativeLift (k + 1) J (by omega) Kabs phi)
          (fun a x => G.1 a x)|)) := hSup
    _ = sSup (Set.range (fun G : NormalizedFunctionTuple (k + 1) =>
        |prismForm (k + 1) (k + 1) (by omega) le_rfl
          (cauchySchwarzLift rho phi) (fun a x => G.1 a x)|)) := by
      congr 1
      funext G
      unfold prismForm
      rw [hLiftTransport]
end Auto
