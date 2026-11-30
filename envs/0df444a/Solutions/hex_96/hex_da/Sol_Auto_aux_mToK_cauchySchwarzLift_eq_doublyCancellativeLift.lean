-- Prove2me | solution 1 for Auto.aux_mToK_cauchySchwarzLift_eq_doublyCancellativeLift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:26:12.856124+00:00
-- url     : https://prove2.me/submissions/25726064-253f-4ab0-b752-4faead493f38

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_0a.hex_c4.Thm_Auto_aux_mToK_cauchySchwarzLift
public import Theorems.hex_09.hex_ff.Thm_Auto_aux_doublyCancellativeLift_eq_singlyCancellativeLift


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    (k J : ℕ) (hk : 1 ≤ k) (rho : Fin J → MKernel k)
    (phi : Fin J → ℝ → ℝ) (hrho : ∀ j, MemW0 (rho j))
    (hphi : ∀ j, MemW0 (phi j)) :
    mToK (k + 1) (by omega) (cauchySchwarzLift rho phi) =
      doublyCancellativeLift (k + 1) J (by omega)
        (fun j => mToK k hk (fun y => |rho j y|)) phi := by
  calc
    mToK (k + 1) (by omega) (cauchySchwarzLift rho phi) =
        singlyCancellativeLift k J
          (fun j => mToK k hk (fun y => |rho j y|)) phi :=
      aux_mToK_cauchySchwarzLift k J hk rho phi hrho hphi
    _ = doublyCancellativeLift (k + 1) J (by omega)
          (fun j => mToK k hk (fun y => |rho j y|)) phi :=
      (aux_doublyCancellativeLift_eq_singlyCancellativeLift k J
        (fun j => mToK k hk (fun y => |rho j y|)) phi).symm
end Auto
