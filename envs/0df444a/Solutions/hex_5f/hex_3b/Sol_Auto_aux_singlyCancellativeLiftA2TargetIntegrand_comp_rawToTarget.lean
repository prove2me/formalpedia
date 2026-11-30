-- Prove2me | solution 1 for Auto.aux_singlyCancellativeLiftA2TargetIntegrand_comp_rawToTarget
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:02:31.893163+00:00
-- url     : https://prove2.me/submissions/b48baf81-c1be-430a-8e7d-f2ba570c2425

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_73.hex_1a.Thm_Auto_aux_prismCoordinates_kernelArguments
public import Theorems.hex_0e.hex_2a.Thm_Auto_aux_prismPoint_eq_prismPullbackCoordinates
public import Theorems.hex_21.hex_eb.Thm_Auto_aux_singlyCancellativeLiftA2_newPrismTailEquiv_apply
public import Theorems.hex_9a.hex_45.Thm_Auto_aux_singlyCancellativeLiftA2_rawToTarget_apply
public import Theorems.hex_69.hex_49.Thm_Auto_aux_singlyCancellativeLiftA2_coordinateSum_newPrismTailEquiv_symm

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    (k d : ℕ) (rho : KKernel k) (phi : ℝ → ℝ)
    (F : Fin (k + 1 + d) → RealVector (k + 1 + d) → ℝ) :
    (fun z : aux_singlyCancellativeA2Target k d =>
      aux_singlyCancellativeA2TargetKernelFactor k d rho phi z *
        aux_singlyCancellativeA2TargetCornerProduct k d F z) ∘
        aux_singlyCancellativeLiftA2_rawToTarget k d =
      fun p : ((RealVector (k + 1) × ℝ) × ℝ) × RealVector (k + 1 + d) =>
        aux_singlyCancellativeLiftExpandedKernel k rho phi p.1 *
          ∏ h : Fin (k + 1) → Fin 2,
            ∏ i : Fin (k + 1 + d - (k + 1) + 1),
              F (prismIndex (show 1 ≤ k + 1 by omega) (by omega) i)
                (aux_prismPullback (k + 1 + d) (k + 1) (by omega)
                  h i p.1.1.1 p.1.1.2 p.2) := by
  funext p
  rcases p with ⟨⟨⟨u, s⟩, q⟩, z⟩
  change (aux_singlyCancellativeA2TargetKernelFactor k d rho phi
      (aux_singlyCancellativeLiftA2_rawToTarget k d (((u, s), q), z)) *
        aux_singlyCancellativeA2TargetCornerProduct k d F
          (aux_singlyCancellativeLiftA2_rawToTarget k d (((u, s), q), z))) = _
  rw [aux_singlyCancellativeLiftA2_rawToTarget_apply]
  let c := aux_prismCoordinates (k + 1 + d) (k + 1) (by omega) (u, (s, z))
  let x := (aux_singlyCancellativeLiftA2_newPrismTailEquiv k d).symm c.2
  have htail : aux_newPrismFiber k d x = c.2 := by
    rw [← aux_singlyCancellativeLiftA2_newPrismTailEquiv_apply]
    exact (aux_singlyCancellativeLiftA2_newPrismTailEquiv k d).apply_symm_apply c.2
  have hsum : coordinateSum x = coordinateSum c.2 :=
    aux_singlyCancellativeLiftA2_coordinateSum_newPrismTailEquiv_symm k d c.2
  have hkernel :
      (c.1.2 - c.1.1, coordinateSum c.1.1 + coordinateSum c.2) = (u, s) := by
    exact aux_prismCoordinates_kernelArguments (k + 1 + d) (k + 1) (by omega) u s z
  have hproduct :
      aux_singlyCancellativeA2TargetCornerProduct k d F ((c.1, q), x) =
        ∏ h : Fin (k + 1) → Fin 2,
          ∏ i : Fin (k + 1 + d - (k + 1) + 1),
            F (prismIndex (show 1 ≤ k + 1 by omega) (by omega) i)
              (aux_prismPullback (k + 1 + d) (k + 1) (by omega)
                h i u s z) := by
    unfold aux_singlyCancellativeA2TargetCornerProduct
    rw [htail]
    apply Finset.prod_congr rfl
    intro h _
    let e : Fin (d + 1) ≃ Fin (k + 1 + d - (k + 1) + 1) :=
      (Fin.castOrderIso (by omega)).toEquiv
    let g : Fin (k + 1 + d - (k + 1) + 1) → ℝ := fun i =>
      F (prismIndex (show 1 ≤ k + 1 by omega) (by omega) i)
        (aux_prismPullback (k + 1 + d) (k + 1) (by omega) h i u s z)
    rw [← e.prod_comp g]
    apply Finset.prod_congr rfl
    intro i _
    dsimp [e, g]
    exact congrArg (F _)
      (aux_prismPoint_eq_prismPullbackCoordinates (k + 1 + d) (k + 1)
        (by omega) (by omega) u s z h (Fin.cast (by omega) i))
  change aux_singlyCancellativeLiftExpandedKernel k rho phi
      ((c.1.2 - c.1.1, coordinateSum c.1.1 + coordinateSum x), q) *
        aux_singlyCancellativeA2TargetCornerProduct k d F ((c.1, q), x) = _
  rw [hsum, hkernel, hproduct]
end Auto
