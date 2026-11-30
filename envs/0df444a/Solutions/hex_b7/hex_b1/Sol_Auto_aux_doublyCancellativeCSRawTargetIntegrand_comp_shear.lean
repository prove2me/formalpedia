-- Prove2me | solution 1 for Auto.aux_doublyCancellativeCSRawTargetIntegrand_comp_shear
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:33:31.885908+00:00
-- url     : https://prove2.me/submissions/413a4ef1-07d3-492f-92af-074a427e6acc

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_2f.hex_9c.Thm_Auto_aux_doublyCancellativeRawPairingShear_apply
public import Theorems.hex_2a.hex_08.Thm_Auto_aux_doublyCancellativeCS_coordinateSum_tail
public import Theorems.hex_31.hex_40.Thm_Auto_aux_doublyCancellativeCSRawA_tail_independent

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k : ℕ)
    (rho : KKernel (k + 1)) (phi : ℝ → ℝ)
    (F : Fin (k + 1 + 1) → SchwartzMap (RealVector (k + 1 + 1)) ℝ) :
    aux_doublyCancellativeCSRawTargetIntegrand k rho phi F ∘
      aux_doublyCancellativeRawPairingShear k =
      aux_doublyCancellativeCSRawSourceIntegrand k rho phi F := by
  funext p
  rcases p with ⟨⟨y, ⟨t, x⟩⟩, q⟩
  change aux_doublyCancellativeCSRawTargetIntegrand k rho phi F
    (aux_doublyCancellativeRawPairingShear k ((y, (t, x)), q)) = _
  rw [aux_doublyCancellativeRawPairingShear_apply]
  let i0 : Fin (k + 1 + 1 - (k + 1)) := ⟨0, by omega⟩
  have hsumx : coordinateSum x = x i0 := by
    simpa [i0] using aux_doublyCancellativeCS_coordinateSum_tail k x
  have hsumconst :
      coordinateSum (fun _ : Fin (k + 1 + 1 - (k + 1)) => x i0 - q) = x i0 - q := by
    simpa [i0] using aux_doublyCancellativeCS_coordinateSum_tail k
      (fun _ : Fin (k + 1 + 1 - (k + 1)) => x i0 - q)
  have hxconst : x = fun _ : Fin (k + 1 + 1 - (k + 1)) => x i0 := by
    funext i
    congr 1
    apply Fin.ext
    omega
  have hA := aux_doublyCancellativeCSRawA_tail_independent k phi F y t x
    (fun _ : Fin (k + 1 + 1 - (k + 1)) => x i0 - q)
  unfold aux_doublyCancellativeCSRawTargetIntegrand
    aux_doublyCancellativeCSRawSourceIntegrand aux_singlyCancellativeCSRawR
    aux_singlyCancellativeCSRawB
  rw [hsumx, hsumconst, ← hA, hxconst]
  ring_nf
end Auto
