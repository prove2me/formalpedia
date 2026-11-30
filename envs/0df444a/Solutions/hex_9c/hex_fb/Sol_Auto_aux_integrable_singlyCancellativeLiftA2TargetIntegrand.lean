-- Prove2me | solution 1 for Auto.aux_integrable_singlyCancellativeLiftA2TargetIntegrand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:03:20.906168+00:00
-- url     : https://prove2.me/submissions/5059757c-049c-45e4-b2e3-83d1eda95cb0

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_b0.hex_eb.Thm_Auto_aux_continuous_coordinateSum
public import Theorems.hex_6c.hex_86.Thm_Auto_aux_memW0_singlyCancellativeLiftExpandedKernel
public import Theorems.hex_88.hex_36.Thm_Auto_aux_integrable_singlyCancellativeLiftExpandedPrismIntegrand
public import Theorems.hex_82.hex_58.Thm_Auto_aux_measurePreserving_singlyCancellativeLiftA2_rawToTarget
public import Theorems.hex_5f.hex_3b.Thm_Auto_aux_singlyCancellativeLiftA2TargetIntegrand_comp_rawToTarget
public import Theorems.hex_c5.hex_74.Thm_Auto_MemW0_aux_continuous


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
    (k d : ℕ) (rho : KKernel k) (hrho : MemW0 rho)
    (phi : ℝ → ℝ) (hphi : MemW0 phi)
    (F : Fin (k + 1 + d) → SchwartzMap (RealVector (k + 1 + d)) ℝ) :
    Integrable (fun z : aux_singlyCancellativeA2Target k d =>
      aux_singlyCancellativeA2TargetKernelFactor k d rho phi z *
        aux_singlyCancellativeA2TargetCornerProduct k d (fun i x => F i x) z) := by
  let G : aux_singlyCancellativeA2Target k d → ℝ := fun z =>
    aux_singlyCancellativeA2TargetKernelFactor k d rho phi z *
      aux_singlyCancellativeA2TargetCornerProduct k d (fun i x => F i x) z
  let htail : d + 1 = k + 1 + d - (k + 1) + 1 := by omega
  have hpointCont (h : Fin (k + 1) → Fin 2) (i : Fin (d + 1)) : Continuous
      (fun z : aux_singlyCancellativeA2Target k d =>
        prismPoint (n := k + 1 + d) (k := k + 1) (by omega) (by omega)
          z.1.1 (aux_newPrismFiber k d z.2) h (Fin.cast htail i)) := by
    apply continuous_pi
    intro a
    unfold prismPoint concatVector
    split_ifs with ha
    · unfold cubeCorner
      split_ifs <;> fun_prop
    · unfold eraseVector aux_newPrismFiber
      fun_prop
  have hprodCont : Continuous
      (aux_singlyCancellativeA2TargetCornerProduct k d (fun i x => F i x)) := by
    unfold aux_singlyCancellativeA2TargetCornerProduct
    apply continuous_finsetProd Finset.univ
    intro h _
    apply continuous_finsetProd Finset.univ
    intro i _
    exact (F (prismIndex (show 1 ≤ k + 1 by omega) (by omega)
      (Fin.cast htail i))).continuous.comp (hpointCont h i)
  have hargCont : Continuous
      (fun z : aux_singlyCancellativeA2Target k d =>
        ((z.1.1.2 - z.1.1.1,
          coordinateSum z.1.1.1 + coordinateSum z.2), z.1.2)) := by
    have hu : Continuous (fun z : aux_singlyCancellativeA2Target k d =>
        z.1.1.2 - z.1.1.1) :=
      (continuous_snd.comp (continuous_fst.comp continuous_fst)).sub
        (continuous_fst.comp (continuous_fst.comp continuous_fst))
    have hs : Continuous (fun z : aux_singlyCancellativeA2Target k d =>
        coordinateSum z.1.1.1 + coordinateSum z.2) :=
      ((aux_continuous_coordinateSum (k + 1)).comp
        (continuous_fst.comp (continuous_fst.comp continuous_fst))).add
        ((aux_continuous_coordinateSum (d + 1)).comp continuous_snd)
    exact (hu.prodMk hs).prodMk (continuous_snd.comp continuous_fst)
  have hGmeas : Measurable G := by
    have hExpanded := aux_memW0_singlyCancellativeLiftExpandedKernel k rho hrho phi hphi
    dsimp [G, aux_singlyCancellativeA2TargetKernelFactor]
    exact ((hExpanded.aux_continuous.comp hargCont).mul hprodCont).measurable
  have hRaw := aux_integrable_singlyCancellativeLiftExpandedPrismIntegrand
    (k + 1 + d) k (by omega) (by omega) rho hrho phi hphi F
  have hcomp : Integrable (G ∘ aux_singlyCancellativeLiftA2_rawToTarget k d) := by
    rw [aux_singlyCancellativeLiftA2TargetIntegrand_comp_rawToTarget]
    exact hRaw
  exact ((aux_measurePreserving_singlyCancellativeLiftA2_rawToTarget k d).integrable_comp
    hGmeas.aestronglyMeasurable).mp hcomp
end Auto
