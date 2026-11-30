-- Prove2me | solution 1 for Auto.aux_singlyCancellativeLift_prismForm_expand_A2Target
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:04:58.537752+00:00
-- url     : https://prove2.me/submissions/94a5b6fd-b0a5-432d-9bb8-a9ca1835a919

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_36.hex_1e.Thm_Auto_aux_measurePreserving_fourBlockReorder
public import Theorems.hex_14.hex_16.Thm_Auto_aux_prismBrascampLiebForm_eq_global
public import Theorems.hex_88.hex_36.Thm_Auto_aux_integrable_singlyCancellativeLiftExpandedPrismIntegrand
public import Theorems.hex_4b.hex_53.Thm_Auto_singlyCancellativeLift_memW0
public import Theorems.hex_82.hex_58.Thm_Auto_aux_measurePreserving_singlyCancellativeLiftA2_rawToTarget
public import Theorems.hex_5f.hex_3b.Thm_Auto_aux_singlyCancellativeLiftA2TargetIntegrand_comp_rawToTarget
public import Theorems.hex_9c.hex_fb.Thm_Auto_aux_integrable_singlyCancellativeLiftA2TargetIntegrand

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
    (k d J : ℕ) (hJ : 1 ≤ J) (hk : 1 ≤ k)
    (rho : Fin J → KKernel k) (phi : Fin J → ℝ → ℝ)
    (hrho : ∀ j, MemW0 (rho j)) (hphi : ∀ j, MemW0 (phi j))
    (F : Fin (k + 1 + d) → SchwartzMap (RealVector (k + 1 + d)) ℝ) :
    prismBrascampLiebForm (k + 1 + d) (k + 1) (by omega) (by omega)
      (singlyCancellativeLift k J rho phi) (fun i x => F i x) =
      ∑ j : Fin J, ∫ z : aux_singlyCancellativeA2Target k d,
        aux_singlyCancellativeA2TargetKernelFactor k d (rho j) (phi j) z *
          aux_singlyCancellativeA2TargetCornerProduct k d (fun i x => F i x) z := by
  let N := k + 1 + d
  let U := RealVector (k + 1)
  let H : Fin J → (((U × ℝ) × ℝ) × RealVector N) → ℝ := fun j p =>
    aux_singlyCancellativeLiftExpandedKernel k (rho j) (phi j) p.1 *
      ∏ h : Fin (k + 1) → Fin 2,
        ∏ i : Fin (N - (k + 1) + 1),
          F (prismIndex (show 1 ≤ k + 1 by omega) (by omega) i)
            (aux_prismPullback N (k + 1) (by omega)
              h i p.1.1.1 p.1.1.2 p.2)
  have hH (j : Fin J) : Integrable (H j) := by
    dsimp [H, N, U]
    exact aux_integrable_singlyCancellativeLiftExpandedPrismIntegrand
      (k + 1 + d) k (by omega) (by omega) (rho j) (hrho j) (phi j) (hphi j) F
  let E := aux_fourBlockReorder (k + 1) N
  have hE : MeasurePreserving E volume volume :=
    aux_measurePreserving_fourBlockReorder (k + 1) N
  have hHE (j : Fin J) : Integrable (H j ∘ E) :=
    hE.integrable_comp_of_integrable (hH j)
  let Q : Fin J → U × (ℝ × RealVector N) → ℝ := fun j w =>
    ∫ q : ℝ, H j (E (w, q))
  have hQ (j : Fin J) : Integrable (Q j) := by
    dsimp [Q]
    exact (hHE j).integral_prod_left
  have hQapply (j : Fin J) (u : U) (w : ℝ × RealVector N) :
      Q j (u, w) =
        (∫ q : ℝ, aux_singlyCancellativeLiftExpandedKernel k (rho j) (phi j)
          ((u, w.1), q)) *
          (∏ h : Fin (k + 1) → Fin 2,
            ∏ i : Fin (N - (k + 1) + 1),
              F (prismIndex (show 1 ≤ k + 1 by omega) (by omega) i)
                (aux_prismPullback N (k + 1) (by omega) h i u w.1 w.2)) := by
    rcases w with ⟨s, z⟩
    change (∫ q : ℝ, H j (E ((u, (s, z)), q))) = _
    change (∫ q : ℝ, H j (((u, s), q), z)) = _
    dsimp [H]
    exact integral_mul_const _ _
  have hQsum : Integrable (fun w : U × (ℝ × RealVector N) => ∑ j, Q j w) :=
    integrable_finsetSum Finset.univ (fun j _ => hQ j)
  have hLift : MemW0 (singlyCancellativeLift k J rho phi) :=
    singlyCancellativeLift_memW0 N k J hJ hk (by omega) rho phi hrho hphi
  calc
    prismBrascampLiebForm N (k + 1) (by omega) (by omega)
        (singlyCancellativeLift k J rho phi) (fun i x => F i x) =
        ∫ u : U, ∫ w : ℝ × RealVector N,
          singlyCancellativeLift k J rho phi (u, w.1) *
            ∏ h : Fin (k + 1) → Fin 2,
              ∏ i : Fin (N - (k + 1) + 1),
                F (prismIndex (show 1 ≤ k + 1 by omega) (by omega) i)
                  (aux_prismPullback N (k + 1) (by omega)
                    h i u w.1 w.2) := by
          exact aux_prismBrascampLiebForm_eq_global N (k + 1) (by omega) (by omega)
            (singlyCancellativeLift k J rho phi) hLift F
    _ = ∫ u : U, ∫ w : ℝ × RealVector N, ∑ j, Q j (u, w) := by
      apply integral_congr_ae
      filter_upwards [] with u
      apply integral_congr_ae
      filter_upwards [] with w
      rcases w with ⟨s, z⟩
      change (∑ j : Fin J, ∫ q : ℝ,
        aux_singlyCancellativeLiftExpandedKernel k (rho j) (phi j) ((u, s), q)) *
          (∏ h : Fin (k + 1) → Fin 2,
            ∏ i : Fin (N - (k + 1) + 1),
              F (prismIndex (show 1 ≤ k + 1 by omega) (by omega) i)
                (aux_prismPullback N (k + 1) (by omega) h i u s z)) =
          ∑ j, Q j (u, (s, z))
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      exact (hQapply j u (s, z)).symm
    _ = ∫ w : U × (ℝ × RealVector N), ∑ j, Q j w := by
      simpa only [Measure.volume_eq_prod] using (integral_prod _ hQsum).symm
    _ = ∑ j, ∫ w : U × (ℝ × RealVector N), Q j w := by
      exact integral_finsetSum Finset.univ (fun j _ => hQ j)
    _ = ∑ j, ∫ p : (U × (ℝ × RealVector N)) × ℝ, H j (E p) := by
      apply Finset.sum_congr rfl
      intro j _
      simpa [Q, Function.comp_def, Measure.volume_eq_prod] using
        (integral_prod (H j ∘ E) (hHE j)).symm
    _ = ∑ j, ∫ p : ((U × ℝ) × ℝ) × RealVector N, H j p := by
      apply Finset.sum_congr rfl
      intro j _
      exact hE.integral_comp' (H j)
    _ = ∑ j : Fin J, ∫ z : aux_singlyCancellativeA2Target k d,
        aux_singlyCancellativeA2TargetKernelFactor k d (rho j) (phi j) z *
          aux_singlyCancellativeA2TargetCornerProduct k d (fun i x => F i x) z := by
      apply Finset.sum_congr rfl
      intro j _
      let G : aux_singlyCancellativeA2Target k d → ℝ := fun z =>
        aux_singlyCancellativeA2TargetKernelFactor k d (rho j) (phi j) z *
          aux_singlyCancellativeA2TargetCornerProduct k d (fun i x => F i x) z
      have hG : Integrable G :=
        aux_integrable_singlyCancellativeLiftA2TargetIntegrand k d (rho j) (hrho j)
          (phi j) (hphi j) F
      let hmp := aux_measurePreserving_singlyCancellativeLiftA2_rawToTarget k d
      have hchange := MeasureTheory.integral_map hmp.measurable.aemeasurable
        (show AEStronglyMeasurable G
          (Measure.map (aux_singlyCancellativeLiftA2_rawToTarget k d) volume) by
          simpa [hmp.map_eq] using hG.aestronglyMeasurable)
      rw [hmp.map_eq] at hchange
      change (∫ p : ((U × ℝ) × ℝ) × RealVector N, H j p) = ∫ z, G z
      calc
        (∫ p : ((U × ℝ) × ℝ) × RealVector N, H j p) =
            ∫ p : ((U × ℝ) × ℝ) × RealVector N,
              G (aux_singlyCancellativeLiftA2_rawToTarget k d p) := by
          apply integral_congr_ae
          filter_upwards [] with p
          simpa [G, H, N, U] using
            (congrFun
              (aux_singlyCancellativeLiftA2TargetIntegrand_comp_rawToTarget
                k d (rho j) (phi j) (fun i x => F i x)) p).symm
        _ = ∫ z, G z := hchange.symm
end Auto
