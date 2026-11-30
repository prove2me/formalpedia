-- Prove2me | solution 1 for Auto.aux_singlyCancellative_prismForm_expand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:08:45.002644+00:00
-- url     : https://prove2.me/submissions/91ae4c17-37f5-4e27-a0b0-44432202cc62

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_36.hex_1e.Thm_Auto_aux_measurePreserving_fourBlockReorder
public import Theorems.hex_14.hex_16.Thm_Auto_aux_prismBrascampLiebForm_eq_global
public import Theorems.hex_e1.hex_8e.Thm_Auto_singlyCancellativeKernel_memW0
public import Theorems.hex_e2.hex_3f.Thm_Auto_aux_integrable_singlyCancellativeExpandedPrismIntegrand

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
    (n k J : ℕ) (hJ : 1 ≤ J) (hk : 1 ≤ k) (hkn : k < n)
    (rho : Fin J → KKernel k) (phi : Fin J → ℝ → ℝ)
    (hrho : ∀ j, MemW0 (rho j)) (hphi : ∀ j, MemW0 (phi j))
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    prismBrascampLiebForm n k hk hkn.le (singlyCancellativeKernel k J rho phi)
      (fun i x => F i x) =
      ∑ j, ∫ p : ((RealVector k × ℝ) × ℝ) × RealVector n,
        aux_singlyCancellativeExpandedKernel k (rho j) (phi j) p.1 *
          ∏ h : Fin k → Fin 2, ∏ i : Fin (n - k + 1),
            F (prismIndex hk hkn.le i)
              (aux_prismPullback n k hkn.le h i p.1.1.1 p.1.1.2 p.2) := by
  classical
  let P : RealVector k → ℝ → RealVector n → ℝ := fun u s z =>
    ∏ h : Fin k → Fin 2, ∏ i : Fin (n - k + 1),
      F (prismIndex hk hkn.le i) (aux_prismPullback n k hkn.le h i u s z)
  let H : Fin J → ((RealVector k × ℝ) × ℝ) × RealVector n → ℝ := fun j p =>
    aux_singlyCancellativeExpandedKernel k (rho j) (phi j) p.1 *
      P p.1.1.1 p.1.1.2 p.2
  have hH (j : Fin J) : Integrable (H j) := by
    simpa [H, P] using
      aux_integrable_singlyCancellativeExpandedPrismIntegrand n k hk hkn.le
        (rho j) (hrho j) (phi j) (hphi j) F
  have hHs (j : Fin J) :
      Integrable (fun p : (RealVector k × (ℝ × RealVector n)) × ℝ =>
        H j (aux_fourBlockReorder k n p)) := by
    exact (aux_measurePreserving_fourBlockReorder k n).integrable_comp_of_integrable (hH j)
  let G : Fin J → (RealVector k × (ℝ × RealVector n)) × ℝ → ℝ := fun j p =>
    H j (aux_fourBlockReorder k n p)
  let Q : Fin J → RealVector k × (ℝ × RealVector n) → ℝ := fun j uw =>
    ∫ q : ℝ, G j (uw, q)
  have hG (j : Fin J) : Integrable (G j) := by
    simpa [G] using hHs j
  have hQ (j : Fin J) : Integrable (Q j) := by
    simpa [Q] using (hG j).integral_prod_left
  have hQsum : Integrable (fun uw : RealVector k × (ℝ × RealVector n) =>
      ∑ j, Q j uw) :=
    integrable_finsetSum Finset.univ (fun j _ => hQ j)
  have hQ_apply (j : Fin J) (u : RealVector k) (w : ℝ × RealVector n) :
      Q j (u, w) =
        (∫ q : ℝ, rho j (u, w.1 - q) * phi j q) * P u w.1 w.2 := by
    rcases w with ⟨s, z⟩
    change (∫ q : ℝ, H j (aux_fourBlockReorder k n ((u, (s, z)), q))) = _
    change (∫ q : ℝ, H j (((u, s), q), z)) = _
    dsimp [H]
    exact integral_mul_const _ _
  have hK : MemW0 (singlyCancellativeKernel k J rho phi) :=
    singlyCancellativeKernel_memW0 n k J hJ hk hkn rho phi hrho hphi
  rw [aux_prismBrascampLiebForm_eq_global n k hk hkn.le
    (singlyCancellativeKernel k J rho phi) hK F]
  change (∫ u : RealVector k, ∫ w : ℝ × RealVector n,
      (∑ j, ∫ q : ℝ, rho j (u, w.1 - q) * phi j q) * P u w.1 w.2) = _
  calc
    (∫ u : RealVector k, ∫ w : ℝ × RealVector n,
        (∑ j, ∫ q : ℝ, rho j (u, w.1 - q) * phi j q) * P u w.1 w.2) =
        ∫ u : RealVector k, ∫ w : ℝ × RealVector n, ∑ j, Q j (u, w) := by
          apply integral_congr_ae
          filter_upwards [] with u
          apply integral_congr_ae
          filter_upwards [] with w
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          rw [hQ_apply]
    _ = ∫ uw : RealVector k × (ℝ × RealVector n), ∑ j, Q j uw := by
      simpa only [Measure.volume_eq_prod] using
        (integral_prod (fun uw : RealVector k × (ℝ × RealVector n) =>
          ∑ j, Q j uw) hQsum).symm
    _ = ∑ j, ∫ uw : RealVector k × (ℝ × RealVector n), Q j uw := by
      exact integral_finsetSum Finset.univ (fun j _ => hQ j)
    _ = ∑ j, ∫ p : (RealVector k × (ℝ × RealVector n)) × ℝ, G j p := by
      apply Finset.sum_congr rfl
      intro j _
      simpa only [Measure.volume_eq_prod] using (integral_prod (G j) (hG j)).symm
    _ = ∑ j, ∫ p : ((RealVector k × ℝ) × ℝ) × RealVector n, H j p := by
      apply Finset.sum_congr rfl
      intro j _
      simpa [G] using
        (aux_measurePreserving_fourBlockReorder k n).integral_comp' (H j)
    _ = _ := by rfl
end Auto
