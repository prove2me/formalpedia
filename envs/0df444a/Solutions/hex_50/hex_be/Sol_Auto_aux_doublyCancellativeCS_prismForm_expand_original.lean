-- Prove2me | solution 1 for Auto.aux_doublyCancellativeCS_prismForm_expand_original
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:06:05.222102+00:00
-- url     : https://prove2.me/submissions/d63383f0-01e7-4f7e-ad36-ae1d2ad39c2e

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_cd.hex_3d.Thm_Auto_aux_integrable_doublyCancellativeCSOriginalIntegrand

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
    (k J : ℕ) (rho : Fin J → KKernel (k + 1))
    (phi : Fin J → ℝ → ℝ) (hrho : ∀ j, MemW0 (rho j))
    (hphi : ∀ j, MemW0 (phi j))
    (F : Fin (k + 1 + 1) → SchwartzMap (RealVector (k + 1 + 1)) ℝ) :
    prismBrascampLiebForm (k + 1 + 1) (k + 1) (by omega) (by omega)
      (doublyCancellativeKernel (k + 1 + 1) J rho phi) (fun i x => F i x) =
      ∑ j, ∫ p : aux_doublyCancellativeCSOriginalSpace (k + 1 + 1) (k + 1),
        aux_doublyCancellativeCSOriginalIntegrand (k + 1 + 1) (k + 1)
          (by omega) (by omega) (rho j) (phi j) F p := by
  classical
  let P : (RealVector (k + 1) × RealVector (k + 1)) →
      RealVector (k + 1 + 1 - (k + 1) + 1) → ℝ := fun y x =>
    ∏ h : Fin (k + 1) → Fin 2, ∏ i : Fin (k + 1 + 1 - (k + 1) + 1),
      F (prismIndex (by omega) (by omega) i)
        (prismPoint (by omega) (by omega) y x h i)
  let H : Fin J → aux_doublyCancellativeCSOriginalSpace (k + 1 + 1) (k + 1) → ℝ :=
    fun j p => aux_doublyCancellativeCSOriginalIntegrand (k + 1 + 1) (k + 1)
      (by omega) (by omega) (rho j) (phi j) F p
  have hH (j : Fin J) : Integrable (H j) := by
    simpa [H] using aux_integrable_doublyCancellativeCSOriginalIntegrand
      (k + 1 + 1) (k + 1) (by omega) (by omega) (rho j) (hrho j)
        (phi j) (hphi j) F
  let Q : Fin J → (RealVector (k + 1) × RealVector (k + 1)) ×
      RealVector (k + 1 + 1 - (k + 1) + 1) → ℝ := fun j yx =>
    ∫ r : ℝ, ∫ s : ℝ, H j ((yx, r), s)
  have hQ (j : Fin J) : Integrable (Q j) := by
    simpa [Q] using ((hH j).integral_prod_left).integral_prod_left
  have hQsum : Integrable (fun yx : (RealVector (k + 1) × RealVector (k + 1)) ×
      RealVector (k + 1 + 1 - (k + 1) + 1) => ∑ j, Q j yx) :=
    integrable_finsetSum Finset.univ (fun j _ => hQ j)
  have hQ_apply (j : Fin J) (y : RealVector (k + 1) × RealVector (k + 1))
      (x : RealVector (k + 1 + 1 - (k + 1) + 1)) :
      Q j (y, x) =
        (∫ r : ℝ, ∫ s : ℝ,
          rho j (y.2 - y.1, coordinateSum y.1 + coordinateSum x - r - s) *
            phi j r * phi j s) * P y x := by
    change (∫ r : ℝ, ∫ s : ℝ, H j (((y, x), r), s)) = _
    change (∫ r : ℝ, ∫ s : ℝ,
      (rho j (y.2 - y.1, coordinateSum y.1 + coordinateSum x - r - s) *
        phi j r * phi j s) * P y x) = _
    calc
      (∫ r : ℝ, ∫ s : ℝ,
        (rho j (y.2 - y.1, coordinateSum y.1 + coordinateSum x - r - s) *
          phi j r * phi j s) * P y x) =
          ∫ r : ℝ, (∫ s : ℝ,
            rho j (y.2 - y.1, coordinateSum y.1 + coordinateSum x - r - s) *
              phi j r * phi j s) * P y x := by
            apply integral_congr_ae
            filter_upwards [] with r
            exact integral_mul_const (P y x) _
      _ = _ := integral_mul_const (P y x) _
  unfold prismBrascampLiebForm doublyCancellativeKernel
  change (∫ y : RealVector (k + 1) × RealVector (k + 1),
      ∫ x : RealVector (k + 1 + 1 - (k + 1) + 1),
        (∑ j, ∫ r : ℝ, ∫ s : ℝ,
          rho j (y.2 - y.1, coordinateSum y.1 + coordinateSum x - r - s) *
            phi j r * phi j s) * P y x) = _
  calc
    (∫ y : RealVector (k + 1) × RealVector (k + 1),
      ∫ x : RealVector (k + 1 + 1 - (k + 1) + 1),
        (∑ j, ∫ r : ℝ, ∫ s : ℝ,
          rho j (y.2 - y.1, coordinateSum y.1 + coordinateSum x - r - s) *
            phi j r * phi j s) * P y x) =
        ∫ y : RealVector (k + 1) × RealVector (k + 1),
          ∫ x : RealVector (k + 1 + 1 - (k + 1) + 1), ∑ j, Q j (y, x) := by
            apply integral_congr_ae
            filter_upwards [] with y
            apply integral_congr_ae
            filter_upwards [] with x
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro j _
            rw [hQ_apply]
    _ = ∫ yx : (RealVector (k + 1) × RealVector (k + 1)) ×
        RealVector (k + 1 + 1 - (k + 1) + 1), ∑ j, Q j yx := by
          simpa only [Measure.volume_eq_prod] using
            (integral_prod (fun yx : (RealVector (k + 1) × RealVector (k + 1)) ×
              RealVector (k + 1 + 1 - (k + 1) + 1) => ∑ j, Q j yx) hQsum).symm
    _ = ∑ j, ∫ yx : (RealVector (k + 1) × RealVector (k + 1)) ×
        RealVector (k + 1 + 1 - (k + 1) + 1), Q j yx :=
          integral_finsetSum Finset.univ (fun j _ => hQ j)
    _ = ∑ j, ∫ p : ((RealVector (k + 1) × RealVector (k + 1)) ×
        RealVector (k + 1 + 1 - (k + 1) + 1)) × ℝ,
          ∫ s : ℝ, H j (p, s) := by
          apply Finset.sum_congr rfl
          intro j _
          simpa only [Measure.volume_eq_prod] using
            (integral_prod (fun p : ((RealVector (k + 1) × RealVector (k + 1)) ×
              RealVector (k + 1 + 1 - (k + 1) + 1)) × ℝ =>
                ∫ s : ℝ, H j (p, s)) ((hH j).integral_prod_left)).symm
    _ = ∑ j, ∫ p : aux_doublyCancellativeCSOriginalSpace (k + 1 + 1) (k + 1),
        H j p := by
          apply Finset.sum_congr rfl
          intro j _
          simpa only [Measure.volume_eq_prod] using (integral_prod (H j) (hH j)).symm
    _ = _ := by rfl
end Auto
