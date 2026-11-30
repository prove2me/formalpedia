-- Prove2me | solution 1 for Auto.aux_singlyCancellativeA2_weightedSquare_eq_source
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:10:27.615773+00:00
-- url     : https://prove2.me/submissions/b4f733f8-ee6a-4441-84af-a8581bb6ceb6

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_06.hex_9a.Thm_Auto_aux_measurePreserving_singlyCancellativeA2SourceSquareReorder
public import Theorems.hex_25.hex_57.Thm_Auto_aux_singlyCancellativeA2_sourceIntegrand_eq_weightedAProduct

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
    (k d : ℕ) (hk : 1 ≤ k) (rho : KKernel k) (phi : ℝ → ℝ)
    (F : Fin (k + 1 + d) → SchwartzMap (RealVector (k + 1 + d)) ℝ)
    (hsource : Integrable (fun s : aux_singlyCancellativeA2GroupedSource k d =>
      aux_singlyCancellativeA2SourceKernelFactor k d rho phi s *
        aux_singlyCancellativeA2SourceCornerProduct k d hk (fun i x => F i x) s)) :
    (∫ p : aux_singlyCancellativeCSPairingSpace (k + 1 + d) k,
      |Real.sqrt |aux_singlyCancellativeCSRawR (k + 1 + d) k rho p| *
        aux_singlyCancellativeCSRawA (k + 1 + d) k hk (by omega) phi F p| ^ (2 : ℝ)) =
      ∫ s : aux_singlyCancellativeA2GroupedSource k d,
        aux_singlyCancellativeA2SourceKernelFactor k d rho phi s *
          aux_singlyCancellativeA2SourceCornerProduct k d hk (fun i x => F i x) s := by
  let e := aux_singlyCancellativeA2SourceSquareReorder k d
  let g : aux_singlyCancellativeCSPairingSpace (k + 1 + d) k → ℝ → ℝ := fun p r =>
    aux_singlyCancellativeWeightedAIntegrand (k + 1 + d) k hk (by omega) rho phi F (p, r)
  let Hs : aux_singlyCancellativeA2GroupedSource k d → ℝ := fun s =>
    aux_singlyCancellativeA2SourceKernelFactor k d rho phi s *
      aux_singlyCancellativeA2SourceCornerProduct k d hk (fun i x => F i x) s
  have hcomp : Integrable (Hs ∘ e.symm) := by
    have hinv := (aux_measurePreserving_singlyCancellativeA2SourceSquareReorder k d).symm e
    exact hinv.integrable_comp_of_integrable hsource
  have hH : Integrable (fun q :
      aux_singlyCancellativeCSPairingSpace (k + 1 + d) k × (ℝ × ℝ) =>
      g q.1 q.2.1 * g q.1 q.2.2) := by
    refine hcomp.congr ?_
    filter_upwards [] with q
    have hpoint := aux_singlyCancellativeA2_sourceIntegrand_eq_weightedAProduct
      k d hk rho phi F (e.symm q)
    change Hs (e.symm q) = _ at hpoint
    rw [e.apply_symm_apply q] at hpoint
    exact hpoint
  have hg (p : aux_singlyCancellativeCSPairingSpace (k + 1 + d) k) :
      (∫ r : ℝ, g p r) =
        Real.sqrt |aux_singlyCancellativeCSRawR (k + 1 + d) k rho p| *
          aux_singlyCancellativeCSRawA (k + 1 + d) k hk (by omega) phi F p := by
    unfold g aux_singlyCancellativeWeightedAIntegrand aux_singlyCancellativeCSRawA
    change (∫ r : ℝ,
      Real.sqrt |aux_singlyCancellativeCSRawR (k + 1 + d) k rho p| *
        (phi (r - p.2.1) *
          aux_singlyCancellativeAProduct (k + 1 + d) k hk (by omega) F p.1 r p.2.2)) =
      Real.sqrt |aux_singlyCancellativeCSRawR (k + 1 + d) k rho p| *
        (∫ r : ℝ, phi (r - p.2.1) *
          aux_singlyCancellativeAProduct (k + 1 + d) k hk (by omega) F p.1 r p.2.2)
    exact integral_const_mul _ _
  have hpoint (p : aux_singlyCancellativeCSPairingSpace (k + 1 + d) k) :
      |Real.sqrt |aux_singlyCancellativeCSRawR (k + 1 + d) k rho p| *
        aux_singlyCancellativeCSRawA (k + 1 + d) k hk (by omega) phi F p| ^ (2 : ℝ) =
        ∫ q : ℝ × ℝ, g p q.1 * g p q.2 := by
    calc
      |Real.sqrt |aux_singlyCancellativeCSRawR (k + 1 + d) k rho p| *
          aux_singlyCancellativeCSRawA (k + 1 + d) k hk (by omega) phi F p| ^ (2 : ℝ) =
          (Real.sqrt |aux_singlyCancellativeCSRawR (k + 1 + d) k rho p| *
            aux_singlyCancellativeCSRawA (k + 1 + d) k hk (by omega) phi F p) ^ 2 := by
            rw [Real.rpow_two, sq_abs]
      _ = (∫ r : ℝ, g p r) ^ 2 := by rw [hg p]
      _ = (∫ r : ℝ, g p r) * ∫ r : ℝ, g p r := by ring
      _ = ∫ q : ℝ × ℝ, g p q.1 * g p q.2 := by
        simpa only [Measure.volume_eq_prod] using (integral_prod_mul (g p) (g p)).symm
  have hsourceEq :
      (∫ s : aux_singlyCancellativeA2GroupedSource k d, Hs s) =
        ∫ q : aux_singlyCancellativeCSPairingSpace (k + 1 + d) k × (ℝ × ℝ),
          g q.1 q.2.1 * g q.1 q.2.2 := by
    calc
      (∫ s : aux_singlyCancellativeA2GroupedSource k d, Hs s) =
          ∫ s : aux_singlyCancellativeA2GroupedSource k d,
            g (e s).1 (e s).2.1 * g (e s).1 (e s).2.2 := by
              apply integral_congr_ae
              filter_upwards [] with s
              have hpoint := aux_singlyCancellativeA2_sourceIntegrand_eq_weightedAProduct
                k d hk rho phi F s
              change Hs s = _ at hpoint
              exact hpoint
      _ = ∫ q : aux_singlyCancellativeCSPairingSpace (k + 1 + d) k × (ℝ × ℝ),
          g q.1 q.2.1 * g q.1 q.2.2 := by
        simpa [e] using
          ((aux_measurePreserving_singlyCancellativeA2SourceSquareReorder k d).integral_comp'
            (fun q : aux_singlyCancellativeCSPairingSpace (k + 1 + d) k × (ℝ × ℝ) =>
              g q.1 q.2.1 * g q.1 q.2.2))
  calc
    (∫ p : aux_singlyCancellativeCSPairingSpace (k + 1 + d) k,
      |Real.sqrt |aux_singlyCancellativeCSRawR (k + 1 + d) k rho p| *
        aux_singlyCancellativeCSRawA (k + 1 + d) k hk (by omega) phi F p| ^ (2 : ℝ)) =
        ∫ p : aux_singlyCancellativeCSPairingSpace (k + 1 + d) k,
          ∫ q : ℝ × ℝ, g p q.1 * g p q.2 := by
            apply integral_congr_ae
            filter_upwards [] with p
            exact hpoint p
    _ = ∫ q : aux_singlyCancellativeCSPairingSpace (k + 1 + d) k × (ℝ × ℝ),
        g q.1 q.2.1 * g q.1 q.2.2 := by
          simpa only [Measure.volume_eq_prod] using
            (integral_prod (fun q :
              aux_singlyCancellativeCSPairingSpace (k + 1 + d) k × (ℝ × ℝ) =>
              g q.1 q.2.1 * g q.1 q.2.2) hH).symm
    _ = ∫ s : aux_singlyCancellativeA2GroupedSource k d, Hs s := hsourceEq.symm
    _ = ∫ s : aux_singlyCancellativeA2GroupedSource k d,
        aux_singlyCancellativeA2SourceKernelFactor k d rho phi s *
          aux_singlyCancellativeA2SourceCornerProduct k d hk (fun i x => F i x) s := by rfl
end Auto
