-- Prove2me | solution 1 for Auto.aux_memLp_singlyCancellativeCSRawA_of_integrable_source
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:10:25.680697+00:00
-- url     : https://prove2.me/submissions/fe3704ee-8fee-4483-8eb0-f1f9bad64b92

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_1b.hex_83.Thm_Auto_aux_memLp_two_of_integrable_product_square
public import Theorems.hex_99.hex_fb.Thm_Auto_aux_measurable_singlyCancellativeWeightedAIntegrand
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
    (k d : ℕ) (hk : 1 ≤ k) (rho : KKernel k) (hrho : MemW0 rho)
    (phi : ℝ → ℝ) (hphi : MemW0 phi)
    (F : Fin (k + 1 + d) → SchwartzMap (RealVector (k + 1 + d)) ℝ)
    (hsource : Integrable (fun s : aux_singlyCancellativeA2GroupedSource k d =>
      aux_singlyCancellativeA2SourceKernelFactor k d rho phi s *
        aux_singlyCancellativeA2SourceCornerProduct k d hk (fun i x => F i x) s)) :
    MemLp (fun p : aux_singlyCancellativeCSPairingSpace (k + 1 + d) k =>
      Real.sqrt |aux_singlyCancellativeCSRawR (k + 1 + d) k rho p| *
        aux_singlyCancellativeCSRawA (k + 1 + d) k hk (by omega) phi F p) 2 volume := by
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
  have hraw : AEStronglyMeasurable
      (aux_singlyCancellativeWeightedAIntegrand (k + 1 + d) k hk (by omega) rho phi F)
      (volume : Measure (aux_singlyCancellativeCSPairingSpace (k + 1 + d) k × ℝ)) :=
    (aux_measurable_singlyCancellativeWeightedAIntegrand (k + 1 + d) k hk (by omega)
      rho hrho phi hphi F).aestronglyMeasurable
  have hg : AEStronglyMeasurable (fun p :
      aux_singlyCancellativeCSPairingSpace (k + 1 + d) k => ∫ r : ℝ, g p r) volume := by
    simpa only [g, Measure.volume_eq_prod] using hraw.integral_prod_right'
  have hmem := aux_memLp_two_of_integrable_product_square volume g hg hH
  convert hmem using 1
  funext p
  unfold g aux_singlyCancellativeWeightedAIntegrand aux_singlyCancellativeCSRawA
  change Real.sqrt |aux_singlyCancellativeCSRawR (k + 1 + d) k rho p| *
      (∫ r : ℝ, phi (r - p.2.1) *
        aux_singlyCancellativeAProduct (k + 1 + d) k hk (by omega) F p.1 r p.2.2) =
      ∫ r : ℝ, Real.sqrt |aux_singlyCancellativeCSRawR (k + 1 + d) k rho p| *
        (phi (r - p.2.1) *
          aux_singlyCancellativeAProduct (k + 1 + d) k hk (by omega) F p.1 r p.2.2)
  exact (integral_const_mul _ _).symm
end Auto
