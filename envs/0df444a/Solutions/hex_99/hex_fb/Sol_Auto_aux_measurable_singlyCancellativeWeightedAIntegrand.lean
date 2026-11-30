-- Prove2me | solution 1 for Auto.aux_measurable_singlyCancellativeWeightedAIntegrand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:11:35.634491+00:00
-- url     : https://prove2.me/submissions/808bf399-8251-46c5-8421-407a10958df1

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_b0.hex_eb.Thm_Auto_aux_continuous_coordinateSum
public import Theorems.hex_15.hex_0b.Thm_Auto_aux_measurable_singlyCancellativeAProductFiber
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
theorem _root_.solution (n k : ℕ)
    (hk : 1 ≤ k) (hkn : k ≤ n) (rho : KKernel k) (hrho : MemW0 rho)
    (phi : ℝ → ℝ) (hphi : MemW0 phi)
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    Measurable (aux_singlyCancellativeWeightedAIntegrand n k hk hkn rho phi F) := by
  unfold aux_singlyCancellativeWeightedAIntegrand aux_singlyCancellativeCSRawR
  apply Measurable.mul
  · have hArg : Measurable (fun q : aux_singlyCancellativeCSPairingSpace n k × ℝ =>
        (q.1.1.2 - q.1.1.1,
          coordinateSum q.1.1.1 + q.1.2.1 + coordinateSum q.1.2.2)) := by
      exact (((continuous_snd.comp (continuous_fst.comp continuous_fst)).sub
        (continuous_fst.comp (continuous_fst.comp continuous_fst))).prodMk
        ((((aux_continuous_coordinateSum k).comp
          (continuous_fst.comp (continuous_fst.comp continuous_fst))).add
          (continuous_fst.comp (continuous_snd.comp continuous_fst))).add
          ((aux_continuous_coordinateSum (n - k)).comp
            (continuous_snd.comp (continuous_snd.comp continuous_fst))))).measurable
    exact (hrho.aux_continuous.measurable.comp hArg).abs.sqrt
  · exact
      (hphi.aux_continuous.measurable.comp
        (continuous_snd.sub
          (continuous_fst.comp (continuous_snd.comp continuous_fst))).measurable).mul
        (aux_measurable_singlyCancellativeAProductFiber n k hk hkn F)
end Auto
