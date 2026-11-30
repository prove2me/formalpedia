-- Prove2me | solution 1 for Auto.aux_singlyCancellativeCSRawIntegral_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:35:19.216805+00:00
-- url     : https://prove2.me/submissions/4c126fa5-b3d3-46e9-b3bd-b44a2eb7d933

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n k : ℕ) (hk : 1 ≤ k)
    (hkn : k ≤ n) (rho : KKernel k) (phi : ℝ → ℝ)
    (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (p : aux_singlyCancellativeCSPairingSpace n k) :
    (∫ r : ℝ, aux_singlyCancellativeCSFubiniIntegrand n k hk hkn rho phi F (p, r)) =
      aux_singlyCancellativeCSRawR n k rho p *
        aux_singlyCancellativeCSRawA n k hk hkn phi F p *
          aux_singlyCancellativeCSRawB n k hk hkn F p := by
  unfold aux_singlyCancellativeCSFubiniIntegrand aux_singlyCancellativeCSRawR
    aux_singlyCancellativeCSRawA aux_singlyCancellativeCSRawB
  change (∫ r : ℝ,
      rho (p.1.2 - p.1.1, coordinateSum p.1.1 + p.2.1 + coordinateSum p.2.2) *
        (phi (r - p.2.1) * aux_singlyCancellativeAProduct n k hk hkn F p.1 r p.2.2) *
          aux_singlyCancellativeBProduct n k hk hkn F p.1 p.2.2) = _
  rw [integral_mul_const, integral_const_mul]
end Auto
