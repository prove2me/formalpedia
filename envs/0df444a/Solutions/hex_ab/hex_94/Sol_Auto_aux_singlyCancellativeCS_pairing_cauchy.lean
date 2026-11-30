-- Prove2me | solution 1 for Auto.aux_singlyCancellativeCS_pairing_cauchy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:06:02.161944+00:00
-- url     : https://prove2.me/submissions/499b9be0-9abd-4628-88dd-9d4f6654ff3f

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_a9.hex_fb.Thm_Auto_aux_finite_weightedCauchySchwarz
public import Theorems.hex_dc.hex_2a.Thm_Auto_aux_integrable_singlyCancellativeCSRawPairing
public import Theorems.hex_e7.hex_f9.Thm_Auto_aux_memLp_singlyCancellativeCSRawB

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
    (n k J : ℕ) (hk : 1 ≤ k) (hkn : k < n)
    (rho : Fin J → KKernel k) (phi : Fin J → ℝ → ℝ)
    (hrho : ∀ j, MemW0 (rho j)) (hphi : ∀ j, MemW0 (phi j))
    (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (hA : ∀ j, MemLp (fun p : aux_singlyCancellativeCSPairingSpace n k =>
      Real.sqrt |aux_singlyCancellativeCSRawR n k (rho j) p| *
        aux_singlyCancellativeCSRawA n k hk hkn.le (phi j) F p) 2 volume) :
    |∑ j, ∫ p : aux_singlyCancellativeCSPairingSpace n k,
      aux_singlyCancellativeCSRawR n k (rho j) p *
        aux_singlyCancellativeCSRawA n k hk hkn.le (phi j) F p *
          aux_singlyCancellativeCSRawB n k hk hkn.le F p| ^ 2 ≤
      (∑ j, ∫ p : aux_singlyCancellativeCSPairingSpace n k,
        |Real.sqrt |aux_singlyCancellativeCSRawR n k (rho j) p| *
          aux_singlyCancellativeCSRawA n k hk hkn.le (phi j) F p| ^ (2 : ℝ)) *
        (∑ j, ∫ p : aux_singlyCancellativeCSPairingSpace n k,
          |Real.sqrt |aux_singlyCancellativeCSRawR n k (rho j) p| *
            aux_singlyCancellativeCSRawB n k hk hkn.le F p| ^ (2 : ℝ)) := by
  exact aux_finite_weightedCauchySchwarz volume J
    (fun j => aux_singlyCancellativeCSRawR n k (rho j))
    (fun j p => |aux_singlyCancellativeCSRawR n k (rho j) p|)
    (fun j => aux_singlyCancellativeCSRawA n k hk hkn.le (phi j) F)
    (aux_singlyCancellativeCSRawB n k hk hkn.le F)
    (fun _ _ => abs_nonneg _)
    (fun _ _ => le_rfl)
    hA
    (fun j => aux_memLp_singlyCancellativeCSRawB n k J hk hkn rho hrho F j)
    (fun j => aux_integrable_singlyCancellativeCSRawPairing n k hk hkn.le
      (rho j) (hrho j) (phi j) (hphi j) F)
end Auto
