-- Prove2me | solution 1 for Auto.singlyCancellativeCauchySchwarz_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:07:24.723275+00:00
-- url     : https://prove2.me/submissions/d13dd9bf-19c1-4d31-8562-ea94f21fe4cb

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_15.hex_61.Thm_Auto_aux_singlyCancellative_prismForm_eq_rawPairing
public import Theorems.hex_39.hex_3d.Thm_Auto_aux_singlyCancellativeB2Original_sum_le
public import Theorems.hex_ab.hex_94.Thm_Auto_aux_singlyCancellativeCS_pairing_cauchy
public import Theorems.hex_c5.hex_ca.Thm_Auto_aux_memLp_singlyCancellativeCSRawA
public import Theorems.hex_09.hex_23.Thm_Auto_aux_singlyCancellativeA2_eq_liftPrism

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
    (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (hF : F ∈ normalizedFunctionTuples n) :
    |prismBrascampLiebForm n k hk hkn.le
      (singlyCancellativeKernel k J rho phi) (fun i x => F i x)| ^ 2 ≤
      prismBrascampLiebForm n (k + 1) (by omega) (by omega)
        (singlyCancellativeLift k J rho phi) (fun i x => F i x) *
          ∑ j : Fin J, (eLpNorm (rho j) 1 volume).toReal := by
  classical
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_iff.mpr hkn)
  let i0 : Fin (k + 1 + d) := ⟨k - 1, by omega⟩
  have hA (j : Fin J) : MemLp
      (fun p : aux_singlyCancellativeCSPairingSpace (k + 1 + d) k =>
        Real.sqrt |aux_singlyCancellativeCSRawR (k + 1 + d) k (rho j) p| *
          aux_singlyCancellativeCSRawA (k + 1 + d) k hk (by omega) (phi j) F p)
      2 volume :=
    aux_memLp_singlyCancellativeCSRawA k d hk (rho j) (hrho j) (phi j) (hphi j) F
  have hcs := aux_singlyCancellativeCS_pairing_cauchy (k + 1 + d) k J hk
    (by omega) rho phi hrho hphi F hA
  have hAeq := aux_singlyCancellativeA2_eq_liftPrism k d J hJ hk
    rho phi hrho hphi F
  have hBeq :
      (∑ j : Fin J, ∫ p : aux_singlyCancellativeCSPairingSpace (k + 1 + d) k,
        |Real.sqrt |aux_singlyCancellativeCSRawR (k + 1 + d) k (rho j) p| *
          aux_singlyCancellativeCSRawB (k + 1 + d) k hk (by omega) F p| ^ (2 : ℝ)) =
        ∑ j : Fin J, ∫ p : (RealVector k × RealVector k) ×
          (ℝ × RealVector (k + 1 + d - k)),
          aux_singlyCancellativeB2OriginalIntegrand (k + 1 + d) k hk (by omega)
            (rho j) (F i0) p := by
    apply Finset.sum_congr rfl
    intro j _
    apply integral_congr_ae
    filter_upwards [] with p
    rw [Real.rpow_two, sq_abs]
    have hidx : prismIndex hk (by omega) (0 : Fin (k + 1 + d - k + 1)) = i0 := by
      apply Fin.ext
      simp [prismIndex, i0]
    unfold aux_singlyCancellativeCSRawR aux_singlyCancellativeCSRawB
      aux_singlyCancellativeBProduct aux_singlyCancellativeB2OriginalIntegrand
    rw [hidx, mul_pow, Real.sq_sqrt (abs_nonneg _)]
  have hA_nonneg : 0 ≤ prismBrascampLiebForm (k + 1 + d) (k + 1)
      (by omega) (by omega) (singlyCancellativeLift k J rho phi)
      (fun i x => F i x) := by
    rw [← hAeq]
    apply Finset.sum_nonneg
    intro j _
    apply integral_nonneg
    intro p
    exact Real.rpow_nonneg (abs_nonneg _) _
  have hBbound :
      (∑ j : Fin J, ∫ p : (RealVector k × RealVector k) ×
          (ℝ × RealVector (k + 1 + d - k)),
          aux_singlyCancellativeB2OriginalIntegrand (k + 1 + d) k hk (by omega)
            (rho j) (F i0) p) ≤
        ∑ j : Fin J, (eLpNorm (rho j) 1 volume).toReal := by
    simpa [i0] using
      (aux_singlyCancellativeB2Original_sum_le (k + 1 + d) k J hk (by omega)
        rho hrho F hF)
  rw [aux_singlyCancellative_prismForm_eq_rawPairing (k + 1 + d) k J hJ hk
    (by omega) rho phi hrho hphi F]
  calc
    |∑ j, ∫ p : aux_singlyCancellativeCSPairingSpace (k + 1 + d) k,
      aux_singlyCancellativeCSRawR (k + 1 + d) k (rho j) p *
        aux_singlyCancellativeCSRawA (k + 1 + d) k hk (by omega) (phi j) F p *
          aux_singlyCancellativeCSRawB (k + 1 + d) k hk (by omega) F p| ^ 2 ≤
        (∑ j, ∫ p : aux_singlyCancellativeCSPairingSpace (k + 1 + d) k,
          |Real.sqrt |aux_singlyCancellativeCSRawR (k + 1 + d) k (rho j) p| *
            aux_singlyCancellativeCSRawA (k + 1 + d) k hk (by omega) (phi j) F p| ^
              (2 : ℝ)) *
          (∑ j, ∫ p : aux_singlyCancellativeCSPairingSpace (k + 1 + d) k,
            |Real.sqrt |aux_singlyCancellativeCSRawR (k + 1 + d) k (rho j) p| *
              aux_singlyCancellativeCSRawB (k + 1 + d) k hk (by omega) F p| ^
                (2 : ℝ)) := hcs
    _ = prismBrascampLiebForm (k + 1 + d) (k + 1) (by omega) (by omega)
          (singlyCancellativeLift k J rho phi) (fun i x => F i x) *
        (∑ j : Fin J, ∫ p : (RealVector k × RealVector k) ×
          (ℝ × RealVector (k + 1 + d - k)),
          aux_singlyCancellativeB2OriginalIntegrand (k + 1 + d) k hk (by omega)
            (rho j) (F i0) p) := by rw [hAeq, hBeq]
    _ ≤ prismBrascampLiebForm (k + 1 + d) (k + 1) (by omega) (by omega)
          (singlyCancellativeLift k J rho phi) (fun i x => F i x) *
        ∑ j : Fin J, (eLpNorm (rho j) 1 volume).toReal :=
      mul_le_mul_of_nonneg_left hBbound hA_nonneg
end Auto
