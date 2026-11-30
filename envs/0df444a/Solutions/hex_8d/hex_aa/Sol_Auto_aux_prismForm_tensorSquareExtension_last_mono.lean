-- Prove2me | solution 1 for Auto.aux_prismForm_tensorSquareExtension_last_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:10:23.807319+00:00
-- url     : https://prove2.me/submissions/8e3f53b9-7886-4957-81e5-e7a078bf2114

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Definitions.hex_86.hex_00.Def_LeanNct_Auto_Preliminaries_MultiplicativelySpacedMonotoneSequences
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Theorems.hex_85.hex_f8.Thm_Auto_aux_mToK_nonnegative
public import Theorems.hex_92.hex_7c.Thm_Auto_aux_mToK_tensorSquareExtension_eq_positivity_last
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar
public import Theorems.hex_68.hex_ea.Thm_Auto_mToK_integrand_memW0
public import Theorems.hex_cc.hex_0c.Thm_Auto_mToK_memW0
public import Theorems.hex_fb.hex_80.Thm_Auto_monotonicityK


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n)
    (M N : MKernel k) (hM : MemW0 M) (hN : MemW0 N)
    (hM_nonneg : ∀ y, 0 ≤ M y) (hMN : ∀ y, M y ≤ N y)
    (phi : ℝ → ℝ) (hphi : MemW0 phi)
    (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (hF : F ∈ normalizedFunctionTuples n) :
    prismForm n (k + 1) (by omega) (by omega)
      (tensorSquareExtension (k + 1) (by omega) (Fin.last k) M phi) (fun a x => F a x) ≤
    prismForm n (k + 1) (by omega) (by omega)
      (tensorSquareExtension (k + 1) (by omega) (Fin.last k) N phi) (fun a x => F a x) := by
  cases k with
  | zero => omega
  | succ d =>
      have hKM : MemW0 (mToK (d + 1) (by omega) M) :=
        mToK_memW0 n (d + 1) (by omega) (by omega) M hM
      have hKN : MemW0 (mToK (d + 1) (by omega) N) :=
        mToK_memW0 n (d + 1) (by omega) (by omega) N hN
      have hKM_nonneg : ∀ u, 0 ≤ mToK (d + 1) (by omega) M u := by
        intro u
        exact aux_mToK_nonnegative (d + 1) (by omega) M hM_nonneg u
      have hKM_le : ∀ u, mToK (d + 1) (by omega) M u ≤
          mToK (d + 1) (by omega) N u := by
        intro u
        unfold mToK
        apply integral_mono_ae
        · exact aux_memW0_integrable_of_addHaar
            (mToK_integrand_memW0 n (d + 1) (by omega) (by omega) M hM u)
        · exact aux_memW0_integrable_of_addHaar
            (mToK_integrand_memW0 n (d + 1) (by omega) (by omega) N hN u)
        · filter_upwards [] with p
          exact hMN _
      unfold prismForm
      rw [aux_mToK_tensorSquareExtension_eq_positivity_last d M hM phi hphi,
        aux_mToK_tensorSquareExtension_eq_positivity_last d N hN phi hphi]
      simpa [monotonicityKernel] using
        (monotonicityK n (d + 1) (by omega) (by omega)
          (mToK (d + 1) (by omega) M) (mToK (d + 1) (by omega) N)
          hKM hKN hKM_nonneg hKM_le phi hphi F hF)
end Auto
