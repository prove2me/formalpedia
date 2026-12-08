-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.IntegralLatticeDensity.DN.spanPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T03:57:58.505603+00:00
-- url     : https://prove2.me/submissions/f24e9e85-c371-4b3e-82ee-6856069606b7

import Mathlib
import Definitions.hex_83.hex_4d.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData
import Definitions.hex_0f.hex_be.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_LinkThIndep
import Definitions.hex_2e.hex_16.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_LinkThU
import Definitions.hex_f7.hex_56.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_DetIdealsKernelNormOne
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_6d.hex_e4.Thm_Formalism_L2_Col_ZSubHasBlocks_mono
import Theorems.hex_f2.hex_3f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_theta_norm_independent_of_bounds
import Theorems.hex_91.hex_96.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_theta_norm_unitary_invariant_of_bounds
import Theorems.hex_42.hex_9c.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_theta_norm_unitary_invariant_of_bounds
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.IntegralLatticeDensity Formalism.L2.Ker.Cd.IntegralLatticeDensity.DN
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity hiding CMConjEmb CMTransitive DedekindFactor LinkChi LinkPer LinkThIndep LinkThU LinkThUFam ThetaNormIndependent theta_norm_independent_of_bounds th22U theta_norm_unitary_invariant_of_bounds
open NumberField Formalism.BasicNotions Matrix nonZeroDivisors
open Formalism.L2.Ker.Cd.TaylorLogMetric
open Formalism.MainNotions.TaylorLogMetric hiding admitted AdmittedStatements AllSplit CoefIn DataIn DualB EqAt EqAway FamE Hf IdE InProd Iop IsChi IsComb IsCurveIdeal IsDiscriminantTwelfthRootOfIdealLattice IsFrobC IsIdem JetsInt La LocBasis LocBasisW Mono N1 NNBasis OrthoBasisW Orthonormal Pos Qd QdB Stmt TVar TVarB Th ThSp Tor TorsPrime U VC Wop XiF YYl adm1 al atLog chK chg chgB coordV der detId logDerivativeAtOne ellT embT embV eq22 fF fnConj hYY hh homL int22 jet kap lamOf letterOf liftY logOmVal meanLogNormSq meanLogOm mmM mom22 LargerSupportMomentCondition mono normSq pSer pairN per22 posEmb posG aux₃ pull qH sE sgm str22 tauEmb tauSg taylor th22 tor0 torConj vec22 vecN wPh zB
open FractionalIdeal
namespace Formalism.L2.Ker.Cd.IntegralLatticeDensity.DN
theorem _root_.solution {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] (I : FractionalIdeal R⁰ K) (hI : I ≠ 0) (S : Set K)
    (hIS : (I : Submodule R K) = Submodule.span R S) (k : ℕ) :
    (I : Submodule R K) ^ k ≤ Submodule.span R ((fun s => s ^ k) '' S) := by
  classical
  set Q := Submodule.span R ((fun s => s ^ k) '' S)
  have hQle : Q ≤ ((I ^ k : FractionalIdeal R⁰ K) : Submodule R K) := by
    rw [coe_pow, Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    exact Submodule.pow_mem_pow _ (hIS ▸ Submodule.subset_span hs) k
  let Qf : FractionalIdeal R⁰ K := ⟨Q, isFractional_of_le hQle⟩
  have hQf : Qf ≤ I ^ k := hQle
  have hIk : I ^ k ≠ 0 := pow_ne_zero _ hI
  suffices h : I ^ k ≤ Qf by
    rw [← coe_pow]; exact h
  by_contra hne
  have hb : Qf * (I ^ k)⁻¹ ≤ 1 := by
    calc Qf * (I ^ k)⁻¹ ≤ I ^ k * (I ^ k)⁻¹ := mul_le_mul' hQf le_rfl
      _ = 1 := mul_inv_cancel₀ hIk
  obtain ⟨B, hB⟩ := le_one_iff_exists_coeIdeal.mp hb
  have hBtop : B ≠ ⊤ := by
    rintro rfl
    apply hne
    have h1 : Qf * (I ^ k)⁻¹ = 1 := by rw [← hB, coeIdeal_top]
    calc I ^ k = Qf * (I ^ k)⁻¹ * I ^ k := by rw [h1, one_mul]
      _ = Qf := by rw [mul_assoc, inv_mul_cancel₀ hIk, mul_one]
      _ ≤ Qf := le_rfl
  obtain ⟨P, hPmax, hBP⟩ := Ideal.exists_le_maximal B hBtop
  have := hPmax.isPrime
  have hstep : ∀ s ∈ S, s ∈ ((P : FractionalIdeal R⁰ K) * I) := by
    intro s hs
    have hsI : spanSingleton R⁰ s ≤ I := by
      rw [spanSingleton_le_iff_mem, ← mem_coe, hIS]; exact Submodule.subset_span hs
    have hc : spanSingleton R⁰ s * I⁻¹ ≤ 1 := by
      calc spanSingleton R⁰ s * I⁻¹ ≤ I * I⁻¹ := mul_le_mul' hsI le_rfl
        _ = 1 := mul_inv_cancel₀ hI
    obtain ⟨C, hC⟩ := le_one_iff_exists_coeIdeal.mp hc
    have hCk : C ^ k ≤ P := by
      rw [← coeIdeal_le_coeIdeal K, coeIdeal_pow, hC, mul_pow, spanSingleton_pow, inv_pow]
      calc spanSingleton R⁰ (s ^ k) * (I ^ k)⁻¹ ≤ Qf * (I ^ k)⁻¹ := by
            refine mul_le_mul' ?_ le_rfl
            rw [spanSingleton_le_iff_mem]
            exact Submodule.subset_span ⟨s, hs, rfl⟩
        _ = B := hB.symm
        _ ≤ P := (coeIdeal_le_coeIdeal K).mpr hBP
    have hCP : C ≤ P := Ideal.IsPrime.le_of_pow_le hCk
    have h2 : spanSingleton R⁰ s * I⁻¹ ≤ P := hC ▸ (coeIdeal_le_coeIdeal K).mpr hCP
    have h3 : spanSingleton R⁰ s ≤ (P : FractionalIdeal R⁰ K) * I := by
      calc spanSingleton R⁰ s = spanSingleton R⁰ s * I⁻¹ * I := by
            rw [mul_assoc, inv_mul_cancel₀ hI, mul_one]
        _ ≤ P * I := mul_le_mul' h2 le_rfl
    exact spanSingleton_le_iff_mem.mp h3
  have hIP : I ≤ (P : FractionalIdeal R⁰ K) * I := by
    rw [← coe_le_coe, hIS, Submodule.span_le]
    intro s hs
    exact mem_coe.mpr (hstep s hs)
  have h1P : (1 : FractionalIdeal R⁰ K) ≤ P := by
    calc (1 : FractionalIdeal R⁰ K) = I * I⁻¹ := (mul_inv_cancel₀ hI).symm
      _ ≤ P * I * I⁻¹ := mul_le_mul' hIP le_rfl
      _ = P := by rw [mul_assoc, mul_inv_cancel₀ hI, mul_one]
  rw [← coeIdeal_top, coeIdeal_le_coeIdeal] at h1P
  exact hPmax.ne_top (top_le_iff.mp h1P)
end Formalism.L2.Ker.Cd.IntegralLatticeDensity.DN
