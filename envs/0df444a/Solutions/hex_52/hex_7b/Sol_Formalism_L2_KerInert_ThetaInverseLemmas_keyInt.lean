-- Prove2me | solution 1 for Formalism.L2.KerInert.ThetaInverseLemmas.keyInt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:19:32.366658+00:00
-- url     : https://prove2.me/submissions/583711d8-0057-4469-a51b-eea645fb7a51

import Definitions.hex_4c.hex_6c.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMInv
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_4a.hex_4b.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormulaUnit
import Definitions.hex_74.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_OkpDict
import Definitions.hex_f5.hex_d1.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_UnitSubstOfLoc
import Theorems.hex_c5.hex_6a.Thm_Formalism_L2_KerInert_ThetaInverseLemmas_isAlg
import Theorems.hex_f3.hex_52.Thm_Formalism_L2_KerInert_ThetaInverseLemmas_okp_range
import Theorems.hex_a0.hex_38.Thm_Formalism_L2_KerInert_ThetaInverseLemmas_okp_zp
import Theorems.hex_b2.hex_0f.Thm_Formalism_L2_KerInert_ThetaInverseLemmas_pow_dvd_of_norm
import Theorems.hex_62.hex_ce.Thm_Formalism_L2_KerInert_ThetaInverseLemmas_tauK_nat
import Theorems.hex_3e.hex_2a.Thm_Formalism_L2_KerInert_ThetaInverseLemmas_tauKc_nat
import Theorems.hex_38.hex_72.Thm_Formalism_MainNotions_Ext_CutA_norm_int_cp_eq_one
import Theorems.hex_3a.hex_55.Thm_Formalism_MainNotions_Ext_CutA_norm_int_zp_eq_one
import Theorems.hex_48.hex_68.Thm_Formalism_MainNotions_Ext_CutA_tauK_mul
import Theorems.hex_36.hex_f1.Thm_Formalism_MainNotions_Ext_CutA_tauKc_mul
import Theorems.hex_b3.hex_6a.Thm_Formalism_MainNotions_Ext_CutA_tau_norm
import Theorems.hex_e6.hex_a4.Thm_Formalism_MainNotions_Ext_CutA_tau_trace
import Theorems.hex_41.hex_14.Thm_Formalism_MainNotions_Ext_CutA_zc_int
import Theorems.hex_2e.hex_45.Thm_Formalism_MainNotions_Ext_okp_mul
import Theorems.hex_c1.hex_a3.Thm_Formalism_MainNotions_Ext_tauKp_apply
import Theorems.hex_c4.hex_a7.Thm_P2M_Formalism_L2_KerInert_ThetaInverseLemmas_zc_mul__41c29c93f271
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism.L2.KerInert.ThetaInverseLemmas
open Formalism.MainNotions.GL3Theta Formalism.MainNotions.Ext Formalism.MainNotions.Ext.CutA IntegralOrthonormalChange
variable (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
theorem solution (k : D.host.K) (h1 : ‖tauK D lam k‖ ≤ 1) (h2 : ‖tauKc D lam k‖ ≤ 1) :
    (tauK D lam k, tauKc D lam k) ∈ OKp D lam := by
  have hp : p.Prime := Fact.out
  obtain ⟨y, hy0, hyI⟩ := (isAlg D k).exists_integral_multiple
  obtain ⟨m, hm⟩ : ∃ m : ℕ, y = m ∨ y = -m := ⟨y.natAbs, Int.natAbs_eq y⟩
  have hm0 : m ≠ 0 := by
    rintro rfl
    rcases hm with h | h <;> simp [h] at hy0
  have hy : IsIntegral ℤ ((y : D.host.K) * k) := by rwa [zsmul_eq_mul] at hyI
  have hmI : IsIntegral ℤ ((m : D.host.K) * k) := by
    rcases hm with h | h
    · subst h
      simpa using hy
    · subst h
      have e : ((m : D.host.K)) * k = -((((-(m : ℤ)) : ℤ) : D.host.K) * k) := by push_cast; ring
      rw [e]
      exact hy.neg
  obtain ⟨e, n', hn', hmn⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 p hp.ne_one
  let c : 𝓞 D.host.K := ⟨(m : D.host.K) * k, hmI⟩
  have hcK : ((c : 𝓞 D.host.K) : D.host.K) = (m : D.host.K) * k := rfl
  have ht := tau_trace D lam c
  have hn := tau_norm D lam c
  rw [hcK, tauK_mul, tauKc_mul, tauK_nat, tauKc_nat] at ht hn
  generalize (Algebra.norm ℤ (1 + c) - Algebra.norm ℤ c - 1 : ℤ) = T at ht
  generalize (Algebra.norm ℤ c : ℤ) = Nn at hn
  have hn'1 : ‖(n' : ℂ_[p])‖ = 1 := by
    have := norm_int_cp_eq_one (p := p) (n' : ℤ) (by exact_mod_cast hn')
    simpa using this
  have hmc : (m : ℂ_[p]) = (p : ℂ_[p]) ^ e * n' := by rw [hmn]; push_cast; ring
  have hnorm_m : ‖(m : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ e := by
    rw [hmc, norm_mul, norm_pow, hn'1, mul_one]
  have hA : ‖(m : ℂ_[p]) * tauK D lam k‖ ≤ ‖(p : ℂ_[p])‖ ^ e := by
    rw [norm_mul, hnorm_m]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) h1
  have hB : ‖(m : ℂ_[p]) * tauKc D lam k‖ ≤ ‖(p : ℂ_[p])‖ ^ e := by
    rw [norm_mul, hnorm_m]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) h2
  have hT : ‖(T : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ ^ e := by
    rw [← ht]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hA hB)
  have hN : ‖(Nn : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ ^ (2 * e) := by
    rw [← hn, norm_mul, two_mul, pow_add]
    exact mul_le_mul hA hB (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
  obtain ⟨t', rfl⟩ := pow_dvd_of_norm T e hT
  obtain ⟨n'', rfl⟩ := pow_dvd_of_norm Nn (2 * e) hN
  have hp0 : (p : ℂ_[p]) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpe : (p : ℂ_[p]) ^ e ≠ 0 := pow_ne_zero _ hp0
  have hpe2 : (p : ℂ_[p]) ^ (2 * e) ≠ 0 := pow_ne_zero _ hp0
  have hsum : (n' : ℂ_[p]) * tauK D lam k + n' * tauKc D lam k = t' := by
    apply mul_left_cancel₀ hpe
    rw [hmc] at ht
    push_cast at ht
    linear_combination ht
  have hprod : ((n' : ℂ_[p]) * tauK D lam k) * (n' * tauKc D lam k) = n'' := by
    apply mul_left_cancel₀ hpe2
    rw [hmc] at hn
    push_cast at hn
    linear_combination hn
  let c' : D.host.K := (n' : D.host.K) * k
  have htc' : tauKp D lam c' = (n' : ℂ_[p]) * tauK D lam k := by
    rw [tauKp_apply]
    show tauK D lam ((n' : D.host.K) * k) = _
    rw [tauK_mul, tauK_nat]
  have hK : c' ^ 2 - (t' : D.host.K) * c' + (n'' : D.host.K) = 0 := by
    apply (tauKp D lam).injective
    rw [map_zero, map_add, map_sub, map_mul, map_pow, map_intCast, map_intCast, htc']
    linear_combination (↑n' * tauK D lam k) * hsum - hprod
  have hc'I : IsIntegral ℤ c' := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C t' * Polynomial.X + Polynomial.C n'', ?_, ?_⟩
    · monicity!
    · simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_C]
      simp only [eq_intCast]
      exact hK
  obtain ⟨u, hu⟩ : ∃ u : ℤ_[p], zc u * (n' : ℂ_[p]) = 1 := by
    have h1 : ‖(n' : ℤ_[p])‖ = 1 := by
      simpa using norm_int_zp_eq_one (p := p) (n' : ℤ) (by exact_mod_cast hn')
    obtain ⟨w, hw⟩ := PadicInt.isUnit_iff.2 h1
    refine ⟨((w⁻¹ : ℤ_[p]ˣ) : ℤ_[p]), ?_⟩
    have h4 : zc ((n' : ℤ_[p])) = (n' : ℂ_[p]) := by simpa using zc_int (p := p) (n' : ℤ)
    rw [← h4, ← zc_mul', ← hw, Units.inv_mul]
    simp [zc]
  let c'' : 𝓞 D.host.K := ⟨c', hc'I⟩
  have e1 : tauK D lam (c'' : D.host.K) = (n' : ℂ_[p]) * tauK D lam k := by
    show tauK D lam ((n' : D.host.K) * k) = _
    rw [tauK_mul, tauK_nat]
  have e2 : tauKc D lam (c'' : D.host.K) = (n' : ℂ_[p]) * tauKc D lam k := by
    show tauKc D lam ((n' : D.host.K) * k) = _
    rw [tauKc_mul, tauKc_nat]
  have hm' := okp_mul D lam _ _ (okp_zp D lam u) (okp_range D lam c'')
  rw [Prod.mk_mul_mk, e1, e2, ← mul_assoc, ← mul_assoc, hu, one_mul, one_mul] at hm'
  exact hm'
