-- Prove2me | solution 1 for GlobalTheory.SiegSep.exp_siegel_ord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:37:08.395135+00:00
-- url     : https://prove2.me/submissions/d0c792b8-9eca-4d46-92db-3668a53ec617

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_27.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerSlActionRowVectorStatement
import Definitions.hex_ce.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitQExpansionCoefficientsStatement
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitQExpansionCoeffsIntegral
import Definitions.hex_bd.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitIndexAddIntVector
import Definitions.hex_23.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AdmissibleOfSl2Action
import Definitions.hex_f4.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelInvarianceImpliesCongruence
import Theorems.hex_9a.hex_5e.Thm_GlobalTheory_SiegSep_hasQ_expo
import Theorems.hex_30.hex_60.Thm_GlobalTheory_SiegSep_ee_add
import Theorems.hex_7c.hex_52.Thm_GlobalTheory_SiegSep_hasQ_shift
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_26.hex_d8.Thm_GlobalTheory_QFam_HasQ_coeff_unique
import Theorems.hex_f2.hex_f8.Thm_GlobalTheory_Sieg_Model_ee_add
import Theorems.hex_f8.hex_25.Thm_GlobalTheory_Sieg_Per_expo
import Theorems.hex_8a.hex_80.Thm_GlobalTheory_T_siegel_unit_q_expansion_coefficients
import Theorems.hex_54.hex_e1.Thm_GlobalTheory_ThZero_ee_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.SiegSep
open GlobalTheory.Sieg GlobalTheory.QFam GlobalTheory.SiegQ
namespace GlobalTheory.SiegSep
theorem _root_.solution {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (T : Tower Ω ε)
    (c M a b : ℕ) (hM : 0 < M) (ha : a < M) (hadm : admitted c ![(a : ℚ) / M, (b : ℚ) / M]) :
    (T.exp (siegel T c ![(a : ℚ) / M, (b : ℚ) / M])).coeff ((expo c M a : ℚ) / M) ≠ 0 ∧
    ∀ r : ℚ, (T.exp (siegel T c ![(a : ℚ) / M, (b : ℚ) / M])).coeff r ≠ 0 → (expo c M a : ℚ) / M ≤ r := by
  obtain ⟨k, A, hA, hco, hz⟩ := GlobalTheory.T.siegel_unit_q_expansion_coefficients Ω ε T c M a b hM ha hadm
  obtain ⟨B, hB, hB0⟩ := hasQ_expo c M a b hM ha hadm
  set e := expo c M a with he
  set f := sg c ![(a : ℚ) / M, (b : ℚ) / M] with hf
  have shift : ∀ (u v : ℤ) (d : ℕ), (d : ℤ) = u - v →
      (fun τ : ℍ => f τ * ee (-((u : ℂ) / M) * (τ : ℂ)) * ee (((d : ℂ) / M) * (τ : ℂ))) =
        fun τ => f τ * ee (-((v : ℂ) / M) * (τ : ℂ)) := by
    intro u v d hd
    funext τ
    rw [mul_assoc, ← ee_add]
    congr 2
    have hd' : (d : ℂ) = (u : ℂ) - v := by exact_mod_cast hd
    rw [hd']; ring
  have hke : k ≤ e := by
    by_contra hlt
    push_neg at hlt
    have hd : (((k - e).toNat : ℕ) : ℤ) = k - e := Int.toNat_of_nonneg (by omega)
    have h1 := hasQ_shift hA (k - e).toNat
    rw [shift k e _ hd] at h1
    have h2 := HasQ.coeff_unique hM hB h1
    have h3 := congrFun h2 0
    rw [if_neg (by omega)] at h3
    exact hB0 h3
  have hd : (((e - k).toNat : ℕ) : ℤ) = e - k := Int.toNat_of_nonneg (by omega)
  set d := (e - k).toNat with hdd
  have h1 := hasQ_shift hB d
  rw [shift e k _ hd] at h1
  have h2 := HasQ.coeff_unique hM hA h1
  have hAd : A d ≠ 0 := by
    intro h0
    have h3 := congrFun h2 d
    simp only [le_refl, if_true, Nat.sub_self, h0, map_zero] at h3
    exact hB0 h3.symm
  have hAn : ∀ n, n < d → A n = 0 := by
    intro n hn
    have h3 := congrFun h2 n
    simp only [if_neg (show ¬ d ≤ n by omega)] at h3
    exact (map_eq_zero ε).1 h3
  have hMq : (0 : ℚ) < M := by exact_mod_cast hM
  have hed : (e : ℚ) = (k : ℚ) + d := by
    have : (e : ℤ) = k + (d : ℤ) := by omega
    exact_mod_cast this
  refine ⟨?_, fun r hr => ?_⟩
  · rw [hed, hco d]; exact hAd
  · by_contra hlt
    push_neg at hlt
    by_cases hex : ∃ n : ℕ, r = ((k : ℚ) + n) / M
    · obtain ⟨n, rfl⟩ := hex
      rw [hco n] at hr
      have hnd : d ≤ n := by
        by_contra hnd; exact hr (hAn n (by omega))
      rw [hed] at hlt
      have : ((k : ℚ) + n) < (k : ℚ) + d := (div_lt_div_iff_of_pos_right hMq).1 hlt
      have : (n : ℚ) < d := by linarith
      exact absurd (by exact_mod_cast this : n < d) (by omega)
    · push_neg at hex
      exact hr (hz r hex)
end GlobalTheory.SiegSep
