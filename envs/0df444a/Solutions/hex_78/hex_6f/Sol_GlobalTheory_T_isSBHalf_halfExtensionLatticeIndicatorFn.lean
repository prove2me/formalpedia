-- Prove2me | solution 1 for GlobalTheory.T.isSBHalf_halfExtensionLatticeIndicatorFn
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:11:19.084371+00:00
-- url     : https://prove2.me/submissions/abb8728e-6f8a-4829-818e-643f1ea60d3a

import Mathlib
import Definitions.hex_ae.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSBHalfHalfExtensionLatticeIndicatorFn
import Mathlib
import Definitions.hex_da.hex_79.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmulMemLatOIdem
import Definitions.hex_d7.hex_66.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSBHalfHalfExtensionLatticeIndicatorFnStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.FlipRun
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
set_option maxHeartbeats 1000000

theorem solution : ∀ {D : D7} {m n : ℕ} {Λ : AddSubgroup (Mx D m n)} {e₀ e₁ : AE D} {Φ : Mx D m n → ℂ}, e₀ * e₀ = e₀ → e₁ * e₁ = e₁ → e₀ * e₁ = 0 → (∀ u ∈ Λ, e₀ • u ∈ Λ) → (∀ u ∈ Λ, e₁ • u ∈ Λ) → IsSBHalf e₀ Λ Φ → IsSBHalf (e₀ + e₁) Λ (GlobalTheory.CosetRow.extFn e₀ e₁ Λ Φ) := by
  intro D m n Λ e₀ e₁ Φ h00 h11 _h01 hΛ0 hΛ1 hΦ
  obtain ⟨_hsupp, k, hk, hper, hlat⟩ := hΦ
  have hsm : ∀ (e : AE D) (u : Mx D m n) (i : Fin m) (j : Fin n), (e • u) i j = e * u i j :=
    fun e u i j => by first | rfl | simp only [Matrix.smul_apply, smul_eq_mul]
  have hns : ∀ (u : Mx D m n) (i : Fin m) (j : Fin n), (k • u) i j = (k : AE D) * u i j :=
    fun u i j => by rw [Matrix.smul_apply, nsmul_eq_mul]
  have hHalfIdem : ∀ e : AE D, e * e = e → ∀ u : Mx D m n, Formalism.IndefR.Datum.IsHalf e (e • u) := by
    intro e he u i j
    rw [hsm, ← mul_assoc, he]
  have hdist : ∀ (e : AE D) (t u : Mx D m n), e • (t + k • u) = e • t + k • (e • u) := by
    intro e t u
    ext i j
    rw [Matrix.add_apply, hsm, Matrix.add_apply, hns, hns, hsm, hsm]
    ring
  refine ⟨?_, k, hk, ?_, ?_⟩
  · intro t ht
    unfold GlobalTheory.CosetRow.extFn at ht
    by_contra hn
    exact ht (if_neg hn)
  · intro u hu huH t
    unfold GlobalTheory.CosetRow.extFn
    have hiff : Formalism.IndefR.Datum.IsHalf (e₀ + e₁) (t + k • u) ↔
        Formalism.IndefR.Datum.IsHalf (e₀ + e₁) t := by
      constructor
      · intro h i j
        have h1 := h i j
        have h2 := huH i j
        rw [Matrix.add_apply, hns] at h1
        linear_combination h1 - (k : AE D) * h2
      · intro h i j
        have h1 := h i j
        have h2 := huH i j
        rw [Matrix.add_apply, hns]
        linear_combination h1 + (k : AE D) * h2
    by_cases hT : Formalism.IndefR.Datum.IsHalf (e₀ + e₁) t
    · rw [if_pos (hiff.2 hT), if_pos hT, hdist e₀ t u, hper (e₀ • u) (hΛ0 u hu) (hHalfIdem e₀ h00 u)]
      congr 1
      unfold Formalism.IndefR.Datum.halfInd
      have hmem : e₁ • (t + k • u) ∈ Λ ↔ e₁ • t ∈ Λ := by
        rw [hdist e₁ t u]
        constructor
        · intro h
          have h' := Λ.sub_mem h (Λ.nsmul_mem (hΛ1 u hu) k)
          rwa [add_sub_cancel_right] at h'
        · intro h
          exact Λ.add_mem h (Λ.nsmul_mem (hΛ1 u hu) k)
      by_cases hm : e₁ • t ∈ Λ
      · rw [if_pos ⟨hmem.2 hm, hHalfIdem e₁ h11 _⟩, if_pos ⟨hm, hHalfIdem e₁ h11 _⟩]
      · rw [if_neg (fun h => hm (hmem.1 h.1)), if_neg (fun h => hm h.1)]
    · rw [if_neg (fun h => hT (hiff.1 h)), if_neg hT]
  · intro t ht
    unfold GlobalTheory.CosetRow.extFn at ht
    by_cases hT : Formalism.IndefR.Datum.IsHalf (e₀ + e₁) t
    · rw [if_pos hT] at ht
      have hΦ0 : Φ (e₀ • t) ≠ 0 := left_ne_zero_of_mul ht
      have hI : Formalism.IndefR.Datum.halfInd e₁ Λ (e₁ • t) ≠ 0 := right_ne_zero_of_mul ht
      have h1 : e₁ • t ∈ Λ := by
        unfold Formalism.IndefR.Datum.halfInd at hI
        by_contra hc
        exact hI (if_neg (fun h => hc h.1))
      have h0 : k • (e₀ • t) ∈ Λ := hlat _ hΦ0
      have ht' : k • t = k • (e₀ • t) + k • (e₁ • t) := by
        ext i j
        rw [Matrix.add_apply, hns, hns, hns, hsm, hsm]
        have := hT i j
        linear_combination (-(k : AE D)) * this
      rw [ht']
      exact Λ.add_mem h0 (Λ.nsmul_mem h1 k)
    · rw [if_neg hT] at ht
      exact absurd rfl ht
