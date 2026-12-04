-- Prove2me | solution 1 for Formalism.L2.Col.clPf_cond_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:29:44.904462+00:00
-- url     : https://prove2.me/submissions/f5c8bf16-84a4-4cf6-9d37-91051d975d6a

import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiA
import Definitions.hex_5d.hex_8d.Def_Formalism_LocalToGlobal_Columns_OcbTIntOfStab
import Definitions.hex_b1.hex_ff.Def_Formalism_LocalToGlobal_Columns_FirstUnfoldingEqZeroOfNotIntegral
import Definitions.hex_e2.hex_ce.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiPf
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_e4.hex_04.Thm_Formalism_L2_Col_ciIntAt_div
import Theorems.hex_d9.hex_6a.Thm_Formalism_L2_Col_ciQ_ne_zero
import Theorems.hex_cb.hex_95.Thm_Formalism_L2_Col_ciRed_of_div
import Theorems.hex_0a.hex_d8.Thm_Formalism_L2_Col_clPf_beta_lt_iff
import Theorems.hex_db.hex_2d.Thm_Formalism_L2_Col_clPf_beta_of_ge
import Theorems.hex_4e.hex_d4.Thm_Formalism_L2_Th1_H_IsQuadFn_right
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hu : ((q : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2) {k₀ rS r t j c n : ℕ}
    (hr : k₀ + rS < r) (han : r + (j - 1) * t ≤ n + c) (M : ℕ → ℕ → E) :
    symPhiCond P q k₀ rS r t j c n M ↔
      (∀ p p', p < n + c → p' < r + (j - 1) * t → IntAt P (M p p')) ∧
        clPfPat k₀ rS r t (n + c) (r + (j - 1) * t) (fun p p' => redP P (M p p')) := by
  have hq0 := ciQ_ne_zero hu
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, fun p' hp' => (h3 p' hp').1, fun p p' hp hp' hne hnz => ?_⟩
    have hpa : p < r + (j - 1) * t := by
      by_contra hpa
      exact hnz (ciRed_of_div hq hq0 (h2 p p' (not_lt.1 hpa) hp hp')).2
    have hb : betaExponentOfRanks k₀ rS r t p ≤ betaExponentOfRanks k₀ rS r t p' := by
      by_contra hlt
      rw [not_le] at hlt
      by_cases hp'r : p' < r
      · apply hnz
        refine (h3 p' hp'r).2 p hpa hne ?_
        by_cases hpr : p < r
        · right; left
          unfold betaExponentOfRanks at hlt
          rwa [if_pos hp'r, if_pos hpr] at hlt
        · left; omega
      · by_cases hpr : p < r
        · have h5 := (clPf_beta_lt_iff (t := t) hr p).2 hpr
          have h6 := (clPf_beta_lt_iff (t := t) hr p').not.2 hp'r
          omega
        · rw [clPf_beta_of_ge (not_lt.1 hpr), clPf_beta_of_ge (not_lt.1 hp'r)] at hlt
          exact hnz (h4 p p' (not_lt.1 hp'r) hp' hpa (by omega))
    refine ⟨hpa, hb, fun ⟨e1, e2⟩ => hnz ((h3 p' (by omega)).2 p hpa hne (Or.inr (Or.inr ⟨e1, e2⟩)))⟩
  · rintro ⟨h1, hD, hO⟩
    refine ⟨h1, fun p p' h0 hp hp' => ?_, fun p' hp' => ⟨hD p' hp', fun p hp hne hor => ?_⟩, fun p p' hrp' hp' hp hlt => ?_⟩
    · have hz : redP P (M p p') = 0 := by
        by_contra hnz
        have := (hO p p' hp hp' (by omega) hnz).1
        omega
      exact ciIntAt_div hq hu (h1 p p' hp hp') hz
    · by_contra hnz
      obtain ⟨-, hb, he⟩ := hO p p' (by omega) (by omega) hne hnz
      rcases hor with h | h | h
      · have h5 := (clPf_beta_lt_iff (t := t) hr p).not.2 (by omega)
        have h6 := (clPf_beta_lt_iff (t := t) hr p').2 hp'
        omega
      · by_cases hpr : p < r
        · unfold betaExponentOfRanks at hb
          rw [if_pos hpr, if_pos hp'] at hb
          omega
        · have h5 := (clPf_beta_lt_iff (t := t) hr p).not.2 hpr
          have h6 := (clPf_beta_lt_iff (t := t) hr p').2 hp'
          omega
      · exact he h
    · by_contra hnz
      have hne : p ≠ p' := by
        rintro rfl
        exact lt_irrefl _ hlt
      obtain ⟨-, hb, -⟩ := hO p p' (by omega) hp' hne hnz
      by_cases hpr : p < r
      · have e0 : (p - r) / t = 0 := by rw [show p - r = 0 by omega, Nat.zero_div]
        rw [e0] at hlt
        exact absurd hlt (Nat.not_lt_zero _)
      · rw [clPf_beta_of_ge (not_lt.1 hpr), clPf_beta_of_ge hrp'] at hb
        omega
end Formalism.L2.Col
