-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P11.fourElementarySteps_necessaryAndSufficient
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:49:04.504483+00:00
-- url     : https://prove2.me/submissions/7271d985-aaea-406f-affb-7d4ef23a2009

import Definitions.hex_70.hex_13.Def_QAlgorithms_Papers_Independent_Intake100_P11
import Theorems.hex_2f.hex_44.Thm_QAlgorithms_Papers_Independent_Intake100_P11_fourStep_explicitParameters
set_option maxHeartbeats 1200000
noncomputable section

open scoped Matrix BigOperators

open QAlgorithms.Papers.Independent.Intake100.P11

/-- PDF pp.4--5, unnumbered Theorem: minimum uniform elementary-word length
four. The obstruction covers each length 0,1,2,3 within the FO(kappa) chain
model, not arbitrary graphs; individual targets can require fewer steps. -/
theorem solution :
    (∀ A : Mat2, IsOneModeSymplectic A →
      ∃ settings : List ℝ, settings.length = 4 ∧
        elementaryAncillas settings = 4 ∧ elementaryWord settings = A) ∧
    (∀ m : ℕ, m < 4 → ∃ A : Mat2, IsOneModeSymplectic A ∧
      ∀ settings : List ℝ, settings.length = m → elementaryWord settings ≠ A) := by
  constructor
  · intro A hA
    obtain ⟨⟨u, hu⟩, chart⟩ := fourStep_explicitParameters.2.1 A hA
    exact ⟨_, rfl, rfl, chart u hu⟩
  · intro m hm
    refine ⟨!![0,-2;1/2,0], by norm_num [IsOneModeSymplectic], ?_⟩
    intro settings hlen eq
    have hb := congrArg (fun L : Mat2 => L 0 1) eq
    have hd := congrArg (fun L : Mat2 => L 1 1) eq
    rcases settings with _ | ⟨u,s⟩
    · norm_num [elementaryWord] at hb
    rcases s with _ | ⟨v,s⟩
    · norm_num [elementaryWord, elementary] at hb
    rcases s with _ | ⟨w,s⟩
    · norm_num [elementaryWord, elementary, Matrix.mul_apply, Fin.sum_univ_two] at hd
    rcases s with _ | ⟨z,s⟩
    · norm_num [elementaryWord, elementary, Matrix.mul_apply, Fin.sum_univ_two] at hd hb
      subst v
      norm_num at hb
    · simp at hlen
      omega
