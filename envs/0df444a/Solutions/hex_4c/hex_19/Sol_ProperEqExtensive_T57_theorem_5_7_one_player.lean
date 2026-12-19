-- Prove2me | solution 1 for ProperEqExtensive.T57.theorem_5_7_one_player
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:52:52.154009+00:00
-- url     : https://prove2.me/submissions/9c277322-2d81-4efb-959f-892b7a44b8b2

import Mathlib
import Theorems.hex_d4.hex_68.Thm_ProperEqExtensive_T57_pe_one_player_polytime
import Theorems.hex_ee.hex_89.Thm_ProperEqExtensive_Sec22_searchReduces_of_solver

namespace ProperEqExtensive.T1A

open ProperEqExtensive

theorem main :
    InFIXPa (nearPEProblem fun Γ => Γ.n = 1) ∧
    InPPAD (exactPEProblem fun Γ => Γ.n = 1) ∧
    InPLS (nearPEProblem fun Γ => Γ.n = 1) ∧
    InCLS (nearPEProblem fun Γ => Γ.n = 1) := by
  obtain ⟨P, hP, hspec⟩ := T57.pe_one_player_polytime
  have hnear : ∀ c, P c ∈ nearPEProblem (fun Γ => Γ.n = 1) c := by
    intro c
    by_cases hc : ∃ (Γ : EFG) (δ : ℚ), (fun Γ : EFG => Γ.n = 1) Γ ∧ 0 < δ ∧ c = Γ.enc ++ encRat δ
    · obtain ⟨Γ, δ, hn, hδ, rfl⟩ := hc
      obtain ⟨xq, hPx, hPE⟩ := hspec Γ hn (encRat δ)
      refine Or.inr ⟨Γ, δ, hn, hδ, rfl, xq, hPx, Γ.ofRat xq, hPE, ?_⟩
      simp [EFG.profDist, hδ.le]
    · exact Or.inl hc
  have hexact : ∀ c, P c ∈ exactPEProblem (fun Γ => Γ.n = 1) c := by
    intro c
    by_cases hc : ∃ Γ : EFG, (fun Γ : EFG => Γ.n = 1) Γ ∧ c = Γ.enc
    · obtain ⟨Γ, hn, rfl⟩ := hc
      obtain ⟨xq, hPx, hPE⟩ := hspec Γ hn []
      rw [List.append_nil] at hPx
      exact Or.inr ⟨Γ, hn, rfl, xq, hPx, hPE⟩
    · exact Or.inl hc
  have htn : (nearPEProblem fun Γ => Γ.n = 1).Total := fun c => ⟨_, hnear c⟩
  have hte : (exactPEProblem fun Γ => Γ.n = 1).Total := fun c => ⟨_, hexact c⟩
  exact ⟨⟨htn, Sec22.searchReduces_of_solver _ _ P hP hnear⟩,
    ⟨hte, Sec22.searchReduces_of_solver _ _ P hP hexact⟩,
    ⟨htn, Sec22.searchReduces_of_solver _ _ P hP hnear⟩,
    ⟨htn, Sec22.searchReduces_of_solver _ _ P hP hnear⟩⟩

end ProperEqExtensive.T1A

open ProperEqExtensive in
theorem solution :
    InFIXPa (nearPEProblem fun Γ => Γ.n = 1) ∧
    InPPAD (exactPEProblem fun Γ => Γ.n = 1) ∧
    InPLS (nearPEProblem fun Γ => Γ.n = 1) ∧
    InCLS (nearPEProblem fun Γ => Γ.n = 1) :=
  ProperEqExtensive.T1A.main
