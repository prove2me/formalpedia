-- Prove2me | solution 1 for ProperEqExtensive.T57.theorem_5_7_decoupled
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:54:44.624667+00:00
-- url     : https://prove2.me/submissions/9da66f5e-b913-4058-ad01-e33d83e72501

import Mathlib
import Theorems.hex_6f.hex_b7.Thm_ProperEqExtensive_T57_pe_decoupled_polytime
import Theorems.hex_ee.hex_89.Thm_ProperEqExtensive_Sec22_searchReduces_of_solver

namespace ProperEqExtensive.T1D

open ProperEqExtensive

theorem main :
    InFIXPa (nearPEProblem fun Γ : EFG => ∀ i (x y : Γ.Profile), Γ.uvec i x = Γ.uvec i y) ∧
    InPPAD (exactPEProblem fun Γ : EFG => ∀ i (x y : Γ.Profile), Γ.uvec i x = Γ.uvec i y) ∧
    InPLS (nearPEProblem fun Γ : EFG => ∀ i (x y : Γ.Profile), Γ.uvec i x = Γ.uvec i y) ∧
    InCLS (nearPEProblem fun Γ : EFG => ∀ i (x y : Γ.Profile), Γ.uvec i x = Γ.uvec i y) := by
  obtain ⟨P, hP, hspec⟩ := T57.pe_decoupled_polytime
  have hnear : ∀ c, P c ∈ nearPEProblem (fun Γ : EFG => ∀ i (x y : Γ.Profile), Γ.uvec i x = Γ.uvec i y) c := by
    intro c
    by_cases hc : ∃ (Γ : EFG) (δ : ℚ), (fun Γ : EFG => ∀ i (x y : Γ.Profile), Γ.uvec i x = Γ.uvec i y) Γ ∧ 0 < δ ∧ c = Γ.enc ++ encRat δ
    · obtain ⟨Γ, δ, hn, hδ, rfl⟩ := hc
      obtain ⟨xq, hPx, hPE⟩ := hspec Γ hn (encRat δ)
      refine Or.inr ⟨Γ, δ, hn, hδ, rfl, xq, hPx, Γ.ofRat xq, hPE, ?_⟩
      simp [EFG.profDist, hδ.le]
    · exact Or.inl hc
  have hexact : ∀ c, P c ∈ exactPEProblem (fun Γ : EFG => ∀ i (x y : Γ.Profile), Γ.uvec i x = Γ.uvec i y) c := by
    intro c
    by_cases hc : ∃ Γ : EFG, (fun Γ : EFG => ∀ i (x y : Γ.Profile), Γ.uvec i x = Γ.uvec i y) Γ ∧ c = Γ.enc
    · obtain ⟨Γ, hn, rfl⟩ := hc
      obtain ⟨xq, hPx, hPE⟩ := hspec Γ hn []
      rw [List.append_nil] at hPx
      exact Or.inr ⟨Γ, hn, rfl, xq, hPx, hPE⟩
    · exact Or.inl hc
  have htn : (nearPEProblem fun Γ : EFG => ∀ i (x y : Γ.Profile), Γ.uvec i x = Γ.uvec i y).Total := fun c => ⟨_, hnear c⟩
  have hte : (exactPEProblem fun Γ : EFG => ∀ i (x y : Γ.Profile), Γ.uvec i x = Γ.uvec i y).Total := fun c => ⟨_, hexact c⟩
  exact ⟨⟨htn, Sec22.searchReduces_of_solver _ _ P hP hnear⟩,
    ⟨hte, Sec22.searchReduces_of_solver _ _ P hP hexact⟩,
    ⟨htn, Sec22.searchReduces_of_solver _ _ P hP hnear⟩,
    ⟨htn, Sec22.searchReduces_of_solver _ _ P hP hnear⟩⟩

end ProperEqExtensive.T1D

open ProperEqExtensive in
theorem solution :
    InFIXPa (nearPEProblem fun Γ : EFG => ∀ i (x y : Γ.Profile), Γ.uvec i x = Γ.uvec i y) ∧
    InPPAD (exactPEProblem fun Γ : EFG => ∀ i (x y : Γ.Profile), Γ.uvec i x = Γ.uvec i y) ∧
    InPLS (nearPEProblem fun Γ : EFG => ∀ i (x y : Γ.Profile), Γ.uvec i x = Γ.uvec i y) ∧
    InCLS (nearPEProblem fun Γ : EFG => ∀ i (x y : Γ.Profile), Γ.uvec i x = Γ.uvec i y) :=
  ProperEqExtensive.T1D.main
