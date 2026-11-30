-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.ll_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:25:50.702545+00:00
-- url     : https://prove2.me/submissions/2094a77b-b16e-42be-992a-3f825db26069

import Mathlib
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_a4.hex_68.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_LLineiso
import Theorems.hex_16.hex_15.Thm_PositivityTheory_UnitarySelfGeneration_ll_mon
import Theorems.hex_57.hex_09.Thm_PositivityTheory_UnitarySelfGeneration_ll_mon_notMem
import Theorems.hex_4b.hex_68.Thm_PositivityTheory_UnitarySelfGeneration_llRep_add
import Theorems.hex_d9.hex_d8.Thm_PositivityTheory_UnitarySelfGeneration_llRep_mul
import Theorems.hex_e6.hex_86.Thm_PositivityTheory_UnitarySelfGeneration_llRep_exists
import Theorems.hex_3d.hex_37.Thm_PositivityTheory_UnitarySelfGeneration_llRep_indep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open PositivityTheory PositivityTheory.UnitarySelfGeneration
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace PositivityTheory.UnitarySelfGeneration
theorem _root_.solution (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (hy : ∀ k, y ⟨k, c k⟩ ≠ 0) {W : Ideal (MRing ι)}
    (hW : W.IsPrime) (hPW : mCoordIdeal y ≤ W) (hc : ∀ k, (X ⟨k, c k⟩ : MRing ι) ∉ W) :
    ∃ I : Ideal (Algebra.adjoin ℤ
      (Set.range fun j : (k : K) → ι k => (∏ k, y ⟨k, j k⟩) / ∏ k, y ⟨k, c k⟩)), I.IsPrime ∧
      ∀ s, s ∉ I → ∃ F α, LlRep y c s.1 F α ∧ F ∉ W := by
  let I : Ideal (Algebra.adjoin ℤ
      (Set.range fun j : (k : K) → ι k => (∏ k, y ⟨k, j k⟩) / ∏ k, y ⟨k, c k⟩)) :=
    { carrier := {s | ∃ F α, LlRep y c s.1 F α ∧ F ∈ W}
      add_mem' := by
        rintro s t ⟨F, α, h, hF⟩ ⟨G, β, h', hG⟩
        exact ⟨_, _, llRep_add h h', W.add_mem (W.mul_mem_right _ hF) (W.mul_mem_left _ hG)⟩
      zero_mem' := ⟨0, 0, ⟨fun m hm => by simp at hm, by simp⟩, W.zero_mem⟩
      smul_mem' := by
        rintro r s ⟨F, α, h, hF⟩
        obtain ⟨G, β, h'⟩ := llRep_exists y c hy r.1 r.2
        exact ⟨_, _, llRep_mul h' h, W.mul_mem_left _ hF⟩ }
  have hI : ∀ s, s ∈ I ↔ ∃ F α, LlRep y c s.1 F α ∧ F ∈ W := fun s => Iff.rfl
  refine ⟨I, ⟨?_, ?_⟩, ?_⟩
  · rw [Ideal.ne_top_iff_one, hI]
    rintro ⟨F, α, h, hF⟩
    have h1 : LlRep y c (1 : Ω) (llMon c 0) 0 := ⟨ll_mon c 0, by simp⟩
    exact ll_mon_notMem hW c hc 0 (llRep_indep hW hPW hc h h1 hF)
  · intro s t hst
    obtain ⟨H, γ, h, hH⟩ := (hI _).1 hst
    obtain ⟨F, α, h1⟩ := llRep_exists y c hy s.1 s.2
    obtain ⟨G, β, h2⟩ := llRep_exists y c hy t.1 t.2
    rcases hW.mem_or_mem (llRep_indep hW hPW hc h (llRep_mul h1 h2) hH) with h3 | h3
    · exact Or.inl ((hI _).2 ⟨F, α, h1, h3⟩)
    · exact Or.inr ((hI _).2 ⟨G, β, h2, h3⟩)
  · intro s hs
    obtain ⟨F, α, h1⟩ := llRep_exists y c hy s.1 s.2
    exact ⟨F, α, h1, fun hF => hs ((hI _).2 ⟨F, α, h1, hF⟩)⟩
end PositivityTheory.UnitarySelfGeneration
