-- Prove2me | solution 1 for CrystallineSemistableComparison.D.cov_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T22:05:53.760131+00:00
-- url     : https://prove2.me/submissions/5ca099ae-612b-482c-bbda-f957a683d3fb

import Mathlib
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_0f.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_TensCompl
import Definitions.hex_8e.hex_ed.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_PerfectoidProd
import Definitions.hex_4e.hex_72.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_CechTens
import Definitions.hex_05.hex_3c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_SpanMap
import Theorems.hex_2a.hex_47.Thm_CrystallineSemistableComparison_D_pt_eqA
import Theorems.hex_bd.hex_94.Thm_CrystallineSemistableComparison_D_pt_eqB
import Theorems.hex_21.hex_fc.Thm_CrystallineSemistableComparison_D_root_map
import Theorems.hex_2f.hex_49.Thm_CrystallineSemistableComparison_D_span_map
import Theorems.hex_03.hex_0e.Thm_CrystallineSemistableComparison_D_Leaf_big_step
import Theorems.hex_b2.hex_cd.Thm_CrystallineSemistableComparison_D_Leaf_cov_mono
import Theorems.hex_ce.hex_7d.Thm_CrystallineSemistableComparison_D_Leaf_cov_root
import Theorems.hex_69.hex_ce.Thm_CrystallineSemistableComparison_D_cov_blow
import Theorems.hex_ea.hex_9c.Thm_CrystallineSemistableComparison_D_fin_step
import Theorems.hex_70.hex_e8.Thm_GlobalTheory_CompanionTheory_BigStep_big_step
import Theorems.hex_a8.hex_1d.Thm_GlobalTheory_CompanionTheory_CovMono_cov_mono
import Theorems.hex_56.hex_7c.Thm_GlobalTheory_CompanionTheory_CovRoot_cov_root


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.D
open scoped LaurentPolynomial
open CrystallineSemistableComparison CrystallineSemistableComparison.D
namespace CrystallineSemistableComparison.D
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] (r : ℕ → A), Pf p A → IsRt p r → ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B), Pf p B ∧ Cov p r B ∧ AICm (algebraMap A B) ∧ VALm (r 0) (algebraMap A B) ∧ Splits p (r 0) (algebraMap A B) := by
  intro p _ A _ r hA hr
  let 𝓔 : Set (Set (MvPolynomial (Fin 3) A)) := {E | (∃ P : Polynomial A, P.Monic ∧ 0 < P.natDegree ∧ E = eqA P) ∨
    ∃ f g : A, (∃ N : ℕ, r 0 ^ N ∈ Ideal.span {f, g}) ∧ E = eqB f g}
  obtain ⟨B, _, _, hB, hc, hE, hs⟩ := Leaf.big_step p A r 𝓔 hA (fin_step p A r 𝓔 hA hr (by
    rintro E (⟨P, hP, hd, rfl⟩ | ⟨f, g, ⟨N, hN⟩, rfl⟩) B _ _ hB
    · rcases subsingleton_or_nontrivial B with _ | _
      · exact ⟨B, inferInstance, inferInstance, hB, (Leaf.cov_mono p B _).1, (pt_eqA _ _).2 ⟨0, Subsingleton.elim _ _⟩⟩
      · obtain ⟨B₁, _, _, h1, h2, x, hx⟩ := Leaf.cov_root p B (fun k => algebraMap A B (r k)) (P.map (algebraMap A B)) hB
          (hP.map _) (by rwa [hP.natDegree_map])
        refine ⟨B₁, inferInstance, inferInstance, h1, h2, (pt_eqA _ _).2 ⟨x, ?_⟩⟩
        rw [← Polynomial.map_map, Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
        exact hx
    · obtain ⟨B₁, _, _, h1, h2, e, u, v, he, hu, hv⟩ := cov_blow p B (fun k => algebraMap A B (r k)) (algebraMap A B f)
        (algebraMap A B g) N hB (fun k => by rw [← map_pow, hr k]) (span_map _ hN)
      exact ⟨B₁, inferInstance, inferInstance, h1, h2, (pt_eqB _ _ _).2
        ⟨e, he, Ideal.mem_span_singleton'.2 ⟨u, hu.symm⟩, Ideal.mem_span_singleton'.2 ⟨v, hv.symm⟩⟩⟩))
  refine ⟨B, inferInstance, inferInstance, hB, hc, fun P hP hd => (pt_eqA _ _).1 (hE _ (Or.inl ⟨P, hP, hd, rfl⟩)),
    fun f g h => (pt_eqB _ _ _).1 (hE _ (Or.inr ⟨f, g, h, rfl⟩)), fun T _ x hT h1 h2 => hs T x hT ?_⟩
  rintro E (⟨P, hP, hd, rfl⟩ | ⟨f, g, ⟨N, hN⟩, rfl⟩)
  · exact (pt_eqA _ _).2 (root_map x h1 P hP hd)
  · exact (pt_eqB _ _ _).2 (h2 _ _ ⟨N, span_map x hN⟩)
end CrystallineSemistableComparison.D
