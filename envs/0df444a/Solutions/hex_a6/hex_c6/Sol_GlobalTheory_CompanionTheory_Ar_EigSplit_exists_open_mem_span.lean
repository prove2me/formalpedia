-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.EigSplit.exists_open_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:02:52.633022+00:00
-- url     : https://prove2.me/submissions/9a0c327b-4804-484a-99f6-d4924fcaacc2

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_0f.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjSumSumEmbeddingsEqTrace
import Definitions.hex_7f.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentGeneratorDualIntegral
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
import Theorems.hex_8d.hex_75.Thm_GlobalTheory_CompanionTheory_Ar_EigSplit_exists_open_forall_mem_regAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.EigSplit
open Module NumberField
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.EigSplit
theorem _root_.solution (p : Cpt ξ) {J κ : Type} [Fintype J] [Fintype κ] (x : J → E) (y : κ → E)
    (h : ∀ i, x i ∈ Submodule.span (regAt ξ p) (Set.range y)) :
    ∃ U : X.Opens, p.1 ∈ U ∧ ∀ q : Cpt ξ, q.1 ∈ U → ∀ i,
      x i ∈ Submodule.span (regAt ξ q) (Set.range y) := by
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun (regAt ξ p)).1 (h i)
  obtain ⟨U, hU, hq⟩ := exists_open_forall_mem_regAt p (fun ij : J × κ => (c ij.1 ij.2 : Ω))
    (fun ij => (c ij.1 ij.2).2)
  refine ⟨U, hU, fun q hqU i => ?_⟩
  rw [← hc i]
  refine Submodule.sum_mem _ fun j _ => ?_
  have h1 : (c i j) • y j = (⟨(c i j : Ω), hq q hqU (i, j)⟩ : regAt ξ q) • y j := rfl
  rw [h1]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
end GlobalTheory.CompanionTheory.Ar.EigSplit
