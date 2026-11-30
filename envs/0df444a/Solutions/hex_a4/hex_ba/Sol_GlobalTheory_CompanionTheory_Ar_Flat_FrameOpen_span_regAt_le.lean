-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.FrameOpen.span_regAt_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:03:27.053072+00:00
-- url     : https://prove2.me/submissions/33c5cd2f-54cf-4816-8bad-a91e052a31f3

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_96.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameNearGenericPoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.FrameOpen
namespace GlobalTheory.CompanionTheory.Ar.Flat.FrameOpen
theorem _root_.solution {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
    {E : Type} [AddCommGroup E] [Module Ω E] {r : ℕ} (q : Cpt ξ) (b e : Fin r → E) (M : Fin r → Fin r → Ω)
    (hM : ∀ i, ∑ j, M i j • e j = b i) (hreg : ∀ i j, M i j ∈ regAt ξ q) :
    Submodule.span (regAt ξ q) (Set.range b) ≤ Submodule.span (regAt ξ q) (Set.range e) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨i, rfl⟩
  rw [← hM i]
  refine sum_mem fun j _ => ?_
  exact Submodule.smul_mem _ (⟨M i j, hreg i j⟩ : regAt ξ q) (Submodule.subset_span ⟨j, rfl⟩)
end GlobalTheory.CompanionTheory.Ar.Flat.FrameOpen
