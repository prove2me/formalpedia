-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KTypeCone.exists_prod_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:30:16.027134+00:00
-- url     : https://prove2.me/submissions/dc5fbea9-ea53-45c4-9916-efc93891c376

import Mathlib
import Definitions.hex_03.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_MuQMemHarmSet
import Definitions.hex_a5.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealKTypesInCone

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KTypeCone
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open Formalism.REAL (GlRel KHighest)
variable {n : ℕ} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
local notation "𝐘" => WithLp 2 (V × W)
namespace GlobalTheory.CompanionTheory.KTypeCone
theorem _root_.solution (S1 : Submodule ℂ V) (S2 : Submodule ℂ W) [FiniteDimensional ℂ S1] [FiniteDimensional ℂ S2] :
    ∃ S : Submodule ℂ 𝐘, FiniteDimensional ℂ S ∧ ∀ y : 𝐘, y ∈ S ↔ y.ofLp.1 ∈ S1 ∧ y.ofLp.2 ∈ S2 := by
  let f : (S1 × S2) →ₗ[ℂ] 𝐘 :=
    (WithLp.linearEquiv 2 ℂ (V × W)).symm.toLinearMap ∘ₗ (S1.subtype.prodMap S2.subtype)
  refine ⟨LinearMap.range f, inferInstance, fun y => ⟨?_, fun h => ⟨(⟨_, h.1⟩, ⟨_, h.2⟩), rfl⟩⟩⟩
  rintro ⟨⟨s1, s2⟩, rfl⟩
  exact ⟨s1.2, s2.2⟩
end GlobalTheory.CompanionTheory.KTypeCone
