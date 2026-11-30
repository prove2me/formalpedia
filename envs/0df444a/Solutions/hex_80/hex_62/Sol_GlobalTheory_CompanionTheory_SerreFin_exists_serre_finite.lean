-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SerreFin.exists_serre_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:43:06.298606+00:00
-- url     : https://prove2.me/submissions/033846a5-dec8-448e-b990-9ed083b1ad16

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_25.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteModulesSerreClass
import Theorems.hex_3b.hex_46.Thm_GlobalTheory_CompanionTheory_SerreFin_finite_mid

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SerreFin
namespace GlobalTheory.CompanionTheory.SerreFin
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsNoetherianRing R], ∃ 𝒮 : Serre.{1} R,
    ∀ (M : Type 1) [AddCommGroup M] [Module R M], 𝒮.P M ↔ Module.Finite R M := by
  intro R _ _
  refine ⟨⟨fun M _ _ => Module.Finite R M, fun M _ _ _ => ?_, ?_⟩, fun M _ _ => Iff.rfl⟩
  · exact Module.Finite.of_surjective (0 : (Fin 0 → R) →ₗ[R] M)
      (fun x => ⟨0, Subsingleton.elim _ _⟩)
  · intro M₁ M₂ M₃ _ _ _ _ _ _ f g h h₁ h₃
    exact finite_mid f g h
end GlobalTheory.CompanionTheory.SerreFin
