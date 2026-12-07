-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.exists_sub_of_ample
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:05:30.237574+00:00
-- url     : https://prove2.me/submissions/bd839d54-9d9c-45f8-b055-029f6bcd2533

import Mathlib
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Definitions.hex_95.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedNoetherianStatement
import Definitions.hex_42.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishingOfGradedNoetherianStatement
import Definitions.hex_68.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformGenerationOfVanishingStatement
import Definitions.hex_3e.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AmpleTwistedSectionsApproximationStatement
import Definitions.hex_50.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedSectionsFiniteGeneratorsStatement
import Definitions.hex_0f.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedSectionsUniformGeneratorsStatement
import Definitions.hex_de.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoherentExtensionSurjectionOpenStatement
import Definitions.hex_92.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedSystemRestrictionOpenStatement
import Definitions.hex_d3.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedSystemRestrictionSubobjectStatement
import Definitions.hex_27.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedSystemOpenIdealContainmentStatement
import Definitions.hex_26.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalExistenceProjectiveOpen
import Theorems.hex_60.hex_4d.Thm_GlobalTheory_T_ample_twisted_sections_approximation
import Theorems.hex_25.hex_34.Thm_GlobalTheory_T_graded_noetherian
import Theorems.hex_7e.hex_dc.Thm_GlobalTheory_T_twisted_sections_finite_generators
import Theorems.hex_29.hex_89.Thm_GlobalTheory_T_twisted_sections_uniform_generators
import Theorems.hex_28.hex_0c.Thm_GlobalTheory_T_uniform_generation_of_vanishing
import Theorems.hex_69.hex_d4.Thm_GlobalTheory_T_uniform_vanishing_of_graded_noetherian
import Theorems.hex_6e.hex_34.Thm_P2M_UpperTheory_Reformulated_B_LimitOfFinite_exists_limit_of_finite__77fbe7ded2da


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE
namespace GlobalTheory.CompanionTheory.GE
theorem _root_.solution {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) (hI : IsAdicComplete I A) {X : Scheme.{0}} [X.Over (Spec (.of A))] [IsProper (X ↘ Spec (.of A))] (H : ReciprocityTheory.ChartRestriction.G.Semi.LB X) (hH : GlobalTheory.IsAmpleLB H) {P : X.Modules} (hP : IsCoherent P) (S : ℕ → Subobject P) (hS : ClosedSys I P S) :
    ∃ B : Subobject P, (B : X.Modules).IsQuasicoherent ∧ ∀ e, B ⊔ powSub I P (e + 1) = S e := by
  have hln : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of A))
  have hcs : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of A))
  have hno : IsNoetherian X := ⟨⟩
  have hV : UniformVanishing := @GlobalTheory.T.uniform_vanishing_of_graded_noetherian GlobalTheory.T.graded_noetherian
  have hG : UniformGen := @GlobalTheory.T.uniform_generation_of_vanishing GlobalTheory.T.graded_noetherian (@hV)
  obtain ⟨n₁, h₁⟩ := GlobalTheory.T.ample_twisted_sections_approximation (@hG) I H hH hP S hS
  have hW : ∀ n : ℤ, ∃ W : Set Γ(GlobalTheory.twistZ P H n, ⊤), (∀ e, W ⊆ twSecs H n (S e)) ∧
      (n₁ ≤ n → ∀ e, ∀ x ∈ twSecs H n (S e), ∃ b ∈ W, x - b ∈ twPow I H n P (e + 1)) := fun n => by
    by_cases hn : n₁ ≤ n
    · obtain ⟨W, a, b⟩ := GlobalTheory.T.twisted_sections_finite_generators I hI H hH hP S hS n (h₁ n hn)
      exact ⟨W, a, fun _ => b⟩
    · exact ⟨∅, fun _ => Set.empty_subset _, fun h => absurd h hn⟩
  choose W a b using hW
  exact GlobalTheory.T.twisted_sections_uniform_generators I H hH hP S hS n₁ W a b
end GlobalTheory.CompanionTheory.GE
