-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.Step.step_uniform
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:42:18.136576+00:00
-- url     : https://prove2.me/submissions/eff340f9-d265-4ee1-ac70-a31394af16dd

import Mathlib
import Definitions.hex_a3.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistSmulHomApp
import Definitions.hex_e3.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoherentSubobjectCoherentStatement
import Definitions.hex_41.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealElementMapsClosedSystemDownStatement
import Definitions.hex_be.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedClosedSystemCoherentStatement
import Definitions.hex_8a.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedPiecesGeneratedByIdealGeneratorsStatement
import Definitions.hex_aa.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreVanishingFirstCohomologyStatement
import Definitions.hex_72.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftingBaseOfVanishingCohomologyStatement
import Definitions.hex_c2.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedGradedGenerationGlobalSectionsStatement
import Definitions.hex_3e.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftingInductiveSuccessiveApproximationStatement
import Definitions.hex_68.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AmpleTwistedSectionsApproximation
import Theorems.hex_61.hex_dc.Thm_GlobalTheory_CompanionTheory_GE_Step_grT_comm
import Theorems.hex_b3.hex_ca.Thm_GlobalTheory_T_coherent_subobject_coherent
import Theorems.hex_8f.hex_aa.Thm_GlobalTheory_T_graded_closed_system_coherent
import Theorems.hex_d0.hex_7c.Thm_GlobalTheory_T_graded_pieces_generated_by_ideal_generators
import Theorems.hex_0b.hex_ac.Thm_GlobalTheory_T_ideal_element_maps_closed_system_down
import Theorems.hex_ed.hex_2e.Thm_GlobalTheory_T_lifting_base_of_vanishing_cohomology
import Theorems.hex_ef.hex_b8.Thm_GlobalTheory_T_lifting_inductive_successive_approximation
import Theorems.hex_9a.hex_5a.Thm_GlobalTheory_T_serre_vanishing_first_cohomology
import Theorems.hex_53.hex_bc.Thm_GlobalTheory_T_twisted_graded_generation_global_sections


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Step
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Step
namespace GlobalTheory.CompanionTheory.GE.Step
theorem _root_.solution : UniformGen → ∀ {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{0}} [X.Over (Spec (.of A))] [IsProper (X ↘ Spec (.of A))] (H : ReciprocityTheory.ChartRestriction.G.Semi.LB X), GlobalTheory.IsAmpleLB H → ∀ {P : X.Modules}, IsCoherent P → ∀ S : ℕ → Subobject P, ClosedSys I P S → ∃ n₁ : ℤ, ∀ n, n₁ ≤ n → ∀ e, ∀ x ∈ twSecs H n (S e), ∃ y ∈ twSecs H n (S (e + 1)), x - y ∈ twPow I H n P (e + 1) := by
  intro hG A _ _ I X _ _ H hH P hP S hS
  have hln : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of A))
  have hPq : P.IsQuasicoherent := hP.1
  have hL : H.IsLB := hH.isLB
  obtain ⟨k, g, hg⟩ := exists_fin_generators I
  have hgI : ∀ i, g i ∈ I := fun i => hg ▸ Ideal.subset_span ⟨i, rfl⟩
  have hr : ∀ i, MapsDown S (toFunctions (X := X) (A := A) ⊤ (g i)) :=
    fun i => GlobalTheory.T.ideal_element_maps_closed_system_down I hPq S hS (g i) (hgI i)
  have hO : OpSeq k (fun e => gr (anti hS) e) (fun i e => grT (anti hS) (hr i) e) 0 :=
    ⟨fun e => GlobalTheory.T.graded_closed_system_coherent I hP S hS e, fun i j e => grT_comm _ _ _ _,
      fun e _ U => GlobalTheory.T.graded_pieces_generated_by_ideal_generators I hPq S hS g hg hr e U⟩
  obtain ⟨n₁, h₁⟩ := @hG A _ _ X _ _ H hH k _ _ 0 hO
  have hS0 : IsCoherent (S 0 : X.Modules) := GlobalTheory.T.coherent_subobject_coherent hP (S 0) (hS.qcoh 0)
  obtain ⟨n₂, h₂⟩ := GlobalTheory.T.serre_vanishing_first_cohomology A H hH hS0
  refine ⟨max n₁ n₂, fun n hn e => ?_⟩
  have hl : ∀ e, Lifts I H hS n e := by
    intro e
    induction e with
    | zero => exact GlobalTheory.T.lifting_base_of_vanishing_cohomology I H hL S hS n (h₂ n (le_of_max_le_right hn))
    | succ e ih => exact GlobalTheory.T.twisted_graded_generation_global_sections I H S hS g hgI hr n e (h₁ n (le_of_max_le_left hn) e (Nat.zero_le _)) ih
  exact GlobalTheory.T.lifting_inductive_successive_approximation I H hL S hS n e (hl (e + 1))
end GlobalTheory.CompanionTheory.GE.Step
