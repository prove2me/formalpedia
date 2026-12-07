-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SplitLift.split_place_degreeOne_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:02:21.169601+00:00
-- url     : https://prove2.me/submissions/3512883e-3be7-4da1-9dd7-d69a2675938d

import Mathlib
import Definitions.hex_7b.hex_f0.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_GENSL
import Definitions.hex_f4.hex_29.Def_GroundTheory_LocalFields_Different
import Definitions.hex_8a.hex_39.Def_GroundTheory_LocalFields_LocalFourierTrace
import Definitions.hex_99.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LFunctionEquationGlobal
import Definitions.hex_77.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceDegreeOneEmbedding
import Theorems.hex_f1.hex_26.Thm_GlobalTheory_CompanionTheory_BaseChangeFunctionalEquation_places_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Global.AdicLiesOver Matrix
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitLift
namespace GlobalTheory.CompanionTheory.SplitLift
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
    ∀ (v : Pl) (w₁ w₂ : PlK K) [w₁.asIdeal.LiesOver v.asIdeal] [w₂.asIdeal.LiesOver v.asIdeal],
      w₁ ≠ w₂ → Module.finrank (Qv v) (Kv K w₁) = 1 ∧
        ∀ ξ : K, algebraMap (Qv v) (Kv K w₁) (dg1 v w₁ ξ) = algebraMap K (Kv K w₁) ξ := by
  intro K _ _ h2 v w₁ w₂ _ _ hne
  have h1 : Module.finrank (Qv v) (Kv K w₁) = 1 := (GlobalTheory.CompanionTheory.BaseChangeFunctionalEquation.places_split h2 v w₁ w₂ hne).2.1
  refine ⟨h1, fun ξ => ?_⟩
  have hs : ∀ y : Kv K w₁, ∃ a : Qv v, algebraMap (Qv v) (Kv K w₁) a = y := fun y => by
    have hb := Subalgebra.bot_eq_top_of_finrank_eq_one h1
    have hy : y ∈ (⊥ : Subalgebra (Qv v) (Kv K w₁)) := by rw [hb]; trivial
    exact Algebra.mem_bot.1 hy
  exact Function.invFun_eq (hs _)
end GlobalTheory.CompanionTheory.SplitLift
