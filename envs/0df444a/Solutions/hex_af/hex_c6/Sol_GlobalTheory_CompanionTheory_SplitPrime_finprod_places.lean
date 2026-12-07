-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SplitPrime.finprod_places
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:02:21.844169+00:00
-- url     : https://prove2.me/submissions/64bd650a-faf7-4c45-af8d-ea0f84098c32

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_2d.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsBCBaseChange
import Definitions.hex_92.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnramifiedCharCompUnitsMap
import Definitions.hex_40.hex_38.Def_GroundTheory_GlobalFields_CompletionAtPlace_Degree
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_1d.hex_d4.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Finite
import Definitions.hex_8e.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLFactorSplitPlace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitPrime
variable {K : Type} [Field K] [NumberField K]
open GlobalTheory.CompanionTheory.SphTheta
namespace GlobalTheory.CompanionTheory.SplitPrime
theorem _root_.solution (v : Pl) (w₁ w₂ : PlK K) (h₁ : w₁.asIdeal.LiesOver v.asIdeal)
    (h₂ : w₂.asIdeal.LiesOver v.asIdeal) (hne : w₁ ≠ w₂)
    (hall : ∀ w : PlK K, w.asIdeal.LiesOver v.asIdeal → w = w₁ ∨ w = w₂)
    (f : {w : PlK K // w.asIdeal.LiesOver v.asIdeal} → ℂ) :
    ∏ᶠ w, f w = f ⟨w₁, h₁⟩ * f ⟨w₂, h₂⟩ := by
  classical
  have hab : (⟨w₁, h₁⟩ : {w : PlK K // w.asIdeal.LiesOver v.asIdeal}) ≠ ⟨w₂, h₂⟩ :=
    fun h => hne (congrArg Subtype.val h)
  rw [finprod_eq_prod_of_mulSupport_subset f (s := {⟨w₁, h₁⟩, ⟨w₂, h₂⟩}),
    Finset.prod_pair hab]
  intro x _
  rcases hall x.1 x.2 with h | h
  · exact Finset.mem_coe.2 (Finset.mem_insert.2 (Or.inl (Subtype.ext h)))
  · exact Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_singleton.2 (Subtype.ext h)))
end GlobalTheory.CompanionTheory.SplitPrime
