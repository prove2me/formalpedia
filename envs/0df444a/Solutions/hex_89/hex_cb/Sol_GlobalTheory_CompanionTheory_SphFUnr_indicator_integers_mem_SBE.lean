-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SphFUnr.indicator_integers_mem_SBE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:58:05.372891+00:00
-- url     : https://prove2.me/submissions/eaae11d3-04e2-42f8-8c7f-9f75aa00984e

import Mathlib
import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_77.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilModulusHypothesis
import Definitions.hex_39.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldInducedMaxCompactVector
import Definitions.hex_cf.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldSphericalVectorTheta
import Theorems.hex_47.hex_df.Thm_GroundTheory_LocalField_coe_valBall_zero
import Theorems.hex_73.hex_dd.Thm_GroundTheory_LocalField_isClosed_valBall
import Theorems.hex_01.hex_30.Thm_GroundTheory_LocalField_isOpen_valBall


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th ComplexConjugate
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphFUnr
namespace GlobalTheory.CompanionTheory.SphFUnr
theorem _root_.solution (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] :
    IsLocallyConstant (Set.indicator {x : E | x ∈ 𝒪[E]} (1 : E → ℂ)) ∧
      HasCompactSupport (Set.indicator {x : E | x ∈ 𝒪[E]} (1 : E → ℂ)) := by
  have hset : ({x : E | x ∈ 𝒪[E]} : Set E) = (valBall E 0 : Set E) := by
    rw [coe_valBall_zero]; rfl
  have hclopen : IsClopen ({x : E | x ∈ 𝒪[E]} : Set E) := by
    rw [hset]; exact ⟨isClosed_valBall 0, isOpen_valBall 0⟩
  have hcomp : IsCompact ({x : E | x ∈ 𝒪[E]} : Set E) := by
    rw [hset]; exact isCompact_valBall 0
  refine ⟨?_, HasCompactSupport.intro hcomp fun x hx => Set.indicator_of_notMem hx _⟩
  refine (IsLocallyConstant.iff_exists_open _).2 fun x => ?_
  by_cases hx : x ∈ ({x : E | x ∈ 𝒪[E]} : Set E)
  · exact ⟨_, hclopen.isOpen, hx, fun y hy => by
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hx]; rfl⟩
  · exact ⟨_, hclopen.compl.isOpen, hx, fun y hy => by
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hx]⟩
end GlobalTheory.CompanionTheory.SphFUnr
