-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.StdSphOf.indicator_prod_integers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:25:48.777345+00:00
-- url     : https://prove2.me/submissions/300e019d-2475-4091-92c5-283f78484ac7

import Mathlib
import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_cf.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldSphericalVectorTheta
import Definitions.hex_56.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitOrInertOfUnramified
import Definitions.hex_92.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnramifiedCharCompUnitsMap
import Definitions.hex_bd.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsStdInvAndTrivialAndNontrivial
import Definitions.hex_de.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulIntInd
import Definitions.hex_c3.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentIdealRat
import Definitions.hex_12.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardSphericalNumberField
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
open GroundTheory.Global.AdicLiesOver
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.StdSphOf
namespace GlobalTheory.CompanionTheory.StdSphOf
theorem _root_.solution (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] :
    IsLocallyConstant (Set.indicator {x : F × F | x.1 ∈ 𝒪[F] ∧ x.2 ∈ 𝒪[F]} (1 : F × F → ℂ)) ∧
      HasCompactSupport (Set.indicator {x : F × F | x.1 ∈ 𝒪[F] ∧ x.2 ∈ 𝒪[F]} (1 : F × F → ℂ)) := by
  have hset : ({x : F | x ∈ 𝒪[F]} : Set F) = (valBall F 0 : Set F) := by
    rw [coe_valBall_zero]; rfl
  have hc1 : IsClopen ({x : F | x ∈ 𝒪[F]} : Set F) := by
    rw [hset]; exact ⟨isClosed_valBall 0, isOpen_valBall 0⟩
  have hk1 : IsCompact ({x : F | x ∈ 𝒪[F]} : Set F) := by
    rw [hset]; exact isCompact_valBall 0
  have hS : ({x : F × F | x.1 ∈ 𝒪[F] ∧ x.2 ∈ 𝒪[F]} : Set (F × F)) =
      ({x : F | x ∈ 𝒪[F]} : Set F) ×ˢ ({x : F | x ∈ 𝒪[F]} : Set F) := rfl
  have hclopen : IsClopen ({x : F × F | x.1 ∈ 𝒪[F] ∧ x.2 ∈ 𝒪[F]} : Set (F × F)) := by
    rw [hS]; exact hc1.prod hc1
  have hcomp : IsCompact ({x : F × F | x.1 ∈ 𝒪[F] ∧ x.2 ∈ 𝒪[F]} : Set (F × F)) := by
    rw [hS]; exact hk1.prod hk1
  refine ⟨?_, HasCompactSupport.intro hcomp fun x hx => Set.indicator_of_notMem hx _⟩
  refine (IsLocallyConstant.iff_exists_open _).2 fun x => ?_
  by_cases hx : x ∈ ({x : F × F | x.1 ∈ 𝒪[F] ∧ x.2 ∈ 𝒪[F]} : Set (F × F))
  · exact ⟨_, hclopen.isOpen, hx, fun y hy => by
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hx]; rfl⟩
  · exact ⟨_, hclopen.compl.isOpen, hx, fun y hy => by
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hx]⟩
end GlobalTheory.CompanionTheory.StdSphOf
