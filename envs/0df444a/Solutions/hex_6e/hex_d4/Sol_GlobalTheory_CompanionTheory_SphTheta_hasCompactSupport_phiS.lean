-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SphTheta.hasCompactSupport_phiS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:26:28.71048+00:00
-- url     : https://prove2.me/submissions/00dcf063-7467-480a-947b-e844bcda0283

import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_63.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalSplitOfPointwise
import Theorems.hex_ac.hex_43.Thm_GlobalTheory_CompanionTheory_SphTheta_intInd_of_notMem
import Theorems.hex_47.hex_df.Thm_GroundTheory_LocalField_coe_valBall_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphTheta
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.SphTheta
theorem _root_.solution : HasCompactSupport (phiS : F × F → ℂ) := by
  have hC : IsCompact (𝒪[F] : Set F) := by
    rw [← coe_valBall_zero]; exact isCompact_valBall 0
  refine HasCompactSupport.intro (hC.prod hC) fun p hp => ?_
  unfold phiS
  by_cases h1 : p.1 ∈ 𝒪[F]
  · have h2 : p.2 ∉ 𝒪[F] := fun h2 => hp ⟨h1, h2⟩
    rw [intInd_of_notMem h2, mul_zero]
  · rw [intInd_of_notMem h1, zero_mul]
end GlobalTheory.CompanionTheory.SphTheta
