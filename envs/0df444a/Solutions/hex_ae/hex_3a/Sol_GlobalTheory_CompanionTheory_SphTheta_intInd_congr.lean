-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SphTheta.intInd_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:02:19.93656+00:00
-- url     : https://prove2.me/submissions/04b19b1f-9f5f-4b29-a0ba-50fdb332fa5c

import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_63.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalSplitOfPointwise
import Theorems.hex_38.hex_34.Thm_GlobalTheory_CompanionTheory_SphTheta_intInd_of_mem
import Theorems.hex_ac.hex_43.Thm_GlobalTheory_CompanionTheory_SphTheta_intInd_of_notMem
import Theorems.hex_25.hex_2d.Thm_GroundTheory_LocalField_modulus_le_one_iff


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
theorem _root_.solution {x y : F} (h : modulus x = modulus y) : intInd x = intInd y := by
  have hiff : x ∈ 𝒪[F] ↔ y ∈ 𝒪[F] := by
    rw [← modulus_le_one_iff, ← modulus_le_one_iff, h]
  by_cases hx : x ∈ 𝒪[F]
  · rw [intInd_of_mem hx, intInd_of_mem (hiff.1 hx)]
  · rw [intInd_of_notMem hx, intInd_of_notMem (fun hy => hx (hiff.2 hy))]
end GlobalTheory.CompanionTheory.SphTheta
