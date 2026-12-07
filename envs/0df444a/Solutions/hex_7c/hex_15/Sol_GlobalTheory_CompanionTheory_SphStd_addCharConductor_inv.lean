-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SphStd.addCharConductor_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:02:31.907928+00:00
-- url     : https://prove2.me/submissions/c24e5742-c48b-4bf6-8d88-2d12d8c4c87b

import Mathlib
import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_89.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalRankinSelbergBasicFacts
import Definitions.hex_45.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AddCharConductorInv
import Theorems.hex_52.hex_7c.Thm_GlobalTheory_CompanionTheory_SphStd_isTrivialOn_inv_iff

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphStd
namespace GlobalTheory.CompanionTheory.SphStd
theorem _root_.solution {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : AddChar F Circle) :
    addCharConductor ψ⁻¹ = addCharConductor ψ := by
  unfold addCharConductor
  congr 1
  ext n
  exact isTrivialOn_inv_iff ψ n
end GlobalTheory.CompanionTheory.SphStd
