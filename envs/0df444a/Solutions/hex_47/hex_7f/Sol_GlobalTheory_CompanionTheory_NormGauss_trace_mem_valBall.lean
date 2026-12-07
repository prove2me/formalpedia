-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NormGauss.trace_mem_valBall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:53:16.546169+00:00
-- url     : https://prove2.me/submissions/0a11bd05-acb8-4c90-bbf9-479414e97264

import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_de.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulIntInd
import Theorems.hex_fc.hex_73.Thm_GlobalTheory_CompanionTheory_NormGauss_map_mem_valBall_iff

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormGauss
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [hE : Fact (Module.finrank F E = 2)]
namespace GlobalTheory.CompanionTheory.NormGauss
theorem _root_.solution (h1 : ord (algebraMap F E (unifUnit F : F)) = 1) {n : ℤ} {x : E}
    (hx : x ∈ valBall E n) : Algebra.trace F E x ∈ valBall F n := by
  rw [← map_mem_valBall_iff (E := E) h1, algebraMap_trace_eq_add_conj]
  exact add_mem hx (conj_mem_valBall_iff.2 hx)
end GlobalTheory.CompanionTheory.NormGauss
