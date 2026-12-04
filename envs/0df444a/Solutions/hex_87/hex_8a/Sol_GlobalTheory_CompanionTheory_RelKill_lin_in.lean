-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RelKill.lin_in
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:21:29.802102+00:00
-- url     : https://prove2.me/submissions/b6d77e5b-d5e7-4bdb-b847-93f7b7289cef

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_30.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormConsMul
import Theorems.hex_c8.hex_99.Thm_CrystallineSemistableComparison_B_ClD_hi
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT CrystallineSemistableComparison.Onto
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RelKill
variable {K : Type} [CommRing K]
namespace GlobalTheory.CompanionTheory.RelKill
theorem _root_.solution {Hr X O : Type*} [AddCommGroup Hr] [Module K Hr] [AddCommGroup X] [Module K X] [AddCommGroup O] [Module K O]
    (i : Hr →ₗ[K] X) (e : O →ₗ[K] X) (N : Submodule K O) (hi : Function.Injective i)
    (hr : ∀ ω, e ω ∈ LinearMap.range i ↔ ω ∈ N) : ∃ g : N →ₗ[K] Hr, ∀ ω, i (g ω) = e ω := by
  let E := LinearEquiv.ofInjective i hi
  refine ⟨(E.symm : LinearMap.range i →ₗ[K] Hr).comp ((e.domRestrict N).codRestrict _ fun ω => (hr ω).2 ω.2), fun ω => ?_⟩
  have := E.apply_symm_apply ((e.domRestrict N).codRestrict _ (fun ω => (hr ω).2 ω.2) ω)
  exact congrArg Subtype.val this
end GlobalTheory.CompanionTheory.RelKill
