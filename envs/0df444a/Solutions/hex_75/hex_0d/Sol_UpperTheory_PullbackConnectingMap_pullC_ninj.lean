-- Prove2me | solution 1 for UpperTheory.PullbackConnectingMap.pullC_ninj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T03:05:56.241845+00:00
-- url     : https://prove2.me/submissions/2c32ec99-7c1d-4173-a1af-34b3f303db2a

import Mathlib
import Definitions.hex_05.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GermCompatId
import Definitions.hex_cd.hex_df.Def_Development_AutomorphicArithmetic_GenericGermInjectivity_CoverGeneric
import Definitions.hex_03.hex_ee.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_FunctionFieldOfFiniteEtaleCover
import Definitions.hex_e2.hex_ab.Def_Development_AutomorphicArithmetic_Foundations_PullbackRestriction_AppRes
import Definitions.hex_17.hex_74.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FlatHermRootLineDegree
import Definitions.hex_f7.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GenericGermDifferentialFormPullbackDominantStatement
import Definitions.hex_76.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RiemannFormHermitianLattice
import Definitions.hex_dd.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CechHomologyEquivFamStatement
import Definitions.hex_4d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GenericGermDifferentialFormRestrictAffineOpenStatement
import Definitions.hex_7f.hex_6b.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_ExistsComparisonFamilyNatural
import Theorems.hex_70.hex_fd.Thm_UpperTheory_PullbackConnectingMap_pullC_apply
import Theorems.hex_07.hex_f4.Thm_GlobalTheory_PD_PullMap_pullC_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.HodgeCoh GlobalTheory.CechDR GlobalTheory.PD KaehlerDifferential GlobalTheory.W1 GlobalTheory.W1.Lef
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.PullbackConnectingMap
variable {k : Type} [Field k] {ι κ : Type} [LinearOrder ι] [LinearOrder κ] {E E' : Type}
  [AddCommGroup E] [Module k E] [AddCommGroup E'] [Module k E']
namespace UpperTheory.PullbackConnectingMap
theorem _root_.solution (τ : κ → ι) (φ : E →ₗ[k] E') (c : Finset ι → E) {s : Finset κ}
    (h : ¬ Set.InjOn τ s) : pullC τ φ c s = 0 := by
  rw [pullC_apply, if_neg h]
end UpperTheory.PullbackConnectingMap
