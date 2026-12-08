-- Prove2me | solution 1 for GlobalTheory.ResAniso.mat_nElt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T00:02:43.802486+00:00
-- url     : https://prove2.me/submissions/9aee5787-b23f-4015-8fc0-683e5a6d91e9

import Mathlib
import Definitions.hex_2f.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnisoClauseOfFirstTerm
import Definitions.hex_16.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__AdelicConjTransposeBlockMatrixTwoByTwoFin_a0f6f0cb8c23f92f
import Definitions.hex_75.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictIsotropicQuotientWittTowerPropertie
import Definitions.hex_62.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiniteAnnihilatorOpenSubgroupInBox
import Definitions.hex_e3.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedHermN
import Theorems.hex_0d.hex_84.Thm_GlobalTheory_StdUnn_Model_exists_unip
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal TensorProduct Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW GlobalTheory.RegSch
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ResAniso
variable (D : D7) (n : ℕ)
variable {D n}
namespace GlobalTheory.ResAniso
theorem _root_.solution (b : hermN D n) : StdUnn.mat (nElt b) = StdUnn.blk4 1 b.1 0 1 :=
  ((StdUnn.Model.exists_unip b.1).2 b.2).choose_spec
end GlobalTheory.ResAniso
