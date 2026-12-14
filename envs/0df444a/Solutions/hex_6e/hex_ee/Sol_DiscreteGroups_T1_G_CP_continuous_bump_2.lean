-- Prove2me | solution 2 for DiscreteGroups.T1.G.CP.continuous_bump
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:28:39.856982+00:00
-- url     : https://prove2.me/submissions/baa5ecf3-e7eb-48ff-a575-0d2242cfeb06

import Mathlib
import Definitions.hex_63.hex_49.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_CuspPairB
import Definitions.hex_71.hex_82.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiClosT
import Definitions.hex_39.hex_fd.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_IntegrableOfBd
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFiniteMeasureQuotMeasure
import Definitions.hex_b7.hex_a2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_CuspRapidDecayGL_CuspRapidDecaySiegelGL
import Definitions.hex_97.hex_e7.Def_Development_WeilBound_RepresentationTheoryGL_ConstantTermFiniteness_LieInvariants_InvariantOfLieOneLEqZero
import Definitions.hex_f0.hex_f7.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_CuspPairD
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.all false
noncomputable section
open NumberField Matrix MeasureTheory Set
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CuspRep.CuspidalL2GL PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.Desc
open scoped ENNReal Pointwise
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G DiscreteGroups.T1.G.CP
attribute [local instance] borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem solution (R : ℝ) : Continuous (bump R) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold bump; first | fun_prop | continuity | measurability | simp_all | aesop)
