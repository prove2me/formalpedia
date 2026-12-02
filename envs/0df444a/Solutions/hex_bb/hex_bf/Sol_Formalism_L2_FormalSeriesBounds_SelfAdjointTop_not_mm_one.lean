-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.SelfAdjointTop.not_mm_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:06:05.605044+00:00
-- url     : https://prove2.me/submissions/9a5e3dbb-b32c-44d3-9ab5-81d9b14b1387

import Definitions.hex_6a.hex_60.Def_Formalism_LocalToGlobal_CharacterGerms_UncurryLinearCombination
import Definitions.hex_c2.hex_56.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroFirstThenZero
import Definitions.hex_b5.hex_ae.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroDoubleMultiplicationPair
import Definitions.hex_67.hex_5a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAddCvSelf
import Definitions.hex_32.hex_e9.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelfCuts
import Definitions.hex_3c.hex_6d.Def_Formalism_LocalToGlobal_CharacterGerms_RankMaximalSelfCore
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism.L2.FormalSeriesBounds.SelfAdjointTop
open MaximalIdealCongruence
variable {C : Type} [Field C]
namespace Formalism.L2.FormalSeriesBounds.SelfAdjointTop
theorem _root_.solution {V : VF C} : ¬ V.MM (1 : C) := by
  intro h
  have h1 : (0 : WithTop ℝ) < V.v 1 := h
  rw [AddValuation.map_one] at h1
  exact lt_irrefl _ h1
end Formalism.L2.FormalSeriesBounds.SelfAdjointTop
