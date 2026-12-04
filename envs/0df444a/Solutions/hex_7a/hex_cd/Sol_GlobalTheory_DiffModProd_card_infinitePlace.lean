-- Prove2me | solution 1 for GlobalTheory.DiffModProd.card_infinitePlace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:43:15.682869+00:00
-- url     : https://prove2.me/submissions/1ba16e12-89c6-4cdc-8abf-802980479176

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_43.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanDifferentEqLocalGeneratorStatement
import Definitions.hex_a8.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelIndexMulMeasure
import Definitions.hex_8e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AbsNormEqFinprod
import Definitions.hex_e7.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GFrames
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_6e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SubMemDifferentIdeal
import Definitions.hex_48.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FinprodModKLocalGen
import Theorems.hex_6a.hex_11.Thm_GlobalTheory_RealPlaces_existsUnique_place


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc
open ValuativeRel Formalism.MainNotions.S.Loc IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DiffModProd
namespace GlobalTheory.DiffModProd
theorem _root_.solution (D : D7) : Fintype.card (InfinitePlace D.host.E) = D.R.f := by
  rw [← D.what₂.card_Tau]
  exact (Fintype.card_of_bijective
    ((Function.bijective_iff_existsUnique _).2 (GlobalTheory.RealPlaces.existsUnique_place D))).symm
end GlobalTheory.DiffModProd
