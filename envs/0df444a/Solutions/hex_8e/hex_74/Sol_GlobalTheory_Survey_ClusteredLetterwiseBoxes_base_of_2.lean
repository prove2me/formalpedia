-- Prove2me | solution 2 for GlobalTheory.Survey.ClusteredLetterwiseBoxes.base_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T22:25:17.354257+00:00
-- url     : https://prove2.me/submissions/b5556b67-f2d9-4ad1-be47-4371aec2e7e7

import Mathlib
import Definitions.hex_69.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThickLetterWordLatticeSurjectionHypotheses
import Definitions.hex_4c.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_ExtendedRepresentation
import Definitions.hex_fd.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousTwistedDualRhoO
import Definitions.hex_18.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThickLetterWordHypothesesOfCommonConditions
import Definitions.hex_67.hex_72.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AlternatingWordHypothesesEveryLatticeSurjection
import Definitions.hex_27.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CommutingEndomorphismCondition
import Definitions.hex_4a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrobGIsArithFrobAndSign
import Definitions.hex_84.hex_ee.Def_Development_AbelianVarietyTheory_Counterexamples_HeckeCharacterExamples_ClusteredLetterwiseBoxes
import Theorems.hex_86.hex_5e.Thm_GlobalTheory_Survey_ClusteredLetterwiseBoxes_win_eq
import Theorems.hex_09.hex_6d.Thm_GlobalTheory_Survey_ClusteredLetterwiseBoxes_hB_le
import Theorems.hex_61.hex_b8.Thm_GlobalTheory_Survey_ClusteredLetterwiseBoxes_recS_isTwistedDual_of_isTwistedDual
import Theorems.hex_46.hex_4c.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_CoefExt_split
import Theorems.hex_af.hex_c8.Thm_GlobalTheory_HTW_RecS_Model_coefExt_dvr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.ClusteredLetterwiseBoxes
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.FrobeniusOrbits Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.HTW
  GlobalTheory.HTW.Rec
variable {D : D7} (L : SizeData₂ D) (HW : HWOf D.loc) (i : D.nd.Loc)
  (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
namespace GlobalTheory.Survey.ClusteredLetterwiseBoxes
theorem _root_.solution {w : HeightOneSpectrum (𝓞 D.host.E)} {hw : w ∈ placesOver D.host.E (D.nd.l i)}
    {Cx : TruncatedSeriesCountingIdentities.CoefExt D i w hw} {hG : Good (D.nbr i w hw).Kw 1 Cx.LL} {Wd : NWord (RecS.nLet i w hw)}
    (h : RecS.WordBase L HW i r ρ π w hw Cx hG Wd) : Formalism.MainNotions.N.WordBase L HW i r ρ π w hw Cx hG (toDat Wd) where
  unram := h.unram
  deg := h.deg
  split := h.split
  dvr := RecS.Model.coefExt_dvr i w hw Cx
  t1 T hT := ⟨(h.t1 T hT).1, fun a => by rw [win_eq]; exact (h.t1 T hT).2.1 a, (h.t1 T hT).2.2⟩
  t2 T hT := h.t2 T (recS_isTwistedDual_of_isTwistedDual i ρ π hT)
  thick_or := h.num.thick_or
  h_le := h.num.h_le.trans (hB_le L)
  w_le := h.num.w_le
  S_le := h.num.S_le
  η_le := h.num.η_le
  m_eq := h.num.m_eq
end GlobalTheory.Survey.ClusteredLetterwiseBoxes
