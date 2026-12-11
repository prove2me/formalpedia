-- Prove2me | solution 1 for GlobalTheory.T.char_R2_of_exAt_of_singleIndexPlacesTwisted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T20:58:32.773428+00:00
-- url     : https://prove2.me/submissions/e02d431f-84b3-4d97-ac1d-63906454c18d

import Mathlib
import Definitions.hex_55.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPartRealisationWithScalarsCharOfWeak
import Definitions.hex_f0.hex_a9.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SingleIndexPlacesAreTwisted
import Definitions.hex_cd.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPartRealisationWithScalarsCharOfWeakStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_d5.hex_51.Thm_GlobalTheory_BigOn_splitPartRealisationWithScalars_char_of_weak
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.IndefR.FWT
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (L : SizeData₂ D) (hT : GatTies D) (Gi : Formalism.MainNotions.G.Inst D L) (Gl : Formalism.MainNotions.G.LatInst D) (Kc : Formalism.MainNotions.G.Consts) (Y : DivX D) (cX : ExtraC) (ex : Extra D L hT Gi Gl Kc Y cX) (Csz : ℝ) (p : PtAt ex Csz), p.R.toRealDat.ExAt → SingleIndexPlacesAreTwisted p → (R2 p).Char (F2 p) := by
  first | exact @GlobalTheory.BigOn.splitPartRealisationWithScalars_char_of_weak | exact GlobalTheory.BigOn.splitPartRealisationWithScalars_char_of_weak | (intros; apply GlobalTheory.BigOn.splitPartRealisationWithScalars_char_of_weak <;> assumption)
end _root_.GlobalTheory.T
