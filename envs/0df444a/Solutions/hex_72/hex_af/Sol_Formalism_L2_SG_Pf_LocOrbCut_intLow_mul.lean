-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocOrbCut.intLow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:36:15.848846+00:00
-- url     : https://prove2.me/submissions/a9cf5790-c806-4073-82bc-39d88a1a41ce

import Definitions.hex_a5.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumPf
import Definitions.hex_64.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbCut
import Theorems.hex_38.hex_53.Thm_Formalism_L2_SG_Pf_LocOrbCut_int_mul
import Theorems.hex_f4.hex_7c.Thm_Formalism_L2_SG_Pf_LocOrbCut_lowUni_of
import Theorems.hex_43.hex_df.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_int_mul
import Theorems.hex_4f.hex_93.Thm_Formalism_FourierDecayAlt_P_TwoBlockPoint_int_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocOrbCut
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut MeasureTheory
open Formalism.L2.SG.LsDatumB Formalism.L2.SG.Pf.LocOrbSumPf
open Classical ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
namespace Formalism.L2.SG.Pf.LocOrbCut
theorem _root_.solution (M : Loc.Model F E) {n : ℕ} {l l' : Matrix (Fin n) (Fin n) E} (h : Formalism.MainNotions.S.TieN.IntLow M l)
    (h' : Formalism.MainNotions.S.TieN.IntLow M l') : Formalism.MainNotions.S.TieN.IntLow M (l * l') := by
  have u := Formalism.DoubleCosetMeasures.isLowUni_mul E (lowUni_of M h) (lowUni_of M h')
  exact ⟨u.2, fun a b hab => u.1 hab, int_mul M.R h.2.2 h'.2.2⟩
end Formalism.L2.SG.Pf.LocOrbCut
