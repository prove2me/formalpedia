-- Prove2me | solution 1 for Formalism.L2.SG.Pf.TupFinal.repAtTup_of_stab
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:36:51.418871+00:00
-- url     : https://prove2.me/submissions/bba98647-7039-4db3-9970-98c7eb268f23

import Mathlib
import Definitions.hex_32.hex_9d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupOnto
import Definitions.hex_bc.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GlobMoveOf
import Definitions.hex_d6.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MemDdSPow
import Definitions.hex_8f.hex_07.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupFinal
import Theorems.hex_44.hex_52.Thm_Formalism_L2_SG_Pf_FibD_dict_holds
import Theorems.hex_22.hex_64.Thm_Formalism_L2_SG_Pf_TupGlob_globMove_of
import Theorems.hex_0d.hex_a5.Thm_Formalism_L2_SG_Pf_TupOnto_repAtTup_of_glob
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.TupFinal
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG
theorem solution {D : D7} (Zd : TermLoc.LocDat D) (u u' : D.what₂.Word)
    (F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)) (what₂ : Finset (Submodule (NumberField.RingOfIntegers D.host.E) (VS D).V))
    (hS : Pf.TupGlob.StabApprox Zd u u') : Pf.FibPart.RepAtTup Zd.M Zd.δ u u' F0 what₂ := by
  exact Pf.TupOnto.repAtTup_of_glob Zd.M Zd.δ u u' F0 what₂ (Pf.TupGlob.globMove_of u u' hS (Pf.FibD.dict_holds Zd))
