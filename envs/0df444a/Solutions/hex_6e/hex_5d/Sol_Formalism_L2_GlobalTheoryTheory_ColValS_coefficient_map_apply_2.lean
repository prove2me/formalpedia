-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.ColValS.coefficient_map_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:58:04.323563+00:00
-- url     : https://prove2.me/submissions/954bf474-8d54-4b56-a235-2c54b7a1ebc3

import Mathlib
import Definitions.hex_95.hex_5c.Def_Formalism_LocalToGlobal_GlobalTheory_ColValOfTiedSOfRest
import Definitions.hex_ff.hex_28.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_RankConditionsOfLayerTwo
import Definitions.hex_73.hex_9a.Def_Formalism_LocalToGlobal_Columns_TiedValRat
import Definitions.hex_51.hex_38.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColStd
import Definitions.hex_c4.hex_13.Def_Formalism_LocalToGlobal_GlobalTheory_CoefficientMapSurjective
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_8d.hex_6c.Thm_Formalism_MainNotions_UnusedSlot33_PolarisationData_pol
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word} (T : Forms0 D u)
theorem solution (x : ((D.fm u).lat 0).V) (c : (D.mem u).C.cls 0) : co0 T x c = pol T x c := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold co0; try unfold pol; first | rfl | simp_all | ring | omega | grind | aesop)
