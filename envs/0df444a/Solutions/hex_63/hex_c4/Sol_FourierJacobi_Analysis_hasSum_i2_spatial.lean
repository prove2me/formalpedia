-- Prove2me | solution 1 for FourierJacobi.Analysis.hasSum_i2_spatial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T11:37:35.595217+00:00
-- url     : https://prove2.me/submissions/e0697a84-7c13-4aaa-a813-cafa7387c593

import Definitions.hex_f8.hex_01.Def_FourierJacobi_Analysis_I2Complete
import Definitions.hex_e4.hex_cf.Def_FourierJacobi_Analysis_I2Predicates
import Definitions.hex_49.hex_0c.Def_FourierJacobi_Analysis_CoreParameters
import Definitions.hex_bf.hex_4d.Def_FourierJacobi_Analysis_I2Assembly
import Theorems.hex_65.hex_c5.Thm_FourierJacobi_Analysis_hasSum_i2_case10_regionTerm
import Theorems.hex_ea.hex_27.Thm_FourierJacobi_Analysis_hasSum_i2_case1a_regionTerm
import Theorems.hex_3e.hex_d1.Thm_FourierJacobi_Analysis_hasSum_i2_case1b_regionTerm
import Theorems.hex_83.hex_77.Thm_FourierJacobi_Analysis_hasSum_i2_case2_regionTerm
import Theorems.hex_81.hex_79.Thm_FourierJacobi_Analysis_hasSum_i2_case3a_regionTerm
import Theorems.hex_40.hex_de.Thm_FourierJacobi_Analysis_hasSum_i2_case3b_regionTerm
import Theorems.hex_a0.hex_ed.Thm_FourierJacobi_Analysis_hasSum_i2_case3c_regionTerm
import Theorems.hex_33.hex_8a.Thm_FourierJacobi_Analysis_hasSum_i2_case3d_regionTerm
import Theorems.hex_fc.hex_2e.Thm_FourierJacobi_Analysis_hasSum_i2_case4_regionTerm
import Theorems.hex_be.hex_fc.Thm_FourierJacobi_Analysis_hasSum_i2_case5_regionTerm
import Theorems.hex_30.hex_67.Thm_FourierJacobi_Analysis_hasSum_i2_case6a_regionTerm
import Theorems.hex_9d.hex_14.Thm_FourierJacobi_Analysis_hasSum_i2_case6aa_regionTerm
import Theorems.hex_d7.hex_6d.Thm_FourierJacobi_Analysis_hasSum_i2_case6aaa_regionTerm
import Theorems.hex_5a.hex_7a.Thm_FourierJacobi_Analysis_hasSum_i2_case6b_regionTerm
import Theorems.hex_fb.hex_4f.Thm_FourierJacobi_Analysis_hasSum_i2_case6bb_regionTerm
import Theorems.hex_75.hex_6b.Thm_FourierJacobi_Analysis_hasSum_i2_case6bbb_regionTerm
import Theorems.hex_cd.hex_15.Thm_FourierJacobi_Analysis_hasSum_i2_case6c_regionTerm
import Theorems.hex_96.hex_dd.Thm_FourierJacobi_Analysis_hasSum_i2_case6cc_regionTerm
import Theorems.hex_ae.hex_0c.Thm_FourierJacobi_Analysis_hasSum_i2_case6ccc_regionTerm
import Theorems.hex_a8.hex_00.Thm_FourierJacobi_Analysis_hasSum_i2_case7_regionTerm
import Theorems.hex_27.hex_13.Thm_FourierJacobi_Analysis_hasSum_i2_case8a_regionTerm
import Theorems.hex_d4.hex_aa.Thm_FourierJacobi_Analysis_hasSum_i2_case8b_regionTerm
import Theorems.hex_16.hex_51.Thm_FourierJacobi_Analysis_hasSum_i2_case8c_regionTerm
import Theorems.hex_85.hex_70.Thm_FourierJacobi_Analysis_hasSum_i2_case8d_regionTerm
import Theorems.hex_f8.hex_9f.Thm_FourierJacobi_Analysis_hasSum_i2_case9_regionTerm


set_option autoImplicit false
noncomputable section
open FourierJacobi FourierJacobi.Analysis
open FourierJacobi.Valuations
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
namespace FourierJacobi.Analysis
theorem _root_.solution (q t d U V T : ℂ) (ν : Fin 25)
    (hq : q * t ^ 2 = 1) (hd : d ≠ 0) (h : GeometricRange t d U V T) :
    HasSum (fun p : I2SpatialRow ν => i2SpatialTerm q t d U V T ν p.val)
      (i2RegionTerm ν t d (T * U) (T * V)) := by
  fin_cases ν
  · exact hasSum_i2_case1a_regionTerm q t d U V T hq hd h.t2 h.p
  · exact hasSum_i2_case1b_regionTerm q t d U V T hq hd h.t2
  · exact hasSum_i2_case2_regionTerm q t d U V T hq hd h.t2 h.p h.g
  · exact hasSum_i2_case3a_regionTerm q t d U V T hq hd h.t2 h.p h.e
  · exact hasSum_i2_case3b_regionTerm q t d U V T hq hd h.t2 h.p h.e
  · exact hasSum_i2_case3c_regionTerm q t d U V T hq hd h.t2 h.p h.e
  · exact hasSum_i2_case3d_regionTerm q t d U V T hq hd h.t2 h.p h.e
  · exact hasSum_i2_case4_regionTerm q t d U V T hq hd h.t2 h.p h.e h.f
  · exact hasSum_i2_case5_regionTerm q t d U V T hq hd h.t2 h.p h.f h.g
  · exact hasSum_i2_case6a_regionTerm q t d U V T hq hd h.t2
  · exact hasSum_i2_case6aa_regionTerm q t d U V T hq hd h.t2
  · exact hasSum_i2_case6aaa_regionTerm q t d U V T hq hd h.t2 h.g
  · exact hasSum_i2_case6b_regionTerm q t d U V T hq hd h.t2
  · exact hasSum_i2_case6bb_regionTerm q t d U V T hq hd h.t2
  · exact hasSum_i2_case6bbb_regionTerm q t d U V T hq hd h.t2 h.g
  · exact hasSum_i2_case6c_regionTerm q t d U V T hq hd h.t2 h.n
  · exact hasSum_i2_case6cc_regionTerm q t d U V T hq hd h.t2 h.n
  · exact hasSum_i2_case6ccc_regionTerm q t d U V T hq hd h.t2 h.n h.g
  · exact hasSum_i2_case7_regionTerm q t d U V T hq hd h.t2 h.n h.g
  · exact hasSum_i2_case8a_regionTerm q t d U V T hq hd h.t2 h.n h.e
  · exact hasSum_i2_case8b_regionTerm q t d U V T hq hd h.t2 h.n h.e
  · exact hasSum_i2_case8c_regionTerm q t d U V T hq hd h.t2 h.n h.e
  · exact hasSum_i2_case8d_regionTerm q t d U V T hq hd h.t2 h.n h.e
  · exact hasSum_i2_case9_regionTerm q t d U V T hq hd h.t2 h.n h.e h.f
  · exact hasSum_i2_case10_regionTerm q t d U V T hq hd h.t2 h.n h.f h.g
end FourierJacobi.Analysis
