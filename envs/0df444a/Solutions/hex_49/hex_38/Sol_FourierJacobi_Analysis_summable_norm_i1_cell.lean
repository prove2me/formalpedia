-- Prove2me | solution 1 for FourierJacobi.Analysis.summable_norm_i1_cell
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T11:30:07.7519+00:00
-- url     : https://prove2.me/submissions/afbbf9e4-aa5e-4299-a56a-5a176a4593d0

import Definitions.hex_2c.hex_a4.Def_FourierJacobi_Analysis_I1Partition
import Definitions.hex_49.hex_0c.Def_FourierJacobi_Analysis_CoreParameters
import Definitions.hex_34.hex_e5.Def_FourierJacobi_Analysis_I1Assembly
import Theorems.hex_df.hex_99.Thm_FourierJacobi_Analysis_summable_norm_i1r1_master
import Theorems.hex_c6.hex_4c.Thm_FourierJacobi_Analysis_summable_norm_i1r2_master
import Theorems.hex_ab.hex_56.Thm_FourierJacobi_Analysis_summable_norm_i1r3ae_master
import Theorems.hex_c9.hex_c0.Thm_FourierJacobi_Analysis_summable_norm_i1r3ao_master
import Theorems.hex_22.hex_e4.Thm_FourierJacobi_Analysis_summable_norm_i1r3b_master
import Theorems.hex_51.hex_5e.Thm_FourierJacobi_Analysis_summable_norm_i1r3c_master
import Theorems.hex_96.hex_00.Thm_FourierJacobi_Analysis_summable_norm_i1r4_master
import Theorems.hex_af.hex_b4.Thm_FourierJacobi_Analysis_summable_norm_i1r5_master
import Theorems.hex_7c.hex_07.Thm_FourierJacobi_Analysis_summable_norm_i1r6a_master
import Theorems.hex_ed.hex_32.Thm_FourierJacobi_Analysis_summable_norm_i1r6b_master
import Theorems.hex_e3.hex_09.Thm_FourierJacobi_Analysis_summable_norm_i1r7_master
import Theorems.hex_83.hex_38.Thm_FourierJacobi_Analysis_summable_norm_i1r8ae_master
import Theorems.hex_d0.hex_20.Thm_FourierJacobi_Analysis_summable_norm_i1r8ao_master
import Theorems.hex_78.hex_7b.Thm_FourierJacobi_Analysis_summable_norm_i1r8b_master
import Theorems.hex_8f.hex_e4.Thm_FourierJacobi_Analysis_summable_norm_i1r8c_master
import Theorems.hex_0d.hex_2d.Thm_FourierJacobi_Analysis_summable_norm_i1r9_master
import Theorems.hex_0d.hex_a6.Thm_FourierJacobi_Analysis_summable_norm_i1r10_master

set_option autoImplicit false
noncomputable section
open FourierJacobi FourierJacobi.Analysis
open FourierJacobi.Valuations
open FourierJacobi.Algebra
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
namespace FourierJacobi.Analysis
theorem _root_.solution (q t d U V T : ℂ)
    (ht : t ≠ 0) (hqt : q*t^2=1) (h : GeometricRange t d U V T) (i : Fin 17) :
    Summable (fun p : I1Cell i => ‖masterTerm q t d U V T 1 p.val‖) := by
  fin_cases i
  · exact summable_norm_i1r1_master q t d U V T ht hqt h
  · exact summable_norm_i1r2_master q t d U V T ht hqt h
  · exact summable_norm_i1r3ae_master q t d U V T ht hqt h
  · exact summable_norm_i1r3ao_master q t d U V T ht hqt h
  · exact summable_norm_i1r3b_master q t d U V T ht hqt h
  · exact summable_norm_i1r3c_master q t d U V T ht hqt h
  · exact summable_norm_i1r4_master q t d U V T ht hqt h
  · exact summable_norm_i1r5_master q t d U V T ht hqt h
  · exact summable_norm_i1r6a_master q t d U V T ht hqt h
  · exact summable_norm_i1r6b_master q t d U V T ht hqt h
  · exact summable_norm_i1r7_master q t d U V T ht hqt h
  · exact summable_norm_i1r8ae_master q t d U V T ht hqt h
  · exact summable_norm_i1r8ao_master q t d U V T ht hqt h
  · exact summable_norm_i1r8b_master q t d U V T ht hqt h
  · exact summable_norm_i1r8c_master q t d U V T ht hqt h
  · exact summable_norm_i1r9_master q t d U V T ht hqt h
  · exact summable_norm_i1r10_master q t d U V T ht hqt h
end FourierJacobi.Analysis
