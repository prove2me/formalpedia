-- Prove2me | solution 2 for GlobalTheory.FrameTransport.adSwap_inc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:10:00.486503+00:00
-- url     : https://prove2.me/submissions/bc02a8d7-cb60-4309-8514-7cd8012fe4f8

import Mathlib
import Definitions.hex_14.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrConjApply
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_d8.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDetSmulSubOne
import Definitions.hex_3d.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameConjStandardRationalMemUnitaryRational
import Theorems.hex_16.hex_d6.Thm_GlobalTheory_FrameTransport_Cong_adSwap_inc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.TestLat GlobalTheory.SumSize GlobalTheory.RowClaim GlobalTheory.ClassCount
open GlobalTheory.FrameTransport
noncomputable section
open GlobalTheory GlobalTheory.FrameTransport
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem _root_.solution (D : D7) (x : D.host.E) : adSwap D (StandardLatticesGL3.inc D x) = inclEAf D x := by
  first
  | exact (GlobalTheory.FrameTransport.Cong.adSwap_inc x)
  | (intros; exact (GlobalTheory.FrameTransport.Cong.adSwap_inc x))
  | (apply GlobalTheory.FrameTransport.Cong.adSwap_inc <;> first | assumption | infer_instance)
