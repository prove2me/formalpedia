-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.entOK_QQr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:53:53.361382+00:00
-- url     : https://prove2.me/submissions/9526c0a3-a57f-41ec-a48e-a78ccb23389f

import Definitions.hex_be.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreCut
import Definitions.hex_d1.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCModelLocal
import Theorems.hex_92.hex_62.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_entOK_add
import Theorems.hex_8a.hex_e6.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_entOK_mul
import Theorems.hex_e6.hex_da.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_entOK_sum
import Theorems.hex_47.hex_14.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_entOK_algebraMap
import Theorems.hex_10.hex_f7.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_entOK_fnP
import Theorems.hex_f8.hex_97.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_entOK_kap
import Theorems.hex_6e.hex_36.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_entOK_SS
import Theorems.hex_de.hex_55.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_entOK_star_SS
import Theorems.hex_69.hex_e8.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_entOK_nab
import Theorems.hex_a1.hex_7f.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_entOK_nabs
import Theorems.hex_c9.hex_1c.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_entOK_neg
import Theorems.hex_08.hex_23.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_entOK_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Filter Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
theorem _root_.solution (Y : ℂ) (a b : Fin 2) : EntOK P (MA.QQr P (MA.DQ P) Y a b) := by
  have hz : EntOK P (MA.zA P (MA.DQ P)) := entOK_fnP P _ _
  have hzb : EntOK P (MA.zbA P (MA.DQ P)) := entOK_fnP P _ _
  have hgg : EntOK P (MA.ggA P (MA.DQ P)) := entOK_fnP P _ _
  have hggi : EntOK P (MA.ggiA P (MA.DQ P)) := entOK_fnP P _ _
  have hx : EntOK P (MA.xA P (MA.DQ P) Y) := entOK_kap P _
  have hl0 : EntOK P (MA.l0A P (MA.DQ P) Y) :=
    entOK_sub P (entOK_neg P (entOK_nab P)) (entOK_mul P (entOK_algebraMap P _) (entOK_mul P hzb hggi))
  have hm0 : EntOK P (MA.m0A P (MA.DQ P) Y) :=
    entOK_sub P (entOK_neg P (entOK_nabs P)) (entOK_mul P (entOK_algebraMap P _) (entOK_mul P hz hggi))
  have hS21 : EntOK P (MA.weightedSumBis P (MA.DQ P) Y) :=
    entOK_sum P _ _ fun l _ => entOK_mul P (entOK_SS P l) (entOK_kap P _)
  have hS12 : EntOK P (MA.S12 P (MA.DQ P) Y) :=
    entOK_sum P _ _ fun l _ => entOK_mul P (entOK_kap P _) (entOK_star_SS P l)
  have hS4 : EntOK P (MA.S4 P (MA.DQ P) Y) :=
    entOK_sum P _ _ fun l _ => entOK_sum P _ _ fun j _ =>
      entOK_mul P (entOK_mul P (entOK_star_SS P l) (entOK_SS P j)) (entOK_kap P _)
  fin_cases a <;> fin_cases b
  · show EntOK P (MA.t11 P (MA.DQ P) Y)
    unfold MA.t11
    exact entOK_add P (entOK_add P (entOK_add P (entOK_add P (entOK_mul P hggi (entOK_kap P _))
      (entOK_mul P (entOK_mul P (entOK_mul P hgg hx) hm0) hl0))
      (entOK_mul P (entOK_mul P (entOK_mul P hgg hm0) hggi) hS21)) (entOK_mul P hS12 hl0)) (entOK_mul P hggi hS4)
  · show EntOK P (MA.t12 P (MA.DQ P) Y)
    unfold MA.t12
    exact entOK_add P (entOK_mul P (entOK_mul P hgg hx) hm0) hS12
  · show EntOK P (MA.t21 P (MA.DQ P) Y)
    unfold MA.t21
    exact entOK_add P (entOK_mul P (entOK_mul P hgg hx) hl0) hS21
  · show EntOK P (MA.t22 P (MA.DQ P) Y)
    unfold MA.t22
    exact entOK_mul P hgg hx
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
