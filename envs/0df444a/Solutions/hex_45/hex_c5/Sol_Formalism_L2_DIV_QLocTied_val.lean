-- Prove2me | solution 1 for Formalism.L2.DIV.QLocTied.val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:21:53.91215+00:00
-- url     : https://prove2.me/submissions/acc598a4-6d04-448e-b107-00a6faa643c4

import Definitions.hex_6b.hex_1b.Def_Formalism_LocalToGlobal_UnitaryNorms_CharDiv
import Definitions.hex_ab.hex_60.Def_Formalism_LocalToGlobal_UnitaryNorms_DefsDatum
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_5b.hex_a4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowD
import Definitions.hex_f6.hex_19.Def_Formalism_LocalToGlobal_Divisibility_QLocTied
import Theorems.hex_78.hex_ea.Thm_Formalism_L2_DIV_QLoc_zVal_one
import Theorems.hex_9d.hex_27.Thm_Formalism_L2_DIV_isDel_delQ
import Theorems.hex_f6.hex_ce.Thm_Formalism_L2_DIV_isNu_nuP
import Theorems.hex_9f.hex_cc.Thm_Formalism_L2_DIV_QLocTied_nu_nuP
import Theorems.hex_16.hex_1e.Thm_Formalism_E_FockPermanent_deg1
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.DIV
open QLoc
variable {D : D7} {C : CharFrame D} {nch : NChoice D}
namespace Formalism.L2.DIV
namespace QLocTied
theorem _root_.solution (hQ : ThmQ) {Tp : TupTied D C nch} {Z : DivX D} {PQ} (h : QLocTied Tp Z PQ) : QLocVal Z := by
  have ht : 1 ≤ D.R.t := D.R.t_odd.pos
  have hm := D.R.two_le_m
  refine ⟨fun μ v j hj => ?_, fun μ v j h1 hj => ?_, fun μ v => ?_⟩
  · exact (hQ D.host.E (PQ μ v) (h.deg1 μ v) (delQ Tp μ (PQ μ v)) (nuP C (PQ μ v))
      (isDel_delQ Tp μ (h.ram μ v)) (fun i => isNu_nuP C (h.off_g μ v) i) D.R.r D.R.t j ht).1 _
      (h.typeDim_eq μ v j hj)
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hz := (hQ D.host.E (PQ μ v) (h.deg1 μ v) (delQ Tp μ (PQ μ v)) (nuP C (PQ μ v))
      (isDel_delQ Tp μ (h.ram μ v)) (fun i => isNu_nuP C (h.off_g μ v) i) D.R.r D.R.t j' ht).2 _
      (h.ZQ_eq μ v j' (by omega))
    rw [hz, h.qv_eq μ v]
    unfold zVal
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Finset.mem_Ico] at hi
    rw [h.nu_nuP μ v i hi.1 (by omega), h.nu_nuP μ v (j' + 1) (by omega) hj]
  · have hz := (hQ D.host.E (PQ μ v) (h.deg1 μ v) (delQ Tp μ (PQ μ v)) (fun _ => nuP C (PQ μ v) 1)
      (isDel_delQ Tp μ (h.ram μ v)) (fun _ => isNu_nuP C (h.off_g μ v) 1) D.R.r D.R.t 0 ht).2 _
      (h.quotientLocalValueFirst_eq μ v 1 le_rfl (by omega))
    rw [hz, zero_add, zVal_one, h.qv_eq μ v]
end QLocTied
end Formalism.L2.DIV
