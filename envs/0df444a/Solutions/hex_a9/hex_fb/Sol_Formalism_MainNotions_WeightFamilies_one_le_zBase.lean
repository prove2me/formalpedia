-- Prove2me | solution 1 for Formalism.MainNotions.WeightFamilies.one_le_zBase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T06:54:35.162587+00:00
-- url     : https://prove2.me/submissions/26514192-8afc-4a87-b0b3-946eb1582910

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_91.hex_1c.Def_Formalism_GelfandTransference_EnergyIdentity
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WeightFamilies
open Formalism.BasicNotions NumberField IsDedekindDomain
open scoped ComplexOrder
attribute [instance] Prov.fKO Prov.nfKO Prov.acgC Prov.modC Prov.fdC Prov.modOC Prov.towC
  Prov.acgF Prov.modF
namespace Formalism.MainNotions.WeightFamilies
theorem _root_.solution {D : D7} (L : SizeData₂ D) : 1 ≤ zBase L := by
  unfold zBase
  have hL : 1 ≤ L.sc.L := by
    unfold Formalism.BasicNotions.Scale.L
    exact le_of_lt (Real.one_lt_rpow L.sc.one_lt_alt L.sc.eps_pos)
  have hf : (1 : ℝ) ≤ (D.R.f : ℝ) := by
    have h : 1 ≤ D.R.f := by
      unfold Formalism.BasicNotions.Ranks.f Formalism.BasicNotions.Ranks.n
      have := D.R.m_le_f
      have := D.R.two_le_m
      omega
    exact_mod_cast h
  have hr : (1 : ℝ) ≤ (D.R.r : ℝ) := by
    have h : 1 ≤ D.R.r := by
      unfold Formalism.BasicNotions.Ranks.r
      have := D.R.two_le_m
      omega
    exact_mod_cast h
  calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
    _ ≤ (D.R.f : ℝ) * (D.R.r : ℝ) * L.sc.L := by gcongr
end Formalism.MainNotions.WeightFamilies
