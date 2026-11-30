-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelDataX.xiR_le_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:52:54.411779+00:00
-- url     : https://prove2.me/submissions/088c8d46-4d8f-43f4-87ee-449e6402e502

import Definitions.hex_bf.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupGenTies
import Definitions.hex_d9.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_SumSingleEmbeddingExtendLe
import Definitions.hex_e2.hex_8b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_TorusFrame
import Definitions.hex_73.hex_93.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_TransvectionPeriodicity
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_e4.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelDataX
import Theorems.hex_10.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelDataX_xiR_facts
import Theorems.hex_f8.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfTies1_dimPos_fr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelDataX
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelDataX
theorem _root_.solution (D : D7) : xiR D ≤ 1 / 2 := by
  obtain ⟨hxi, hN1, hd1⟩ := xiR_facts D
  have ht : 1 ≤ D.R.t := D.R.t_odd.pos
  have hr : 1 ≤ D.R.r := (PfTies1.dimPos_fr D).2
  have h4 : 4 ≤ 4 * D.R.t * D.R.r := by nlinarith
  have hd : 4 ≤ D.host.d := by have := D.host.qd_big.2; omega
  have hsd : 2 ≤ Real.sqrt D.host.d := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hd)
  rw [hxi]
  have hpos : 0 < (Ideal.absNorm D.host.ccK : ℝ) * Real.sqrt D.host.d := by positivity
  rw [div_le_div_iff₀ hpos (by norm_num)]
  nlinarith
end ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelDataX
