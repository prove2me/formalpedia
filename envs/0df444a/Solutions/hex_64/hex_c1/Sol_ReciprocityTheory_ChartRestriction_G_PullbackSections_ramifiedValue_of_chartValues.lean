-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.ramifiedValue_of_chartValues
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:59:11.939906+00:00
-- url     : https://prove2.me/submissions/9cdac429-1f07-428e-b704-9cb5b3003348

import Definitions.hex_38.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ChartValueBoundRamified
import Definitions.hex_83.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_PlaceBoundOwnPrimeOf
import Definitions.hex_62.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_IntegralValueOfChartValues
import Theorems.hex_e9.hex_cd.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_M_not_mem_of_ram
import Theorems.hex_af.hex_24.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_differentExponent_nonneg
import Theorems.hex_12.hex_8b.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_DF_wtA_le
import Theorems.hex_e6.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_Pf_vLa_nat_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution (hVC : HarmonicValueAtIntegralPoint) (hCR : ChartValueBoundRamified) : ChartValueRamified := by
  intro D T h j hj _ nab hnab w x P hP f hf Tc io yI e la ho hy p hp hpl _C
  have hM := M_not_mem_of_ram D T h la p hp hpl
  obtain ⟨T', io', e', yI', ho', hy', C, P', g, hP', hg, hval⟩ :=
    hVC D T h j hj nab hnab w x P hP f hf Tc io yI e la ho hy hM
  rw [hval]
  refine le_trans ?_ (hCR D T h j hj hnab.1 T' io' yI' e' la ho' hy' p hp hpl C (T.Q.l.M ^ 2) (wtA w) w.n P' hP' g hg)
  apply EReal.coe_le_coe_iff.2
  have hv : (0 : ℝ) ≤ ((vLa la (p : T.Q.c.F) : ℤ) : ℝ) := by exact_mod_cast Pf.vLa_nat_nonneg la p
  have hvd : 0 ≤ vdP D p := differentExponent_nonneg D p
  have hdf : (Formalism.L2.Pj.DF (T.Q.Dw j) (wtA w) : ℝ) ≤ (Formalism.MainNotions.WeightAlgebra.DF w : ℝ) := by
    exact_mod_cast DF_wtA_le T j w
  have hvv := mul_nonneg hv hvd
  nlinarith
end ReciprocityTheory.ChartRestriction.G.PullbackSections
