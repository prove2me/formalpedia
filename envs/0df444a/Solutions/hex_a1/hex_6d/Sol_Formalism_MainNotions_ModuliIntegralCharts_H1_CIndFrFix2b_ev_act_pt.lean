-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.CIndFrFix2b.ev_act_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:02:46.86978+00:00
-- url     : https://prove2.me/submissions/50ae32d3-144f-40ef-a75f-62e10a8d6687

import Definitions.hex_8b.hex_01.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndFrFix
import Definitions.hex_1e.hex_ce.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThetaSwapFirstTwo
import Definitions.hex_f2.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcExp
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcAdd
import Definitions.hex_a0.hex_bb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_ActLin
import Definitions.hex_8f.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_ExpLaw
import Definitions.hex_a0.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_HomUniq
import Definitions.hex_11.hex_8f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_PderivSecondEvFirstPointEqZero
import Definitions.hex_5d.hex_20.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ConstantCoeffAddSecondThird
import Theorems.hex_78.hex_a5.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_CIndFrFix2b_ev_eq_hom
import Theorems.hex_d9.hex_bf.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_CIndFrFix2b_log_act
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_36.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_X
import Theorems.hex_27.hex_f0.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_ev
import Theorems.hex_de.hex_1a.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_ev_X
import Theorems.hex_23.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_ev_ev
import Theorems.hex_b1.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_exp_add
import Theorems.hex_b8.hex_56.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_hasSubst_pts
import Theorems.hex_4a.hex_02.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_subst_exp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.CIndFrFix2b
open MvPolynomial Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1.CIndFrFix ReciprocityTheory.ChartRestriction.G.TB
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1 FGLaw FB)
variable {S : Type} [CommRing S] [Algebra ℚ S] {d : ℕ}
open ReciprocityTheory.ChartRestriction.G.TB.WickVanishing (ev_ev ev_X hasSubst_pts exp_add subst_exp)
namespace Formalism.MainNotions.ModuliIntegralCharts.H1.CIndFrFix2b
theorem _root_.solution {O : Type} [CommRing O] [StarRing O] (B : FB S d O) (a : O) {n : ℕ} (q : Fin n) (i : Fin d) :
    ev ![comp1 (B.A.act a) (pt S d q)] (LogPf.logOf B.G i) =
      ∑ j, dLin (B.A.act a) i j • ev ![pt S d q] (LogPf.logOf B.G j) := by
  have hq : ∀ (j : Fin 1) (k : Fin d), MvPowerSeries.constantCoeff ((![pt S d q] : Fin 1 → Pt S n d) j k) = 0 := by
    intro j k; fin_cases j; simp [pt]
  have hA : ∀ (j : Fin 1) (k : Fin d), MvPowerSeries.constantCoeff ((![B.A.act a] : Fin 1 → Pt S 1 d) j k) = 0 := by
    intro j k; fin_cases j; simpa using B.A.const a k
  have e := ev_ev (![B.A.act a] : Fin 1 → Pt S 1 d) (![pt S d q] : Fin 1 → Pt S n d) hA hq (LogPf.logOf B.G i)
  have h2 : ev (![B.A.act a] : Fin 1 → Pt S 1 d) (LogPf.logOf B.G i) = ∑ j, dLin (B.A.act a) i j • lgv B.G j :=
    log_act B a i
  refine Eq.trans ?_ (e.symm.trans ?_)
  · congr 1
    funext j k
    fin_cases j
    rfl
  · rw [h2, ev_eq_hom _ hq, map_sum]
    simp only [map_smul]
    simp only [← ev_eq_hom _ hq]
end Formalism.MainNotions.ModuliIntegralCharts.H1.CIndFrFix2b
