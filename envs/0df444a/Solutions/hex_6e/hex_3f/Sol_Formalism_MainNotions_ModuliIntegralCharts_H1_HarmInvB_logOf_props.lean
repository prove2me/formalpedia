-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.HarmInvB.logOf_props
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:39:47.694188+00:00
-- url     : https://prove2.me/submissions/8d728362-88f0-4409-bc62-eff4ee309f4f

import Definitions.hex_8b.hex_01.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndFrFix
import Definitions.hex_0f.hex_72.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpOfPf
import Definitions.hex_76.hex_c8.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_HarmInvA
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcAdd
import Definitions.hex_2c.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_KillAdd
import Definitions.hex_7f.hex_cc.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_HarmInvB
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_30.hex_cb.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_cc_om
import Theorems.hex_f6.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_coeff_prim
import Theorems.hex_ee.hex_1c.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_constantCoeff_prim
import Theorems.hex_bd.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_logOf_add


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
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.HarmInvB
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB Formalism.L2.Pj NumberField
open Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.CIndFrFix Formalism.MainNotions.ModuliIntegralCharts.H1.ExpOf Formalism.MainNotions.ModuliIntegralCharts.H1.HarmInvA
open ReciprocityTheory.ChartRestriction.G.TB.LogPf (logOf)
variable {S : Type} [CommRing S] [Algebra ℚ S] {d : ℕ}
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.TB.LogPf
namespace Formalism.MainNotions.ModuliIntegralCharts.H1.HarmInvB
theorem _root_.solution (G : FGLaw S d) :
    (∀ i, constantCoeff ((fun i => logOf G i) i) = 0) ∧ dLin (fun i => logOf G i) = 1 ∧
    comp1 (fun i => logOf G i) (G.add (pt S (n := 2) d 0) (pt S (n := 2) d 1)) =
      comp1 (fun i => logOf G i) (pt S (n := 2) d 0) + comp1 (fun i => logOf G i) (pt S (n := 2) d 1) := by
  refine ⟨fun i => ReciprocityTheory.ChartRestriction.G.TB.LogPf.constantCoeff_prim _, ?_, ?_⟩
  · ext i j
    have hc := congrFun (congrFun (ReciprocityTheory.ChartRestriction.G.TB.LogPf.cc_om (G := G)) i) j
    simp only [Matrix.map_apply] at hc
    show coeff (Finsupp.single ((0 : Fin 1), j) 1) (logOf G i) = (1 : Matrix (Fin d) (Fin d) S) i j
    unfold logOf
    rw [ReciprocityTheory.ChartRestriction.G.TB.LogPf.coeff_prim, Finset.sum_eq_single ((0 : Fin 1), j)]
    · simp [Finsupp.degree_single, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hc]
    · intro w _ hw
      have h0 : (Finsupp.single ((0 : Fin 1), j) 1 : Fin 1 × Fin d →₀ ℕ) w = 0 := by
        rw [Finsupp.single_apply, if_neg (Ne.symm hw)]
      rw [if_pos h0]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · funext i
    show ev ![G.add (pt S (n := 2) d 0) (pt S (n := 2) d 1)] (logOf G i) =
      ev ![pt S (n := 2) d 0] (logOf G i) + ev ![pt S (n := 2) d 1] (logOf G i)
    have hF : G.add (pt S (n := 2) d 0) (pt S (n := 2) d 1) = G.F := by
      funext l
      show MvPowerSeries.subst (fun p : Fin 2 × Fin d =>
        (![pt S (n := 2) d 0, pt S (n := 2) d 1] : Fin 2 → Pt S 2 d) p.1 p.2) (G.F l) = G.F l
      have hX : (fun p : Fin 2 × Fin d =>
          (![pt S (n := 2) d 0, pt S (n := 2) d 1] : Fin 2 → Pt S 2 d) p.1 p.2) = MvPowerSeries.X := by
        funext p
        rcases p with ⟨a, c⟩
        fin_cases a <;> rfl
      rw [hX]
      first
      | exact congrFun MvPowerSeries.subst_self _
      | (rw [MvPowerSeries.subst_self]; rfl)
      | (rw [← MvPowerSeries.map_algebraMap_eq_subst_X]; simp)
    rw [hF]
    exact ReciprocityTheory.ChartRestriction.G.TB.LogPf.logOf_add G i
end Formalism.MainNotions.ModuliIntegralCharts.H1.HarmInvB
