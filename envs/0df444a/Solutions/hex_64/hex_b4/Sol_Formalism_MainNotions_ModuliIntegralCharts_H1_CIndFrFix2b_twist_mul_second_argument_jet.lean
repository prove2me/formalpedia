-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.CIndFrFix2b.twist_mul_second_argument_jet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T09:48:38.597303+00:00
-- url     : https://prove2.me/submissions/3a06d01d-82c3-4110-a249-54204cf5d435

import Definitions.hex_8b.hex_01.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndFrFix
import Definitions.hex_1e.hex_ce.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThetaSwapFirstTwo
import Definitions.hex_f2.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcExp
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcAdd
import Definitions.hex_a0.hex_bb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_ActLin
import Definitions.hex_8f.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_ExpLaw
import Definitions.hex_a0.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_HomUniq
import Definitions.hex_11.hex_8f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_PderivSecondEvFirstPointEqZero
import Definitions.hex_5d.hex_20.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ConstantCoeffAddSecondThird
import Theorems.hex_60.hex_f6.Thm_P2M_Formalism_MainNotions_ModuliIntegralCharts_H1_CIndFrFix2b_cc_pt__5e1994025291
import Theorems.hex_d3.hex_7b.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_CIndFrFix2b_constantCoeff_add_second_third
import Theorems.hex_f7.hex_21.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_CIndFrFix2b_twist_mul_second_argument
import Theorems.hex_df.hex_4a.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_CIndFrFix2b_jetSubstP_psJet
import Theorems.hex_7e.hex_80.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_CIndFrFix2b_mk_X_psJet
import Theorems.hex_c9.hex_c8.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_CIndFrFix2b_mk_psIn_psJet
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_36.hex_5c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdJet_psJet_mul
import Theorems.hex_6b.hex_3c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdPh_cc_psIn
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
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
theorem _root_.solution (G : FGLaw S d) (cc : Fin d → Fin d → S) (m : ℕ) :
    jetSubstP m (fun p : Fin 2 × Fin d => (![fun j => X ((0 : Fin 3), j), fun j => psIn d m ![1, 2] (G.F j)] :
        Fin 2 → Fin d → MvPolynomial (Fin 3 × Fin d) S) p.1 p.2) (psJet m (expP (-bilL G cc))) =
      jetSubstP m (fun p : Fin 2 × Fin d => (![fun j => X ((0 : Fin 3), j), fun j => X ((1 : Fin 3), j)] :
        Fin 2 → Fin d → MvPolynomial (Fin 3 × Fin d) S) p.1 p.2) (psJet m (expP (-bilL G cc))) *
      jetSubstP m (fun p : Fin 2 × Fin d => (![fun j => X ((0 : Fin 3), j), fun j => X ((2 : Fin 3), j)] :
        Fin 2 → Fin d → MvPolynomial (Fin 3 × Fin d) S) p.1 p.2) (psJet m (expP (-bilL G cc))) := by
  have hrel : (![pt S d 1, pt S d 2] : Fin 2 → Pt S 3 d) = fun i => pt S d ((![1, 2] : Fin 2 → Fin 3) i) := by
    funext i; fin_cases i <;> rfl
  have hφ3 : ∀ p : Fin 2 × Fin d, constantCoeff ((![fun j => X ((0 : Fin 3), j), fun j => psIn d m ![1, 2] (G.F j)] :
      Fin 2 → Fin d → MvPolynomial (Fin 3 × Fin d) S) p.1 p.2) = 0 := by
    rintro ⟨i, j⟩
    fin_cases i
    · simp
    · show constantCoeff (psIn d m ![1, 2] (G.F j)) = 0
      rw [FBIdPh.cc_psIn, G.const]
  have ha3 : ∀ p : Fin 2 × Fin d, MvPowerSeries.constantCoeff
      ((![pt S d 0, G.add (pt S d 1) (pt S d 2)] : Fin 2 → Pt S 3 d) p.1 p.2) = 0 := by
    rintro ⟨i, j⟩
    fin_cases i
    · exact cc_pt' _ j
    · exact constantCoeff_add_second_third G j
  rw [jetSubstP_psJet m _ (![pt S d 0, G.add (pt S d 1) (pt S d 2)] : Fin 2 → Pt S 3 d) ha3 hφ3
      (fun p => by
        obtain ⟨i, j⟩ := p
        fin_cases i
        · exact mk_X_psJet m _
        · show _ = psJet m (ev (n := 3) ![pt S d 1, pt S d 2] (G.F j))
          rw [hrel]
          exact mk_psIn_psJet m _ _),
    jetSubstP_psJet m _ (![pt S d 0, pt S d 1] : Fin 2 → Pt S 3 d)
      (fun p => by obtain ⟨i, j⟩ := p; fin_cases i <;> exact cc_pt' _ j)
      (fun p => by obtain ⟨i, j⟩ := p; fin_cases i <;> simp)
      (fun p => by obtain ⟨i, j⟩ := p; fin_cases i <;> exact mk_X_psJet m _),
    jetSubstP_psJet m _ (![pt S d 0, pt S d 2] : Fin 2 → Pt S 3 d)
      (fun p => by obtain ⟨i, j⟩ := p; fin_cases i <;> exact cc_pt' _ j)
      (fun p => by obtain ⟨i, j⟩ := p; fin_cases i <;> simp)
      (fun p => by obtain ⟨i, j⟩ := p; fin_cases i <;> exact mk_X_psJet m _),
    twist_mul_second_argument, FBIdJet.psJet_mul]
end Formalism.MainNotions.ModuliIntegralCharts.H1.CIndFrFix2b
