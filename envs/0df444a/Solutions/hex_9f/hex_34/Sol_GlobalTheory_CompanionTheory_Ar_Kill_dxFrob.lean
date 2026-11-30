-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Kill.dxFrob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:20:55.748634+00:00
-- url     : https://prove2.me/submissions/756de2cc-de45-4ed7-91e4-75e8fdfcc64c

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_4c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GermPointsNoConstantTermFirstZero
import Definitions.hex_1a.hex_04.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalModuleActionLawsStatement
import Definitions.hex_66.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MultiplicationByPFactorsFrobeniusStatement
import Definitions.hex_b9.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowOneSeriesPFormulaStatement
import Definitions.hex_ac.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowerSeriesPowPFrobeniusStatement
import Definitions.hex_a3.hex_19.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlphaKernelDerivativeVanishes
import Theorems.hex_cf.hex_36.Thm_GlobalTheory_CompanionTheory_Ar_Kill_noConst_three
import Theorems.hex_3e.hex_ad.Thm_GlobalTheory_CompanionTheory_Ar_Kill_cc_ptPow
import Theorems.hex_e4.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_Kill_ev_ptPow
import Theorems.hex_47.hex_27.Thm_GlobalTheory_CompanionTheory_Ar_Kill_no_constant_evaluation_triple
import Theorems.hex_51.hex_db.Thm_GlobalTheory_CompanionTheory_Ar_Kill_pd_ptPow_ne
import Theorems.hex_3c.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_Kill_pd_pt_eq
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_a7.hex_fb.Thm_GlobalTheory_DerivEndo_cc_pt
import Theorems.hex_b7.hex_78.Thm_GlobalTheory_DerivEndo_ev_C
import Theorems.hex_81.hex_bd.Thm_GlobalTheory_DerivEndo_ev_ev
import Theorems.hex_ac.hex_4d.Thm_GlobalTheory_DerivEndo_ev_mul
import Theorems.hex_8f.hex_09.Thm_GlobalTheory_DerivEndo_ev_pt
import Theorems.hex_e6.hex_ba.Thm_GlobalTheory_DerivEndo_ev_sum
import Theorems.hex_c1.hex_75.Thm_GlobalTheory_DerivEndo_ev_zero
import Theorems.hex_33.hex_4d.Thm_GlobalTheory_DerivEndo_noConst_two
import Theorems.hex_38.hex_7b.Thm_GlobalTheory_DerivEndo_pderiv_ev
import Theorems.hex_a1.hex_e5.Thm_PositivityTheory_HtPt_Ca_ev_ev
import Theorems.hex_d0.hex_b6.Thm_PositivityTheory_HtPt_Ca_ev_zero
import Theorems.hex_65.hex_7d.Thm_PositivityTheory_HtPt_Cb_scl_apply
import Theorems.hex_ee.hex_9b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Germ_ev_C
import Theorems.hex_96.hex_18.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Germ_ev_mul
import Theorems.hex_95.hex_6e.Thm_ReciprocityTheory_ChartRestriction_G_TB_ChartChgPfTP_ev_C
import Theorems.hex_1f.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_TB_ChartChgPfTP_ev_ev
import Theorems.hex_3a.hex_7b.Thm_ReciprocityTheory_ChartRestriction_G_TB_ChartChgPfTP_ev_mul
import Theorems.hex_3a.hex_0d.Thm_ReciprocityTheory_ChartRestriction_G_TB_ChartChgPfTP_ev_sum
import Theorems.hex_69.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_TB_ChartChgPfTP_pderiv_ev
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_ca.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_cc_pt
import Theorems.hex_97.hex_51.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_C
import Theorems.hex_27.hex_f0.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_ev
import Theorems.hex_03.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_mul
import Theorems.hex_30.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_pt
import Theorems.hex_e3.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_sum
import Theorems.hex_0e.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_pderiv_ev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PositivityTheory.HtPt.Cb.scl_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Kill
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.DerivEndo
variable {R : Type} [CommRing R] {d : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Kill
theorem _root_.solution {p : ℕ} (hp : p ≠ 0) (u : Fin d → R) (φ : PS R 3 d) :
    ∑ i, C (u i) * ev (n := 2) ![0, pt R d 0, pt R d 1]
        (pderiv R ((0 : Fin 3), i) (ev (n := 3) ![pt R d 0, ptPow R d p 1, ptPow R d p 2] φ)) =
      ev (n := 2) ![ptPow R d p 0, ptPow R d p 1]
        (∑ i, C (u i) * ev (n := 2) ![0, pt R d 0, pt R d 1] (pderiv R ((0 : Fin 3), i) φ)) := by
  have nA : NoConst (![pt R d 0, ptPow R d p 1, ptPow R d p 2] : Fin 3 → Pt R 3 d) :=
    noConst_three (cc_pt 0) (cc_ptPow hp 1) (cc_ptPow hp 2)
  have nS : NoConst (![ptPow R d p 0, ptPow R d p 1] : Fin 2 → Pt R 2 d) :=
    noConst_two (cc_ptPow hp 0) (cc_ptPow hp 1)
  have hd : ∀ (i : Fin d) (k : PS R 3 d), pderiv R ((0 : Fin 3), i) (ev (n := 3) ![pt R d 0, ptPow R d p 1, ptPow R d p 2] k) =
      ev (n := 3) ![pt R d 0, ptPow R d p 1, ptPow R d p 2] (pderiv R ((0 : Fin 3), i) k) := by
    intro i k
    have e1 : ∀ l, pderiv R ((0 : Fin 3), i) (ptPow R d p (1 : Fin 3) l : PS R 3 d) = 0 :=
      fun l => pd_ptPow_ne (by simp)
    have e2 : ∀ l, pderiv R ((0 : Fin 3), i) (ptPow R d p (2 : Fin 3) l : PS R 3 d) = 0 :=
      fun l => pd_ptPow_ne (by simp)
    rw [pderiv_ev nA, Fin.sum_univ_three]
    simp [pt, pd_pt_eq, e1, e2]
  have hv : ∀ k : PS R 3 d, ev (n := 2) ![0, pt R d 0, pt R d 1] (ev (n := 3) ![pt R d 0, ptPow R d p 1, ptPow R d p 2] k) =
      ev (n := 2) ![ptPow R d p 0, ptPow R d p 1] (ev (n := 2) ![0, pt R d 0, pt R d 1] k) := by
    intro k
    rw [GlobalTheory.DerivEndo.ev_ev no_constant_evaluation_triple nA, GlobalTheory.DerivEndo.ev_ev nS no_constant_evaluation_triple]
    congr 1
    funext j i
    fin_cases j
    · exact (ev_pt no_constant_evaluation_triple 0 i).trans (GlobalTheory.DerivEndo.ev_zero nS).symm
    · exact (ev_ptPow no_constant_evaluation_triple 1 i).trans (ev_pt nS 0 i).symm
    · exact (ev_ptPow no_constant_evaluation_triple 2 i).trans (ev_pt nS 1 i).symm
  simp only [hd, hv]
  rw [GlobalTheory.DerivEndo.ev_sum nS]
  simp only [GlobalTheory.DerivEndo.ev_mul nS, GlobalTheory.DerivEndo.ev_C]
end GlobalTheory.CompanionTheory.Ar.Kill
