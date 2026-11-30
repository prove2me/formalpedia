-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Kill.dxV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:40:58.439105+00:00
-- url     : https://prove2.me/submissions/1b27eb76-00a7-41ce-b480-4f27e1c33bc3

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
import Theorems.hex_3c.hex_09.Thm_GlobalTheory_CompanionTheory_Ar_Kill_cc_comp1
import Theorems.hex_47.hex_27.Thm_GlobalTheory_CompanionTheory_Ar_Kill_no_constant_evaluation_triple
import Theorems.hex_06.hex_52.Thm_GlobalTheory_CompanionTheory_Ar_Kill_pd_pt_ne
import Theorems.hex_8c.hex_86.Thm_GlobalTheory_CompanionTheory_Ar_Kill_evaluation_zero_composition_invariant
import Theorems.hex_bf.hex_34.Thm_GlobalTheory_CompanionTheory_Ar_Kill_evaluation_zero_derivative_linear_term
import Theorems.hex_a7.hex_fb.Thm_GlobalTheory_DerivEndo_cc_pt
import Theorems.hex_ac.hex_4d.Thm_GlobalTheory_DerivEndo_ev_mul
import Theorems.hex_e6.hex_ba.Thm_GlobalTheory_DerivEndo_ev_sum
import Theorems.hex_38.hex_7b.Thm_GlobalTheory_DerivEndo_pderiv_ev
import Theorems.hex_65.hex_7d.Thm_PositivityTheory_HtPt_Cb_scl_apply
import Theorems.hex_96.hex_18.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Germ_ev_mul
import Theorems.hex_3a.hex_7b.Thm_ReciprocityTheory_ChartRestriction_G_TB_ChartChgPfTP_ev_mul
import Theorems.hex_3a.hex_0d.Thm_ReciprocityTheory_ChartRestriction_G_TB_ChartChgPfTP_ev_sum
import Theorems.hex_69.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_TB_ChartChgPfTP_pderiv_ev
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_ca.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_cc_pt
import Theorems.hex_03.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_mul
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
theorem _root_.solution (u : Fin d → R) (V : Pt R 1 d) (k : PS R 3 d) (hV : ∀ i, constantCoeff (V i) = 0)
    (hu : (lin V 1).mulVec u = 0) :
    ∑ i, C (u i) * ev (n := 2) ![0, pt R d 0, pt R d 1]
        (pderiv R ((0 : Fin 3), i) (ev (n := 3) ![comp1 V (pt R d 0), pt R d 1, pt R d 2] k)) = 0 := by
  have nA : NoConst (![comp1 V (pt R d 0), pt R d 1, pt R d 2] : Fin 3 → Pt R 3 d) :=
    noConst_three (cc_comp1 hV (cc_pt 0)) (cc_pt 1) (cc_pt 2)
  have hd : ∀ i : Fin d, pderiv R ((0 : Fin 3), i) (ev (n := 3) ![comp1 V (pt R d 0), pt R d 1, pt R d 2] k) =
      ∑ l, ev (n := 3) ![comp1 V (pt R d 0), pt R d 1, pt R d 2] (pderiv R ((0 : Fin 3), l) k) *
        pderiv R ((0 : Fin 3), i) (comp1 V (pt R d 0) l) := by
    intro i
    have e1 : ∀ l, pderiv R ((0 : Fin 3), i) (pt R d (1 : Fin 3) l : PS R 3 d) = 0 :=
      fun l => pd_pt_ne (by simp)
    have e2 : ∀ l, pderiv R ((0 : Fin 3), i) (pt R d (2 : Fin 3) l : PS R 3 d) = 0 :=
      fun l => pd_pt_ne (by simp)
    rw [pderiv_ev nA, Fin.sum_univ_three]
    simp [e1, e2]
  simp only [hd, GlobalTheory.DerivEndo.ev_sum no_constant_evaluation_triple, GlobalTheory.DerivEndo.ev_mul no_constant_evaluation_triple, evaluation_zero_composition_invariant V hV, evaluation_zero_derivative_linear_term, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l _ => ?_
  have hl : ∑ i, (C (lin V 1 l i * u i) : PS R 2 d) = 0 := by
    rw [← map_sum]
    have := congrFun hu l
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
    rw [this, map_zero]
  calc _ = ev (n := 2) ![0, pt R d 0, pt R d 1] (pderiv R ((0 : Fin 3), l) k) *
        ∑ i, (C (lin V 1 l i * u i) : PS R 2 d) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul]
        ring
    _ = 0 := by rw [hl, mul_zero]
end GlobalTheory.CompanionTheory.Ar.Kill
