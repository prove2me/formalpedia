-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Kill.inter2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:24:46.730726+00:00
-- url     : https://prove2.me/submissions/fecc86cb-07a1-4fcc-a3bd-9f6b3947b6d6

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
import Theorems.hex_de.hex_b4.Thm_GlobalTheory_CompanionTheory_Ar_Kill_cc_zero
import Theorems.hex_3c.hex_09.Thm_GlobalTheory_CompanionTheory_Ar_Kill_cc_comp1
import Theorems.hex_4b.hex_35.Thm_GlobalTheory_CompanionTheory_Ar_Kill_cc_addOf
import Theorems.hex_e5.hex_dd.Thm_GlobalTheory_CompanionTheory_Ar_Kill_ev_addOf
import Theorems.hex_39.hex_f5.Thm_GlobalTheory_CompanionTheory_Ar_Kill_ev_step
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_04.hex_00.Thm_GlobalTheory_CompanionTheory_Ar_Conj_ev_pt_self
import Theorems.hex_a7.hex_fb.Thm_GlobalTheory_DerivEndo_cc_pt
import Theorems.hex_81.hex_bd.Thm_GlobalTheory_DerivEndo_ev_ev
import Theorems.hex_ac.hex_4d.Thm_GlobalTheory_DerivEndo_ev_mul
import Theorems.hex_8f.hex_09.Thm_GlobalTheory_DerivEndo_ev_pt
import Theorems.hex_c1.hex_75.Thm_GlobalTheory_DerivEndo_ev_zero
import Theorems.hex_69.hex_ac.Thm_GlobalTheory_DerivEndo_noConst_one
import Theorems.hex_33.hex_4d.Thm_GlobalTheory_DerivEndo_noConst_two
import Theorems.hex_ff.hex_2a.Thm_GlobalTheory_T_formal_module_action_laws
import Theorems.hex_a1.hex_e5.Thm_PositivityTheory_HtPt_Ca_ev_ev
import Theorems.hex_d0.hex_b6.Thm_PositivityTheory_HtPt_Ca_ev_zero
import Theorems.hex_65.hex_7d.Thm_PositivityTheory_HtPt_Cb_scl_apply
import Theorems.hex_96.hex_18.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Germ_ev_mul
import Theorems.hex_1f.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_TB_ChartChgPfTP_ev_ev
import Theorems.hex_3a.hex_7b.Thm_ReciprocityTheory_ChartRestriction_G_TB_ChartChgPfTP_ev_mul
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_ca.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_cc_pt
import Theorems.hex_de.hex_ff.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_cc_zero
import Theorems.hex_27.hex_f0.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_ev
import Theorems.hex_03.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_mul
import Theorems.hex_30.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_pt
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
variable {O : Type} [CommRing O] [StarRing O]
namespace GlobalTheory.CompanionTheory.Ar.Kill
theorem _root_.solution (B : FB R d O) (m : ℕ) :
    ev (n := 3) ![pt R d 0, pt R d 1] (pow1 B m) * ev (n := 3) ![pt R d 0, pt R d 2] (pow1 B m) *
        ev (n := 3) ![comp1 (B.A.act (m : O)) (pt R d 0), pt R d 1, pt R d 2] B.ph2 =
      B.ph2 ^ m * ev (n := 3) ![pt R d 0, B.G.add (pt R d 1) (pt R d 2)] (pow1 B m) := by
  obtain ⟨h0, hs, -, -⟩ := GlobalTheory.T.formal_module_action_laws R d O B
  have cadd : ∀ i, constantCoeff (B.G.add (pt R (n := 3) d 1) (pt R d 2) i) = 0 :=
    cc_addOf B.G.const (cc_pt 1) (cc_pt 2)
  induction m with
  | zero =>
    have e0 : comp1 (B.A.act ((0 : ℕ) : O)) (pt R (n := 3) d 0) = 0 := by
      funext i
      rw [Nat.cast_zero, h0]
      exact GlobalTheory.DerivEndo.ev_zero (noConst_one (cc_pt 0))
    have n1 : NoConst (![pt R d 1, pt R d 2] : Fin 2 → Pt R 3 d) := noConst_two (cc_pt 1) (cc_pt 2)
    have e1 : ev (n := 3) ![(0 : Pt R 3 d), pt R d 1, pt R d 2] B.ph2 = 1 := by
      have := congrArg (ev (n := 3) ![pt R d 1, pt R d 2]) B.cocycleRight_zero_fst
      rw [GlobalTheory.DerivEndo.ev_ev n1 (noConst_three cc_zero (cc_pt 0) (cc_pt 1)), ev_one] at this
      refine Eq.trans ?_ this
      congr 1
      funext j i
      fin_cases j
      · exact (GlobalTheory.DerivEndo.ev_zero n1).symm
      · exact (ev_pt n1 0 i).symm
      · exact (ev_pt n1 1 i).symm
    rw [e0, e1]
    simp [pow1]
  | succ m ih =>
    set a := B.A.act (m : O) with ha
    set T : Pt R 3 d := comp1 a (pt R d 0) with hT
    have a0 : ∀ i, constantCoeff (a i) = 0 := B.A.const _
    have cT : ∀ i, constantCoeff (T i) = 0 := cc_comp1 a0 (cc_pt 0)
    have ns : NoConst (![T, pt R d 0, pt R d 1, pt R d 2] : Fin 4 → Pt R 3 d) := by
      intro j i
      fin_cases j
      exacts [cT i, cc_pt 0 i, cc_pt 1 i, cc_pt 2 i]
    have E : ∀ (c : Fin 3 → Pt R 4 d) (c' : Fin 3 → Pt R 3 d), NoConst c →
        (∀ j i, ev (n := 3) ![T, pt R d 0, pt R d 1, pt R d 2] (c j i) = c' j i) → ∀ k : PS R 3 d,
        ev (n := 3) ![T, pt R d 0, pt R d 1, pt R d 2] (ev (n := 4) c k) = ev (n := 3) c' k := by
      intro c c' hc h k
      rw [GlobalTheory.DerivEndo.ev_ev ns hc]
      congr 1
      funext j i
      exact h j i
    have q0 : ∀ i, ev (n := 3) ![T, pt R d 0, pt R d 1, pt R d 2] (pt R d (0 : Fin 4) i) = T i := ev_pt ns 0
    have q1 : ∀ i, ev (n := 3) ![T, pt R d 0, pt R d 1, pt R d 2] (pt R d (1 : Fin 4) i) = pt R d 0 i := ev_pt ns 1
    have q2 : ∀ i, ev (n := 3) ![T, pt R d 0, pt R d 1, pt R d 2] (pt R d (2 : Fin 4) i) = pt R d 1 i := ev_pt ns 2
    have q3 : ∀ i, ev (n := 3) ![T, pt R d 0, pt R d 1, pt R d 2] (pt R d (3 : Fin 4) i) = pt R d 2 i := ev_pt ns 3
    have t1 := E ![pt R d 0, pt R d 1, pt R d 2] ![T, pt R d 0, pt R d 1]
      (noConst_three (cc_pt _) (cc_pt _) (cc_pt _))
      (by intro j i; fin_cases j; exacts [q0 i, q1 i, q2 i]) B.ph1
    have t2 := E ![pt R d 0, pt R d 1, pt R d 3] ![T, pt R d 0, pt R d 2]
      (noConst_three (cc_pt _) (cc_pt _) (cc_pt _))
      (by intro j i; fin_cases j; exacts [q0 i, q1 i, q3 i]) B.ph1
    have t3 := E ![B.G.add (pt R d 0) (pt R d 1), pt R d 2, pt R d 3]
      ![B.G.add T (pt R d 0), pt R d 1, pt R d 2]
      (noConst_three (cc_addOf B.G.const (cc_pt _) (cc_pt _)) (cc_pt _) (cc_pt _))
      (by
        intro j i
        fin_cases j
        · refine (ev_addOf ns (cc_pt _) (cc_pt _) i).trans ?_
          simp only [q0, q1]
          rfl
        · exact q2 i
        · exact q3 i) B.ph2
    have t4 := E ![pt R d 0, pt R d 2, pt R d 3] ![T, pt R d 1, pt R d 2]
      (noConst_three (cc_pt _) (cc_pt _) (cc_pt _))
      (by intro j i; fin_cases j; exacts [q0 i, q2 i, q3 i]) B.ph2
    have t5 := E ![pt R d 1, pt R d 2, pt R d 3] ![pt R d 0, pt R d 1, pt R d 2]
      (noConst_three (cc_pt _) (cc_pt _) (cc_pt _))
      (by intro j i; fin_cases j; exacts [q1 i, q2 i, q3 i]) B.ph2
    have t6 := E ![pt R d 0, pt R d 1, B.G.add (pt R d 2) (pt R d 3)]
      ![T, pt R d 0, B.G.add (pt R d 1) (pt R d 2)]
      (noConst_three (cc_pt _) (cc_pt _) (cc_addOf B.G.const (cc_pt _) (cc_pt _)))
      (by
        intro j i
        fin_cases j
        · exact q0 i
        · exact q1 i
        · refine (ev_addOf ns (cc_pt _) (cc_pt _) i).trans ?_
          simp only [q2, q3]
          rfl) B.ph1
    have I := congrArg (ev (n := 3) ![T, pt R d 0, pt R d 1, pt R d 2]) B.interchange
    simp only [GlobalTheory.DerivEndo.ev_mul ns] at I
    have t7 : ev (n := 3) ![pt R d 0, pt R d 1, pt R d 2] B.ph2 = B.ph2 :=
      ev_pt_self _ (fun j => by fin_cases j <;> rfl) _
    rw [t1, t2, t3, t4, t5, t6, t7] at I
    have hpow : pow1 B (m + 1) = pow1 B m *
        ev (n := 2) ![comp1 a (pt R d 0), pt R d 0, pt R d 1] B.ph1 := by
      rw [pow1, Finset.prod_range_succ]
      rfl
    have hact : comp1 (B.A.act ((m + 1 : ℕ) : O)) (pt R (n := 3) d 0) = B.G.add T (pt R d 0) := by
      rw [hs m]
      funext i
      change ev (n := 3) ![pt R d 0] (ev (n := 1) ![a, pt R d 0] (B.G.F i)) = ev (n := 3) ![T, pt R d 0] (B.G.F i)
      rw [GlobalTheory.DerivEndo.ev_ev (noConst_one (cc_pt 0)) (noConst_two a0 (cc_pt 0))]
      congr 1
      funext j l
      fin_cases j
      · rfl
      · exact ev_pt (noConst_one (cc_pt 0)) 0 l
    have n1 : NoConst (![pt R d 0, pt R d 1] : Fin 2 → Pt R 3 d) := noConst_two (cc_pt 0) (cc_pt 1)
    have n2 : NoConst (![pt R d 0, pt R d 2] : Fin 2 → Pt R 3 d) := noConst_two (cc_pt 0) (cc_pt 2)
    have n3 : NoConst (![pt R d 0, B.G.add (pt R d 1) (pt R d 2)] : Fin 2 → Pt R 3 d) :=
      noConst_two (cc_pt 0) cadd
    rw [hact, hpow, GlobalTheory.DerivEndo.ev_mul n1, GlobalTheory.DerivEndo.ev_mul n2, GlobalTheory.DerivEndo.ev_mul n3,
      ev_step a a0 _ (cc_pt 1), ev_step a a0 _ (cc_pt 2), ev_step a a0 _ cadd]
    rw [pow_succ]
    linear_combination
      (ev (n := 3) ![pt R d 0, pt R d 1] (pow1 B m) * ev (n := 3) ![pt R d 0, pt R d 2] (pow1 B m)) * I +
      (B.ph2 * ev (n := 3) ![T, pt R d 0, B.G.add (pt R d 1) (pt R d 2)] B.ph1) * ih
end GlobalTheory.CompanionTheory.Ar.Kill
