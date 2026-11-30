-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Kill.inj3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:21:11.219991+00:00
-- url     : https://prove2.me/submissions/6888194a-6d6d-4695-ad57-945d92608525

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
import Theorems.hex_b2.hex_17.Thm_GlobalTheory_CompanionTheory_Ar_Kill_ev_ptPow_all
import Theorems.hex_1e.hex_11.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Kill_expand_injective__3531bc1fbaa3
import Theorems.hex_a7.hex_fb.Thm_GlobalTheory_DerivEndo_cc_pt
import Theorems.hex_81.hex_bd.Thm_GlobalTheory_DerivEndo_ev_ev
import Theorems.hex_8f.hex_09.Thm_GlobalTheory_DerivEndo_ev_pt
import Theorems.hex_a1.hex_e5.Thm_PositivityTheory_HtPt_Ca_ev_ev
import Theorems.hex_1f.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_TB_ChartChgPfTP_ev_ev
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_ca.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_cc_pt
import Theorems.hex_27.hex_f0.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_ev
import Theorems.hex_30.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
theorem _root_.solution {p : ℕ} (hp : p ≠ 0) {f g : PS R 3 d}
    (h : ev (n := 3) ![ptPow R d p 0, pt R d 1, pt R d 2] f = ev (n := 3) ![ptPow R d p 0, pt R d 1, pt R d 2] g) :
    f = g := by
  have n1 : NoConst (![ptPow R d p 0, pt R d 1, pt R d 2] : Fin 3 → Pt R 3 d) :=
    noConst_three (cc_ptPow hp 0) (cc_pt 1) (cc_pt 2)
  have n2 : NoConst (![pt R d 0, ptPow R d p 1, ptPow R d p 2] : Fin 3 → Pt R 3 d) :=
    noConst_three (cc_pt 0) (cc_ptPow hp 1) (cc_ptPow hp 2)
  have key : ∀ k : PS R 3 d, ev (n := 3) ![pt R d 0, ptPow R d p 1, ptPow R d p 2]
      (ev (n := 3) ![ptPow R d p 0, pt R d 1, pt R d 2] k) = expand p hp k := by
    intro k
    rw [GlobalTheory.DerivEndo.ev_ev n2 n1, ← ev_ptPow_all hp]
    congr 1
    funext j i
    fin_cases j
    · exact ev_ptPow n2 0 i
    · exact ev_pt n2 1 i
    · exact ev_pt n2 2 i
  exact expand_injective' hp (by rw [← key, ← key, h])
end GlobalTheory.CompanionTheory.Ar.Kill
