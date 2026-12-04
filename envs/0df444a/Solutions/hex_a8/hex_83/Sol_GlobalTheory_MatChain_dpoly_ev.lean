-- Prove2me | solution 1 for GlobalTheory.MatChain.dpoly_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:07:19.849024+00:00
-- url     : https://prove2.me/submissions/81c4a21f-85bf-455c-868b-d8576c166003

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_4c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GermPointsNoConstantTermFirstZero
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_2d.hex_d7.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FoldPermutation
import Definitions.hex_27.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_FormalGroupLawPointMaps
import Definitions.hex_56.hex_12.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ConstantCoeffInvariantOperatorAlongMatrix
import Theorems.hex_65.hex_b0.Thm_GlobalTheory_MatChain_Tan_add
import Theorems.hex_6a.hex_5c.Thm_GlobalTheory_MatChain_dpoly_mul_X
import Theorems.hex_c9.hex_5a.Thm_GlobalTheory_MatChain_dpoly_C_mul
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_3f.hex_97.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FormalGroupCopies_dmon_zero
import Theorems.hex_6d.hex_5e.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FormalGroupCopies_dpoly_monomial
import Theorems.hex_b7.hex_78.Thm_GlobalTheory_DerivEndo_ev_C
import Theorems.hex_56.hex_23.Thm_GlobalTheory_DerivEndo_ev_add
import Theorems.hex_ac.hex_4d.Thm_GlobalTheory_DerivEndo_ev_mul
import Theorems.hex_ee.hex_9b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Germ_ev_C
import Theorems.hex_96.hex_18.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Germ_ev_mul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_97.hex_51.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_C
import Theorems.hex_69.hex_f6.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_add
import Theorems.hex_03.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_mul
import Theorems.hex_bd.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_jac_F
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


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
open GlobalTheory GlobalTheory.MatChain
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB Formalism.L2.Pj GlobalTheory.DerivEndo
open ReciprocityTheory.ChartRestriction.G.TB.LogPf (Jac Ar jac_F)
variable {k : Type} [CommRing k] {d n : ℕ}
variable (G : FGLaw k d) (j : Fin n) (v : Fin d → k)
variable {G j v}
open Formalism.MainNotions.ModuliIntegralCharts.H1.FormalGroupCopies
namespace GlobalTheory.MatChain
theorem _root_.solution (G : FGLaw k d) {ι κ : Type} [Fintype ι] [Fintype κ] (cp : ι → Fin n) (u : ι → Fin d → k)
    {M : Fin n → Pt k n d} (hM : NoConst M) (co : ι → κ → k) (t : ι → κ → ι)
    (h : ∀ l g, DofN G.F (cp l) (u l) (ev M g) = ev M (∑ b, C (co l b) * DofN G.F (cp (t l b)) (u (t l b)) g))
    (P : MvPolynomial ι k) (g : PS k n d) :
    DpolyN G.F cp u P (ev M g) = ev M (DpolyN G.F cp u
      (MvPolynomial.aeval (fun l => ∑ b, MvPolynomial.C (co l b) * MvPolynomial.X (t l b)) P) g) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.C_apply, dpoly_monomial, dpoly_monomial,
      dmon_zero, dmon_zero, ev_mul hM, DerivEndo.ev_C]
  | add P Q hP hQ => rw [map_add, dpoly_add, dpoly_add, ev_add hM, hP, hQ]
  | mul_X P l hP =>
    rw [dpoly_mul_X, hP, h, map_mul, MvPolynomial.aeval_X, Finset.mul_sum]
    congr 1
    refine Eq.trans ?_ (map_sum (dpolyHom G.F cp u g) _ _).symm
    refine Finset.sum_congr rfl fun b _ => ?_
    change _ = DpolyN G.F cp u _ g
    rw [mul_left_comm, dpoly_C_mul, dpoly_mul_X]
end GlobalTheory.MatChain
