-- Prove2me | solution 1 for GlobalTheory.MatChain.dpoly_mul_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:49:40.042661+00:00
-- url     : https://prove2.me/submissions/3133eaca-777c-419d-99b0-8512b63cfc3a

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_4c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GermPointsNoConstantTermFirstZero
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_2d.hex_d7.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FoldPermutation
import Definitions.hex_27.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_FormalGroupLawPointMaps
import Definitions.hex_56.hex_12.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ConstantCoeffInvariantOperatorAlongMatrix
import Theorems.hex_f4.hex_b2.Thm_GlobalTheory_MatChain_dofN_add
import Theorems.hex_9a.hex_86.Thm_GlobalTheory_MatChain_dofN_C_mul
import Theorems.hex_65.hex_b0.Thm_GlobalTheory_MatChain_Tan_add
import Theorems.hex_a8.hex_0d.Thm_GlobalTheory_MatChain_foldr_add_single
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_99.hex_b0.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FoldPermutation_dofN_comm
import Theorems.hex_6d.hex_5e.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FormalGroupCopies_dpoly_monomial
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_bd.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_jac_F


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
theorem _root_.solution (G : FGLaw k d) {ι : Type} [Fintype ι] (cp : ι → Fin n) (u : ι → Fin d → k)
    (P : MvPolynomial ι k) (l : ι) (g : PS k n d) :
    DpolyN G.F cp u (P * MvPolynomial.X l) g = DofN G.F (cp l) (u l) (DpolyN G.F cp u P g) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one, dpoly_monomial, dpoly_monomial, dofN_C_mul]
    congr 1
    unfold DmonN
    rw [foldr_add_single (fun l => DofN G.F (cp l) (u l))
      (fun a b g => Formalism.MainNotions.ModuliIntegralCharts.H1.FoldPermutation.dofN_comm G _ _ _ _ g) m l _ (Finset.nodup_toList _),
      if_pos (Finset.mem_toList.2 (Finset.mem_univ l))]
  | add P Q hP hQ => rw [add_mul, dpoly_add, dpoly_add, dofN_add, hP, hQ]
end GlobalTheory.MatChain
