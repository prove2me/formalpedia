-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.ExpUniqLoc.diag_sum_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-24T10:46:55.010738+00:00
-- url     : https://prove2.me/submissions/8b3ebeb0-9844-4daf-8547-15b152e66109

import Definitions.hex_04.hex_98.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpUniqJet
import Definitions.hex_df.hex_a7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_DualLiftInjective
import Definitions.hex_fd.hex_e9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_ChartLawPf
import Definitions.hex_b9.hex_33.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpUniqLoc
import Theorems.hex_06.hex_c6.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpUniqLoc_sumJ_alt
import Theorems.hex_65.hex_bf.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpUniqLoc_diag_alt_alt
import Theorems.hex_14.hex_99.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpUniqLoc_fin_one_pair_eq_local
import Theorems.hex_b3.hex_23.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpUniqJet_scale_jet_variable
import Theorems.hex_5f.hex_a1.Thm_P2M_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpUniqJet_jet_ext__4fc5f26daf9f
import Theorems.hex_d2.hex_e9.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Chart_comp_one__39cc6a6ed057
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp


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
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpUniqLoc
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open MvPolynomial Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1.ExpUniqJet
open ReciprocityTheory.ChartRestriction.G.Chart (JetR zR IsUnivChart sp spMap spMap_comp comp_one')
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R]
variable (d : ℕ)
namespace Formalism.MainNotions.ModuliIntegralCharts.H1.ExpUniqLoc
theorem _root_.solution (M : ℕ) (a : Jet R (Fin 1 × Fin d) M) : diag d M (sumJ d M a) = sc M 2 a := by
  have : (diag (R := R) d M).comp (sumJ d M) = sc M 2 :=
    jet_ext' fun p => by rw [AlgHom.comp_apply, sumJ_alt, map_add, diag_alt_alt, diag_alt_alt, scale_jet_variable, fin_one_pair_eq_local, two_smul]
  exact DFunLike.congr_fun this a
end Formalism.MainNotions.ModuliIntegralCharts.H1.ExpUniqLoc
