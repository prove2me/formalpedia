-- Prove2me | solution 1 for GlobalTheory.FrameTwistCompare.lin_comp1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:47:28.757675+00:00
-- url     : https://prove2.me/submissions/66b97d2a-fe08-4ca6-b02f-b78687c1ff3c

import Mathlib
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ScaledBilinearLog
import Definitions.hex_8b.hex_01.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndFrFix
import Definitions.hex_c4.hex_8f.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdSy
import Definitions.hex_1e.hex_ce.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThetaSwapFirstTwo
import Definitions.hex_05.hex_68.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PrimUniqPf
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_53.hex_fd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_IntegralFamilyPointZero
import Definitions.hex_8f.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_ExpLaw
import Definitions.hex_f2.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcExp
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_cc.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PsJetTwistedSeriesOfLeOne
import Theorems.hex_83.hex_56.Thm_GlobalTheory_FrameTwistCompare_lin_eq_coeff
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_36.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_cc_ev
import Theorems.hex_0e.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_pderiv_ev
import Theorems.hex_f7.hex_52.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_cc_ev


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
open GlobalTheory GlobalTheory.FrameTwistCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1 FGLaw FB)
open ReciprocityTheory.ChartRestriction.G.TB (dLin)
open ReciprocityTheory.ChartRestriction.G.TB.LogPf (logOf CZ)
open Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.CIndFrFix
open GlobalTheory.IndefiniteRowSideFullHecke.ScaledBilinearLog
attribute [local instance] Over.cartesianMonoidalCategory
open MvPowerSeries
variable {S : Type} [CommRing S]
variable {n d : ℕ}
variable {c : Fin d → Fin d → S} {P Q : Pt S n d}
variable [Algebra ℚ S]
omit [Algebra ℚ S]
namespace GlobalTheory.FrameTwistCompare
theorem _root_.solution (φ : Pt S 1 d) {a : Pt S n d} (ha : ∀ i, constantCoeff (a i) = 0) (v : Fin n × Fin d) (i : Fin d) :
    lin v (comp1 φ a i) = ∑ j, dLin φ i j * lin v (a j) := by
  have hz : CZ (![a] : Fin 1 → Pt S n d) := fun j i => by fin_cases j; exact ha i
  unfold comp1
  rw [lin, TB.LogPf.pderiv_ev hz, Fintype.sum_prod_type, Fin.sum_univ_one, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, TB.LogPf.cc_ev hz]
  congr 1
  exact lin_eq_coeff _ _
end GlobalTheory.FrameTwistCompare
