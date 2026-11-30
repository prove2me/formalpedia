-- Prove2me | solution 1 for GlobalTheory.FrameTwistCompare.quad_ev_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:30:34.625576+00:00
-- url     : https://prove2.me/submissions/d446435b-53a7-49aa-a54d-552587639a73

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
import Theorems.hex_2e.hex_af.Thm_GlobalTheory_FrameTwistCompare_cc_bil
import Theorems.hex_8e.hex_f9.Thm_GlobalTheory_FrameTwistCompare_lin_bil
import Theorems.hex_ff.hex_db.Thm_GlobalTheory_FrameTwistCompare_quad_bil
import Theorems.hex_1b.hex_d7.Thm_GlobalTheory_FrameTwistCompare_quad_exp
import Theorems.hex_f4.hex_79.Thm_GlobalTheory_FrameTwistCompare_bilLog_eq_bil
import Theorems.hex_3f.hex_57.Thm_GlobalTheory_FrameTwistCompare_ev_bilL_eq
import Theorems.hex_3f.hex_24.Thm_GlobalTheory_FrameTwistCompare_cc_comp1_log
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_FrameTwistCompare_lin_comp1_log
import Theorems.hex_d7.hex_b0.Thm_GlobalTheory_FrameTwistCompare_ev_expP
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val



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
namespace GlobalTheory.FrameTwistCompare
theorem _root_.solution (G : FGLaw S d) (c : Fin d → Fin d → S) {a : Fin 2 → Pt S n d} (ha : CZ a)
    (v w : Fin n × Fin d) :
    quad v w (ev a (expP (-bilL G c))) =
      -∑ i, ∑ l, c i l * (lin v (a 0 i) * lin w (a 1 l) + lin w (a 0 i) * lin v (a 1 l)) := by
  have h0 := cc_comp1_log G (ha 0)
  have h1 := cc_comp1_log G (ha 1)
  rw [ev_expP G c ha, ev_bilL_eq G c ha, bilLog_eq_bil, quad_exp]
  · have := quad_bil (c := c) h0 h1 v w
    simp only [lin_comp1_log G (ha 0), lin_comp1_log G (ha 1)] at this
    rw [← this]
    simp [quad]
  · rw [map_neg, cc_bil h0, neg_zero]
  · have := lin_bil (c := c) h0 h1 w
    unfold lin at this ⊢
    rw [map_neg, map_neg, this, neg_zero]
end GlobalTheory.FrameTwistCompare
