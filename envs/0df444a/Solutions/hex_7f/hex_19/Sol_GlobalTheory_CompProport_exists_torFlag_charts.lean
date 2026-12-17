-- Prove2me | solution 1 for GlobalTheory.CompProport.exists_torFlag_charts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:10:53.098479+00:00
-- url     : https://prove2.me/submissions/2f847d53-effa-42f8-b4ff-c1d342170cfb

import Mathlib
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_8e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CuspIso
import Definitions.hex_84.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Multiplier
import Definitions.hex_8e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagSpaceComponentSmoothProjectiveConnected
import Definitions.hex_c9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommonRestrIsoTens
import Definitions.hex_70.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeFormula
import Definitions.hex_68.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsBijectiveKappa
import Definitions.hex_de.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SysExOfPol
import Definitions.hex_0f.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefLineBundleWeightGapStatement
import Definitions.hex_90.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormsExtendVanishCompactifiedFlagSpaceStatement
import Definitions.hex_18.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanBdLeSpace
import Definitions.hex_e9.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyIntegralFlagModelOfSmoothCoefficientFiel
import Definitions.hex_f7.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PushInvertibleOfHasTheta
import Definitions.hex_25.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasFibrewiseNonvanishingThetaSectionOfSmoothMode
import Definitions.hex_bc.hex_c2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AdmissibleBaseChartRing_5c7cba666a6da6ed
import Definitions.hex_f1.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoExponentDivisorPullbackFlagCoverStatement
import Definitions.hex_16.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEffCartierCompl
import Theorems.hex_ff.hex_b5.Thm_GlobalTheory_CompHS_TorFlagEx_pushInvertible_of_hasTheta
import Theorems.hex_a3.hex_05.Thm_GlobalTheory_FlagMod_FieldFlag_nonempty_flagModel
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a0.hex_c1.Thm_GlobalTheory_MumfordChart_hasChart_iff
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_bf.hex_67.Thm_GlobalTheory_ThetaNormal_hasTheta_of_smooth
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS
open Filter
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompProport
open Formalism.BasicNotions Formalism.L2.Theta GlobalTheory.CovTop GlobalTheory.HSApp GlobalTheory.DegCmp
open GlobalTheory.Toroidal (genBd HasToricChart)
namespace GlobalTheory.CompProport
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
    {Dw : Datum H} (hr : 1 ≤ Dw.p + Dw.q) {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} (Y : Model Xo c (RingHom.id c.F))
    (hs : SmoothOfRelativeDimension Dw.dim Y.s) (hb : ReciprocityTheory.AnForm.R.FinalTheorems.Snc (LogKS.boundary Y))
    (hk : LogKS.HasLogKS Y.t Y.s (LogKS.interior Y)) (hc : ∀ x ∈ genBd Y, GlobalTheory.MumfordChart.HasChart Y x) :
    ∃ TF : TorFlag Xo c, ∀ x ∈ genBd TF.Y, HasToricChart TF.Y x :=
  ⟨⟨Y, hs, hb, hk, (GlobalTheory.FlagMod.FieldFlag.nonempty_flagModel E H Dw l Xo c Y hs (TorFlagEx.pushInvertible_of_hasTheta Y
    (GlobalTheory.ThetaNormal.hasTheta_of_smooth E H Dw hr l Xo c Y hs))).some⟩,
    fun x hx => (GlobalTheory.MumfordChart.hasChart_iff Y x).1 (hc x hx)⟩
end GlobalTheory.CompProport
