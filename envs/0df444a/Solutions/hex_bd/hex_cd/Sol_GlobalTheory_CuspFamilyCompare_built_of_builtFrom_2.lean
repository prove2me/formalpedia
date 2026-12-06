-- Prove2me | solution 2 for GlobalTheory.CuspFamilyCompare.built_of_builtFrom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:03:36.793942+00:00
-- url     : https://prove2.me/submissions/7e4db02a-cd31-4b7d-8df0-10a9d42173bb

import Mathlib
import Definitions.hex_ff.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_PairingSsNu
import Definitions.hex_70.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_MonomialNorms
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
import Definitions.hex_34.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SplitTorusToAbelianVarietyConst
import Definitions.hex_0d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsSmulPtSmulPt
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_ef.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsLocalRingDual
import Definitions.hex_1f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcDatumArcLieBasis
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_ab.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InputExistsOfMemberExists
import Theorems.hex_80.hex_9e.Thm_GlobalTheory_CuspFamilyCompare_exists_integral_point
import Theorems.hex_2d.hex_97.Thm_GlobalTheory_CuspFamilyCompare_exists_keyPB_of_same
import Theorems.hex_08.hex_d3.Thm_GlobalTheory_CuspFamilyCompare_fibre_transport
import Theorems.hex_b9.hex_af.Thm_GlobalTheory_CuspFamilyCompare_letters_tangent
import Theorems.hex_b3.hex_41.Thm_GlobalTheory_CuspFamilyCompare_separates_iff
import Theorems.hex_10.hex_ce.Thm_GlobalTheory_CuspFamilyCompare_trace_cast
import Theorems.hex_3b.hex_51.Thm_GlobalTheory_CuspFamilyCompare_letters_iff
import Theorems.hex_62.hex_91.Thm_GlobalTheory_CuspFamilyCompare_fibre_of_same
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_26.hex_a5.Thm_GlobalTheory_ArcQ_arcDatum_arcLieBasis
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj Formalism.L2.Pj.QAt Formalism.L2.Pj.abelian₂ Formalism.L2.LamCM Formalism.MainNotions Formalism.BasicNotions
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke
open GlobalTheory GlobalTheory.CuspFamilyCompare
variable {D : D7} {T : Core D} {j : ℕ}
variable {n' : ℕ} {La c₁ : ℝ}
set_option maxHeartbeats 1600000
namespace GlobalTheory.CuspFamilyCompare
theorem _root_.solution (h1 : Out.Laws) (h2 : Out.Laws2) {o : MonomialNorms.CMObj T j} {d : ArcDatumAt T j o.fld}
    {ψ : letI := T.Q.H.starRing; d.a.D₀.P.A.left ⟶ o.xB.P.A.left} {ξ : Module.Dual ℤ d.a.D₀.X}
    {χ₀ : d.a.D₀.X × d.a.D₀.X →₀ ℤ} (h : SemisimplePairingSeparation.BuiltFrom n' La c₁ o d ψ ξ χ₀) :
    letI := T.Q.H.starRing
    ∃ x φ, MonomialNorms.Built n' La c₁ (withFibre o x φ) d ξ (SemisimplePairingSeparation.ssNu D.host.E T.Q.l.M ξ χ₀) (ψ ≫ o.φB) := by
  letI := T.Q.H.starRing
  obtain ⟨⟨hn, hg, hs, hact, hrk, hξ, ⟨hc, hτ⟩, hsep, htr⟩, hlet, harc⟩ := h
  obtain ⟨g1, g2, v, hv, e, hve, hk⟩ := exists_keyPB_of_same _ d.a.D₀ d.th o.xB ψ hs
  have hp := fibre_of_same hg hs
  have ht := letters_tangent _ _ _ _ _ n' _ La o d.a d.th ψ ξ d.e hg hs hlet
  have hl := (letters_iff o d ξ ψ _ rfl hp.1 hg.2.2.2.2.1.1.1.w hg.2.2.2.2.2.1.1.1.w).2 hlet
  obtain ⟨he, w, hψ, hw, -⟩ := hs
  obtain ⟨f1, f2, f3, f4⟩ := fibre_transport _ o.B o.xB ⟨d.a.D₀.P, g1, d.a.D₀.rig, d.a.D₀.rig_gen, d.th, g2, v, hv⟩ o.φB ψ e
    o.Tl o.LamL hψ ⟨w, hw⟩ hve hk
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23⟩ := hg
  have := o.B.isAb.proper
  refine ⟨⟨d.a.D₀.P, g1, d.a.D₀.rig, d.a.D₀.rig_gen, d.th, g2, v, hv⟩, ψ ≫ o.φB,
    ⟨a1, a2, a3, f1 a4, a5, a6, a7, a8, e.trans a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
      fun p => f2 p (a21 p), fun σ => f3 σ (a22 σ), fun p => f4 p (a23 p)⟩,
    ⟨g1, g2, v, hv, rfl⟩, HEq.rfl, fun x => (hact x).trans (Category.assoc _ _ _).symm, fun y => ?_, hrk, hξ, hn, hc, hτ,
    (separates_iff T.Q.H d.a.be_symm d.a.be_adj _ _).2 ⟨χ₀, rfl, hsep⟩, (trace_cast _).symm.trans_le htr, hl,
    GlobalTheory.ArcQ.arcDatum_arcLieBasis h1 h2 _ _ _ _ _ _ _
      ⟨d.Wp, d.Y, d.a, d.χ, d.W, d.e, d.yF, d.th, d.arcDatum_isArc_point_basis, d.isArc3, d.μ, d.jj⟩ ht, harc⟩
  refine exists_integral_point _ o.B.A this _ ?_
  rw [Category.assoc, hp.1.w, ← Category.assoc, Over.w]
  exact Category.id_comp _
end GlobalTheory.CuspFamilyCompare
