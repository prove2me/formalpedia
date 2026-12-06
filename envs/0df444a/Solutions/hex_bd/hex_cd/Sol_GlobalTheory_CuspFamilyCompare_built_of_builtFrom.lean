-- Prove2me | solution 1 for GlobalTheory.CuspFamilyCompare.built_of_builtFrom
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:53:55.165181+00:00
-- url     : https://prove2.me/submissions/3d8108d2-0f1f-41fb-8374-a28fbab14b1f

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
import Theorems.hex_61.hex_90.Thm_Formalism_L2_Pj_QAt_arcS_pin
import Theorems.hex_3c.hex_84.Thm_GlobalTheory_ArcConst_algebraMap_injective
import Theorems.hex_99.hex_5e.Thm_GlobalTheory_ArcConst_isDomain
import Theorems.hex_db.hex_50.Thm_GlobalTheory_ArcQ_DatumBasis_comb_iff
import Theorems.hex_43.hex_9c.Thm_GlobalTheory_ArcQ_DatumBasis_eigBasis_descent
import Theorems.hex_12.hex_43.Thm_GlobalTheory_ArcQ_DatumBasis_eig_iff
import Theorems.hex_e4.hex_b3.Thm_GlobalTheory_ArcQ_DatumBasis_tan_iff
import Theorems.hex_55.hex_df.Thm_GlobalTheory_ArcQ_DatumBasis_tangent_of_bc
import Theorems.hex_a3.hex_9b.Thm_GlobalTheory_ConstLie_exists_const_basis
import Theorems.hex_ab.hex_bc.Thm_GlobalTheory_ConstLie_main
import Theorems.hex_93.hex_d2.Thm_GlobalTheory_ConstLin_lieImg_iff_isLieComb
import Theorems.hex_80.hex_9e.Thm_GlobalTheory_CuspFamilyCompare_exists_integral_point
import Theorems.hex_2d.hex_97.Thm_GlobalTheory_CuspFamilyCompare_exists_keyPB_of_same
import Theorems.hex_62.hex_91.Thm_GlobalTheory_CuspFamilyCompare_fibre_of_same
import Theorems.hex_08.hex_d3.Thm_GlobalTheory_CuspFamilyCompare_fibre_transport
import Theorems.hex_3b.hex_51.Thm_GlobalTheory_CuspFamilyCompare_letters_iff
import Theorems.hex_b9.hex_af.Thm_GlobalTheory_CuspFamilyCompare_letters_tangent
import Theorems.hex_b3.hex_41.Thm_GlobalTheory_CuspFamilyCompare_separates_iff
import Theorems.hex_10.hex_ce.Thm_GlobalTheory_CuspFamilyCompare_trace_cast
import Theorems.hex_4b.hex_05.Thm_GlobalTheory_T_exists_normalForm_arcDatum_framedPoint_rootOfUnity
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1600000

section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open GlobalTheory.ArcQ.DatumBasis
theorem GlobalTheory.ArcQ.arcDatum_arcLieBasis : Out.Laws → Out.Laws2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (K₁ : Type) [Field K₁] [Algebra c.F K₁] (d : ArcDatum Xo c K₁), (∀ τ k, GtTanR (d.e τ k)) → ArcLieBasis d.W d.e := by
  intro hL hL2 E _ _ _ H Dw l Xo c K₁ _ _ d htan
  obtain ⟨ζ, -, -, -, hN, -⟩ := GlobalTheory.T.exists_normalForm_arcDatum_framedPoint_rootOfUnity hL hL2 E H Dw l Xo c K₁ d
  obtain ⟨y, hy, -⟩ := hN htan
  obtain ⟨-, G, m1, m2, -, -, -, -, -, -, h, -⟩ := hy
  choose v p hv hp1 hp2 hp3 using h
  let q : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → (epsR (ArcS Dw K₁) ⟶ G.G) := fun τ k => Over.homMk (p τ k) (hp3 τ k)
  have hq1 : ∀ τ k, (q τ k).left ≫ m1.φ = y.u τ k := hp1
  have hq2 : ∀ τ k, (q τ k).left ≫ m2.φ = spMap (dualMap (arcι Dw K₁)) ≫ (v τ k).left := hp2
  have hι : Function.Injective (arcι Dw K₁) := (GlobalTheory.ArcConst.algebraMap_injective Dw K₁).comp
    ((MvPolynomial.C_injective _ _).comp HahnSeries.ofPowerSeries_injective)
  have := GlobalTheory.ArcConst.isDomain Dw K₁
  have tq : ∀ τ k, IsTangent (q τ k) := fun τ k => (tan_iff m1 _).1 (hq1 τ k ▸ y.tan τ k)
  have tv : ∀ τ k, IsTangent (v τ k) := fun τ k => tangent_of_bc m2 hι (hq2 τ k) (tq τ k)
  obtain ⟨g, e₀, B, M, h₀, hB, hc, hM⟩ := GlobalTheory.ConstLie.exists_const_basis hL.globalFns E H Dw l Xo c _ _ d.Y K₁ _ _ d.χ d.W
  have hU : ∀ τ k, ∃ U : Fin g → K₁, IsLieComb (fun i => PowerSeries.C (R := K₁) (U i)) B (v τ k) := fun τ k => by
    obtain ⟨U, hU, -⟩ := hc (d.e τ k)
      (((GlobalTheory.ConstLie.main hL.globalFns E H Dw l Xo c _ _ d.Y K₁ _ _ d.χ d.W (d.e τ k)).2 _ (hv τ k)).2 (tv τ k))
    exact ⟨U, (GlobalTheory.ConstLin.lieImg_iff_isLieComb hL.globalFns E H Dw l Xo c _ _ d.Y K₁ _ _ d.χ d.W g U e₀ (d.e τ k) B (v τ k)
      (fun i => (h₀ i).2) hU).1 (hv τ k)⟩
  choose U hU using hU
  have eig : ∀ (τ : E →+* ℂ) (w : epsR (ArcS Dw K₁) ⟶ G.G), IsEigAt c τ (w.left ≫ m1.φ) ↔
      ∀ x : 𝓞 E, (w ≫ G.act.act x).left = spMap (epsScaleR (arcι Dw K₁
        (PowerSeries.C (R := K₁) (algebraMap c.F K₁ (embK c τ x))))) ≫ w.left :=
    fun τ w => forall_congr' fun x => by rw [← arcS_pin]; exact eig_iff m1 w x _
  refine ⟨v, hv, fun τ => ?_⟩
  have hu : y.u τ = fun k => (q τ k).left ≫ m1.φ := funext fun k => (hq1 τ k).symm
  obtain ⟨a₁, a₂⟩ := eigBasis_descent m2 hB hM (hU τ) (hq2 τ) (fun x => algebraMap c.F K₁ (embK c τ x))
    (fun k => (eig τ _).1 (hq1 τ k ▸ y.eig τ k)) fun w hw he =>
      (existsUnique_congr fun cf => by rw [hu]; exact comb_iff m1 (q τ) cf w).1
        (y.basis τ _ ((tan_iff m1 w).2 hw) ((eig τ w).2 he))
  exact ⟨fun k => ⟨tv τ k, a₁ k⟩, a₂⟩
end
end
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
theorem solution (h1 : Out.Laws) (h2 : Out.Laws2) {o : MonomialNorms.CMObj T j} {d : ArcDatumAt T j o.fld}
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
