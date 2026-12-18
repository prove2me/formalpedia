-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Ar_OrLinked_omP_ext__4e17c8704cd3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T22:38:45.623509+00:00
-- url     : https://prove2.me/submissions/914b0a78-8eaf-43de-bad0-bf3837fcc4ac

import Mathlib
import Definitions.hex_db.hex_23.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TowerOrigin
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_42.hex_ab.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SplitComps
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_0f.hex_31.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ArMonoReline
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSpecializesBijective
import Definitions.hex_69.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarCommonCoverStatement
import Definitions.hex_b5.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptFieldExtensionStatement
import Definitions.hex_7f.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentTwistLatticeCompat
import Definitions.hex_a7.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentTwistAutomorphism
import Definitions.hex_26.hex_13.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HodgeComponentFactorPointStatement
import Definitions.hex_64.hex_71.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCompFieldExtension
import Definitions.hex_1d.hex_10.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FullTorsionIntegrallyClosed
import Definitions.hex_0a.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FullTorsionIntegrallyClosedStatement
import Definitions.hex_da.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OmegaLatticeDominantCompatStatement
import Definitions.hex_cf.hex_13.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianSchemePointObjectStatement
import Definitions.hex_ab.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptFieldExtension
import Definitions.hex_fe.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProperSemiAbelianFamily
import Definitions.hex_db.hex_71.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RootOriginComparisonSubset
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_c9.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_BT_CharMul_pull
import Theorems.hex_1e.hex_f1.Thm_GlobalTheory_CompanionTheory_Ar_HFlag_exists_adjoint
import Theorems.hex_c6.hex_af.Thm_GlobalTheory_CompanionTheory_Ar_HFlag_isVBOn_mono
import Theorems.hex_24.hex_5e.Thm_GlobalTheory_CompanionTheory_Ar_HFlag_li_of_adjoint
import Theorems.hex_db.hex_17.Thm_GlobalTheory_CompanionTheory_Ar_HcptPull_noeth_stalk
import Theorems.hex_19.hex_ea.Thm_GlobalTheory_CompanionTheory_Ar_HcptPull_pull_eq
import Theorems.hex_83.hex_77.Thm_GlobalTheory_CompanionTheory_Ar_LatModel_dominates_regAt
import Theorems.hex_e5.hex_d3.Thm_GlobalTheory_CompanionTheory_Ar_LatModel_dominates_spec
import Theorems.hex_cb.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_IsGrNorm_pos
import Theorems.hex_e4.hex_8e.Thm_GlobalTheory_CompanionTheory_Ar_OmLinkK_genWeil_trivial
import Theorems.hex_41.hex_7c.Thm_GlobalTheory_CompanionTheory_Ar_OmLink_genWeil_trivial
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_31.hex_58.Thm_GlobalTheory_HeckeTate_exists_adjoint
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_d1.hex_a0.Thm_GlobalTheory_SS_Dil_tors
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_25.hex_27.Thm_GlobalTheory_T_abelian_scheme_point_object
import Theorems.hex_c3.hex_35.Thm_GlobalTheory_T_eigen_lattice_constant_rank
import Theorems.hex_45.hex_6e.Thm_GlobalTheory_T_full_torsion_integrally_closed
import Theorems.hex_33.hex_f5.Thm_GlobalTheory_T_hodge_tate_weil_pullback
import Theorems.hex_53.hex_87.Thm_GlobalTheory_T_lattice_vector_bundle_pullback
import Theorems.hex_a6.hex_d3.Thm_GlobalTheory_T_lie_lattice_dominant_compat
import Theorems.hex_cf.hex_e0.Thm_GlobalTheory_T_normal_cpt_iff_normal_scheme
import Theorems.hex_48.hex_77.Thm_GlobalTheory_T_omega_lattice_dominant_compat
import Theorems.hex_7a.hex_a8.Thm_GlobalTheory_T_regAt_noetherian_model_noetherian
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_ba.hex_b3.Thm_GlobalTheory_ZJ_GenericInv_pull_eq
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_2e.hex_df.Thm_PositivityTheory_HtPt_Htat_SeparatedTensorPullback_pull
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open MvPolynomial Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ IsPullHerm blockFnField)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter (pullHerm)
open GlobalTheory.CompanionTheory.Ar.Num
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.OrLinked
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}
namespace GlobalTheory.CompanionTheory.Ar.OrLinked
theorem _root_.solution {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {S : Finset ℕ} {Ω Ω' : Type} [Field Ω] [CharZero Ω]
    [Field Ω'] [CharZero Ω'] (i : Ω →+* Ω') {K K' : Type} [Fintype K] [Fintype K'] {J : K → Type} {J' : K' → Type}
    [∀ k, Fintype (J k)] [∀ k, Fintype (J' k)] {y : (Σ k, J k) → Ω} {y' : (Σ k, J' k) → Ω'} (A : HodgeCpt Y S y)
    (A' : HodgeCpt Y S y') (g : A'.X ⟶ A.X) (m : SABMap A'.t A.t g) (j₁ : A.Li →+ A'.Li) (y₀ : Sp Ω ⟶ Xo.XF c)
    (p : ℕ) (hp : p ∈ S) (hd : GlobalTheory.CompanionTheory.Ar.Dominates A'.ξ A.ξ g i) (hf : A'.f = g ≫ A.f) (hR : A'.R = A.R)
    (hext : IsExtOver i j₁) (hpt : ∀ v, (A'.M.pt (j₁ v)).left ≫ m.φ = spMap (dualMap i) ≫ (A.M.pt v).left)
    (hy : A.ξ ≫ A.f = y₀ ≫ Y.j)
    (h : (HT.omP A p).IsVBOn {q | InFibre A.ξ p q} (Module.finrank Ω A.Li) ⊤) :
    (HT.omP A' p).IsVBOn {q | InFibre A'.ξ p q} (Module.finrank Ω' A'.Li) ⊤ := by
  classical
  have hN : 0 < p ^ A.R p := pow_pos (A.S_prime p hp).pos _
  have hn : p ^ A.R p ≠ 0 := hN.ne'
  have hy' : A'.ξ ≫ A'.f = (spMap i ≫ y₀) ≫ Y.j := by
    have hd' : A'.ξ ≫ g = spMap i ≫ A.ξ := hd
    rw [hf, ← Category.assoc, hd', Category.assoc, hy, Category.assoc]
  have hfd : FiniteDimensional Ω A.Li :=
    (GlobalTheory.T.eigen_lattice_constant_rank E H D l Xo c Y A.X Ω A.ξ A.f y₀ A.t A.m A.Li A.M A.ρ A.cst hy A.cst_over A.act).1
  obtain ⟨-, hspan, -⟩ := GlobalTheory.T.lie_lattice_dominant_compat A.X A'.X Ω Ω' A.ξ A'.ξ g i A.t.G A'.t.G m.φ A.Li A'.Li A.M A'.M j₁
    A.tie.gen A'.tie.gen hd m.cart A.t.semi.smooth hpt
  obtain ⟨hrk, jd, hadj, hsm, hjs⟩ := HFlag.exists_adjoint hext hspan
  obtain ⟨s0, o, ⟨m0⟩⟩ := GlobalTheory.T.abelian_scheme_point_object E H D l Xo c _ _ Y A.X A.f A.t A.m Ω A.ξ y₀ hy
  obtain ⟨s0', o', ⟨m0'⟩⟩ := GlobalTheory.T.abelian_scheme_point_object E H D l Xo c _ _ Y A'.X A'.f A'.t A'.m Ω' A'.ξ (spMap i ≫ y₀) hy'
  have := ((GlobalTheory.T.regAt_noetherian_model_noetherian _ Ω A.ξ ℤ _ _ A.tie).2 A.all).1
  have := ((GlobalTheory.T.regAt_noetherian_model_noetherian _ Ω' A'.ξ ℤ _ _ A'.tie).2 A'.all).1
  have htors' : FullTorsion A'.t.G A'.ξ (p ^ A.R p) := by
    have := A'.tors p hp
    rwa [hR] at this
  have key : A'.M.htOm A'.t.PP.L (p ^ A.R p) = (A.M.htOm A.t.PP.L (p ^ A.R p)).pull A'.ξ g jd := by
    rcases Nat.eq_zero_or_pos (D.p + D.q) with hpq | hpq
    · exact (GlobalTheory.T.hodge_tate_weil_pullback A.X Ω A.ξ A.tie.gen ((GlobalTheory.T.normal_cpt_iff_normal_scheme _ Ω A.ξ A.tie.gen A.all).2.2 A.normal) A.t.G A.t.semi
        A.t.PP.L _ (Nat.one_le_iff_ne_zero.2 hn) (A.tors p hp) _ (OmLink.genWeil_trivial o A.t m0 hN hpq) A.Li A.M A'.X Ω' A'.ξ A'.tie.gen
        ((GlobalTheory.T.normal_cpt_iff_normal_scheme _ Ω' A'.ξ A'.tie.gen A'.all).2.2 A'.normal) g i hd A'.t.G m.φ m.cart A'.t.PP.L _
        (OmLink.genWeil_trivial o' A'.t m0' hN hpq) A'.Li A'.M j₁ jd hpt hadj).1
    · funext p'
      have hsp : genPt A.ξ ⤳ g p'.1 := LatModel.dominates_spec hd p'
      have hnoeth := (GlobalTheory.T.regAt_noetherian_model_noetherian A.X Ω A.ξ ℤ _ _ A.tie).1
      have hnoeth' := (GlobalTheory.T.regAt_noetherian_model_noetherian A'.X Ω' A'.ξ ℤ _ _ A'.tie).1
      have hc1 : IsIntegrallyClosed (A.X.presheaf.stalk (g p'.1)) := (A.normal _).2
      have hn1 : IsNoetherianRing (A.X.presheaf.stalk (g p'.1)) :=
        HcptPull.noeth_stalk A.tie.gen ⟨g p'.1, hsp⟩ (hnoeth _)
      have h1 := GlobalTheory.T.full_torsion_integrally_closed E H D l (KA l) (baseKA l) A.X Ω A.ξ s0 o A.t m0 A.Li A.M (p ^ A.R p) ⟨g p'.1, hsp⟩
        A.tie.gen hN (A.tors p hp) hc1 hn1
      have h1' := GlobalTheory.T.full_torsion_integrally_closed E H D l (KA l) (baseKA l) A'.X Ω' A'.ξ s0' o' A'.t m0' A'.Li A'.M (p ^ A.R p) p'
        A'.tie.gen hN htors' (A'.normal _).2 (HcptPull.noeth_stalk A'.tie.gen _ (hnoeth' _))
      have h2 := GlobalTheory.T.omega_lattice_dominant_compat A.X A'.X Ω Ω' A.ξ A'.ξ g i A.t.G A'.t.G m.φ A.Li A'.Li A.M A'.M j₁ A.tie.gen
        A'.tie.gen hd m.cart A.t.semi.smooth hpt jd hadj (p ^ A.R p) hN p' hsp hc1 hn1 (h1.2.1 hpq) h1.1
      rw [h1'.2.2, h2, HcptPull.pull_eq A'.ξ g _ jd p' hsp, HcptPull.pull_eq A'.ξ g _ jd p' hsp, h1.2.2]
  have h2 := GlobalTheory.T.lattice_vector_bundle_pullback A.X Ω A.ξ (Module.Dual Ω A.Li) A'.X Ω' A'.ξ g i (Module.Dual Ω' A'.Li) jd (HT.omP A p)
    {q | InFibre A.ξ p q} _ ⊤ hd hsm (fun _ _ hb => HFlag.li_of_adjoint j₁ jd hadj hb) h
  have key' : HT.omP A' p = (HT.omP A p).pull A'.ξ g jd := by
    show A'.M.htOm A'.t.PP.L (p ^ A'.R p) = _
    rw [hR]
    exact key
  rw [← key', hjs, ← hrk] at h2
  refine HFlag.isVBOn_mono (fun q hq => ?_) h2
  refine ⟨LatModel.dominates_spec hd q, fun hu => hq ?_⟩
  have hu' : unitAt A.ξ ⟨g q.1, LatModel.dominates_spec hd q⟩ (p : Ω) := hu
  have e1 : (p : Ω') = i (p : Ω) := (map_natCast i p).symm
  have e2 : (p : Ω')⁻¹ = i (p : Ω)⁻¹ := by rw [map_inv₀, map_natCast]
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; exact (map_ne_zero i).2 hu'.1
  · rw [e1]; exact LatModel.dominates_regAt hd q _ hu'.2.1
  · rw [e2]; exact LatModel.dominates_regAt hd q _ hu'.2.2
end GlobalTheory.CompanionTheory.Ar.OrLinked
