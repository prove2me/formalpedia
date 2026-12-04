-- Prove2me | solution 1 for GlobalTheory.ShortValueCompare.shortValAt_iff_locVal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:36:04.308011+00:00
-- url     : https://prove2.me/submissions/7f026e54-b284-46be-b001-d1b418286ae7

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_9c.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_NormFactorThetaValue
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulMemOfMemSpan
import Definitions.hex_0c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdmissibleFalseIffFirstInvariant
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_06.hex_be.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalNormalisedMulByNatPullbackIso
import Definitions.hex_d3.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ModuliUnivEtaKilled
import Definitions.hex_81.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsTranslationSectionsUniversalObject
import Definitions.hex_13.hex_08.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InZhGeoInjStable
import Definitions.hex_83.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIsotropicGroupLatticeClassRepresentatives
import Definitions.hex_ca.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPowLeHalfPart
import Theorems.hex_10.hex_e5.Thm_GlobalTheory_ShortValueCompare_isTwoLifts_iff
import Theorems.hex_6f.hex_26.Thm_GlobalTheory_ShortValueCompare_inZh_iff
import Theorems.hex_ab.hex_33.Thm_GlobalTheory_ShortValueCompare_isDivPt_iff
import Theorems.hex_07.hex_a7.Thm_GlobalTheory_ShortValueCompare_levPtCl_pow
import Theorems.hex_b5.hex_0e.Thm_GlobalTheory_ShortValueCompare_splitsZ_iff_of_card
import Theorems.hex_f3.hex_07.Thm_GlobalTheory_ShortValueCompare_card_of_splitsZ
import Theorems.hex_51.hex_9a.Thm_GlobalTheory_ShortValueCompare_sum_eq
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_ca.hex_35.Thm_GlobalTheory_IndefiniteRowSideFullHecke_NormFactorThetaValue_one_inZ
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_69.hex_aa.Thm_GlobalTheory_ShortDatumEq_levPt_levRep
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_20.hex_33.Thm_GlobalTheory_UnivPol_pol_A
import Theorems.hex_8a.hex_2f.Thm_GlobalTheory_UnivPol_pol_L
import Theorems.hex_bc.hex_08.Thm_GlobalTheory_UnivPol_pol_g
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_72.hex_5c.Thm_GlobalTheory_exists_isVtOver_and_existsUnique_isUUOver
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.UnivPol.pol_A
attribute [local simp] GlobalTheory.UnivPol.pol_L
attribute [local simp] GlobalTheory.UnivPol.pol_g
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShortValueCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleHarmonicLattice GlobalTheory.IndefiniteRowSideFullHecke.LevelSpanSeparation GlobalTheory.IndefiniteRowSideFullHecke.NormFactorThetaValue GlobalTheory.GenusLatCompare
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
namespace GlobalTheory.ShortValueCompare
theorem _root_.solution (nab : NabV Xo c) {S : Type} [CommRing S] [Algebra c.F S] (y : FrPt Xo c S)
    {n N : ℕ} {Λ : Lat E n} (hs : Λ.SelfDual) (h : Λ.Admissible l.M N) (β : c.F)
    (w : (Fin n → LevQ Dw l) → c.F) (P : MvPolynomial (LtN Dw n) c.F) (v : S) :
    ShortValAt Xo c nab w (toGen Λ) β N P y v ↔ LocVal Xo c nab y h β (normCoef c w) P v := by
  have hN : N ≠ 0 := h.1.pos.ne'
  have hsq : ∀ {T : Over Xo.X} {t t' : T ⟶ Xo.univ.t.G}, t ^ N = 1 → t' ^ N = t → t' ^ (N ^ 2) = 1 :=
    fun h1 h2 => by rw [sq, pow_mul, h2, h1]
  constructor
  · rintro ⟨S', _, _, φ, y', z, tp, F, hφ, hy, hz, hg, ht, hF, hv⟩
    simp only [ShortDatumEq.levPt_levRep] at ht
    exact ⟨S', _, _, φ, y', hφ, hy, _, z, tp, F, (splitsZ_iff_of_card Xo hs h _ z).2 ⟨hz, hg⟩,
      fun q b => (isDivPt_iff Xo hN (levPtCl_pow Xo h.2.1 _ _) _).1 (ht q b),
      fun q i b => (isTwoLifts_iff _ _ _ _ _ _ _).2
        ⟨h.1, (hz i).1 b, hsq (levPtCl_pow Xo h.2.1 _ _) (ht q b).1, hF q i b⟩,
      hv.trans (sum_eq c Λ N β w P _)⟩
  · rintro ⟨S', _, _, φ, y', hφ, hy, r, z, tp, F, hz, ht, hF, hv⟩
    have ht' : ∀ q b, tp q b ^ N = levPt Xo y'.x (levRep (q b)) ∧ ∃ j : ℕ, KilledBy Xo (l.Mb ^ j) (tp q b) :=
      fun q b => by
        rw [ShortDatumEq.levPt_levRep]
        exact (isDivPt_iff Xo hN (levPtCl_pow Xo h.2.1 _ _) _).2 (ht q b)
    rcases subsingleton_or_nontrivial S' with h0 | h0
    ·
      choose G hG using fun q b => ((exists_isVtOver_and_existsUnique_isUUOver abelianSchemeLaws_all.1 E H Dw l Xo N
        h.1 _ y'.s).2 1 (tp q b) (one_pow _) (hsq (levPtCl_pow Xo h.2.1 _ _) (ht q b).1)).exists
      exact ⟨S', _, _, φ, y', fun _ _ => 1, tp, fun q _ b => G q b, hφ, hy,
        fun _ => (inZh_iff Xo h _).2 (one_inZ Xo h), fun k _ ψ => (not_subsingleton k ψ.codomain_trivial).elim,
        ht', fun q _ b => hG q b, Subsingleton.elim _ _⟩
    · obtain rfl := card_of_splitsZ Xo hs h hz
      obtain ⟨h1, h2⟩ := (splitsZ_iff_of_card Xo hs h _ z).1 hz
      exact ⟨S', _, _, φ, y', z, tp, F, hφ, hy, h1, h2, ht',
        fun q i b => ((isTwoLifts_iff _ _ _ _ _ _ _).1 (hF q i b)).2.2.2, hv.trans (sum_eq c Λ N β w P _).symm⟩
end GlobalTheory.ShortValueCompare
