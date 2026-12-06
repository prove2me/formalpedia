-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.MemChart.chart_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:33:06.515544+00:00
-- url     : https://prove2.me/submissions/861130df-fd03-4dd9-aecb-e37300958924

import Mathlib
import Definitions.hex_d7.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SetStab
import Definitions.hex_3d.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPDivOfUnit
import Definitions.hex_3e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsDefiniteLaws
import Definitions.hex_cd.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoordsStatement
import Definitions.hex_6d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DecoratedLatticeDiagonalBasePointMulStatement
import Definitions.hex_d9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryDiagonalBasePointLevelPrimeStatement
import Definitions.hex_85.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CouplingCosetInFramesEqIffReductionEqStatement
import Definitions.hex_d2.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnPointEqOfDecoAndCosetReductionStatement
import Definitions.hex_9d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCouplingCosetWithGivenReductionStatement
import Definitions.hex_14.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdelicPointDecoratedLatticeAllTwistsStatement
import Definitions.hex_95.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMemberStepCharts
import Theorems.hex_1d.hex_ac.Thm_GlobalTheory_Mem_Col2_MemChart_ufGL_ratHom
import Theorems.hex_93.hex_00.Thm_GlobalTheory_Mem_Col2_MemChart_ufGL_mem
import Theorems.hex_4d.hex_1e.Thm_GlobalTheory_Mem_Col2_MemChart_ufGL_inj
import Theorems.hex_e8.hex_f5.Thm_GlobalTheory_Mem_Col2_MemChart_cls_dia
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a9.hex_74.Thm_Formalism_L2_Col_IsOver_conj
import Theorems.hex_ab.hex_7f.Thm_Formalism_L2_Col_adToCls_injective
import Theorems.hex_62.hex_d3.Thm_Formalism_L2_Col_adToCls_mk
import Theorems.hex_62.hex_74.Thm_Formalism_L2_Col_decoRaw_carries
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_ThetaConj_IsLat_conj
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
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
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.MemChart
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] {ST SG : Finset (Pl E)}
namespace GlobalTheory.Mem.Col2.MemChart
theorem _root_.solution (Hw : ∀ w : SG, Subgroup (GL (Fin n) (𝓞 E ⧸ w.1.asIdeal))) {π : 𝓞 E} {T f : ℕ}
    (hB : BasePi ST π) (hTπ : π * cO E π = (T : 𝓞 E)) (hST : ∀ P : Pl E, P ∈ ST ↔ π ∈ P.asIdeal)
    (hcard : ∀ P ∈ ST, Nat.card (𝓞 E ⧸ P.asIdeal) = T)
    (hSG : ∀ v : HeightOneSpectrum (𝓞 F), (T : 𝓞 F) ∈ v.asIdeal → v ∉ plUnder F SG)
    (hidx : (baseLb E n ST).toAddSubgroup.relIndex
      (Submodule.span (𝓞 E) (Formalism.BasicNotions.dualSet (hc.sig : E →+* E) (1 : Matrix (Fin n) (Fin n) E) (baseLb E n ST))).toAddSubgroup = T ^ (2 * f))
    (lam : (Subgroup.pi Set.univ Hw : Subgroup (GLG E n SG)) →* ℂˣ)
    (J : Matrix (Fin n) (Fin n) E) (hJ : J = 1) (bad : Set (HeightOneSpectrum (𝓞 F))) (hb : bad = plUnder F SG)
    {cl : Type} (stab : cl → Type) [∀ c, Group (stab c)] (lat : cl → Submodule (𝓞 E) (Fin n → E)) (c₀ : DiaG E ST)
    (s : cl → DecoSet E n ST SG) (y : cl → GL (Fin n) (AfE F E)) (hy : ∀ c, y c ∈ UAd hc n)
    (hd : ∀ c, (decoOf ST SG (y c)).dia c₀ = s c)
    (hs : Function.Bijective fun c => decoCls n ST SG (Subgroup.pi Set.univ Hw) (s c)) (hlat : ∀ c, lat c = (s c).1.L)
    (st : ∀ c, stab c →* GL (Fin n) E) (hinj : ∀ c, Function.Injective (st c))
    (hr : ∀ c γ, γ ∈ (st c).range ↔ ∃ g : UF E n × (Subgroup.pi Set.univ Hw : Subgroup (GLG E n SG)), ufGL E n g.1 = γ ∧ g • s c = s c) :
    ∃ (lev : StepLevel F E hc.sig J T f bad) (Y : cl → UPts hc.sig J (FiniteAdeleRing (𝓞 F) F))
      (SI : ∀ c, stab c →* UJ (hc.sig : E →+* E) J),
      Function.Bijective (fun c => (Quotient.mk'' (Y c) : Cls lev)) ∧
      (∀ c (x : Fin n → E ⊗[F] FiniteAdeleRing (𝓞 F) F),
        x ∈ latS (F := F) (FiniteAdeleRing (𝓞 F) F) (tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)) (lat c) ↔
        ((Y c).1⁻¹).1 *ᵥ x ∈ latS (F := F) (FiniteAdeleRing (𝓞 F) F)
          (tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)) lev.Lb) ∧
      (∀ c, Function.Injective (SI c)) ∧
      (∀ c (γ : UJ (hc.sig : E →+* E) J), γ ∈ (SI c).range ↔
        bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ.1 ∈ lev.U.map (MulAut.conj (Y c).1).toMonoidHom) ∧
      lev.Lb = baseLb E n ST ∧ lev.U = levU hc n ST SG (Subgroup.pi Set.univ Hw) ∧
      (∀ (x : lev.U) (h : x.1 ∈ levU hc n ST SG (Subgroup.pi Set.univ Hw)), lev.chi x = levTyp lam ⟨x.1, h⟩) ∧
      (∀ c, (Y c).1 = y c) ∧ ∀ c a, (SI c a).1 = st c a := by
  subst hJ hb
  have hm : ∀ c a, st c a ∈ URat hc n := fun c a => by
    obtain ⟨g, hg, -⟩ := (hr c _).1 ⟨a, rfl⟩
    rw [← hg]
    exact ufGL_mem hc n _
  have hd' : ∀ c, decoOf ST SG (y c) = (s c).dia c₀⁻¹ := fun c => by rw [← hd, rla_dia_inv']
  refine ⟨stepOf hc n Hw hB hTπ hST hcard hSG hidx lam, fun c => ⟨y c, hy c⟩, fun c => (st c).codRestrict _ (hm c), ?_, fun c x => ?_,
    fun c a b h => hinj c (congrArg Subtype.val h), fun c γ => ?_, rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  · have hA := adToCls_injective hc n ST SG (Subgroup.pi Set.univ Hw)
    have key : ∀ c, adToCls hc n ST SG (Subgroup.pi Set.univ Hw) (Quotient.mk'' (⟨y c, hy c⟩ : UAd hc n)) =
        decoCls n ST SG (Subgroup.pi Set.univ Hw) ((s c).dia c₀⁻¹) := fun c => by
      rw [adToCls_mk]
      exact congrArg _ (hd' c)
    constructor
    · intro c c' e
      have e' : (Quotient.mk'' (⟨y c, hy c⟩ : UAd hc n) : AdCl hc n ST SG (Subgroup.pi Set.univ Hw)) =
        Quotient.mk'' (⟨y c', hy c'⟩ : UAd hc n) := e
      have := congrArg (adToCls hc n ST SG (Subgroup.pi Set.univ Hw)) e'
      rw [key, key, cls_dia] at this
      exact hs.1 this
    · intro q
      induction q using Quotient.inductionOn' with
      | h x =>
        obtain ⟨c, hc'⟩ := hs.2 (decoCls n ST SG (Subgroup.pi Set.univ Hw) ((decoOf ST SG x.1).dia c₀))
        refine ⟨c, hA ?_⟩
        refine (key c).trans (Eq.trans ?_ (adToCls_mk hc n ST SG _ x).symm)
        rw [← cls_dia n _ c₀, rla_dia_inv]
        exact hc'
  · have h := decoRaw_carries hc n ST SG (hy c) x
    rw [← rlc_decoOf_val hc n ST SG (hy c), hd', DecoSet.dia_L, ← hlat] at h
    exact h
  · refine Iff.trans ?_ (stabRat_rangeD hc n ST SG (Subgroup.pi Set.univ Hw) c₀ (s c) ⟨y c, hy c⟩ (hd c) γ)
    rw [rla_mem_range_stabRat]
    refine Iff.trans (b := γ.1 ∈ (st c).range) ⟨fun ⟨a, h⟩ => ⟨a, congrArg Subtype.val h⟩, fun ⟨a, h⟩ => ⟨a, Subtype.ext h⟩⟩ ?_
    rw [hr]
    constructor
    · rintro ⟨⟨g, h⟩, e, hg⟩
      have : g = ratHom hc n γ := ufGL_inj hc n (e.trans (ufGL_ratHom hc n γ).symm)
      subst this
      exact ⟨h, hg⟩
    · rintro ⟨h, hg⟩
      exact ⟨(_, h), ufGL_ratHom hc n γ, hg⟩
end GlobalTheory.Mem.Col2.MemChart
