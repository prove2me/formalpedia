-- Prove2me | solution 1 for GlobalTheory.CarriedPart.witness_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:48:57.256516+00:00
-- url     : https://prove2.me/submissions/7f72193d-5fa8-4cb9-b8fc-40e8c57d735f

import Mathlib
import Definitions.hex_1a.hex_84.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodGeneric
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_af.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharacterisationPlacesPartsOfWeakStatement
import Definitions.hex_02.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PartsEqOfSameEigensystemThetaAdjointStatement
import Definitions.hex_a9.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaIntertwinesMatchedOperatorsStatement
import Definitions.hex_55.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalOperatorsFormsOnRankSpaceNormalStatement
import Definitions.hex_58.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealizationFamilyNormalOperatorsStatement
import Definitions.hex_82.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GoodProjectorUnitaryFormsModelLaws
import Definitions.hex_22.hex_84.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanImageMaxGenEigenspace
import Definitions.hex_e0.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLevelVectorGoodTypeStableSubspace
import Definitions.hex_08.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GoodFormsBaseLevelIffGoodProjection
import Definitions.hex_91.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RangeComplexPointsLevelFormsEqGoodForms
import Definitions.hex_e4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RationalZeroIffRationalSubspace
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_59.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsGoodRationalEigenformHittingCarriedPart
import Theorems.hex_54.hex_d9.Thm_GlobalTheory_CarriedPart_core_witness
import Theorems.hex_9f.hex_19.Thm_GlobalTheory_CarriedPart_parts_orth
import Theorems.hex_b4.hex_a5.Thm_GlobalTheory_CarriedPart_level_vector
import Theorems.hex_f3.hex_4e.Thm_Formalism_IndefR_Bridge_ClassPres_linInd
import Theorems.hex_ef.hex_dc.Thm_Formalism_IndefR_Links_Tw_linInd
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_18.hex_ae.Thm_GlobalTheory_Hk3_eH_laws
import Theorems.hex_28.hex_5a.Thm_GlobalTheory_QPosCompare_IsForm_linInd
import Theorems.hex_90.hex_71.Thm_GlobalTheory_QPosCompare_isForm_of_pres
import Theorems.hex_a7.hex_c1.Thm_GlobalTheory_T_realization_family_normal_operators
import Theorems.hex_02.hex_37.Thm_GlobalTheory_T_sphericalOperators_forms_on_rank_space_normal
import Theorems.hex_dd.hex_b1.Thm_GlobalTheory_T_theta_intertwines_matched_operators


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CarriedPart
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
set_option maxHeartbeats 2000000
open Formalism.L2.Col
namespace GlobalTheory.CarriedPart
theorem _root_.solution {I : Type} (R : RealDat D A Ks) (F : Face D A) (hCore : Core R F) (hSch : SchurAll R)
    (hirr : ∀ χ ∈ A.X, IsAbsIrrChar χ) (hG : GoodGeneric A.X F.P0 F.ψ0⁻¹)
    (SF : Finset (HeightOneSpectrum (𝓞 D.host.F))) (hSF : IsSF R SF) (j : Fin D.R.m)
    (op : I → Module.End D.what₂.LL (A.fam.L j A.μ0).S.Forms) (pl : I → Pl D.host.E) (cV cW : I → List ℤ →₀ ℂ)
    (hgood : ∀ i, Good R A.μ0 (pl i)) (hmat : ∀ i, MatchW R j A.μ0 (pl i) (cV i) (cW i))
    (hop : ∀ h, IsOpsV R j A.μ0 h → ∀ i x, R.jV j A.μ0 (op i x) = h (pl i) (cV i) (R.jV j A.μ0 x))
    (hc : PairComm op) (hs : SplitOver op) (Gd : Submodule D.what₂.LL (A.fam.L j A.μ0).S.Forms)
    (hGd : ∀ i, ∀ x ∈ Gd, op i x ∈ Gd)
    (hsep : ∀ c c', ∀ w ∈ Wcc R SF j c, ∀ w' ∈ Wcc R SF j c', LinearMap.adjoint (R.thG j A.μ0) w ≠ 0 →
      LinearMap.adjoint (R.thG j A.μ0) w' ≠ 0 → labW j pl cW c = labW j pl cW c' → Wcc R SF j c = Wcc R SF j c')
    (c : Pl D.host.E → List ℤ → ℂ) (hne : Wcc R SF j c ≠ ⊥)
    (hup : ∀ w, (R.HW j _).e w ∈ R.Wat j (sg0 D A) (R.levL F false (sg0 D A)) →
      LinearMap.adjoint (R.thG j A.μ0) w ∈ Submodule.span ℂ (R.jV j A.μ0 '' (Gd : Set (A.fam.L j A.μ0).S.Forms)))
    (hlam : ∃ l : ℂ, l ≠ 0 ∧ ∀ w ∈ Wcc R SF j c, R.thG j A.μ0 (LinearMap.adjoint (R.thG j A.μ0) w) = l • w) :
    ∃ (sy : I → D.what₂.LL) (x : (A.fam.L j A.μ0).S.Forms), x ∈ Gd ∧ (∀ i, op i x = sy i • x) ∧
      R.thG j A.μ0 (R.jV j A.μ0 x) ∈ Wcc R SF j c ∧ R.thG j A.μ0 (R.jV j A.μ0 x) ≠ 0 ∧
      labW j pl cW c = fun i => D.what₂.embLL (sy i) := by
  have hM := hCore.models
  refine Exists.elim (GlobalTheory.T.sphericalOperators_forms_on_rank_space_normal R F hCore hSch hirr SF hSF j) fun h hh => ?_
  have hOpsW := hh.1
  have hNorm := hh.2.1
  have hSup := hh.2.2.2.1
  have hStab := hh.2.2.2.2.1
  have hEv := hh.2.2.2.2.2.1
  have hLast := hh.2.2.2.2.2.2
  refine Exists.elim ((GlobalTheory.T.realization_family_normal_operators R F hCore.lev hCore.fam hCore.models).2 j A.μ0) fun hV hh' => ?_
  have hOpsV := hh'.1
  have hNormV := hh'.2
  have hsys := fun i => GlobalTheory.T.theta_intertwines_matched_operators R F hCore hSch hirr SF hSF j A.μ0 (pl i) (hgood i) (cV i) (cW i) (hmat i) hV hOpsV
  have hlaws := GlobalTheory.Hk3.eH_laws R F hCore hirr j
  have heH : ∀ c, ∀ x ∈ Wcc R SF j c, eH R j x = x := by
    intro c x hx
    have h1 : x ∈ LinearMap.range (eH R j) := by
      rw [← hSup]
      exact (le_iSup (fun c => Wcc R SF j c) c) hx
    refine Exists.elim h1 fun z hz => ?_
    rw [← hz]
    exact LinearMap.congr_fun hlaws.1 z
  refine Exists.elim (level_vector R F hCore hirr hG j (Wcc R SF j c) (hStab c) hne (heH c)) fun w hw => ?_
  have hwU := hw.1
  have hw0 := hw.2.1
  have hwL := hw.2.2
  refine Exists.elim hlam fun l hl' => ?_
  have hl0 := hl'.1
  have hl := hl'.2
  have hIF : GlobalTheory.QPosCompare.IsForm (R.jV j A.μ0) :=
    GlobalTheory.QPosCompare.isForm_of_pres (R.B.L j A.μ0).pres (R.HV j A.μ0) (hM.HV j A.μ0) (R.jV j A.μ0) (hM.jV j A.μ0)
  haveI : FiniteDimensional D.what₂.LL (A.fam.L j A.μ0).S.Forms := Module.Finite.of_basis (A.fam.L j A.μ0).S.basis
  refine core_witness (R.jV j A.μ0) (R.thG j A.μ0) (fun n v hv => hIF.linInd hv) op (fun i => hV (pl i) (cV i))
    (fun i => h (pl i) (cW i)) (hop hV hOpsV) hc hs Gd hGd (fun i => ?_) (fun i y => (hsys i).1 h hOpsW y) (Wcc R SF j)
    (fun c => labW j pl cW c) (fun c i v hv => hEv c (pl i) (hgood i) _ v hv) (fun c i v hv => ⟨evC (Wc D j) (pl i) (c (pl i)) (dualC (Finsupp.mapRange star (star_zero ℂ) (cW i))), ?_⟩)
    (fun c i w hw => (hsys i).2 c w hw) (parts_orth R SF j h hNorm heH hEv hLast) (fun y => ?_) hsep c hwU (hup w hwL) ?_
  · rw [hNormV.2 _ (hgood i)]
    exact hNormV.1 (pl i) (pl i) (hgood i) (hgood i) (cV i) _
  · rw [hNorm.2 _ (hgood i)]
    exact hEv c (pl i) (hgood i) _ v hv
  · rw [hSup]
    exact ⟨_, hlaws.2.2.2 A.μ0 y⟩
  · rw [hl w hwU]
    exact smul_ne_zero hl0 hw0
end GlobalTheory.CarriedPart
