-- Prove2me | solution 1 for GlobalTheory.ZH.GradedCharts.exists_sections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:13:10.817886+00:00
-- url     : https://prove2.me/submissions/6c3eba0c-4f5b-48ee-9ee4-e2aaa080fe21

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_e9.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisAdaptedToIdempotents
import Definitions.hex_28.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisLatticeNear
import Definitions.hex_9e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsMaximalComapMaximalIdealOO
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_4a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniqueIsRatio
import Definitions.hex_ae.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisedTestDimensionsAndSplitFibre
import Definitions.hex_a6.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNeZeroOfLe
import Definitions.hex_31.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LePreimageOpenPartIffTestCoordinates
import Definitions.hex_97.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomGenericPoint
import Definitions.hex_3e.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanRowsClassZeroEqInvariantStatement
import Definitions.hex_fc.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGeometricTestMapClassicalPointStatement
import Definitions.hex_7d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsoSpecialFibreTestGeometricTestStatement
import Definitions.hex_78.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorusActionWeightedChartsStatement
import Definitions.hex_ce.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LeOfClosedPoints
import Theorems.hex_62.hex_99.Thm_GlobalTheory_ZH_GradedCharts_crd_secPull
import Theorems.hex_df.hex_65.Thm_GlobalTheory_ZH_GradedCharts_crd_lin
import Theorems.hex_72.hex_8a.Thm_GlobalTheory_ZH_GradedCharts_isAffineOpen_lin
import Theorems.hex_b4.hex_e3.Thm_GlobalTheory_ZH_GradedCharts_le_of_closedPoints
import Theorems.hex_c0.hex_5e.Thm_GlobalTheory_ZH_GradedCharts_mem_G_iff
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_da.hex_41.Thm_GlobalTheory_Cartier_nonzeroLocus_secPull
import Theorems.hex_3d.hex_c5.Thm_GlobalTheory_Points_PtsOver_range_map
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_a2.hex_dc.Thm_GlobalTheory_SecRatio_existsUnique_isLin
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a7.hex_d8.Thm_GlobalTheory_ZH_CrdCalc_crd_exists
import Theorems.hex_47.hex_be.Thm_GlobalTheory_ZH_CrdCalc_crd_isUnit_iff
import Theorems.hex_e7.hex_82.Thm_GlobalTheory_ZH_CrdCalc_top_le_iff
import Theorems.hex_bc.hex_ff.Thm_GlobalTheory_ZH_CrdCalc_valR_spMap
import Theorems.hex_b0.hex_f3.Thm_GlobalTheory_ZH_FibreImm_crd_lin
import Theorems.hex_66.hex_c3.Thm_GlobalTheory_ZH_RatModel_range_eq_singleton
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_1c.hex_a8.Thm_GlobalTheory_nonzeroLocus_secPull
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_b2.hex_b6.Thm_GlobalTheory_realExtBilin_tmul
import Theorems.hex_b9.hex_81.Thm_GlobalTheory_realExt_tmul
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.realExtBilin_tmul
attribute [local simp] GlobalTheory.realExt_tmul
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.GradedCharts
open GlobalTheory.ProjSpace GlobalTheory.ZJ Matrix
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {M : RatModel o Ω}
  {U₀ : M.Z.Opens} {EE : M.Lat S.J}
namespace GlobalTheory.ZH.GradedCharts
theorem _root_.solution [ArithBase o Ω] (hB : BaseFacts S M U₀ EE) (Q : Clos ρ M U₀ EE) {l : Q.Λ}
    {A A' : Matrix S.J S.J Ω} (hAA : A' * A = 1) {T : AddSubgroup S.Gam} {wt : S.J → (T →+ ZMod S.N)}
    (hwt : ∀ i, (S.proj _ (wt i)).map (algebraMap o Ω) *ᵥ (A * Q.B l) i = (A * Q.B l) i)
    {W : M.Z.Opens} (hne : (W : Set M.Z).Nonempty) (hle : W ≤ Q.W l)
    (hO : ∀ x ∈ W, ∀ i j, A i j ∈ M.O x ∧ A' i j ∈ M.O x) {R : Type} [CommRing R] (t : Sp R ⟶ M.Z)
    [LocallyOfFiniteType t] (htW : ⊤ ≤ t ⁻¹ᵁ W) (hT : ∀ q, T = S.TT M (t q)) :
    ∃ (H : LB (pullback (Q.G.ι ≫ Q.P.hom) t)) (s : S.J → H.Sec),
      (∀ i, wt i = 0 → IsAffineOpen (nonzeroLocus (s i))) ∧ ⨆ i : {i // wt i = 0}, nonzeroLocus (s i.1) = ⊤ ∧
      ∀ (K : Type) [Field K] (x : Sp K ⟶ pullback (Q.G.ι ≫ Q.P.hom) t),
        ∃ x' : Sp K ⟶ (Q.P.hom ⁻¹ᵁ Q.W l).toScheme, x' ≫ (Q.P.hom ⁻¹ᵁ Q.W l).ι = x ≫ pullback.fst _ _ ≫ Q.G.ι ∧
          ∀ w, Crd (Q.O1.pull (Q.P.hom ⁻¹ᵁ Q.W l).ι) (Q.σ l) x' w →
            Crd H s x (A.map (M.val (x ≫ pullback.snd _ _ ≫ t)) *ᵥ w) := by
  have := M.sep
  have := Q.proper
  have := hB.jac
  have : IsAffineHom t := IsAffineHom.of_comp t M.s
  choose a ha using fun i j => (RatModel.mem_ringOn_iff_exists hne).1
    (RatModel.mem_ringOn.2 fun x hx => (hO x hx i j).1)
  obtain ⟨ξ, hξ⟩ : ∃ ξ : pullback Q.P.hom t ⟶ (Q.P.hom ⁻¹ᵁ Q.W l).toScheme,
      ξ ≫ (Q.P.hom ⁻¹ᵁ Q.W l).ι = pullback.fst _ _ :=
    ⟨IsOpenImmersion.lift _ _ (by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact (congrArg (fun q => q x ∈ Q.W l) (pullback.condition (f := Q.P.hom) (g := t))).mpr
        (hle (htW (Set.mem_univ (pullback.snd Q.P.hom t x))))), IsOpenImmersion.lift_fac _ _ _⟩
  have : IsAffineHom (ξ ≫ (Q.P.hom ⁻¹ᵁ Q.W l).ι) := by
    rw [hξ]
    exact isAffineHom_isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback _ _).flip inferInstance
  have : IsAffineHom ξ := IsAffineHom.of_comp ξ (Q.P.hom ⁻¹ᵁ Q.W l).ι
  choose s hs using fun i => (GlobalTheory.SecRatio.existsUnique_isLin (pullback.snd Q.P.hom t)
    (fun j => GlobalTheory.secPull (Q.σ l j) ξ) fun j => valR t W (a i j)).exists
  have haff : ∀ i, IsAffineOpen (nonzeroLocus (s i)) := fun i => isAffineOpen_lin (hs i) fun j => by
    rw [GlobalTheory.nonzeroLocus_secPull]
    exact ((Q.imm l).2 j trivial).1.preimage ξ
  have hcrd : ∀ (K : Type) [Field K] (x : Sp K ⟶ pullback Q.P.hom t) (w : S.J → K),
      Crd (Q.O1.pull (Q.P.hom ⁻¹ᵁ Q.W l).ι) (Q.σ l) (x ≫ ξ) w →
      Crd _ s x (A.map (M.val (x ≫ pullback.snd _ _ ≫ t)) *ᵥ w) := fun K _ x w hw => by
    obtain ⟨ψ, hψ⟩ : ∃ ψ : R →+* K, x ≫ pullback.snd Q.P.hom t = spMap ψ :=
      ⟨(Spec.preimage (x ≫ pullback.snd Q.P.hom t)).hom, (Spec.map_preimage _).symm⟩
    have h1 := crd_lin (a := Matrix.of fun i j => valR t W (a i j)) hs hψ (crd_secPull _ ξ x w hw)
    obtain ⟨h2, h3⟩ := CrdCalc.valR_spMap ψ t W htW
    have e : A.map (M.val (spMap ψ ≫ t)) = (Matrix.of fun i j => valR t W (a i j)).map ψ := by
      funext i j
      exact (RatModel.val_eq ((top_le_preimage_iff _ _).1 h2) (ha i j)).trans (h3 _)
    rwa [← Category.assoc, hψ, e]
  have : JacobsonSpace (pullback Q.P.hom t : Scheme.{0}) :=
    LocallyOfFiniteType.jacobsonSpace (pullback.snd Q.P.hom t ≫ t)
  have hcrit : ∀ q : (pullback Q.P.hom t : Scheme.{0}), IsClosed ({q} : Set (pullback Q.P.hom t : Scheme.{0})) →
      (q ∈ pullback.fst Q.P.hom t ⁻¹ᵁ Q.G ↔ ∃ i, wt i = 0 ∧ q ∈ nonzeroLocus (s i)) := fun q hq => by
    let x : Sp ((pullback Q.P.hom t).residueField q) ⟶ pullback Q.P.hom t := (pullback Q.P.hom t).fromSpecResidueField q
    have hx : ∀ U : (pullback Q.P.hom t).Opens, ⊤ ≤ x ⁻¹ᵁ U ↔ q ∈ U := fun U =>
      (CrdCalc.top_le_iff x U).trans (iff_of_eq (congrArg (· ∈ U) (Scheme.fromSpecResidueField_apply q _)))
    have e : (x ≫ ξ) ≫ (Q.P.hom ⁻¹ᵁ Q.W l).ι ≫ Q.P.hom = x ≫ pullback.snd _ _ ≫ t := by
      rw [Category.assoc, reassoc_of% hξ, pullback.condition]
    obtain ⟨w, hw⟩ := CrdCalc.crd_exists (LB.isLB_pull Q.isLB _) (Q.σ l) (x ≫ ξ)
    have h1 := mem_G_iff hB Q hAA hwt (x ≫ ξ) (z := t (pullback.snd Q.P.hom t q)) (by
        rw [e, RatModel.range_eq_singleton _ (IsLocalRing.closedPoint _)]
        exact congrArg (fun u => ({t (pullback.snd Q.P.hom t u)} : Set M.Z)) (Scheme.fromSpecResidueField_apply q _))
      ((pullback.snd Q.P.hom t ≫ t).closePoints_subset_preimage_closedPoints hq) (hT _)
      (hO _ (htW (Set.mem_univ _))) hw
    rw [Category.assoc, hξ, e] at h1
    refine (hx _).symm.trans (h1.trans (exists_congr fun i => and_congr_right fun _ => ?_))
    exact isUnit_iff_ne_zero.symm.trans ((CrdCalc.crd_isUnit_iff i (hcrd _ x w hw)).trans (hx _))
  let κ : pullback (Q.G.ι ≫ Q.P.hom) t ⟶ pullback Q.P.hom t :=
    pullback.map _ _ _ _ Q.G.ι (𝟙 _) (𝟙 _) (by simp) (by simp)
  have h1 : κ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ Q.G.ι := pullback.lift_fst _ _ _
  have h2 : κ ≫ pullback.snd _ _ = pullback.snd _ _ := (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  refine ⟨_, fun i => GlobalTheory.secPull (s i) κ, fun i hi => ?_, ?_, fun K _ x => ⟨(x ≫ κ) ≫ ξ, ?_, fun w hw => ?_⟩⟩
  · rw [GlobalTheory.nonzeroLocus_secPull]
    refine (haff i).preimage_of_isOpenImmersion κ
      ((le_of_closedPoints fun q hq h => (hcrit q hq).2 ⟨i, hi, h⟩).trans fun q hq => ?_)
    change q ∈ Set.range κ
    rw [Scheme.Pullback.range_map]
    exact ⟨⟨⟨_, hq⟩, rfl⟩, ⟨_, rfl⟩⟩
  · simp only [GlobalTheory.nonzeroLocus_secPull, ← Scheme.Hom.preimage_iSup]
    have h3 : pullback.fst Q.P.hom t ⁻¹ᵁ Q.G ≤ ⨆ i : {i // wt i = 0}, nonzeroLocus (s i.1) :=
      le_of_closedPoints fun q hq h => by
        obtain ⟨i, hi, h⟩ := (hcrit q hq).1 h
        exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨i, hi⟩, h⟩
    refine top_le_iff.1 fun q _ => h3 ?_
    exact (congrArg (fun f => f q ∈ Q.G) h1).mpr (pullback.fst (Q.G.ι ≫ Q.P.hom) t q).2
  · rw [Category.assoc, hξ, Category.assoc, h1]
  · have h3 := hcrd K (x ≫ κ) w hw
    rw [Category.assoc, reassoc_of% h2] at h3
    exact crd_secPull s κ x _ h3
end GlobalTheory.ZH.GradedCharts
