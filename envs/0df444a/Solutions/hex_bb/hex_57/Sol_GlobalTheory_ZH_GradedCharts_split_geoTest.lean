-- Prove2me | solution 1 for GlobalTheory.ZH.GradedCharts.split_geoTest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:34:41.866845+00:00
-- url     : https://prove2.me/submissions/7e52c479-6981-4293-8b35-632334536540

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
import Definitions.hex_e9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KbIsAlgClosedAndConj
import Definitions.hex_ce.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LeOfClosedPoints
import Definitions.hex_22.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HasGradedChartsNearGenericPointClosure
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_a2.hex_dc.Thm_GlobalTheory_SecRatio_existsUnique_isLin
import Theorems.hex_34.hex_d6.Thm_GlobalTheory_T_exists_torus_action_weighted_charts
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a7.hex_d8.Thm_GlobalTheory_ZH_CrdCalc_crd_exists
import Theorems.hex_1d.hex_62.Thm_GlobalTheory_ZH_CrdCalc_crd_smul
import Theorems.hex_ce.hex_00.Thm_GlobalTheory_ZH_FibPre_H_isLB
import Theorems.hex_b0.hex_f3.Thm_GlobalTheory_ZH_FibreImm_crd_lin
import Theorems.hex_df.hex_65.Thm_GlobalTheory_ZH_GradedCharts_crd_lin
import Theorems.hex_7b.hex_0d.Thm_GlobalTheory_ZH_GradedCharts_exists_matrix
import Theorems.hex_d0.hex_f3.Thm_GlobalTheory_ZH_GradedCharts_locus_ratio
import Theorems.hex_cf.hex_df.Thm_GlobalTheory_ZH_TestMap_exists_matrix
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_07.hex_8b.Thm_GlobalTheory_ZH_utest_dim_and_split
import Theorems.hex_e6.hex_00.Thm_GlobalTheory_ZJ_Core_Test_cl
import Theorems.hex_a0.hex_6e.Thm_GlobalTheory_ZJ_kb_isAlgClosed_and_conj
import Theorems.hex_ba.hex_02.Thm_GlobalTheory_isReduced_of_smooth_of_isReduced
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
theorem _root_.solution (hL : GlobalTheory.UT.LL) [ArithBase o Ω] (hB : BaseFacts S M U₀ EE) (Q : Clos ρ M U₀ EE) (hBig : S.Big)
    {l : Q.Λ} {A A' : Matrix S.J S.J Ω} (hAA : A' * A = 1) {T : AddSubgroup S.Gam} [Finite (T →+ ZMod S.N)]
    {wt : S.J → (T →+ ZMod S.N)}
    (hwt : ∀ i, (S.proj _ (wt i)).map (algebraMap o Ω) *ᵥ (A * Q.B l) i = (A * Q.B l) i)
    {X : Scheme.{0}} (a : X ⟶ Q.P.left) (b : X ⟶ M.Z) {H : LB X} {s : S.J → H.Sec}
    (haff : ∀ i, wt i = 0 → IsAffineOpen (nonzeroLocus (s i))) (hcov : ⨆ i : {i // wt i = 0}, nonzeroLocus (s i.1) = ⊤)
    (hcrd : ∀ (K : Type) [Field K] (x : Sp K ⟶ X),
      ∃ x' : Sp K ⟶ (Q.P.hom ⁻¹ᵁ Q.W l).toScheme, x' ≫ (Q.P.hom ⁻¹ᵁ Q.W l).ι = x ≫ a ∧
        ∀ w, Crd (Q.O1.pull (Q.P.hom ⁻¹ᵁ Q.W l).ι) (Q.σ l) x' w → Crd H s x (A.map (M.val (x ≫ b)) *ᵥ w))
    {p : ℕ} [Fact p.Prime] {y : Sp (ZH.OO p) ⟶ M.Z} {y₀ : S.R →+* PadicAlgCl p} (g : ρ.GeoTest p y₀) (c : Q.Fac y g.u)
    (tm : Q.TMap g c) (hU : Set.range (ZH.gPt p ≫ y) ⊆ U₀) (hl : y (ZH.cPt p) ∈ Q.W l)
    (hT : T = S.TT M (y (ZH.cPt p))) (hO : ∀ i j, A i j ∈ M.O (y (ZH.cPt p)) ∧ A' i j ∈ M.O (y (ZH.cPt p)))
    (φ : g.mod.Φ.G.left ⟶ X) [IsAffineHom φ] (hφ1 : φ ≫ a = g.mod.r ≫ tm.f ≫ (Q.P.hom ⁻¹ᵁ Q.W tm.l).ι)
    (hφ2 : φ ≫ b = g.mod.Φ.G.hom ≫ ZH.rPt p ≫ y) :
    ∃ d ≤ S.g, ∃ cc : Fin d → (T →+ ZMod S.N), ((ofSec wt 0 s haff hcov).pull φ).Split (H := g.mod.Φ.G) cc := by
  obtain ⟨m, cl, hm, hcl, hcl0, hmw, hmv⟩ := exists_matrix hB Q hAA hwt g c tm hU hl hT hO
  have : IsAlgClosed (ZH.kb p) := (GlobalTheory.ZJ.kb_isAlgClosed_and_conj p).1
  have := g.mod.smooth
  have : Smooth g.u.G.hom := SmoothOfRelativeDimension.smooth S.g _
  have : Smooth g.mod.Φ.G.hom := MorphismProperty.of_isPullback g.mod.cart.1 this
  have : IsReduced g.mod.Φ.G.left := GlobalTheory.isReduced_of_smooth_of_isReduced g.mod.Φ.G.hom
  choose F hF using fun i => (GlobalTheory.SecRatio.existsUnique_isLin g.mod.Φ.G.hom g.mod.F (m i)).exists
  have hlr := locus_ratio g.mod.Φ.G.hom φ s F fun u hu => by
    obtain ⟨v, hv⟩ := CrdCalc.crd_exists (g.mod.Φ.H_isLB 1) g.mod.F u
    obtain ⟨x', hx', hc⟩ := hcrd _ (u ≫ φ)
    obtain ⟨w, hw⟩ := CrdCalc.crd_exists (LB.isLB_pull Q.isLB _) (Q.σ l) x'
    rw [Category.assoc, hφ1] at hx'
    obtain ⟨k, hk⟩ := hmv u x' v w hu hx' hv hw
    have h3 := hc w hw
    rw [Category.assoc, hφ2, reassoc_of% hu, hk] at h3
    have h4 := crd_lin hF (ψ := RingHom.id _) (hu.trans (Spec.map_id _).symm) hv
    exact ⟨_, CrdCalc.crd_smul k h4, h3⟩
  exact ⟨_, le_of_add_le_right g.mod.dim.le,
    GlobalTheory.T.exists_torus_action_weighted_charts hL.1 hL.2.1 _ g.mod.Φ S.g S.N (S.r * S.N) _ S.J _ g.mod.F F g.mod.pol m
    ((ofSec wt 0 s haff hcov).pull φ) (Equiv.refl _) (fun α => cl (g.mod.xe α))
    ⟨(GlobalTheory.ZH.utest_dim_and_split hL o Ω S ρ p y₀ g.u).2.2.2.1, hBig.1, hBig.2.1⟩ g.mod.good g.mod.dim hm hF
    (fun α β => (hcl _ _).trans ⟨fun ⟨n, hn⟩ => ⟨g.mod.xe.symm n, g.mod.xe.injective (by simpa using hn)⟩,
      fun ⟨n, hn⟩ => ⟨g.mod.xe n, by simp [hn]⟩⟩)
    ((congrArg cl (map_zero _)).trans hcl0)
    (fun i j hij => (hmw i j hij).trans (congrArg cl (g.mod.xe.apply_symm_apply _).symm))
    fun i => hlr i.1⟩
end GlobalTheory.ZH.GradedCharts
