-- Prove2me | solution 1 for GlobalTheory.ZH.GradedCharts.mem_G_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:31:41.672821+00:00
-- url     : https://prove2.me/submissions/930fb856-e679-4529-b950-0074e1ad60b1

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
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_cd.hex_86.Thm_GlobalTheory_ZH_FreeNear_finite_char
import Theorems.hex_c9.hex_75.Thm_GlobalTheory_ZH_FreeNear_proj_orthogonal
import Theorems.hex_83.hex_97.Thm_GlobalTheory_ZH_OpenPart_le_preimage_G_iff
import Theorems.hex_c8.hex_86.Thm_GlobalTheory_ZH_TestCrit_exists_ne_zero_iff
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_b2.hex_b6.Thm_GlobalTheory_realExtBilin_tmul
import Theorems.hex_b9.hex_81.Thm_GlobalTheory_realExt_tmul
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
theorem _root_.solution [hA : ArithBase o Ω] (hB : BaseFacts S M U₀ EE) (Q : Clos ρ M U₀ EE) {l : Q.Λ}
    {A A' : Matrix S.J S.J Ω} (hAA : A' * A = 1) {T : AddSubgroup S.Gam} {wt : S.J → (T →+ ZMod S.N)}
    (hwt : ∀ i, (S.proj _ (wt i)).map (algebraMap o Ω) *ᵥ (A * Q.B l) i = (A * Q.B l) i)
    {K : Type} [Field K] (x : Sp K ⟶ (Q.P.hom ⁻¹ᵁ Q.W l).toScheme) {z : M.Z}
    (hz : Set.range (x ≫ (Q.P.hom ⁻¹ᵁ Q.W l).ι ≫ Q.P.hom) = {z}) (hc : IsClosed ({z} : Set M.Z))
    (hT : T = S.TT M z) (hO : ∀ i j, A i j ∈ M.O z ∧ A' i j ∈ M.O z) {w : S.J → K}
    (hw : Crd (Q.O1.pull (Q.P.hom ⁻¹ᵁ Q.W l).ι) (Q.σ l) x w) :
    ⊤ ≤ (x ≫ (Q.P.hom ⁻¹ᵁ Q.W l).ι) ⁻¹ᵁ Q.G ↔
      ∃ i, wt i = 0 ∧ (A.map (M.val (x ≫ (Q.P.hom ⁻¹ᵁ Q.W l).ι ≫ Q.P.hom)) *ᵥ w) i ≠ 0 := by
  subst hT
  have : IsDomain o := hA.inj.isDomain
  have := FreeNear.finite_char S (S.TT M z)
  have := Fintype.ofFinite (S.TT M z →+ ZMod S.N)
  obtain ⟨hmul, -⟩ := FreeNear.proj_orthogonal S _ (hB.free z).1
  have hcrd := Q.rel l _ x _ hw
  have hW : Set.range (x ≫ (Q.P.hom ⁻¹ᵁ Q.W l).ι ≫ Q.P.hom) ⊆ Q.W l := by
    rintro _ ⟨q, rfl⟩
    exact (x q).2
  obtain ⟨ψ, hψ⟩ : ∃ ψ : o →+* K, (x ≫ (Q.P.hom ⁻¹ᵁ Q.W l).ι ≫ Q.P.hom) ≫ M.s = spMap ψ :=
    ⟨(Spec.preimage ((x ≫ (Q.P.hom ⁻¹ᵁ Q.W l).ι ≫ Q.P.hom) ≫ M.s)).hom, (Spec.map_preimage _).symm⟩
  rw [OpenPart.le_preimage_G_iff o Ω S ρ M U₀ EE hB Q _ _ z ψ _ (by rwa [Category.assoc]) (Or.inl hc)
    (by simpa only [Category.assoc] using hψ) hcrd]
  generalize x ≫ (Q.P.hom ⁻¹ᵁ Q.W l).ι ≫ Q.P.hom = t at *
  have hl : z ∈ Q.W l := hW (hz.ge rfl)
  let φ := RatModel.valHom t z hz
  let inc := (algebraMap (M.O z) Ω).mapMatrix (m := S.J)
  have hinc : Function.Injective inc := Matrix.map_injective Subtype.val_injective
  let C : Matrix S.J S.J (M.O z) := fun i j => ⟨_, RatModel.valF_mem_O hl (Q.c l i j)⟩
  let a : Matrix S.J S.J (M.O z) := fun i j => ⟨_, (hO i j).1⟩
  let a' : Matrix S.J S.J (M.O z) := fun i j => ⟨_, (hO i j).2⟩
  have haa : a' * a = 1 := hinc (by rw [map_mul, map_one]; exact hAA)
  set P : Matrix S.J S.J Ω := (S.proj (S.TT M z) 0).map (algebraMap o Ω) with hP
  have hE : EE.E z = Submodule.span (M.O z) (Set.range (A * Q.B l)) := by
    have key : ∀ (u : Matrix S.J S.J (M.O z)) (b : Matrix S.J S.J Ω),
        Submodule.span (M.O z) (Set.range (inc u * b)) ≤ Submodule.span (M.O z) (Set.range b) := fun u b => by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      refine (Submodule.mem_span_range_iff_exists_fun (M.O z) (v := fun j k => b j k)).2 ⟨u i, funext fun k => ?_⟩
      rw [Finset.sum_apply]
      rfl
    refine (Q.basis l z hl).trans (le_antisymm ?_ (key a _))
    have := key a' (A * Q.B l)
    rwa [← Matrix.mul_assoc, show inc a' * A = 1 from hAA, Matrix.one_mul] at this
  have := TestCrit.exists_ne_zero_iff Subtype.val_injective φ (C * a')
    (fun i j => algebraMap o (M.O z) (S.proj (S.TT M z) 0 j i)) (A * Q.B l) ?_ {i | wt i = 0} ?_ (a.map φ *ᵥ w)
  · rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, Matrix.mul_assoc, haa, Matrix.mul_one] at this
    have e1 : (Q.c l).map (valR t (Q.W l)) = C.map φ := by
      ext i j
      exact (RatModel.val_valF hW _).symm
    have e2 : ∀ u : o, ψ u = φ (algebraMap o (M.O z) u) := fun u => (RatModel.val_algebraMap hψ u).symm
    simp only [e1, e2]
    exact this
  · rw [Matrix.map_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ A, show a'.map (algebraMap (M.O z) Ω) * A = 1 from hAA,
      Matrix.one_mul]
    exact Q.c_inv l
  · refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨i, hi, rfl⟩
      have h0 := hwt i
      rw [show wt i = 0 from hi] at h0
      have h1 := hB.zero z hc _ (hE.ge (Submodule.subset_span ⟨i, rfl⟩)) h0
      refine (Submodule.mem_span_range_iff_exists_fun (M.O z)).2 ⟨fun j => ⟨_, h1 j⟩, funext fun k => ?_⟩
      rw [Finset.sum_apply]
      exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans (congrFun h0 k)
    · rintro _ ⟨i, rfl⟩
      obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun (M.O z) (v := fun j k => (A * Q.B l) j k)).1
        (hE.le (hB.mem z i))
      have h1 : (fun j => algebraMap (M.O z) Ω (algebraMap o (M.O z) (S.proj (S.TT M z) 0 j i))) =
          P *ᵥ Pi.single i 1 := by
        rw [Matrix.mulVec_single_one]
        rfl
      change (fun j => algebraMap (M.O z) Ω (algebraMap o (M.O z) (S.proj (S.TT M z) 0 j i))) ∈ _
      rw [h1, ← hu, Matrix.mulVec_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [Matrix.mulVec_smul]
      refine Submodule.smul_mem _ _ ?_
      change P *ᵥ (A * Q.B l) j ∈ _
      by_cases hj : wt j = 0
      · have h0 := hwt j
        rw [hj] at h0
        rw [h0]
        exact Submodule.subset_span ⟨j, hj, rfl⟩
      · rw [← hwt j, Matrix.mulVec_mulVec, hP, ← Matrix.map_mul, hmul, if_neg (Ne.symm hj), Matrix.map_zero _ (map_zero _),
          Matrix.zero_mulVec]
        exact Submodule.zero_mem _
end GlobalTheory.ZH.GradedCharts
