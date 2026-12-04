-- Prove2me | solution 1 for GlobalTheory.ZH.LinkMatrix.linearIndependent_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:53:29.424652+00:00
-- url     : https://prove2.me/submissions/965cea33-aeab-4840-8a30-5b9358a3eebc

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_7e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaEmbeddingSectionsBaseChangeAffine
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_35.hex_be.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSmulMemSpanOfExpandsAt
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HasBasisOfBasis
import Definitions.hex_d8.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsInvertibleAdaptedBasisLinkMatrix
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_48.hex_11.Thm_GlobalTheory_ConstFam_IsFETranslate_unique
import Theorems.hex_07.hex_e2.Thm_GlobalTheory_ConstFam_SecThrough_unique
import Theorems.hex_0c.hex_09.Thm_GlobalTheory_ConstFam_pullOver_injective_of_dominant
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_aa.hex_27.Thm_GlobalTheory_Descent_linearIndependent_iff
import Theorems.hex_9d.hex_f5.Thm_GlobalTheory_FieldBaseChange_expands_iff
import Theorems.hex_63.hex_8c.Thm_GlobalTheory_FieldBaseChange_secScal_iff
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_37.hex_6f.Thm_GlobalTheory_SegreCoord_Loc_unique
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_26.hex_92.Thm_ReciprocityTheory_ChartRestriction_G_DVR_GC_isDominant_jFR
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.LinkMatrix
open GlobalTheory.VVRank GlobalTheory.EmbPull GlobalTheory.FieldBaseChange
namespace GlobalTheory.ZH.LinkMatrix
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
    {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
    [IsCommMonObj G] (U : Unif I D A G) (k : ℕ) (hk : 1 ≤ k) {J : Type} [Fintype J]
    (σ : J → IntSec U.toUnifPre k) (f : J → ∀ α, IntTerm D k α) (cls : J → D.toPre.X)
    (hE : ∀ i e, U.toUnifPre.ExpandsAt e k (σ i) (f i))
    (hF : ∀ i, ∃ s : Fam D.toPre (FractionRing R) k, FamOf D.toPre _ (f i) s)
    (hz : ∀ i i₀, cls i ≠ cls i₀ → f i (cls i₀) = 0)
    (hB : ∀ i₀, IsBasisB D.toPre (fun i : {i // cls i = cls i₀} => f i (cls i₀))) :
    LinearIndependent (FractionRing R) (fun i => genericSec U.toUnifPre k (σ i)) := by
  choose F hF using hF
  have := D.toPre.P.isAb.smooth
  have : Flat D.toPre.P.A.hom := inferInstance
  have e : (TF (R := R) (FractionRing R)).hom = jK R := by
    show Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp]; rfl
  have hd : IsDominant (TF (R := R) (FractionRing R)).hom := DVR.GC.isDominant_jFR (V := R) (FractionRing R)
  have h₁ : IsSchemeTheoreticallyDominant (TF (R := R) (FractionRing R)).hom := .of_isDominant _
  have h₅ : QuasiCompact (jK R) :=
    inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R)))))
  have h₃ : QuasiCompact (TF (R := R) (FractionRing R)).hom := e ▸ h₅
  have h₆ : IsSchemeTheoreticallyDominant (DegPre.prB D.toPre (FractionRing R)).left :=
    .of_isPullback (IsPullback.of_hasPullback (TF (R := R) (FractionRing R)).hom D.toPre.P.A.hom)
  have h₇ : QuasiCompact (DegPre.prB D.toPre (FractionRing R)).left :=
    inferInstanceAs (QuasiCompact (pullback.snd (TF (R := R) (FractionRing R)).hom D.toPre.P.A.hom))
  have inj : ∀ α, Function.Injective (genericTerm D k α) := fun α =>
    GlobalTheory.ConstFam.pullOver_injective_of_dominant _ _ _ _
  have hF' : ∀ i α, genericTerm D k α (f i α) = famProj D.toPre _ k α (F i) := fun i α => by
    have := (secScal_iff (prB_hom D.toPre (FractionRing R))
      (famφ_prB D.toPre (FractionRing R) α) D.toPre.P.isLB (famProj D.toPre _ k α (F i)) (f i α) _
      (algebraMap R (FractionRing R)) (bf_hom D.toPre (FractionRing R)) 1).1 (by
        have e₁ : scal (DegPre.BF D.toPre (FractionRing R)).hom (1 : R) = 1 := by unfold scal; rw [map_one, map_one]
        rw [e₁]; exact hF i α)
    rwa [map_one, one_smul] at this
  refine Fintype.linearIndependent_iff.2 fun c hc i₀ => ?_
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) c
  choose a ha using hd
  let x : IntSec U.toUnifPre k × ∀ α, IntTerm D k α := ∑ i, a i • (σ i, f i)
  have hx : x ∈ expansionPairs U.toUnifPre k :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hE i)
  have x₁ : x.1 = ∑ i, a i • σ i := Prod.fst_sum
  have x₂ : ∀ α, x.2 α = ∑ i, a i • f i α := fun α => by
    have : x.2 = ∑ i, a i • f i := Prod.snd_sum
    rw [this, Finset.sum_apply]; rfl
  have g₁ : genericSec U.toUnifPre k x.1 = 0 := by
    rw [x₁, map_sum, ← smul_zero (algebraMap R (FractionRing R) d), ← hc, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smulₛₗ, ha, smul_smul, Algebra.smul_def]
  have g₂ : ∀ α, genericTerm D k α (x.2 α) =
      famProj D.toPre _ k α (∑ i, algebraMap R (FractionRing R) (a i) • F i) := fun α => by
    rw [x₂, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smulₛₗ, map_smul, hF']
  have E₁ := (expands_iff U.toUnifPre k 0 (∑ i, algebraMap R (FractionRing R) (a i) • F i)).2
    ⟨1, one_ne_zero, x, hx, by rw [g₁, smul_zero], fun α => by rw [g₂, map_one, one_smul]⟩
  have E₂ := (expands_iff U.toUnifPre k 0 0).2
    ⟨1, one_ne_zero, 0, Submodule.zero_mem _, by rw [Prod.fst_zero, map_zero, smul_zero], fun α => by
      rw [map_zero, smul_zero]; exact map_zero _⟩
  have z := ((U.expand k hk).1 _).unique E₁ E₂
  have z₂ : ∑ i : {i // cls i = cls i₀}, a i • f i (cls i₀) = 0 := by
    have := inj _ ((g₂ (cls i₀)).trans (by rw [z, map_zero]; exact (map_zero _).symm))
    rw [x₂] at this
    rw [← this, ← Finset.sum_subtype (Finset.univ.filter fun i => cls i = cls i₀) (by simp)
      (fun i => a i • f i (cls i₀)), Finset.sum_filter_of_ne]
    intro i _ h
    by_contra h'
    exact h (by rw [hz i i₀ h', smul_zero])
  have z₃ := (hB i₀ (0 : IntTerm D k (cls i₀))).unique (y₁ := fun i => a i) (y₂ := 0) (fun j => by
    have := congrArg (chartLin _ _ j) z₂
    rw [map_sum] at this
    exact this.symm) (fun j => by
    have := congrArg (chartLin _ _ j) (show ∑ i : {i // cls i = cls i₀}, (0 : R) • f i (cls i₀) = 0 by simp)
    rw [map_sum] at this
    exact this.symm)
  have z₄ : a i₀ = 0 := congrFun z₃ ⟨i₀, rfl⟩
  have := ha i₀
  rw [z₄, map_zero, Algebra.smul_def] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2)
end GlobalTheory.ZH.LinkMatrix
