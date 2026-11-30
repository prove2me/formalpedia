-- Prove2me | solution 1 for GlobalTheory.ZH.TorsionSection.exists_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:52:32.348994+00:00
-- url     : https://prove2.me/submissions/2dc48d21-9cf0-4b28-8952-b5870f1c5a71

import Mathlib
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_a6.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNeZeroOfLe
import Definitions.hex_0d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionValuesCoordsOperatorPermuteStatement
import Definitions.hex_65.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFactorClosedImmersionDensePointsStatement
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_b2.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSectionExtendingTorsionPointsSupport
import Theorems.hex_5e.hex_8e.Thm_GlobalTheory_ZH_TorsionSection_exists_field_point
import Theorems.hex_d5.hex_44.Thm_GlobalTheory_ZH_TorsionSection_crd_trivSec
import Theorems.hex_ca.hex_74.Thm_GlobalTheory_ZH_TorsionSection_exists_closed
import Theorems.hex_8d.hex_60.Thm_GlobalTheory_ZH_TorsionSection_exists_functions
import Theorems.hex_6b.hex_0c.Thm_GlobalTheory_ZH_TorsionSection_torsSec_over
import Theorems.hex_2a.hex_3e.Thm_GlobalTheory_ZH_TorsionSection_agree
import Theorems.hex_c1.hex_af.Thm_GlobalTheory_ZH_TorsionSection_crd_generic
import Theorems.hex_a2.hex_dc.Thm_GlobalTheory_SecRatio_existsUnique_isLin
import Theorems.hex_84.hex_f5.Thm_GlobalTheory_T_exists_factor_closedImmersion_dense_points
import Theorems.hex_0b.hex_d2.Thm_GlobalTheory_T_torsionValues_coords_operator_permute
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_47.hex_be.Thm_GlobalTheory_ZH_CrdCalc_crd_isUnit_iff
import Theorems.hex_e7.hex_82.Thm_GlobalTheory_ZH_CrdCalc_top_le_iff
import Theorems.hex_a1.hex_5f.Thm_GlobalTheory_ZH_OpenPart_le_nonzeroLocus_iff
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TorsionSection
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {M : RatModel o Ω}
  {U₀ : M.Z.Opens} {EE : M.Lat S.J}
namespace GlobalTheory.ZH.TorsionSection
theorem _root_.solution : GlobalTheory.UT.LL → ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (ρ : S.Real) (M : RatModel o Ω) (U₀ : M.Z.Opens) (EE : M.Lat S.J), BaseFacts S M U₀ EE → ∀ (Q : Clos ρ M U₀ EE), ∀ z, ∀ a ∈ S.HH M z, ∃ (W : M.Z.Opens) (h : W.toScheme ⟶ Q.G.toScheme), z ∈ W ∧ h ≫ Q.G.ι ≫ Q.P.hom = W.ι ∧ ∀ (K : Type) [Field K] (x : Sp K ⟶ W.toScheme) (x' : Sp K ⟶ pullback ρ.P.A.hom Q.u₀), x ≫ W.ι = x' ≫ pullback.snd _ _ ≫ U₀.ι → x' ≫ pullback.fst _ _ = x' ≫ pullback.snd _ _ ≫ Q.u₀ ≫ (ρ.pt a).left → x ≫ h ≫ Q.G.ι = x' ≫ Q.a₀ := by
  intro hL o Ω _ _ _ _ S ρ M U₀ EE hB Q z a ha
  obtain ⟨z', hcl, hs, hH⟩ := exists_closed (S := S) hB.jac z
  obtain ⟨W, l, hle, t, i, f, hz', ht, hsup, hf, hkey⟩ := exists_functions hB Q z' (hH ▸ ha)
  have liftPt : ∀ {X : Scheme.{0}} (y : Sp Ω ⟶ X) (V : X.Opens), ⊤ ≤ y ⁻¹ᵁ V →
      ∃ e : Sp Ω ⟶ V.toScheme, e ≫ V.ι = y := fun y V hV =>
    ⟨IsOpenImmersion.lift V.ι y (by rw [Scheme.Opens.range_ι]; exact (top_le_preimage_iff _ _).1 hV),
      IsOpenImmersion.lift_fac _ _ _⟩
  obtain ⟨e, he⟩ := liftPt M.pt W (M.top_le_preimage_pt ⟨z', hz'⟩)
  obtain ⟨e₀, he₀⟩ := liftPt M.pt U₀ (M.top_le_preimage_pt hB.ov.ne)
  have hp : (e₀ ≫ torsSec Q a ≫ Q.a₀) ≫ Q.P.hom = M.pt := by
    simp only [Category.assoc, torsSec_over, he₀]
  obtain ⟨e', he'⟩ := liftPt (e₀ ≫ torsSec Q a ≫ Q.a₀) (Q.P.hom ⁻¹ᵁ Q.W l) (by
    change ⊤ ≤ ((e₀ ≫ torsSec Q a ≫ Q.a₀) ≫ Q.P.hom) ⁻¹ᵁ Q.W l
    rw [hp]
    exact M.top_le_preimage_pt (Q.ne l))
  have hp' : e' ≫ (Q.P.hom ⁻¹ᵁ Q.W l).ι ≫ Q.P.hom = M.pt := by rw [← Category.assoc, he', hp]
  have hc : Crd Q.O1 Q.st (e' ≫ (Q.P.hom ⁻¹ᵁ Q.W l).ι) (S.ev a) := by
    rw [he', ← Category.assoc]
    refine Q.crd Ω _ _ ?_
    rw [Category.assoc, torsSec, pullback.lift_fst, ← Category.assoc, Q.u₀_pt e₀ he₀]
    exact (GlobalTheory.T.torsionValues_coords_operator_permute hL o Ω S ρ).1 Ω S.R.val.toRingHom a
  have hval : ∀ {K : Type} [Field K] (y : Sp K ⟶ W.toScheme), ∃ ψ : o →+* K, (y ≫ W.ι) ≫ M.s = spMap ψ ∧
      ∑ j, ψ (S.proj (S.TT M z') 0 j i) *
        ((Q.c l).map (valR (y ≫ W.ι) (Q.W l))).mulVec (fun k => valR (y ≫ W.ι) W (f k)) j ≠ 0 := fun y =>
    ⟨(Spec.preimage ((y ≫ W.ι) ≫ M.s)).hom, (Spec.map_preimage _).symm,
      hkey _ _ _ (fun w _ => (y w).2) (Spec.map_preimage _).symm⟩
  have hcov : ⨆ j, nonzeroLocus (trivSec (f j)) = ⊤ := by
    refine top_unique fun w _ => ?_
    obtain ⟨K, _, y, rfl⟩ := exists_field_point w
    obtain ⟨ψ, -, hψ⟩ := hval y
    have : ∃ k, valR (y ≫ W.ι) W (f k) ≠ 0 := by
      by_contra hn
      push_neg at hn
      simp [hn, Matrix.mulVec, dotProduct] at hψ
    obtain ⟨k, hk⟩ := this
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨k, (CrdCalc.top_le_iff y _).1
      ((CrdCalc.crd_isUnit_iff k (crd_trivSec f y)).1 (isUnit_iff_ne_zero.2 hk))⟩
  have : IsDominant (e ≫ W.ι) := he ▸ M.isDominant_pt
  have hdom : IsDominant e := IsDominant.of_comp_of_isOpenImmersion e W.ι
  obtain ⟨g, hg, hge, hgc⟩ := GlobalTheory.T.exists_factor_closedImmersion_dense_points Γ(M.Z, Q.W l) _ W.toScheme
    ((Q.P.hom ∣_ Q.W l) ≫ (Q.aff l).isoSpec.hom) (M.Z.homOfLE hle ≫ (Q.aff l).isoSpec.hom) _ _ S.J (Q.σ l)
    (fun j => trivSec (f j)) (LB.isLB_pull Q.isLB _) (Inh.trivLB_isLB _) (Q.imm l) hcov Ω Unit (fun _ => e)
    (fun _ => e') (by rw [Set.iUnion_const]; exact hdom.denseRange) (fun _ => ⟨by
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      rw [← cancel_mono (Q.W l).ι, Category.assoc, morphismRestrict_ι, hp', Category.assoc, Scheme.homOfLE_ι, he],
      _, crd_trivSec f e, by
      have := crd_generic Q a l ht e' hp' hc
      convert this using 2 with k
      rw [he]
      exact hf k⟩)
  have hg' : g ≫ (Q.P.hom ⁻¹ᵁ Q.W l).ι ≫ Q.P.hom = W.ι := by
    rw [← Category.assoc, cancel_mono] at hg
    rw [← morphismRestrict_ι, ← Category.assoc, hg, Scheme.homOfLE_ι]
  have hG : Set.range (g ≫ (Q.P.hom ⁻¹ᵁ Q.W l).ι) ⊆ Set.range Q.G.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨w, rfl⟩
    obtain ⟨K, _, y, rfl⟩ := exists_field_point w
    obtain ⟨ψ, hψ, hne⟩ := hval y
    have h1 := Q.rel l K _ _ (hgc K y _ (crd_trivSec f y))
    rw [Category.assoc y g (_ ≫ _), hg'] at h1
    obtain ⟨φ, hφ, -⟩ := GlobalTheory.SecRatio.existsUnique_isLin (Q.P.hom ≫ M.s) Q.st
      (fun j => S.proj (S.TT M z') 0 j i)
    have h2 := (OpenPart.le_nonzeroLocus_iff hφ (x := (y ≫ g) ≫ (Q.P.hom ⁻¹ᵁ Q.W l).ι) (ψ := ψ) (by
      rw [← hψ, ← hg']; simp only [Category.assoc]) h1).2 hne
    simp only [Clos.G, SetLike.mem_coe, TopologicalSpace.Opens.mem_iSup]
    refine ⟨z', hcl, W, hsup, i, φ, hφ, ?_, (CrdCalc.top_le_iff _ _).1 h2⟩
    change (g ≫ (Q.P.hom ⁻¹ᵁ Q.W l).ι ≫ Q.P.hom) (y (IsLocalRing.closedPoint K)) ∈ W
    rw [hg']
    exact (y _).2
  have hfac := IsOpenImmersion.lift_fac Q.G.ι _ hG
  refine ⟨W, IsOpenImmersion.lift Q.G.ι _ hG, hs.mem_open W.isOpen hz', ?_, fun K _ x x' h1 h2 => ?_⟩
  · rw [← Category.assoc, hfac, Category.assoc, hg']
  · rw [hfac]
    refine agree Q a _ (by rw [Category.assoc, hg']) e he e₀ he₀ ?_ x x' h1 h2
    rw [← Category.assoc, hge (), he']
end GlobalTheory.ZH.TorsionSection
