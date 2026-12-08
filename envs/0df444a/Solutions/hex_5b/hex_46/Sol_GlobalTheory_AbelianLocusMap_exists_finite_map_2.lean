-- Prove2me | solution 2 for GlobalTheory.AbelianLocusMap.exists_finite_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T00:01:03.934259+00:00
-- url     : https://prove2.me/submissions/1c190ea1-4dd0-4138-9520-14e6801ebcd2

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_84.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_OpenImmersionCompStructureEqGeneric
import Definitions.hex_a5.hex_22.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MapToUniversalObjectUnique
import Definitions.hex_30.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelDescentCoefficientField
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_13.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFiniteEtaleSurjective
import Definitions.hex_e2.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsFiniteLiftRestrict
import Theorems.hex_86.hex_f3.Thm_GlobalTheory_AbelianLocusMap_isFinite_lift_comp
import Theorems.hex_fe.hex_a6.Thm_GlobalTheory_AbelianLocusMap_isFinite_lift_restrict
import Theorems.hex_6f.hex_a2.Thm_GlobalTheory_AbelianLocusMap_exists_map_top
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_e4.hex_9b.Thm_GlobalTheory_LevelCover_sab_cancel
import Theorems.hex_13.hex_2c.Thm_GlobalTheory_LevelCover_sab_comp
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_51.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_abLocusOne
import Theorems.hex_ca.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_abLocus_pullback
import Theorems.hex_1d.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabPull
import Theorems.hex_90.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_cubePull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
noncomputable section
open GlobalTheory GlobalTheory.AbelianLocusMap
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.AbelianLocusMap
theorem _root_.solution : Out.Laws → Out.Laws2 → Out.Laws3 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (Xo : ∀ l : Level H, Moduli D l) (n N : ℕ) (T : Top Xo n N), ToroidalLevelCompatibility (H := H) (D := D) → ∀ (l₀ : Level H) (B : BaseModel T l₀) (l : Level H) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model (Xo l) c β) (b : RZ H n N →+* O) (U : Y.X.Opens), 0 < n → (∃ e, N ∣ n ^ e) → l₀.Dvd l → N ∣ l.A → (n * l₀.M : O) ∈ Set.range (Units.val : Oˣ → O) → IsDedFrac β → IsInc (RZ H n N).subtype (c.F.val.toRingHom.comp β) b → Raises B Y → (U : Set Y.X) = abLocus Y.t.G → ∃ (f : U.toScheme ⟶ T.MM) (hf : f ≫ T.sM = (U.ι ≫ Y.s) ≫ spMap b) (tU : SAB H U.toScheme) (m₁ : SABMap tU Y.t U.ι) (m₂ : SABMap tU T.tM f), IsFinite (pullback.lift f _ hf) ∧ ∀ (x : D.La) (j' : (Xo l).XF c ⟶ U.toScheme) (y : (Xo l).XF c ⟶ tU.G.left), j' ≫ U.ι = Y.j → y ≫ m₁.φ = (Y.oF.etaA x ^ (l.A / N)).left ≫ Y.m.φ → y ≫ m₂.φ = j' ≫ f ≫ (T.lev x).left := by
  intro L₁ L₂ L₃ E _ _ _ H D Xo n N T hN l₀ B l c O _ β Y b U _ _ hd hNA _ hβ hb hR hU
  obtain ⟨g, hg, mu, r', hfin, hj, hlevel⟩ := exists_map_top L₁ L₂ L₃ hN B Y b hd hNA hβ hb hR
  have hUeq : U = g ⁻¹ᵁ T.U := by
    apply TopologicalSpace.Opens.ext
    rw [hU]
    ext x
    show x ∈ abLocus Y.t.G ↔ g x ∈ (T.U : Set T.Z)
    rw [T.U_eq]
    exact (abLocus_pullback abLocusOne T.t.semi mu.cart.1 x).symm
  subst hUeq
  have hpb := isPullback_morphismRestrict g T.U
  have hι : (g ∣_ T.U) ≫ T.U.ι = (g ⁻¹ᵁ T.U).ι ≫ g := morphismRestrict_ι g T.U
  have hf : ((g ∣_ T.U) ≫ T.u) ≫ T.sM = ((g ⁻¹ᵁ T.U).ι ≫ Y.s) ≫ spMap b := by
    simp only [Category.assoc]
    rw [T.u_over, ← Category.assoc (g ∣_ T.U), hι, Category.assoc, hg]
  have w₁ : (g ∣_ T.U) ≫ T.U.ι ≫ T.s = ((g ⁻¹ᵁ T.U).ι ≫ Y.s) ≫ spMap b := by
    rw [← Category.assoc (g ∣_ T.U), hι]
    simp only [Category.assoc]
    rw [hg]
  have h₁ := isFinite_lift_restrict hpb Y.s T.s (spMap b) hg w₁ hfin
  have w₂ : T.u ≫ T.sM = (T.U.ι ≫ T.s) ≫ 𝟙 _ := by rw [Category.comp_id, T.u_over]
  have h₂ : IsFinite (pullback.lift T.u (T.U.ι ≫ T.s) w₂) := by
    have e : pullback.lift T.u (T.U.ι ≫ T.s) w₂ = T.u ≫ inv (pullback.fst T.sM (𝟙 _)) := by
      rw [IsIso.eq_comp_inv, pullback.lift_fst]
    rw [e]
    have _ := T.u_fin
    infer_instance
  have hfinal := isFinite_lift_comp (g ∣_ T.U) T.u ((g ⁻¹ᵁ T.U).ι ≫ Y.s) (T.U.ι ≫ T.s) T.sM (spMap b) (𝟙 _)
    (spMap b) (Category.comp_id _) w₁ w₂ hf h₁ h₂
  have hcp : Out.CubePullSt := by
    first
    | exact L₁.cubePull
    | exact L₂.cubePull
    | exact L₃.cubePull
  have key : ∃ tU : SAB H (g ⁻¹ᵁ T.U).toScheme, Nonempty (SABMap tU Y.t (g ⁻¹ᵁ T.U).ι) := by
    obtain ⟨_, _, _, _, _, m, -⟩ := sabPull hcp (g ⁻¹ᵁ T.U).ι Y.t
    exact ⟨_, ⟨m⟩⟩
  obtain ⟨tU, ⟨m₁⟩⟩ := key
  obtain ⟨n₁, hn₁⟩ := GlobalTheory.LevelCover.sab_comp m₁ mu rfl
  obtain ⟨m', hm'⟩ := GlobalTheory.LevelCover.sab_cancel T.mU n₁ (g ∣_ T.U) hι
  obtain ⟨m₂, hm₂⟩ := GlobalTheory.LevelCover.sab_comp m' T.mM rfl
  refine ⟨(g ∣_ T.U) ≫ T.u, hf, tU, m₁, m₂, hfinal, ?_⟩
  intro x j' y hj' hy
  have hKmem : ∀ z ∈ RZ H n N, z ∈ KA B.l₁ := by
    intro z hz
    have hrt : H.rt0 ∈ KA B.l₁ := IntermediateField.subset_adjoin ℚ _ (by simp)
    have hze : zeta N ∈ KA B.l₁ := by
      have e : zeta N = zeta B.l₁.A := by rw [B.A_eq]
      rw [e]
      exact IntermediateField.subset_adjoin ℚ _ (by simp)
    have h2 : (2 : ℂ) ∈ KA B.l₁ := by simp
    refine (Subring.closure_le (t := (KA B.l₁).toSubalgebra.toSubring)).2 ?_ hz
    intro w hw
    rcases hw with h | h | h
    · rw [h]
      show (1 + H.rt0) / 2 ∈ KA B.l₁
      exact div_mem (add_mem (one_mem _) hrt) h2
    · rw [h]
      show (n : ℂ)⁻¹ ∈ KA B.l₁
      exact inv_mem (natCast_mem _ n)
    · rw [Set.mem_singleton_iff.1 h]
      show zeta N ∈ KA B.l₁
      exact hze
  let β' : RZ H n N →+* KA B.l₁ := (RZ H n N).subtype.codRestrict (KA B.l₁) (fun z => hKmem z z.2)
  obtain ⟨W, fW, hW, -, -, hfa, -⟩ := T.fin B.l₁ B.A_eq β' (fun _ => rfl)
  have hrange : Set.range (T.a B.l₁ B.A_eq) ⊆ Set.range T.U.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι, T.U_eq, ← hfa]
    have h1 : W.ι (fW z) ∈ Set.range W.ι := ⟨_, rfl⟩
    rw [Scheme.Opens.range_ι, hW] at h1
    exact h1
  let a' := IsOpenImmersion.lift T.U.ι (T.a B.l₁ B.A_eq) hrange
  have ha' : a' ≫ T.U.ι = T.a B.l₁ B.A_eq := IsOpenImmersion.lift_fac _ _ _
  have hsec : ∀ {S : Scheme.{0}} {G : Over S} (z : 𝟙_ (Over S) ⟶ G), z.left ≫ G.hom = 𝟙 S :=
    fun z => Over.w z
  have hy'w : (((Xo B.l₁).univ.etaA x).left ≫ (T.m B.l₁ B.A_eq).φ) ≫ T.t.G.hom = a' ≫ T.U.ι := by
    rw [ha', Category.assoc, (T.m B.l₁ B.A_eq).cart.1.w, ← Category.assoc, hsec]
    exact Category.id_comp _
  let y' := T.mU.cart.1.lift _ _ hy'w
  have hy'1 : y' ≫ T.mU.φ = ((Xo B.l₁).univ.etaA x).left ≫ (T.m B.l₁ B.A_eq).φ :=
    T.mU.cart.1.lift_fst _ _ _
  have hy'2 : y' ≫ T.tU.G.hom = a' := T.mU.cart.1.lift_snd _ _ _
  have hlev := T.lev_eq B.l₁ B.A_eq a' x y' ha' hy'1
  have hYj : Y.j = Y.jQ ≫ pullback.fst _ _ := rfl
  have hyj : y ≫ tU.G.hom = j' := by
    rw [← cancel_mono (g ⁻¹ᵁ T.U).ι, Category.assoc, ← m₁.cart.1.w, ← Category.assoc y, hy, hj', hYj,
      Category.assoc, Y.m.cart.1.w, ← Category.assoc (Y.oF.etaA x ^ (l.A / N)).left, hsec]
    exact Category.id_comp _
  have hja : j' ≫ (g ∣_ T.U) = r' ≫ a' := by
    rw [← cancel_mono T.U.ι, Category.assoc, hι, ← Category.assoc j', hj', hj, Category.assoc, ha']
  have hym : y ≫ m'.φ = r' ≫ y' := by
    apply T.mU.cart.1.hom_ext
    · rw [Category.assoc, hm', hn₁, ← Category.assoc y, hy, Category.assoc, hlevel x, Category.assoc r', hy'1]
    · rw [Category.assoc, m'.cart.1.w, ← Category.assoc y, hyj, hja, Category.assoc r', hy'2]
  rw [hm₂, ← Category.assoc y, hym, Category.assoc r', hlev]
  simp only [Category.assoc]
  rw [← Category.assoc j', hja, Category.assoc]
end GlobalTheory.AbelianLocusMap
