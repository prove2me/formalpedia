-- Prove2me | solution 1 for GlobalTheory.TorsionZero.card_fibre_zeros_le_of_growth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:48:14.507341+00:00
-- url     : https://prove2.me/submissions/c34e72b3-ddca-4718-b4d2-1f57d10d0a36

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_6c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsMulMemAdjoinOfMemPowRange
import Definitions.hex_96.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_RingKrullDimQuotientLeOne
import Definitions.hex_ba.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsSectionRing
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_RingKrullDimOfEtaleMvPolynomial
import Definitions.hex_12.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsIntegralOfIsAbelianSchemeField
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_CardZerosOnTorsionCosetLe
import Definitions.hex_3b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MulAPullbackIsoPowSqSymmetricAbelianVarietyStatement
import Definitions.hex_7e.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CardZerosOnTorsionLeOfSymmetricVeryAmple
import Theorems.hex_da.hex_12.Thm_GlobalTheory_TorsionZero_card_zeros_le_of_growth
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_5b.hex_12.Thm_GlobalTheory_GradedBezoutCount_exists_point
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_6e.hex_c8.Thm_GlobalTheory_TorsionZero_chart_facts
import Theorems.hex_82.hex_ac.Thm_GlobalTheory_TorsionZero_eq_zero_of_not_mem
import Theorems.hex_f8.hex_a9.Thm_GlobalTheory_TorsionZero_exists_algHom_of_relations
import Theorems.hex_bc.hex_0c.Thm_GlobalTheory_TorsionZero_exists_ev
import Theorems.hex_0e.hex_19.Thm_GlobalTheory_TorsionZero_exists_point
import Theorems.hex_69.hex_59.Thm_GlobalTheory_TorsionZero_finrank_le_of_span
import Theorems.hex_b4.hex_f2.Thm_GlobalTheory_TorsionZero_genericPoint_mem
import Theorems.hex_ba.hex_ee.Thm_GlobalTheory_TorsionZero_point_ext
import Theorems.hex_40.hex_58.Thm_GlobalTheory_TorsionZero_top_le_iff
import Theorems.hex_8b.hex_00.Thm_GlobalTheory_TorsionZero_val_const
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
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
noncomputable section
open GlobalTheory GlobalTheory.TorsionZero
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZV
namespace GlobalTheory.TorsionZero
theorem _root_.solution {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}} [IsIntegral X]
    (p : X ⟶ Sp K) {L : LB X} (hL : L.IsLB) {R : Type} [CommRing R] [IsDomain R] [Algebra K R]
    {𝒜 : ℕ → Submodule K R} [GradedAlgebra 𝒜] (Φ : ∀ e : ℕ, (lbPow L e).Sec ≃ 𝒜 e)
    (ρ : ∀ j : PUnit → L.ι, R →+* Γ(X, (lbPow L 0).U j))
    (hρc : ∀ j a, ρ j (algebraMap K R a) = constFn p _ a)
    (hρ : ∀ j e (s : (lbPow L e).Sec), ρ j (Φ e s) = s.f j)
    {m g N B d a : ℕ} (hg : 1 ≤ g) (hN : 1 ≤ N) (s : Fin m → (lbPow L N).Sec)
    (U : Fin m → X.Opens) (hU : (fun i => Out.nonzeroLocus (s i)) = U)
    (hcov : ⨆ i, U i = ⊤) (haff : ∀ i, IsAffineOpen (U i))
    (r : ∀ i, Fin m → Γ(X, U i))
    (hr : ∀ i j k, resG X (inf_le_right : U i ⊓ (lbPow L N).U k ≤ _) ((s j).f k) =
      resG X inf_le_left (r i j) * resG X inf_le_right ((s i).f k))
    (hgen : ∀ i (f : Γ(X, U i)), ∃ F : MvPolynomial (Fin m) K,
      f = MvPolynomial.eval₂ (constHom p _) (r i) F)
    (hdim : ∀ U : X.Opens, IsAffineOpen U → (U : Set X).Nonempty → ringKrullDim Γ(X, U) = g)
    (hspan : ∀ e, 1 ≤ e → ∃ n ≤ (B * e) ^ g, ∃ b : Fin n → (lbPow L (N * e)).Sec,
      ∀ t : (lbPow L (N * e)).Sec, ∃ c : Fin n → K, ∀ j, t.f j = ∑ i, constFn p _ (c i) * (b i).f j)
    {Pt : Type} (pt : Pt → (Sp K ⟶ X)) (hpt : ∀ z, pt z ≫ p = 𝟙 _) (hinj : Function.Injective pt)
    (hsurj : ∀ z : Sp K ⟶ X, z ≫ p = 𝟙 _ → ∃ w, pt w = z)
    (ν : Pt → Pt) (b : Pt) (hfin : {z | ν z = b}.Finite)
    (hpull : ∀ h : (lbPow L N).Sec, ∃ h' : (lbPow L (N * a)).Sec, ∀ z,
      ⊤ ≤ pt z ⁻¹ᵁ Out.nonzeroLocus h' ↔ ⊤ ≤ pt (ν z) ⁻¹ᵁ Out.nonzeroLocus h)
    (u : (lbPow L (N * d)).Sec) (hu : ∃ j, u.f j ≠ 0) :
    Nat.card {z : Pt // ν z = b ∧ ¬ ⊤ ≤ pt z ⁻¹ᵁ Out.nonzeroLocus u} ≤
      B ^ g * g.factorial * d * a ^ (g - 1) := by
  subst hU
  choose ev hev hevr using fun z => exists_ev p Φ ρ hL hρc hρ (pt z) (hpt z)
  letI alg : ∀ i, Algebra K Γ(X, Out.nonzeroLocus (s i)) := fun i => (constHom p _).toAlgebra
  have hgen' : ∀ i, Function.Surjective (MvPolynomial.aeval (r i) : MvPolynomial (Fin m) K →ₐ[K] _) :=
    fun i f => by
      obtain ⟨F, hF⟩ := hgen i f
      exact ⟨F, hF.symm⟩
  have hch := fun i hi => chart_facts p Φ ρ hL hρc hρ s i hi (fun _ => rfl) (r i) (hr i) (hgen' i)
  have hmem : ∀ y : X, ∃ i, y ∈ Out.nonzeroLocus (s i) := fun y =>
    TopologicalSpace.Opens.mem_iSup.1 (by rw [hcov]; trivial)
  set x : Fin m → R := fun j => (Φ N (s j) : R) with hx
  have hxz : ∀ z i, ev z (x i) ≠ 0 ↔ ⊤ ≤ pt z ⁻¹ᵁ Out.nonzeroLocus (s i) := fun z i => hev z N (s i)
  have hxr : ∀ z i (h : ⊤ ≤ pt z ⁻¹ᵁ Out.nonzeroLocus (s i)) j,
      ev z (x j) = val (pt z) _ h (r i j) * ev z (x i) := fun z i h j =>
    hevr z N (s j) (s i) _ h (r i j) (hr i j)
  have hcov' : ∀ z, ∃ i, ev z (x i) ≠ 0 := fun z => by
    obtain ⟨i, hi⟩ := hmem (pt z (default : PrimeSpectrum K))
    exact ⟨i, (hxz z i).2 ((top_le_iff _ _).2 hi)⟩
  have hsep : ∀ z w (c : K), (∀ j, ev z (x j) = c * ev w (x j)) → z = w := fun z w c h => by
    obtain ⟨i, hi⟩ := hcov' z
    have hi' : ev w (x i) ≠ 0 := fun h0 => hi (by rw [h i, h0, mul_zero])
    have hz := (hxz z i).1 hi
    have hw := (hxz w i).1 hi'
    refine hinj (point_ext (haff i) hz hw (RingHom.ext fun f => ?_))
    obtain ⟨F, rfl⟩ := hgen i f
    rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left]
    congr 1
    · exact RingHom.ext fun t => (val_const p _ (hpt z) _ hz t).trans (val_const p _ (hpt w) _ hw t).symm
    · funext j
      refine mul_right_cancel₀ hi ?_
      change val (pt z) _ hz (r i j) * _ = val (pt w) _ hw (r i j) * _
      rw [← hxr z i hz j, h j, h i, hxr w i hw j]
      ring
  obtain ⟨i₀, hi₀⟩ := hcov' b
  have hb := (hxz b i₀).1 hi₀
  have hη : genericPoint X ∈ Out.nonzeroLocus (s i₀) := genericPoint_mem ((top_le_iff _ _).1 hb)
  have hlin : ∀ j, x j - (ev b (x j) * (ev b (x i₀))⁻¹) • x i₀ ∈ 𝒜 N := fun j =>
    sub_mem (Φ N (s j)).2 (Submodule.smul_mem _ _ (Φ N (s i₀)).2)
  choose h' hh' using fun j => hpull ((Φ N).symm ⟨_, hlin j⟩)
  have hzero : ∀ z j, ev z (Φ _ (h' j)) = 0 ↔
      ev (ν z) (x j) = ev b (x j) * (ev b (x i₀))⁻¹ * ev (ν z) (x i₀) := fun z j => by
    rw [← not_iff_not]
    refine (hev z _ (h' j)).trans ((hh' j z).trans ((hev (ν z) N _).symm.trans ?_))
    rw [Equiv.apply_symm_apply]
    change ev (ν z) (x j - _ • x i₀) ≠ 0 ↔ _
    rw [map_sub, map_smul, smul_eq_mul, sub_ne_zero]
  have : Nonempty (Out.nonzeroLocus (s i₀)) := ⟨⟨_, hη⟩⟩
  have key := card_zeros_le_of_growth 𝒜 (B := B) (d := d) (a := a) hg hN x (fun j => (Φ N (s j)).2)
    (fun e y hy i => ?_) (r i₀) i₀ (hch i₀ hη).1 (fun h => hi₀ (by rw [h, map_zero])) (hgen' i₀)
    (hch i₀ hη).2.1 (hdim _ (haff i₀) ⟨_, hη⟩) (fun e he => ?_) (Φ _ u) (Subtype.prop _) (fun h => ?_)
    (fun j => (Φ _ (h' j) : R)) (fun j => Subtype.prop _) ev hcov' (fun v i hv h => ?_) hsep
    {z | ν z = b} hfin fun z => ?_
  · refine le_trans (le_of_eq (Nat.card_congr (Equiv.subtypeEquivRight fun z => ?_))) key
    refine and_congr Iff.rfl ?_
    rw [← hev z _ u, not_not]
  · by_cases hi : genericPoint X ∈ Out.nonzeroLocus (s i)
    · exact (hch i hi).2.2 e y hy
    · refine ⟨1, 0, MvPolynomial.isHomogeneous_zero _ _ _, ?_⟩
      rw [show x i = 0 from eq_zero_of_not_mem Φ ρ hL hρ (s i) hi]
      simp
  · obtain ⟨n, hn, c, hc⟩ := hspan e he
    obtain ⟨h1, h2⟩ := finrank_le_of_span p Φ ρ hL hρc hρ _ _ c hc
    exact ⟨h1, h2.trans hn⟩
  · obtain ⟨j, hj⟩ := hu
    exact hj ((hρ j _ u).symm.trans ((congrArg (ρ j) h).trans (map_zero _)))
  · have hi : genericPoint X ∈ Out.nonzeroLocus (s i) := by
      by_contra hi
      have h1 := h 1 (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X K i)
        ((MvPolynomial.aeval_X _ _).trans (eq_zero_of_not_mem Φ ρ hL hρ (s i) hi))
      rw [MvPolynomial.aeval_X, hv] at h1
      exact one_ne_zero h1
    obtain ⟨χ, hχ⟩ := exists_algHom_of_relations (r i) i (hch i hi).1 (hgen' i) v hv
      fun n G hG h0 => h n G hG (((hch i hi).2.1 n G hG).2 h0)
    obtain ⟨z, hz, hzi, hzv⟩ := exists_point p (haff i) χ.toRingHom fun t => χ.commutes t
    obtain ⟨w, rfl⟩ := hsurj z hz
    refine ⟨w, (hxz w i).2 hzi, fun j => ?_⟩
    rw [hxr w i hzi j, hzv]
    exact congrArg (· * _) (hχ j)
  · simp only [hzero]
    refine ⟨fun h j => ?_, fun h => hsep _ _ (ev (ν z) (x i₀) * (ev b (x i₀))⁻¹) fun j => ?_⟩
    · rw [show ν z = b from h, inv_mul_cancel_right₀ hi₀]
    · rw [h j]
      ring
end GlobalTheory.TorsionZero
