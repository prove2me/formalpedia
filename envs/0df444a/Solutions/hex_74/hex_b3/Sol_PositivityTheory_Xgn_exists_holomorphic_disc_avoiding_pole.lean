-- Prove2me | solution 1 for PositivityTheory.Xgn.exists_holomorphic_disc_avoiding_pole
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:16:56.977063+00:00
-- url     : https://prove2.me/submissions/d03ce8df-e922-4e86-bf89-ba943a76a1d6

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c6.hex_54.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsHolomorphicChartAtPoint
import Definitions.hex_07.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanFinrankMaximalIdealLeNcardOfLeSupSq
import Definitions.hex_d9.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValueLocallyRegularFunction
import Definitions.hex_63.hex_22.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsBisAlt
import Definitions.hex_bd.hex_08.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsHolomorphicDiscAvoidingPole
import Theorems.hex_bb.hex_eb.Thm_PositivityTheory_Xgn_NoPoleDisc_disc_ring
import Theorems.hex_fb.hex_44.Thm_PositivityTheory_Xgn_NoPoleDisc_ft_sec
import Theorems.hex_a7.hex_55.Thm_PositivityTheory_Xgn_NoPoleDisc_genMap_germ
import Theorems.hex_45.hex_69.Thm_PositivityTheory_Xgn_NoPoleDisc_val_germ
import Theorems.hex_5c.hex_a5.Thm_PositivityTheory_Xgn_NoPoleDisc_spec_centre
import Theorems.hex_c9.hex_bb.Thm_PositivityTheory_Xgn_NoPoleDisc_gen_mem_basicOpen
import Theorems.hex_1a.hex_5c.Thm_PositivityTheory_Xgn_NoPoleDisc_exists_frac
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_1e.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZUnit_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_a6.hex_e0.Thm_PositivityTheory_Xgn_HolomorphicChart_centre_mem
import Theorems.hex_63.hex_d5.Thm_PositivityTheory_Xgn_HolomorphicChart_centre_mem_basicOpen
import Theorems.hex_36.hex_2a.Thm_PositivityTheory_Xgn_HolomorphicChart_over_iff
import Theorems.hex_59.hex_1f.Thm_PositivityTheory_Xgn_HolomorphicChart_top_le_iff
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open PositivityTheory.Xgn.HolomorphicChart PositivityTheory.Xgn.NoPoleDisc
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ (K : Type) [Field K] (σ : K →+* ℂ) (X : Scheme.{0}) (s : X ⟶ Sp K) (Ω : Type) [Field Ω] (ξ : Sp Ω ⟶ X) (W : X.Opens) (x : Cpt ξ) (N : X.Opens) (f : Ω), LocallyOfFiniteType s → IsCptGen ξ → genPt ξ ∈ W → x.1 ∉ W → x.1 ∈ N → IsDiscreteValuationRing (regAt ξ x) → f ∉ regAt ξ x → ∃ (V : X.Opens) (hV : IsAffineOpen V) (ψ : (Fin 1 → ℂ) → (Γ(X, V) →+* ℂ)) (r : (Fin 1 → ℂ) → ℂ) (C : ℝ), V ≤ N ∧ IsHolPts (ball 0 1) ψ ∧ (∀ z ∈ ball (0 : Fin 1 → ℂ) 1, spMap (ψ z) ≫ hV.fromSpec ≫ s = spMap σ ∧ genPt ξ ⤳ centre (spMap (ψ z) ≫ hV.fromSpec)) ∧ ∀ z ∈ punct 1 1 1, ⊤ ≤ (spMap (ψ z) ≫ hV.fromSpec) ⁻¹ᵁ W ∧ ValAt ξ (spMap (ψ z) ≫ hV.fromSpec) f (r z) ∧ r z ≠ 0 ∧ ‖(r z)⁻¹‖ ≤ C * ‖z 0‖ := by
  intro K _ σ X s Ω _ ξ W x N f hs hξ hW _ hN hR hf
  obtain ⟨_, ⟨V, hV, rfl⟩, hx, hVN⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hN N.isOpen
  replace hV : IsAffineOpen V := hV
  replace hx : x.1 ∈ V := hx
  have hg : genPt ξ ∈ V := x.2.mem_open V.isOpen hx
  let e : X.presheaf.stalk x.1 ≃+* regAt ξ x := RingEquiv.ofBijective (genMap ξ x).rangeRestrict
    ⟨fun a b h => hξ.inj x (congrArg Subtype.val h), (genMap ξ x).rangeRestrict_surjective⟩
  have : IsDomain (X.presheaf.stalk x.1) := (hξ.inj x).isDomain _
  have : IsDiscreteValuationRing (X.presheaf.stalk x.1) := IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e.symm
  obtain ⟨w, hw, hfw⟩ := exists_frac hξ hV x hx hf
  let := X.presheaf.algebra_section_stalk ⟨x.1, hx⟩
  have := hV.isLocalization_stalk ⟨x.1, hx⟩
  let := Geo.ResK.secAlgebra s V
  have := ft_sec s hV
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (S := X.presheaf.stalk x.1)
    (hV.primeIdealOf ⟨x.1, hx⟩).asIdeal.primeCompl w
  obtain ⟨h, h1, h2⟩ := hV.exists_basicOpen_le ⟨genPt ξ, hW⟩ hg
  let φ : Γ(X, V) → Ω := fun t => (Scheme.stalkClosedPointTo ξ).hom (X.presheaf.germ V (genPt ξ) hg t)
  have hφ : ∀ t, genMap ξ x (algebraMap Γ(X, V) (X.presheaf.stalk x.1) t) = φ t := genMap_germ V x hx hg
  have hub := IsLocalization.map_units (X.presheaf.stalk x.1) b
  have fab : f * φ a = φ b := by
    rw [← hφ, ← hφ, ← hab, map_mul, ← _root_.mul_assoc, hfw, _root_.one_mul]
  have a0 : φ a ≠ 0 := fun h0 => (hub.map (genMap ξ x)).ne_zero (by rw [hφ, ← fab, h0, mul_zero])
  have h0 : φ h ≠ 0 := (gen_mem_basicOpen hξ hg h).1 h2
  obtain ⟨ψ, C, b₁, b₂, b₃, b₄⟩ := disc_ring (S := X.presheaf.stalk x.1) (hV.primeIdealOf ⟨x.1, hx⟩).asIdeal σ
    (c := h * a) (a := a) (b := b.1)
    (fun h' => mul_ne_zero h0 a0 (by rw [← hφ, ← hφ, ← map_mul, ← map_mul, h', map_zero]))
    ((IsLocalization.AtPrime.to_map_mem_maximal_iff (X.presheaf.stalk x.1) _ a).1 (hab ▸ Ideal.mul_mem_right _ _ hw)) b.2
  have sp : ∀ z, genPt ξ ⤳ centre (spMap (ψ z) ≫ hV.fromSpec) := fun z => spec_centre hV _ fun t ht =>
    (gen_mem_basicOpen hξ hg t).2 fun h' => ht (b₃ z t (hξ.inj x ((hφ t).trans (h'.trans (map_zero _).symm))))
  refine ⟨V, hV, ψ, fun z => ψ z b / ψ z a, C, hVN, b₁, fun z hz => ⟨(over_iff s hV σ _).2 (b₂ z hz), sp z⟩,
    fun z hz => ?_⟩
  obtain ⟨c₁, c₂, c₃⟩ := b₄ z hz
  rw [map_mul] at c₁
  have c₄ := right_ne_zero_of_mul c₁
  refine ⟨(top_le_iff _ W).2 (h1 ((centre_mem_basicOpen hV _ h).2 (left_ne_zero_of_mul c₁))), ?_,
    div_ne_zero c₂ c₄, by rwa [inv_div]⟩
  obtain ⟨u, hu⟩ := (X.mem_basicOpen a _ (centre_mem hV (ψ z))).1 ((centre_mem_basicOpen hV _ a).2 c₄)
  have k : X.presheaf.germ V _ (centre_mem hV (ψ z)) b.1 * u.inv * X.presheaf.germ V _ (centre_mem hV (ψ z)) a =
      X.presheaf.germ V _ (centre_mem hV (ψ z)) b.1 := by
    rw [_root_.mul_assoc]
    exact (congrArg _ (hu ▸ u.inv_val)).trans (_root_.mul_one _)
  refine ⟨sp z, X.presheaf.germ V _ (centre_mem hV (ψ z)) b.1 * u.inv, mul_right_cancel₀ a0 ?_, eq_div_of_mul_eq c₄ ?_⟩
  · have := congrArg (genMap ξ ⟨_, sp z⟩) k
    rw [map_mul, genMap_germ V ⟨_, sp z⟩ _ hg a, genMap_germ V ⟨_, sp z⟩ _ hg b.1] at this
    rw [fab]
    exact this
  · let F : X.presheaf.stalk (centre (spMap (ψ z) ≫ hV.fromSpec)) →+* ℂ :=
      (Scheme.stalkClosedPointTo (spMap (ψ z) ≫ hV.fromSpec)).hom
    have hF : ∀ v, F (X.presheaf.germ V _ (centre_mem hV (ψ z)) v) = ψ z v := val_germ hV (ψ z)
    have := congrArg F k
    rw [map_mul, hF a, hF b.1] at this
    exact this
end PositivityTheory.Xgn
