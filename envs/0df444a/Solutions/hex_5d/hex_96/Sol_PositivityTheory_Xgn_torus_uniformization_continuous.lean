-- Prove2me | solution 1 for PositivityTheory.Xgn.torus_uniformization_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:06:24.435151+00:00
-- url     : https://prove2.me/submissions/450cfc17-f1ea-4ffc-9851-a903a7b1215a

import Mathlib
import Definitions.hex_1b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ToXQFst
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_e1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundle
import Definitions.hex_b9.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularFunctionalSpecializes
import Definitions.hex_a5.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsClosureCoords
import Definitions.hex_d4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalence
import Definitions.hex_9d.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsCocharacterLieModel
import Definitions.hex_89.hex_13.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TorusUniformizationContinuous
import Theorems.hex_d8.hex_a9.Thm_PositivityTheory_Xgn_TorusUniformizationContinuity_spMap_cmp
import Theorems.hex_48.hex_9b.Thm_PositivityTheory_Xgn_TorusUniformizationContinuity_lie_valAt
import Theorems.hex_f7.hex_2b.Thm_PositivityTheory_Xgn_TorusUniformizationContinuity_local_formula
import Theorems.hex_99.hex_ee.Thm_PositivityTheory_Xgn_TorusUniformizationContinuity_mem_nhds_centre
import Theorems.hex_f7.hex_3f.Thm_PositivityTheory_Xgn_TorusUniformizationContinuity_ev_contAt
import Theorems.hex_07.hex_e4.Thm_PositivityTheory_Xgn_TorusUniformizationContinuity_exists_ev
import Theorems.hex_b0.hex_ec.Thm_PositivityTheory_Xgn_TorusUniformizationContinuity_exists_coords
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_74.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_LieFin_exists_tr
import Theorems.hex_50.hex_cb.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_exists_lift
import Theorems.hex_a9.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_exists_tr
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_b4.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_lieModel_exists
import Theorems.hex_49.hex_da.Thm_GlobalTheory_T_lie_model_finite_base_change
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.TorusUnif
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
open PositivityTheory.Xgn.TorusUniformizationContinuity GlobalTheory.CompanionTheory.Ar.LieVB
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)]
    (y : (Σ k, J k) → Ω) (ξ : Sp Ω ⟶ X), (∀ q : X, genPt ξ ⤳ q) →
    CoordTie ℤ ξ (fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩) → ∀ (G : Over X) [GrpObj G] [IsCommMonObj G] [Smooth G.hom]
    (Li : Type) [AddCommGroup Li] [Module Ω Li] (M : LieModel G ξ Li) (h : LieMetric M y)
    (Z' : Scheme.{0}) (ρ : Z' ⟶ X) (G' : Over Z') [GrpObj G'] (Φ : G'.left ⟶ G.left), IsGrpPullback G' G ρ Φ →
    ∀ (Xc : Type) [AddCommGroup Xc] [Module.Free ℤ Xc] [Module.Finite ℤ Xc] (u : splitTorus Z' Xc ⟶ G') [IsMonHom u] (r : ℕ)
    (β : Fin r → (Xc →+ ℤ)) (H : (Sp ℂ ⟶ Z') → Matrix (Fin r) (Fin r) ℂ),
    (∀ (zc : Sp ℂ ⟶ Z') (Mz : LieModel (splitTorus Z' Xc) zc (Xc →+ ℂ)), IsCocharLie Mz →
      ∀ v : Fin r → (epsAt (zc ≫ ρ) ⟶ G), (∀ a, (v a).left = (Mz.pt ((Int.castAddHom ℂ).comp (β a)) ≫ u).left ≫ Φ) →
        H zc = RootHt.gramAt h (zc ≫ ρ) v) →
    @Continuous _ _ (anTop Z') _ H := by
  intro X Ω _ K _ J _ y ξ hall tie G _ _ _ Li _ _ M h Z' ρ G' _ Φ hΦ Xc _ _ _ u _ r β H hH
  letI := anTop Z'
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  obtain ⟨W, hW, hpW, t, ht⟩ := exists_coords hall tie (ρ (centre z₀))
  obtain ⟨_, ⟨V, hV, rfl⟩, hzV, hVW⟩ := Z'.isBasis_affineOpens.exists_subset_of_mem_open
    (a := centre z₀) (u := ((ρ ⁻¹ᵁ W : Z'.Opens) : Set Z')) hpW (ρ ⁻¹ᵁ W).2
  replace hV : IsAffineOpen V := hV
  let x : Sp Γ(X, W) ⟶ X := hW.fromSpec
  haveI : IsOpenImmersion x := inferInstanceAs (IsOpenImmersion hW.fromSpec)
  let xV : Sp Γ(Z', V) ⟶ Z' := hV.fromSpec
  let φ : Γ(X, W) →+* Γ(Z', V) := (ρ.appLE W V hVW).hom
  have hφ : spMap φ ≫ x = xV ≫ ρ := IsAffineOpen.SpecMap_appLE_fromSpec ρ hW hV hVW
  obtain ⟨E, _, _, ⟨MR⟩⟩ := lieModel_exists X G Γ(X, W) x
  haveI : Module.Finite Γ(X, W) E := (GlobalTheory.T.lie_model_finite_base_change X G Γ(X, W) x E MR).1
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := Γ(X, W)) (M := E)
  obtain ⟨c, hc⟩ := local_formula h hΦ u β H hH x xV φ hφ MR s hs
  obtain ⟨ψ, hψ⟩ := exists_lift x ξ (by
    have : x.opensRange = W := hW.opensRange_fromSpec
    rw [this]
    exact (hall _).mem_open W.2 hpW)
  obtain ⟨jξ, hjξ⟩ := exists_tr x ξ ψ hψ MR M
  choose F hF hFip using fun i j => h.cont (jξ (s i)) (jξ (s j))
  let w : (Sp ℂ ⟶ Z') → (Σ k, J k) → ℂ := fun z q => ev V (φ (t q)) z
  have key : ∀ z : Sp ℂ ⟶ Z', centre z ∈ V →
      (∀ i j, w z ∈ {w | ∃ (z : Sp ℂ ⟶ X) (va vb : epsAt z ⟶ G), CoordsAt ξ y z w ∧ M.ValAt z (jξ (s i)) va ∧
        M.ValAt z (jξ (s j)) vb}) ∧
      ∀ a b, H z a b = ∑ i, ∑ j, starRingEnd ℂ (ev V (c a i) z) * ev V (c b j) z * F i j (w z) := by
    intro z hz
    obtain ⟨g, hg, hgev⟩ := exists_ev hV z hz
    obtain ⟨sv, hsv, hform⟩ := hc g z hg
    have hg' : spMap (g.comp φ) ≫ x = z ≫ ρ := by
      rw [← spMap_cmp, Category.assoc, hφ, ← Category.assoc]
      exact congrArg (· ≫ ρ) hg
    have hw : CoordsAt ξ y (z ≫ ρ) (w z) := by
      have e : w z = fun q => (g.comp φ) (t q) := funext fun q => hgev _
      rw [e]
      exact ht _ _ hg'
    have hval : ∀ i, M.ValAt (z ≫ ρ) (jξ (s i)) (sv i) := fun i =>
      lie_valAt hall M x MR ψ hψ (s i) _ (hjξ _) _ _ hg' _ (hsv i)
    refine ⟨fun i j => ⟨_, sv i, sv j, hw, hval i, hval j⟩, fun a b => ?_⟩
    rw [hform]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hgev, hgev, hFip i j _ _ _ _ hw (hval i) (hval j)]
  have hN := mem_nhds_centre V z₀ hzV
  have hwc : ContinuousAt w z₀ := continuousAt_pi.2 fun q => ev_contAt V _ z₀ hzV
  have hFc : ∀ i j, ContinuousAt (fun z => F i j (w z)) z₀ := fun i j =>
    (ContinuousWithinAt.comp (hF i j _ ((key z₀ hzV).1 i j)) hwc.continuousWithinAt
      (fun z hz => (key z hz).1 i j)).continuousAt hN
  refine continuousAt_pi.2 fun a => continuousAt_pi.2 fun b => ?_
  have hcont : ContinuousAt (fun z => ∑ i, ∑ j, starRingEnd ℂ (ev V (c a i) z) * ev V (c b j) z * F i j (w z)) z₀ := by
    refine tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ => ?_
    exact ((Complex.continuous_conj.continuousAt.comp (ev_contAt V _ z₀ hzV)).mul (ev_contAt V _ z₀ hzV)).mul (hFc i j)
  refine hcont.congr ?_
  filter_upwards [hN] with z hz
  exact ((key z hz).2 a b).symm
end PositivityTheory.Xgn
