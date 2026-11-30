-- Prove2me | solution 1 for PositivityTheory.Xgn.quotient_uniformization_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:46:16.093369+00:00
-- url     : https://prove2.me/submissions/258a8bbc-649b-4304-8efa-a8d5e276041b

import Mathlib
import Definitions.hex_52.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbBound
import Definitions.hex_af.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals
import Definitions.hex_c5.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPushAlongMap
import Definitions.hex_09.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsCompactSphere
import Definitions.hex_28.hex_3c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_QuotientUniformizationLower
import Theorems.hex_9e.hex_29.Thm_PositivityTheory_Xgn_QuotientUniformizationLower_analytic
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_07.hex_c2.Thm_GlobalTheory_CompanionTheory_Ar_LiePull_lieModel_pullback
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.QuotUnif Metric
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (σ : KA l →+* ℂ) (n a : ℕ) (C : Flat.BdryChart Xo σ n a) (X : Scheme.{0}) (t : SAB H X) (jj : Sp C.R ⟶ X) (m : SABMap C.t t jj) (Ω : Type) [Field Ω] (ξ : Sp Ω ⟶ X) (K : Type) (J : K → Type) (y : (Σ k, J k) → Ω) (Li : Type) [AddCommGroup Li] [Module Ω Li] (M : LieModel t.G ξ Li) (h : LieMetric M y) (N : ℕ) (s : Fin N → Li) (sc : Fin N → Fin C.g → C.R) (ww : (Fin n → ℂ) → (Σ k, J k) → ℂ), ContinuousOn ww (ball 0 1) → (∀ u ∈ ball (0 : Fin n → ℂ) 1, ∃ Mz : LieModel C.t.G (spMap (C.ψ u)) (Fin C.g → ℂ), ∀ e : Fin C.g → C.R, C.M.Lifts (C.ψ u) (𝟙 _) e (Mz.pt fun i => C.ψ u (e i))) → (∀ u ∈ ball (0 : Fin n → ℂ) 1, CoordsAt ξ y (spMap (C.ψ u) ≫ jj) (ww u)) → (∀ u ∈ ball (0 : Fin n → ℂ) 1, ∀ i, ∃ v : epsAt (spMap (C.ψ u) ≫ jj) ⟶ t.G, M.ValAt (spMap (C.ψ u) ≫ jj) (s i) v ∧ v.left = spMap (GlobalTheory.CompanionTheory.Ar.dualMap (C.ψ u)) ≫ (C.M.pt (sc i)).left ≫ m.φ) → (∀ (V : Type) [AddCommGroup V] [Module ℂ V] (Mz : LieModel t.G (spMap (C.ψ 0) ≫ jj) V) (b : Fin N → V), (∀ i, M.ValAt (spMap (C.ψ 0) ≫ jj) (s i) (Mz.pt (b i))) → LinearIndependent ℂ b ∧ Submodule.span ℂ (Set.range b) = ⊤) → ∃ ρ Kc : ℝ, 0 < ρ ∧ 0 < Kc ∧ ∀ u ∈ ball (0 : Fin n → ℂ) ρ, ∀ Mz : LieModel C.t.G (spMap (C.ψ u)) (Fin C.g → ℂ), (∀ e : Fin C.g → C.R, C.M.Lifts (C.ψ u) (𝟙 _) e (Mz.pt fun i => C.ψ u (e i))) → ∀ (x : Fin C.g → ℂ) (v₀ : epsAt (spMap (C.ψ u) ≫ jj) ⟶ t.G), (Mz.pt x).left ≫ m.φ = v₀.left → ∑ i, ‖x i‖ ^ 2 ≤ Kc * (h.ip (spMap (C.ψ u) ≫ jj) v₀ v₀).re := by
  intro E _ _ _ H D l Xo σ n a C X t jj m Ω _ ξ K J y Li _ _ M h N s sc ww hww hMz hco hval hbasis
  classical
  have hcart : IsGrpPullback C.t.G t.G jj m.φ := m.cart
  have hpull : ∀ (u : Fin n → ℂ) (Mz : LieModel C.t.G (spMap (C.ψ u)) (Fin C.g → ℂ)),
      ∃ M' : LieModel t.G (spMap (C.ψ u) ≫ jj) (Fin C.g → ℂ),
        ∀ e, (Mz.pt e).left ≫ m.φ = (M'.pt e).left := fun u Mz =>
    (GlobalTheory.CompanionTheory.Ar.LiePull.lieModel_pullback _ _ _ _ jj m.φ hcart ℂ (spMap (C.ψ u)) (Fin C.g → ℂ)).2 Mz
  let b : (Fin n → ℂ) → Fin N → Fin C.g → ℂ := fun u i k => C.ψ u (sc i k)
  let vv : ∀ u, u ∈ ball (0 : Fin n → ℂ) 1 → Fin N → (epsAt (spMap (C.ψ u) ≫ jj) ⟶ t.G) :=
    fun u hu i => Classical.choose (hval u hu i)
  have hvv : ∀ u hu i, M.ValAt (spMap (C.ψ u) ≫ jj) (s i) (vv u hu i) ∧
      (vv u hu i).left = spMap (GlobalTheory.CompanionTheory.Ar.dualMap (C.ψ u)) ≫ (C.M.pt (sc i)).left ≫ m.φ :=
    fun u hu i => Classical.choose_spec (hval u hu i)
  let Γ : (Fin n → ℂ) → Matrix (Fin N) (Fin N) ℂ := fun u i j =>
    if hu : u ∈ ball (0 : Fin n → ℂ) 1 then h.ip _ (vv u hu i) (vv u hu j) else 0
  have hkey : ∀ u (hu : u ∈ ball (0 : Fin n → ℂ) 1)
      (Mz : LieModel C.t.G (spMap (C.ψ u)) (Fin C.g → ℂ)),
      (∀ e : Fin C.g → C.R, C.M.Lifts (C.ψ u) (𝟙 _) e (Mz.pt fun i => C.ψ u (e i))) →
      ∀ M' : LieModel t.G (spMap (C.ψ u) ≫ jj) (Fin C.g → ℂ),
      (∀ e, (Mz.pt e).left ≫ m.φ = (M'.pt e).left) → ∀ i, M'.pt (b u i) = vv u hu i := by
    intro u hu Mz hl M' hM' i
    apply Over.OverMorphism.ext
    rw [← hM', (hvv u hu i).2]
    have hli := hl (sc i)
    unfold GlobalTheory.CompanionTheory.Ar.LieModel.Lifts at hli
    rw [Category.comp_id] at hli
    show (Mz.pt (fun k => C.ψ u (sc i k))).left ≫ m.φ = _
    rw [hli, Category.assoc]
  have hcore : ∀ u (hu : u ∈ ball (0 : Fin n → ℂ) 1)
      (Mz : LieModel C.t.G (spMap (C.ψ u)) (Fin C.g → ℂ)),
      (∀ e : Fin C.g → C.R, C.M.Lifts (C.ψ u) (𝟙 _) e (Mz.pt fun i => C.ψ u (e i))) →
      ∃ core : InnerProductSpace.Core ℂ (Fin C.g → ℂ),
        (∀ i j, Γ u i j = core.inner (b u i) (b u j)) ∧
        ∀ (x : Fin C.g → ℂ) (v₀ : epsAt (spMap (C.ψ u) ≫ jj) ⟶ t.G),
          (Mz.pt x).left ≫ m.φ = v₀.left → h.ip _ v₀ v₀ = core.inner x x := by
    intro u hu Mz hl
    obtain ⟨M', hM'⟩ := hpull u Mz
    obtain ⟨core, hcoreip⟩ := h.herm _ (Fin C.g → ℂ) M'
    refine ⟨core, fun i j => ?_, fun x v₀ hx => ?_⟩
    · simp only [Γ, dif_pos hu]
      rw [hcoreip, hkey u hu Mz hl M' hM' i, hkey u hu Mz hl M' hM' j]
    · have hpt : M'.pt x = v₀ := Over.OverMorphism.ext (by rw [← hM']; exact hx)
      rw [hcoreip, hpt]
  have hΓc : ∀ i j, ContinuousOn (fun u => Γ u i j) (ball 0 1) := by
    intro i j
    obtain ⟨F, hF, hFeq⟩ := h.cont (s i) (s j)
    have heq : ∀ u ∈ ball (0 : Fin n → ℂ) 1, F (ww u) = Γ u i j := by
      intro u hu
      simp only [Γ, dif_pos hu]
      exact hFeq _ (ww u) _ _ (hco u hu) (hvv u hu i).1 (hvv u hu j).1
    refine ContinuousOn.congr (hF.comp hww ?_) (fun u hu => (heq u hu).symm)
    intro u hu
    exact ⟨_, vv u hu i, vv u hu j, hco u hu, (hvv u hu i).1, (hvv u hu j).1⟩
  have hbc : ∀ i k, ContinuousOn (fun u => b u i k) (ball 0 1) := fun i k =>
    (C.hol.2 (sc i k)).continuousOn
  have h01 : (0 : Fin n → ℂ) ∈ ball (0 : Fin n → ℂ) 1 := mem_ball_self one_pos
  obtain ⟨Mz0, hMz0⟩ := hMz 0 h01
  obtain ⟨M0', hM0'⟩ := hpull 0 Mz0
  have h0 : LinearIndependent ℂ (b 0) ∧ Submodule.span ℂ (Set.range (b 0)) = ⊤ :=
    hbasis (Fin C.g → ℂ) M0' (b 0) (fun i => by
      rw [hkey 0 h01 Mz0 hMz0 M0' hM0' i]
      exact (hvv 0 h01 i).1)
  obtain ⟨ρ, Kc, hρ, hρ1, hKc, hbound⟩ :=
    PositivityTheory.Xgn.QuotientUniformizationLower.analytic (0 : Fin n → ℂ) b hbc Γ hΓc
      (fun u hu => by
        obtain ⟨Mz, hl⟩ := hMz u hu
        obtain ⟨core, hc1, -⟩ := hcore u hu Mz hl
        exact ⟨core, hc1⟩) h0
  refine ⟨ρ, Kc, hρ, hKc, fun u hu Mz hl x v₀ hx => ?_⟩
  have hu1 : u ∈ ball (0 : Fin n → ℂ) 1 := ball_subset_ball hρ1 hu
  obtain ⟨core, hc1, hc2⟩ := hcore u hu1 Mz hl
  rw [hc2 x v₀ hx]
  exact hbound u hu core hc1 x
end PositivityTheory.Xgn
