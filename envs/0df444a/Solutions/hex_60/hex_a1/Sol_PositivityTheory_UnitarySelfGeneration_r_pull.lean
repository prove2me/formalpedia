-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.r_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:58:12.874128+00:00
-- url     : https://prove2.me/submissions/b072ee6e-3946-41d4-8e03-cd556df033f7

import Definitions.hex_b9.hex_12.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSncModel
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_51.hex_b2.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_IsOpenHoloPreimage
import Definitions.hex_b8.hex_85.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_JPull
import Definitions.hex_a7.hex_66.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_RHolmap
import Definitions.hex_d2.hex_b8.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_NonvanishingDense
import Definitions.hex_06.hex_71.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_RPluri
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_14.hex_58.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_DenseNonvan
import Theorems.hex_7a.hex_d5.Thm_PositivityTheory_UnitarySelfGeneration_dense_nonvan
import Theorems.hex_5f.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_pullback
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_70.hex_f3.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_analyticAt_factor
import Theorems.hex_2a.hex_4b.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_continuousAt_of_closed_rel
import Theorems.hex_e5.hex_e3.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_eval_ne_so
import Theorems.hex_c6.hex_38.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_exists_homog_not_mem
import Theorems.hex_2c.hex_15.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_holo_comp
import Theorems.hex_96.hex_8a.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_holo_continuousAt
import Theorems.hex_f1.hex_33.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_holo_mono
import Theorems.hex_24.hex_55.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_homog_rename
import Theorems.hex_d6.hex_9c.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_isClosed_minors
import Theorems.hex_6a.hex_05.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_isOpen_nonvan
import Theorems.hex_1e.hex_21.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_log_h_orbit
import Theorems.hex_61.hex_ca.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_minors_of_so
import Theorems.hex_ce.hex_9a.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_orbit_re
import Theorems.hex_92.hex_5c.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_so_of_minors
import Theorems.hex_9f.hex_d3.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_so_pull
import Theorems.hex_34.hex_de.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_so_symm
import Theorems.hex_0f.hex_95.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_so_trans
import Theorems.hex_cb.hex_94.Thm_PositivityTheory_UnitarySelfGeneration_j_pull
import Theorems.hex_9c.hex_43.Thm_PositivityTheory_UnitarySelfGeneration_r_holmap
import Theorems.hex_77.hex_1f.Thm_PositivityTheory_UnitarySelfGeneration_r_onto
import Theorems.hex_92.hex_fa.Thm_PositivityTheory_UnitarySelfGeneration_r_pluri
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_05.hex_63.Thm_ReciprocityTheory_AnForm_M_isPotentialPullback
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_5b.hex_19.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isPotential_potOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.PB Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open PositivityTheory PositivityTheory.UnitarySelfGeneration
open HolomorphicMinorCharts
namespace PositivityTheory.UnitarySelfGeneration
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (K₁ : Type) [Fintype K₁] (ι₁ : K₁ → Type) [∀ k, Fintype (ι₁ k)] (κ₁ : K₁ → K) (v₁ : (Σ k, ι₁ k) → Σ k, ι k) (P J : Ideal (MRing ι)) (D : ℕ) (σ : Type) (S : AnSys D σ) (Re : Realis S (imageZ v₁ P)) (R : AnLogRes P J D), IsBlockMap κ₁ v₁ → IsArithVar P (D + 1) → AlgOver Re → ∃ (π : R.X → S.X) (hπ : HoloMap R.A S.A π), (∀ (x : R.X) (x₁ : Re.R.X), SameOrbit (Re.R.lift x₁ x₁) (fun p => R.lift x x (v₁ p)) → π x = Re.π x₁) ∧ (∀ a (ref' : HermLine ι), IsPullHerm κ₁ v₁ (Re.ref a) ref' → SamePot R.A Set.univ (potOf R ref') ((S.th a).pullback π hπ.1)) ∧ (∀ a t, 0 < t → t ≤ S.t₀ → ∀ x, Real.log ((Re.line a t).h fun p => R.lift x x (v₁ p)) = Real.log ((Re.ref a).h fun p => R.lift x x (v₁ p)) + S.phT a t (π x)) ∧ ∃ (β : MRing ι) (b : K → ℕ), IsMultiHomog β b ∧ β ∉ P ∧ ∀ x, π x ∈ bdry S.s → evC (R.lift x x) β = 0 := by
  intro K _ ι _ K₁ _ ι₁ _ κ₁ v₁ P J D σ S Re R hv₁ hP hA
  obtain ⟨K₀, _, ι₀, _, κ, v, U, lam, β₀, b₀, hv, hE, hπ₁, hβ, hβP, hβ0⟩ := hA
  obtain ⟨-, hsm, hm₁, hev₁⟩ := j_pull K₁ ι₁ K ι κ₁ v₁ hv₁
  obtain ⟨-, -, hm₀, hev₀⟩ := j_pull K₀ ι₀ K₁ ι₁ κ v hv
  have hmem : ∀ x, ∀ y ∈ R.U x, (fun p => R.lift x y (v₁ p)) ∈ mcPts (imageZ v₁ P) := fun x y hy =>
    hm₁ P _ (R.mem x y hy)
  obtain ⟨π, hπ, hπo⟩ := r_holmap K₀ ι₀ _ D D S.X R.X S.A R.A U lam R.U (fun x y p => R.lift x y (v₁ (v p))) hE
    (fun x => ⟨R.isOpen_U x, R.mem_U x⟩) (fun x p => R.holo x _) (fun x y hy => hm₀ _ _ (hmem x y hy))
    (fun x x' y hy => so_pull hv (so_pull hv₁ (R.compat x x' y hy)))
  have c1 : ∀ (x : R.X) (x₁ : Re.R.X), SameOrbit (Re.R.lift x₁ x₁) (fun p => R.lift x x (v₁ p)) → π x = Re.π x₁ :=
    fun x x₁ h => hE.inj _ _ (so_trans (hπo x) (so_symm (so_trans (hπ₁ x₁) (so_pull hv h))))
  choose ρ hρ using fun x => r_onto K₁ ι₁ _ Re.J D Re.R Re.arith _ (hmem x x (R.mem_U x))
  refine ⟨π, hπ, c1, fun a ref' hr => ?_, fun a t ht ht' x => ?_, ?_⟩
  · obtain ⟨f, af, hfJ, hfP, hf⟩ := exists_homog_not_mem Re.R.homog Re.R.nondeg
    obtain ⟨bf, hbf⟩ := homog_rename hv₁ hf
    have hO := isOpen_nonvan R hbf
    refine r_pluri D R.X R.A _ _ _ (isPotential_potOf R (hsm _ _ hr (Re.ref_smooth a)))
      (isPotentialPullback S.A R.A π hπ _ (S.sing a).1) hO (dense_nonvan R hP hbf hfP) fun x hx => ?_
    set O := {x | eval (R.lift x x) (map (Int.castRingHom ℂ) (rename v₁ f)) ≠ 0} with hOd
    have hoff : ∀ y ∈ O, Re.R.lift (ρ y) (ρ y) ∉ mcPts Re.J := fun y hy h =>
      hy ((hev₁ (R.lift y y) f).trans ((eval_ne_so hf (hρ y)).mp (h.2 f hfJ)))
    have hcl := isClosed_minors (U := Re.R.U) (lam := Re.R.lift) (V := R.U) (mu := fun x y p => R.lift x y (v₁ p))
      (fun x => ⟨Re.R.isOpen_U x, Re.R.mem_U x⟩) (fun x p => holo_continuousAt (Re.R.holo x p) (Re.R.mem_U x))
      Re.R.compat (fun x => ⟨R.isOpen_U x, R.mem_U x⟩) (fun x p => holo_continuousAt (R.holo x _) (R.mem_U x))
      (fun x x' y hy => so_pull hv₁ (R.compat x x' y hy))
    have hcont : ∀ y ∈ O, ContinuousAt ρ y := fun y hy =>
      continuousAt_of_closed_rel hcl (fun y => minors_of_so (hρ y)) fun x' hx' =>
        (Re.R.inj _ _ (hoff y hy) (so_trans (hρ y) (so_symm
          (so_of_minors hx' (Re.R.mem _ _ (Re.R.mem_U _)).1 (hmem y y (R.mem_U y)).1)))).symm
    have hso : ∀ x' x₁ y, y ∈ R.U x' → ρ y ∈ Re.R.U x₁ →
        SameOrbit (Re.R.lift x₁ (ρ y)) fun p => R.lift x' y (v₁ p) := fun x' x₁ y h1 h2 =>
      so_trans (Re.R.compat _ _ _ ⟨h2, Re.R.mem_U _⟩) (so_trans (hρ y) (so_pull hv₁ (R.compat _ _ _ ⟨R.mem_U _, h1⟩)))
    have han : ∀ y ∈ O, ∀ j k, y ∈ (R.A.chart j).source → ρ y ∈ (Re.R.A.chart k).source →
        AnalyticAt ℂ (Re.R.A.chart k ∘ ρ ∘ (R.A.chart j).symm) (R.A.chart j y) := fun y hy j k hj hk =>
      analyticAt_factor (U := Re.R.U (ρ y)) (lam := Re.R.lift (ρ y)) (V := R.U y)
        (mu := fun w p => R.lift y w (v₁ p)) (Re.R.holo _) (Re.R.mem_U _) (fun p => R.holo y _) (R.mem_U y)
        (hcont y hy) (Re.R.mem _ _ (Re.R.mem_U _)).1 (Re.R.immersion _ (hoff y hy))
        (by
          filter_upwards [(R.isOpen_U y).mem_nhds (R.mem_U y),
            hcont y hy ((Re.R.isOpen_U _).mem_nhds (Re.R.mem_U (ρ y)))] with w h1 h2
          exact hso _ _ _ h1 h2) j k hj hk
    obtain ⟨V₁, hV₁, hxV₁, G₁, hG₁, hE₁⟩ := Re.ref_pot a (ρ x) trivial
    have hN : IsOpen (R.U x ∩ (O ∩ ρ ⁻¹' (V₁ ∩ Re.R.U (ρ x)))) := (R.isOpen_U x).inter
      (ContinuousOn.isOpen_inter_preimage (fun y hy => (hcont y hy).continuousWithinAt) hO
        (hV₁.inter (Re.R.isOpen_U _)))
    obtain ⟨W, hW, hxW, hWN, G, hG, hEG⟩ := orbit_re (A := R.A) (Re.ref a) hN
      (lam := fun y p => R.lift x y (v₁ p)) (mu := fun y => Re.R.lift (ρ x) (ρ y))
      (fun p => holo_mono (R.holo x _) Set.inter_subset_left)
      (fun p => holo_comp (Re.R.holo (ρ x) p) (fun y hy => hy.2.2.2) (fun y hy => hcont y hy.2.1)
        fun y hy => han y hy.2.1)
      (fun y hy => (Re.R.mem _ _ hy.2.2.2).1) (fun y hy => so_symm (hso _ _ _ hy.1 hy.2.2.2))
      (x := x) ⟨R.mem_U x, hx, hxV₁, Re.R.mem_U _⟩
    have hG₂ : R.A.HoloOn W fun y => G₁ (ρ y) := holo_comp hG₁ (fun y hy => (hWN hy).2.2.1)
      (fun y hy => hcont y (hWN hy).2.1) fun y hy => han y (hWN hy).2.1
    refine ⟨W, hW, hxW, fun y => G y + G₁ (ρ y), fun j w hw => (hG j w hw).add (hG₂ j w hw), fun y hy => ?_⟩
    have a1 := hEG y hy
    have a2 := hE₁ _ (hWN hy).2.2.1
    simp only [potOf, LocPot.pullback] at a1 a2 ⊢
    rw [hr.2, c1 x _ (hρ x), c1 y _ (hρ y), Complex.add_re]
    linarith
  · have h1 := Re.line_eq a t ht ht' (ρ x)
    obtain ⟨c, hc, h⟩ := hρ x
    have hnz := (hmem x x (R.mem_U x)).1
    rw [h, log_h_orbit _ hc hnz, log_h_orbit _ hc hnz, Re.line_deg] at h1
    rw [c1 x _ (hρ x)]
    linarith
  · obtain ⟨b₁, hb₁⟩ := homog_rename hv hβ
    obtain ⟨b, hb⟩ := homog_rename hv₁ hb₁
    refine ⟨_, b, hb, hβP, fun x hx => ?_⟩
    rw [hev₁, hev₀]
    exact (eval_ne_so hβ (hπo x)).mp (hβ0 _ hx)
end PositivityTheory.UnitarySelfGeneration
