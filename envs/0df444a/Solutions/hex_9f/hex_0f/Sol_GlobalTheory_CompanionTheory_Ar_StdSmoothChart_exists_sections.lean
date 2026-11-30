-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.StdSmoothChart.exists_sections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:27:04.855556+00:00
-- url     : https://prove2.me/submissions/2d27b668-893c-41fb-b3dd-e74068950fbf

import Mathlib
import Definitions.hex_a7.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OneLeftSpMap
import Definitions.hex_ac.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ImplicitFunctionHolomorphicStatement
import Definitions.hex_8e.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AnChart
import Definitions.hex_fa.hex_df.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerivationDeterminesChart
import Theorems.hex_fa.hex_f3.Thm_P2M_GlobalTheory_CompanionTheory_Ar_StdSmoothChart_differentiableOn_eval__fa1824d5b005
import Theorems.hex_7b.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_StdSmoothChart_algebraMap_ring_eq
import Theorems.hex_e8.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_StdSmoothChart_exists_lift
import Theorems.hex_ee.hex_91.Thm_GlobalTheory_CompanionTheory_Ar_StdSmoothChart_ringHom_ext
import Theorems.hex_5a.hex_3a.Thm_GlobalTheory_CompanionTheory_Ar_StdSmoothChart_hasFDerivAt_family
import Theorems.hex_ea.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_StdSmoothChart_algebraMap_relation
import Theorems.hex_de.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_StdSmoothChart_bijective_base
import Theorems.hex_80.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_StdSmoothChart_der_zero
import Theorems.hex_c5.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_StdSmoothChart_elim_mem_ball
import Theorems.hex_ff.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_StdSmoothChart_differentiable_elim
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_ce.hex_e0.Thm_GlobalTheory_T_implicit_function_holomorphic
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.StdSmoothChart
namespace GlobalTheory.CompanionTheory.Ar.StdSmoothChart
theorem _root_.solution : ∀ (R A : Type) [CommRing R] [CommRing A] [Algebra R A] [Algebra.IsStandardSmooth R A] (n g : ℕ) (B : Set (Fin n → ℂ)) (ψ : (Fin n → ℂ) → (R →+* ℂ)), IsOpen B → (∀ r : R, DifferentiableOn ℂ (fun b => ψ b r) B) → ∀ b₀ ∈ B, ∀ (χ₀ : A →+* ℂ) (t : Fin g → A), χ₀.comp (algebraMap R A) = ψ b₀ → (∀ c, χ₀ (t c) = 0) →
  (∀ D : A →+ ℂ, (∀ r, D (algebraMap R A r) = 0) → (∀ x y, D (x * y) = χ₀ x * D y + χ₀ y * D x) → (∀ c, D (t c) = 0) → D = 0) →
  (∀ c, ∃ D : A →+ ℂ, (∀ r, D (algebraMap R A r) = 0) ∧ (∀ x y, D (x * y) = χ₀ x * D y + χ₀ y * D x) ∧ ∀ c', D (t c') = if c = c' then 1 else 0) →
  ∃ (N : ℕ) (f : Fin N → A) (ε δ : ℝ) (Ψ : (Fin n → ℂ) → (Fin g → ℂ) → (A →+* ℂ)), 0 < ε ∧ 0 < δ ∧ ball b₀ ε ⊆ B ∧ Ψ b₀ 0 = χ₀ ∧
    (∀ b ∈ ball b₀ ε, ∀ z ∈ ball (0 : Fin g → ℂ) ε, (Ψ b z).comp (algebraMap R A) = ψ b ∧ (∀ c, Ψ b z (t c) = z c) ∧
      ∀ D : A →+ ℂ, (∀ r, D (algebraMap R A r) = 0) → (∀ x y, D (x * y) = Ψ b z x * D y + Ψ b z y * D x) → (∀ c, D (t c) = 0) → D = 0) ∧
    (∀ a : A, DifferentiableOn ℂ (fun bz : (Fin n → ℂ) × (Fin g → ℂ) => Ψ bz.1 bz.2 a) (ball b₀ ε ×ˢ ball (0 : Fin g → ℂ) ε)) ∧
    (∀ c, ∃ j, f j = t c) ∧
    ∀ b ∈ ball b₀ δ, ∀ χ : A →+* ℂ, χ.comp (algebraMap R A) = ψ b → (∀ j, ‖χ (f j) - χ₀ (f j)‖ < δ) →
      (fun c => χ (t c)) ∈ ball (0 : Fin g → ℂ) ε ∧ χ = Ψ b (fun c => χ (t c)) := by
  intro R A _ _ _ _ n g B ψ hB hψ b₀ hb₀ χ₀ t h₀ ht hinj hsurj
  classical
  obtain ⟨I₀, K₀, _, _, ⟨P⟩⟩ := Algebra.IsStandardSmooth.out (R := R) (S := A)
  letI := Fintype.ofFinite I₀
  letI := Fintype.ofFinite K₀
  choose T hT using fun c => P.algebraMap_surjective (t c)
  obtain ⟨Q, hQ⟩ : ∃ Q : K₀ ⊕ Fin g → MvPolynomial I₀ R, Q = Sum.elim P.relation T := ⟨_, rfl⟩
  obtain ⟨Φ, hΦd⟩ : ∃ Φ : (Fin n → ℂ) × (I₀ → ℂ) → (K₀ ⊕ Fin g → ℂ),
      Φ = fun bx j => MvPolynomial.eval₂ (ψ bx.1) bx.2 (Q j) := ⟨_, rfl⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : I₀ → ℂ, (fun i => χ₀ (P.val i)) = x₀ := ⟨_, rfl⟩
  have hΦ : DifferentiableOn ℂ Φ (B ×ˢ Set.univ) := by
    rw [hΦd]
    exact differentiableOn_pi.2 fun j => differentiableOn_eval₂ ψ hψ (Q j)
  have e₀ : ∀ p, MvPolynomial.eval₂ (ψ b₀) x₀ p = χ₀ (algebraMap P.Ring A p) := fun p => by
    rw [algebraMap_ring_eq, h₀, hx₀]

  have eQ : ∀ (b : Fin n → ℂ) (χ : A →+* ℂ), χ.comp (algebraMap R A) = ψ b →
      Φ (b, fun i => χ (P.val i)) = Sum.elim (0 : K₀ → ℂ) (fun c => χ (t c)) := fun b χ hχ => by
    funext j
    rw [hΦd]
    show MvPolynomial.eval₂ (ψ b) _ (Q j) = _
    rw [← hχ, ← algebraMap_ring_eq, hQ]
    rcases j with j | c
    · simp [algebraMap_relation]
    · simp [hT]
  have Φ₀ : Φ (b₀, x₀) = 0 := by
    rw [← hx₀, eQ b₀ χ₀ h₀]
    funext j
    rcases j with j | c
    · rfl
    · exact ht c
  obtain ⟨F₀, hF₀, hF₀v⟩ := hasFDerivAt_family (ψ b₀) Q x₀
  have bij : Function.Bijective F₀ := bijective_base P χ₀ t T hT hinj hsurj F₀ (by
    rw [h₀, hx₀, ← hQ]; exact hF₀v)
  obtain ⟨L, hL⟩ : ∃ L : (I₀ → ℂ) ≃L[ℂ] (K₀ ⊕ Fin g → ℂ),
      (L : (I₀ → ℂ) →L[ℂ] (K₀ ⊕ Fin g → ℂ)) = F₀ :=
    ⟨(LinearEquiv.ofBijective F₀.toLinearMap bij).toContinuousLinearEquiv, by ext; rfl⟩
  obtain ⟨ε', δ', X, ε'0, δ'0, hX₀, hXd, hX, hXinv⟩ := GlobalTheory.T.implicit_function_holomorphic n I₀ (K₀ ⊕ Fin g)
    (B ×ˢ Set.univ) Φ b₀ x₀ L (hB.prod isOpen_univ) ⟨hb₀, trivial⟩ hΦ (by
      rw [hL, hΦd]; exact hF₀)
  rw [Φ₀] at hX₀ hXd hX hXinv
  obtain ⟨ε'', ε''0, hε''⟩ := Metric.isOpen_iff.1 hB b₀ hb₀
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min ε' ε'' := ⟨_, rfl⟩
  have ε0 : 0 < ε := hε ▸ lt_min ε'0 ε''0
  have εa : ε ≤ ε' := hε ▸ min_le_left _ _
  have εb : ε ≤ ε'' := hε ▸ min_le_right _ _
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min δ' ε := ⟨_, rfl⟩
  have δ0 : 0 < δ := hδ ▸ lt_min δ'0 ε0
  have δa : δ ≤ δ' := hδ ▸ min_le_left _ _
  have δb : δ ≤ ε := hδ ▸ min_le_right _ _
  obtain ⟨emb, hemb⟩ : ∃ emb : (Fin g → ℂ) → (K₀ ⊕ Fin g → ℂ), emb = fun z => Sum.elim (0 : K₀ → ℂ) z :=
    ⟨_, rfl⟩
  have inU : ∀ b ∈ ball b₀ ε, ∀ z ∈ ball (0 : Fin g → ℂ) ε,
      (b, emb z) ∈ ball b₀ ε' ×ˢ ball (0 : K₀ ⊕ Fin g → ℂ) ε' := fun b hb z hz => by
    refine ⟨ball_subset_ball εa hb, ?_⟩
    rw [hemb]
    exact ball_subset_ball εa (elim_mem_ball z ε0 hz)
  have hev : ∀ b x j, Φ (b, x) j = MvPolynomial.eval₂ (ψ b) x (Q j) := fun b x j => by rw [hΦd]
  have rel : ∀ b ∈ ball b₀ ε, ∀ z ∈ ball (0 : Fin g → ℂ) ε, ∀ j,
      MvPolynomial.eval₂ (ψ b) (X (b, emb z)) (P.relation j) = 0 := fun b hb z hz j => by
    have := congrFun (hX _ (inU b hb z hz)).2.1 (Sum.inl j)
    rw [hev, hQ] at this
    rw [hemb] at this ⊢
    simpa using this
  have lf : ∀ (b : Fin n → ℂ) (x : I₀ → ℂ), (∀ j, MvPolynomial.eval₂ (ψ b) x (P.relation j) = 0) →
      ∃ χ : A →+* ℂ, ∀ p, χ (algebraMap P.Ring A p) = MvPolynomial.eval₂ (ψ b) x p :=
    fun b x hx => exists_lift P (MvPolynomial.eval₂Hom (ψ b) x) hx
  choose Ψ₀ hΨ₀ using lf
  obtain ⟨Ψ, hΨd⟩ : ∃ Ψ : (Fin n → ℂ) → (Fin g → ℂ) → (A →+* ℂ), Ψ = fun b z =>
      if h : b ∈ ball b₀ ε ∧ z ∈ ball (0 : Fin g → ℂ) ε then Ψ₀ b _ (rel b h.1 z h.2 ) else χ₀ :=
    ⟨_, rfl⟩
  have hΨ : ∀ b ∈ ball b₀ ε, ∀ z ∈ ball (0 : Fin g → ℂ) ε, ∀ p,
      Ψ b z (algebraMap P.Ring A p) = MvPolynomial.eval₂ (ψ b) (X (b, emb z)) p :=
    fun b hb z hz p => by
      rw [hΨd]
      simp only [dif_pos (show b ∈ ball b₀ ε ∧ z ∈ ball (0 : Fin g → ℂ) ε from ⟨hb, hz⟩)]
      exact hΨ₀ _ _ _ p
  have hcomp : ∀ b ∈ ball b₀ ε, ∀ z ∈ ball (0 : Fin g → ℂ) ε,
      (Ψ b z).comp (algebraMap R A) = ψ b := fun b hb z hz => RingHom.ext fun r => by
    rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply R P.Ring A r, hΨ b hb z hz]
    exact MvPolynomial.eval₂_C _ _ _
  have hval : ∀ b ∈ ball b₀ ε, ∀ z ∈ ball (0 : Fin g → ℂ) ε,
      (fun i => Ψ b z (P.val i)) = X (b, emb z) := fun b hb z hz => by
    funext i
    rw [show P.val i = algebraMap P.Ring A (MvPolynomial.X i) by simp, hΨ b hb z hz]
    exact MvPolynomial.eval₂_X _ _ _
  have emb0 : emb 0 = 0 := by
    rw [hemb]
    funext j
    rcases j with j | c <;> rfl
  have mb : b₀ ∈ ball b₀ ε := mem_ball_self ε0
  have m0 : (0 : Fin g → ℂ) ∈ ball (0 : Fin g → ℂ) ε := mem_ball_self ε0
  obtain ⟨e⟩ : Nonempty (I₀ ⊕ Fin g ≃ Fin (Fintype.card (I₀ ⊕ Fin g))) :=
    ⟨Fintype.equivFin _⟩
  refine ⟨_, fun j => Sum.elim P.val t (e.symm j), ε, δ, Ψ, ε0, δ0,
    (ball_subset_ball εb).trans hε'', ?_, ?_, ?_, ?_, ?_⟩
  · refine ringHom_ext P fun p => ?_
    rw [hΨ b₀ mb 0 m0, emb0, hX₀, e₀]
  · intro b hb z hz
    refine ⟨hcomp b hb z hz, fun c => ?_, fun D h0 hLD hDt => ?_⟩
    · have := congrFun (hX _ (inU b hb z hz)).2.1 (Sum.inr c)
      rw [hev, hQ, hemb] at this
      rw [← hT c, hΨ b hb z hz, hemb]
      simpa using this
    · obtain ⟨F, hF, hFv⟩ := hasFDerivAt_family (ψ b) Q (X (b, emb z))
      refine der_zero P (Ψ b z) (ψ b) (X (b, emb z)) (hcomp b hb z hz) (hval b hb z hz) t T hT F
        (by rw [← hQ]; exact hFv) (fun v hv => ?_) D h0 hLD hDt
      refine (hX _ (inU b hb z hz)).2.2 v ?_
      have hF' : HasFDerivAt (fun x => Φ (b, x)) F (X (b, emb z)) := by
        rw [hΦd]; exact hF
      show fderiv ℂ (fun x => Φ (b, x)) (X (b, emb z)) v = 0
      rw [hF'.fderiv, hv]
  · intro a
    obtain ⟨p, rfl⟩ := P.algebraMap_surjective a
    have hG : DifferentiableOn ℂ
        (fun bz : (Fin n → ℂ) × (Fin g → ℂ) => (bz.1, X (bz.1, emb bz.2)))
        (ball b₀ ε ×ˢ ball (0 : Fin g → ℂ) ε) := by
      refine differentiableOn_fst.prodMk (hXd.comp (differentiableOn_fst.prodMk ?_) ?_)
      · rw [hemb]
        have hdz : Differentiable ℂ (fun z : Fin g → ℂ => (Sum.elim 0 z : K₀ ⊕ Fin g → ℂ)) :=
          differentiable_elim
        exact (hdz.comp (ContinuousLinearMap.snd ℂ (Fin n → ℂ) (Fin g → ℂ)).differentiable).differentiableOn
      · exact fun bz hbz => inU _ hbz.1 _ hbz.2
    refine DifferentiableOn.congr (f := fun bz : (Fin n → ℂ) × (Fin g → ℂ) =>
      MvPolynomial.eval₂ (ψ bz.1) (X (bz.1, emb bz.2)) p) ?_ fun bz hbz => hΨ _ hbz.1 _ hbz.2 p
    exact (differentiableOn_eval₂ ψ hψ p).comp hG fun bz hbz =>
      ⟨hε'' (ball_subset_ball εb hbz.1), trivial⟩
  · exact fun c => ⟨e (Sum.inr c), by simp⟩
  · intro b hb χ hχ hj
    have hb' : b ∈ ball b₀ ε := ball_subset_ball δb hb
    have hx : (fun i => χ (P.val i)) ∈ ball x₀ δ' := by
      refine (dist_pi_lt_iff δ'0).2 fun i => ?_
      have := hj (e (Sum.inl i))
      rw [← hx₀, dist_eq_norm]
      simp only [Equiv.symm_apply_apply, Sum.elim_inl] at this
      exact this.trans_le δa
    have hz : (fun c => χ (t c)) ∈ ball (0 : Fin g → ℂ) ε := by
      refine (dist_pi_lt_iff ε0).2 fun c => ?_
      have := hj (e (Sum.inr c))
      simp only [Equiv.symm_apply_apply, Sum.elim_inr, ht, sub_zero] at this
      rw [dist_eq_norm]
      simpa using this.trans_le δb
    refine ⟨hz, ?_⟩
    have hinv := (hXinv b (ball_subset_ball δa hb) _ hx).2.2
    rw [eQ b χ hχ] at hinv
    refine ringHom_ext P fun p => ?_
    rw [hΨ b hb' _ hz, hemb]
    show _ = MvPolynomial.eval₂ (ψ b) (X (b, Sum.elim (0 : K₀ → ℂ) fun c => χ (t c))) p
    rw [hinv, algebraMap_ring_eq, hχ]
end GlobalTheory.CompanionTheory.Ar.StdSmoothChart
