-- Prove2me | solution 1 for FiniteEnergyPlane.graphDbarJet_rescaled_bounds_puncturedDisk
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-16T11:01:54.159843+00:00
-- url     : https://prove2.me/submissions/e4577ec3-abb0-450f-9d55-f46f8cd787fc
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_6f.hex_ea.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart
import Definitions.hex_57.hex_8e.Def_FredholmBanach_Setting
import Theorems.hex_b5.hex_ae.Thm_FiniteEnergyPlane_graphDbarJet_add_right
import Theorems.hex_4b.hex_eb.Thm_DbarRegularity_norm_iteratedFDeriv_le_of_add_affine
import Theorems.hex_5f.hex_bb.Thm_DbarRegularity_exists_bound_iteratedFDeriv_prodMk_of_isCompact
import Theorems.hex_d9.hex_fe.Thm_FiniteEnergyPlane_contDiffOn_jtilde_param
import Theorems.hex_a9.hex_79.Thm_FiniteEnergyPlane_contDiffOn_graphDbarJet_param
import Theorems.hex_7a.hex_62.Thm_FiniteEnergyPlane_graphDbarJet_rescaled_bounds_near_puncture
import Mathlib.Analysis.InnerProductSpace.Calculus



/-!
# Kreg leaf CB 66f7ffbf: glue
-/

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

noncomputable section

namespace CBR

lemma cylWeight_pos (Γ₀ : Finset ℂ) {z : ℂ} (hz : z ∉ (Γ₀ : Set ℂ)) : 0 < cylWeight Γ₀ z := by
  unfold cylWeight
  refine Finset.prod_pos fun w hw => norm_pos_iff.2 (sub_ne_zero.2 ?_)
  rintro rfl
  exact hz hw

lemma cylWeight_contDiffAt (Γ₀ : Finset ℂ) {z : ℂ} (hz : z ∉ (Γ₀ : Set ℂ)) :
    ContDiffAt ℝ ∞ (cylWeight Γ₀) z := by
  unfold cylWeight
  refine contDiffAt_prod fun w hw => ?_
  have hne : z - w ≠ 0 := sub_ne_zero.2 (by rintro rfl; exact hz hw)
  exact (contDiffAt_norm ℝ hne).comp z (contDiffAt_id.sub contDiffAt_const)

lemma cylWeight_inv_contDiffAt (Γ₀ : Finset ℂ) {z : ℂ} (hz : z ∉ (Γ₀ : Set ℂ)) :
    ContDiffAt ℝ ∞ (fun z => (cylWeight Γ₀ z)⁻¹) z :=
  (cylWeight_contDiffAt Γ₀ hz).inv (cylWeight_pos Γ₀ hz).ne'

lemma three_le_infty : (3 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  exact WithTop.coe_le_coe.2 le_top

abbrev L1 := ℂ [×1]→L[ℝ] ℂ
abbrev L2 := ℂ [×2]→L[ℝ] ℂ

variable {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- The rescaling `(z, (p, (b, X), Y)) ↦ (p, z, b, w⁻¹ X, w⁻² Y)`. -/
def jetG (Γ₀ : Finset ℂ) (q : ℂ × (Λ × (ℂ × L1) × L2)) : Λ × ℂ × ℂ × L1 × L2 :=
  (q.2.1, q.1, q.2.2.1.1, (cylWeight Γ₀ q.1)⁻¹ • q.2.2.1.2, ((cylWeight Γ₀ q.1)⁻¹) ^ 2 • q.2.2.2)

lemma jetG_contDiffAt (Γ₀ : Finset ℂ) {q : ℂ × (Λ × (ℂ × L1) × L2)}
    (hz : q.1 ∉ (Γ₀ : Set ℂ)) : ContDiffAt ℝ ∞ (jetG (Λ := Λ) Γ₀) q := by
  have hi : ContDiffAt ℝ ∞ (fun q : ℂ × (Λ × (ℂ × L1) × L2) => (cylWeight Γ₀ q.1)⁻¹) q :=
    (cylWeight_inv_contDiffAt Γ₀ hz).comp q contDiffAt_fst
  have h1 : ContDiffAt ℝ ∞ (fun q : ℂ × (Λ × (ℂ × L1) × L2) => q.2.1) q := by fun_prop
  have h2 : ContDiffAt ℝ ∞ (fun q : ℂ × (Λ × (ℂ × L1) × L2) => q.1) q := by fun_prop
  have h3 : ContDiffAt ℝ ∞ (fun q : ℂ × (Λ × (ℂ × L1) × L2) => q.2.2.1.1) q := by fun_prop
  have h4' : ContDiffAt ℝ ∞ (fun q : ℂ × (Λ × (ℂ × L1) × L2) => q.2.2.1.2) q := by fun_prop
  have h5' : ContDiffAt ℝ ∞ (fun q : ℂ × (Λ × (ℂ × L1) × L2) => q.2.2.2) q := by fun_prop
  have h4 := hi.smul h4'
  have h5 := (hi.pow 2).smul h5'
  exact h1.prodMk (h2.prodMk (h3.prodMk (h4.prodMk h5)))

/-- The weighted jet as a function of `(z, (p, a, Y))`. -/
def jetF (H : V 1 → ℝ) (J : Λ → V 1 → V 1 →L[ℝ] V 1) (Φ : ℂ × ℂ → V 1) (Γ₀ : Finset ℂ)
    (q : ℂ × (Λ × (ℂ × L1) × L2)) : ℂ × L1 :=
  graphDbarJet Φ (Jtilde H (J q.2.1)) Γ₀ q.1 q.2.2.1.1
    ((cylWeight Γ₀ q.1)⁻¹ • q.2.2.1.2) (((cylWeight Γ₀ q.1)⁻¹) ^ 2 • q.2.2.2)

lemma jetF_contDiffOn (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : Λ → V 1 → V 1 →L[ℝ] V 1) (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (Φ : ℂ × ℂ → V 1) (Γ₀ : Finset ℂ) (R c : ℝ)
    (hΦs : ContDiffOn ℝ ∞ Φ ((ball (0 : ℂ) R \ (Γ₀ : Set ℂ)) ×ˢ ball (0 : ℂ) c))
    (hbij : ∀ z ∈ ball (0 : ℂ) R \ (Γ₀ : Set ℂ), ∀ b ∈ ball (0 : ℂ) c,
      Φ (z, b) ≠ 0 ∧ Function.Bijective (fderiv ℝ Φ (z, b))) :
    ContDiffOn ℝ ∞ (jetF H J Φ Γ₀)
      {q | q.1 ∈ ball (0 : ℂ) R \ (Γ₀ : Set ℂ) ∧ q.2.2.1.1 ∈ ball (0 : ℂ) c} := by
  have hWo : IsOpen ((ball (0 : ℂ) R \ (Γ₀ : Set ℂ)) ×ˢ ball (0 : ℂ) c) :=
    (isOpen_ball.sdiff Γ₀.finite_toSet.isClosed).prod isOpen_ball
  have hSM := contDiffOn_graphDbarJet_param Φ _ hWo hΦs
    (fun q hq => (hbij q.1 hq.1 q.2 hq.2).2) (fun p => Jtilde H (J p)) {y | y ≠ 0}
    isOpen_ne (contDiffOn_jtilde_param H hH J hsmooth)
    (fun q hq => (hbij q.1 hq.1 q.2 hq.2).1) Γ₀
  have hg : ContDiffOn ℝ ∞ (jetG (Λ := Λ) Γ₀)
      {q | q.1 ∈ ball (0 : ℂ) R \ (Γ₀ : Set ℂ) ∧ q.2.2.1.1 ∈ ball (0 : ℂ) c} :=
    fun q hq => (jetG_contDiffAt Γ₀ hq.1.2).contDiffWithinAt
  have heq : jetF H J Φ Γ₀ = (fun x : Λ × ℂ × ℂ × L1 × L2 =>
      graphDbarJet Φ (Jtilde H (J x.1)) Γ₀ x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) ∘ jetG Γ₀ := rfl
  rw [heq]
  refine hSM.comp hg ?_
  intro q hq
  exact ⟨⟨hq.1, hq.2⟩, hq.1.2⟩

lemma jetF_affine (H : V 1 → ℝ) (J : Λ → V 1 → V 1 →L[ℝ] V 1) (Φ : ℂ × ℂ → V 1)
    (Γ₀ : Finset ℂ) (z : ℂ) (x : Λ × (ℂ × L1) × L2) (v v' : L2) :
    jetF H J Φ Γ₀ (z, x + (0, 0, v + v')) =
      jetF H J Φ Γ₀ (z, x + (0, 0, v)) + jetF H J Φ Γ₀ (z, x + (0, 0, v')) - jetF H J Φ Γ₀ (z, x) := by
  simp only [jetF, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero, add_zero, smul_add]
  have e1 := graphDbarJet_add_right Φ (Jtilde H (J x.1)) Γ₀ z x.2.1.1
    ((cylWeight Γ₀ z)⁻¹ • x.2.1.2)
    (((cylWeight Γ₀ z)⁻¹) ^ 2 • x.2.2 + ((cylWeight Γ₀ z)⁻¹) ^ 2 • v) (((cylWeight Γ₀ z)⁻¹) ^ 2 • v')
  have e2 := graphDbarJet_add_right Φ (Jtilde H (J x.1)) Γ₀ z x.2.1.1
    ((cylWeight Γ₀ z)⁻¹ • x.2.1.2) (((cylWeight Γ₀ z)⁻¹) ^ 2 • x.2.2) (((cylWeight Γ₀ z)⁻¹) ^ 2 • v')
  rw [← add_assoc, e1, e2]
  abel

theorem cbr_main (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hpos₀ : 0 < dlambdaEnergy H (ball 0 1 \ Γ₀) u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1))
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) :
    ∃ r > 0, ∃ c₁ > 0, ∃ K : ℝ,
      (∀ p ∈ ball p₀ r, ContinuousOn (fun w : ℂ × (ℂ × (ℂ [×1]→L[ℝ] ℂ)) × (ℂ [×2]→L[ℝ] ℂ) =>
        graphDbarJet Φ (Jtilde H (J p)) Γ₀ w.1 w.2.1.1 ((cylWeight Γ₀ w.1)⁻¹ • w.2.1.2) (((cylWeight Γ₀ w.1)⁻¹) ^ 2 • w.2.2))
        ((ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) ×ˢ (ball (0 : ℂ × (ℂ [×1]→L[ℝ] ℂ)) c₁ ×ˢ univ))) ∧
      (∀ z ∈ (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)), ContDiffOn ℝ 3 (fun w : Λ × (ℂ × (ℂ [×1]→L[ℝ] ℂ)) × (ℂ [×2]→L[ℝ] ℂ) =>
        graphDbarJet Φ (Jtilde H (J w.1)) Γ₀ z w.2.1.1 ((cylWeight Γ₀ z)⁻¹ • w.2.1.2) (((cylWeight Γ₀ z)⁻¹) ^ 2 • w.2.2))
        (ball p₀ r ×ˢ (ball (0 : ℂ × (ℂ [×1]→L[ℝ] ℂ)) c₁ ×ˢ univ))) ∧
      ∀ k ≤ 3, ∀ z ∈ (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)), ∀ p ∈ ball p₀ r, ∀ a ∈ ball (0 : ℂ × (ℂ [×1]→L[ℝ] ℂ)) c₁, ∀ Q : (ℂ [×2]→L[ℝ] ℂ),
        ‖iteratedFDeriv ℝ k (fun w : Λ × (ℂ × (ℂ [×1]→L[ℝ] ℂ)) × (ℂ [×2]→L[ℝ] ℂ) =>
          graphDbarJet Φ (Jtilde H (J w.1)) Γ₀ z w.2.1.1 ((cylWeight Γ₀ z)⁻¹ • w.2.1.2) (((cylWeight Γ₀ z)⁻¹) ^ 2 • w.2.2)) (p, a, Q)‖ ≤ K * (1 + ‖Q‖) := by
  have hΓ : (Γ₀ : Set ℂ) ⊆ ball 0 1 := hu₀.1
  obtain ⟨hc, R, hR, hΦs, hbij, -⟩ := id hΦ
  have hF := jetF_contDiffOn H hH J hsmooth Φ Γ₀ R c hΦs hbij
  have hUo : IsOpen {q : ℂ × (Λ × (ℂ × L1) × L2) |
      q.1 ∈ ball (0 : ℂ) R \ (Γ₀ : Set ℂ) ∧ q.2.2.1.1 ∈ ball (0 : ℂ) c} :=
    ((isOpen_ball.sdiff Γ₀.finite_toSet.isClosed).preimage continuous_fst).inter
      (isOpen_ball.preimage (by fun_prop))
  have hD : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), z ∈ ball (0 : ℂ) R \ (Γ₀ : Set ℂ) :=
    fun z hz => ⟨mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 hz.1).trans hR), hz.2⟩
  -- the bound near the punctures
  have hE := fun w (hw : w ∈ Γ₀) =>
    graphDbarJet_rescaled_bounds_near_puncture H hH e ρ Γ₀ u₀ hΓ c Φ hΦ J hsmooth p₀ w hw
  choose! ε hε δE hδE ME hME using hE
  -- the bound away from the punctures
  have hKc : IsCompact (closedBall (0 : ℂ) 1 \ ⋃ w ∈ Γ₀, ball w (ε w)) :=
    (isCompact_closedBall _ _).diff (isOpen_biUnion fun w _ => isOpen_ball)
  have hKU : ∀ z ∈ closedBall (0 : ℂ) 1 \ ⋃ w ∈ Γ₀, ball w (ε w),
      (z, ((p₀, 0, 0) : Λ × (ℂ × L1) × L2)) ∈ {q : ℂ × (Λ × (ℂ × L1) × L2) |
        q.1 ∈ ball (0 : ℂ) R \ (Γ₀ : Set ℂ) ∧ q.2.2.1.1 ∈ ball (0 : ℂ) c} := by
    intro z hz
    refine ⟨⟨?_, ?_⟩, by simpa using hc⟩
    · exact mem_ball_zero_iff.2 (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hz.1) hR)
    · intro hzΓ
      exact hz.2 (mem_biUnion hzΓ (mem_ball_self (hε z hzΓ)))
  obtain ⟨δ', hδ', M', hM'⟩ := DbarRegularity.exists_bound_iteratedFDeriv_prodMk_of_isCompact _ hUo 3
    (jetF H J Φ Γ₀) (hF.of_le three_le_infty) _ hKc _ hKU
  obtain ⟨δ₀, hδ₀⟩ : ∃ δ₀, δ₀ = min δ' (Γ₀.inf' hΓ₀ δE) := ⟨_, rfl⟩
  have hδ₀p : 0 < δ₀ := hδ₀ ▸ lt_min hδ' ((Finset.lt_inf'_iff hΓ₀).2 fun w hw => hδE w hw)
  obtain ⟨M₀, hM₀⟩ : ∃ M₀, M₀ = max M' (Γ₀.sup' hΓ₀ ME) := ⟨_, rfl⟩
  have hB : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      ∀ x ∈ ball ((p₀, 0, 0) : Λ × (ℂ × L1) × L2) δ₀, ∀ m ≤ 3,
        ‖iteratedFDeriv ℝ m (fun y => jetF H J Φ Γ₀ (z, y)) x‖ ≤ M₀ := by
    intro z hz x hx m hm
    by_cases hzw : ∃ w ∈ Γ₀, z ∈ ball w (ε w)
    · obtain ⟨w, hw, hzw⟩ := hzw
      have hne : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 (by rintro rfl; exact hz.2 hw))
      have hxw : x ∈ ball ((p₀, 0, 0) : Λ × (ℂ × L1) × L2) (δE w) :=
        ball_subset_ball (hδ₀ ▸ (min_le_right _ _).trans (Finset.inf'_le _ hw)) hx
      exact (hME w hw z hne (by simpa [dist_eq_norm] using hzw) x hxw m hm).trans
        (hM₀ ▸ (Finset.le_sup' ME hw).trans (le_max_right _ _))
    · have hzK : z ∈ closedBall (0 : ℂ) 1 \ ⋃ w ∈ Γ₀, ball w (ε w) := by
        refine ⟨ball_subset_closedBall hz.1, ?_⟩
        simp only [mem_iUnion]
        rintro ⟨w, hw, h⟩
        exact hzw ⟨w, hw, h⟩
      exact (hM' z hzK x (ball_subset_ball (hδ₀ ▸ min_le_left _ _) hx) m hm).trans
        (hM₀ ▸ le_max_left _ _)
  have hsub : ∀ a : ℂ × L1, a ∈ ball (0 : ℂ × L1) (min δ₀ c) → a.1 ∈ ball (0 : ℂ) c :=
    fun a ha => mem_ball_zero_iff.2 ((norm_fst_le a).trans_lt
      ((mem_ball_zero_iff.1 ha).trans_le (min_le_right _ _)))
  refine ⟨δ₀, hδ₀p, min δ₀ c, lt_min hδ₀p hc, 3 * M₀ + 4 * M₀ / δ₀, ?_, ?_, ?_⟩
  · intro p hp
    have hcomp' : ContinuousOn (fun w : ℂ × (ℂ × L1) × L2 => jetF H J Φ Γ₀ (w.1, (p, w.2.1, w.2.2)))
        ((ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) ×ˢ (ball (0 : ℂ × L1) (min δ₀ c) ×ˢ univ)) :=
      hF.continuousOn.comp (by fun_prop) fun w hw => ⟨hD _ hw.1, hsub _ hw.2.1⟩
    exact hcomp'
  · intro z hz
    have h : ContDiffOn ℝ 3 (fun y : Λ × (ℂ × L1) × L2 => jetF H J Φ Γ₀ (z, y))
        (ball p₀ δ₀ ×ˢ (ball (0 : ℂ × L1) (min δ₀ c) ×ˢ univ)) :=
      (hF.comp (contDiff_prodMk_right z).contDiffOn fun x hx => ⟨hD z hz, hsub _ hx.2.1⟩).of_le
        three_le_infty
    exact h
  · intro k hk z hz p hp a ha Q
    have hSo : IsOpen {x : Λ × (ℂ × L1) × L2 | x.2.1.1 ∈ ball (0 : ℂ) c} :=
      isOpen_ball.preimage (by fun_prop)
    have hfS : ContDiffOn ℝ 3 (fun y : Λ × (ℂ × L1) × L2 => jetF H J Φ Γ₀ (z, y))
        {x : Λ × (ℂ × L1) × L2 | x.2.1.1 ∈ ball (0 : ℂ) c} :=
      (hF.comp (contDiff_prodMk_right z).contDiffOn fun x hx => ⟨hD z hz, hx⟩).of_le
        three_le_infty
    let ι : L2 →L[ℝ] Λ × (ℂ × L1) × L2 :=
      (ContinuousLinearMap.inr ℝ Λ _).comp (ContinuousLinearMap.inr ℝ (ℂ × L1) _)
    have hιv : ∀ v, ι v = (0, 0, v) := fun v => rfl
    have hSι : ∀ x ∈ {x : Λ × (ℂ × L1) × L2 | x.2.1.1 ∈ ball (0 : ℂ) c}, ∀ v, x + ι v ∈
        {x : Λ × (ℂ × L1) × L2 | x.2.1.1 ∈ ball (0 : ℂ) c} := by
      intro x hx v
      simpa [hιv] using hx
    have haff : ∀ x ∈ {x : Λ × (ℂ × L1) × L2 | x.2.1.1 ∈ ball (0 : ℂ) c}, ∀ v v',
        jetF H J Φ Γ₀ (z, x + ι (v + v')) =
          jetF H J Φ Γ₀ (z, x + ι v) + jetF H J Φ Γ₀ (z, x + ι v') - jetF H J Φ Γ₀ (z, x) := by
      intro x _ v v'
      simp only [hιv]
      exact jetF_affine H J Φ Γ₀ z x v v'
    have hS₀S : {x : Λ × (ℂ × L1) × L2 | x.1 ∈ ball p₀ δ₀ ∧ x.2.1 ∈ ball (0 : ℂ × L1) (min δ₀ c) ∧
        x.2.2 = 0} ⊆ {x : Λ × (ℂ × L1) × L2 | x.2.1.1 ∈ ball (0 : ℂ) c} :=
      fun x hx => hsub _ hx.2.1
    have hMb : ∀ x ∈ {x : Λ × (ℂ × L1) × L2 | x.1 ∈ ball p₀ δ₀ ∧
        x.2.1 ∈ ball (0 : ℂ × L1) (min δ₀ c) ∧ x.2.2 = 0}, ∀ v : L2, ‖v‖ < δ₀ → ∀ m ≤ 3,
        ‖iteratedFDeriv ℝ m (fun y => jetF H J Φ Γ₀ (z, y)) (x + ι v)‖ ≤ M₀ := by
      intro x hx v hv m hm
      refine hB z hz _ ?_ m hm
      obtain ⟨hx1, hx2, hx3⟩ := hx
      have h2 : ‖x.2.1‖ < δ₀ := (mem_ball_zero_iff.1 hx2).trans_le (min_le_left _ _)
      rw [mem_ball, hιv, Prod.dist_eq, Prod.dist_eq]
      refine max_lt ?_ (max_lt ?_ ?_)
      · simpa using hx1
      · simpa [dist_eq_norm] using h2
      · simpa [hx3, dist_eq_norm] using hv
    have key := DbarRegularity.norm_iteratedFDeriv_le_of_add_affine _ hSo 3
      (fun y => jetF H J Φ Γ₀ (z, y)) hfS ι hSι haff _ hS₀S δ₀ M₀ hδ₀p hMb (p, a, 0)
      ⟨hp, ha, rfl⟩ Q k hk
    have hpt : ((p, a, 0) : Λ × (ℂ × L1) × L2) + ι Q = (p, a, Q) := by
      rw [hιv]; simp
    rw [hpt] at key
    exact key

end CBR

end

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hpos₀ : 0 < dlambdaEnergy H (ball 0 1 \ Γ₀) u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1))
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) :
    ∃ r > 0, ∃ c₁ > 0, ∃ K : ℝ,
      (∀ p ∈ ball p₀ r, ContinuousOn (fun w : ℂ × (ℂ × (ℂ [×1]→L[ℝ] ℂ)) × (ℂ [×2]→L[ℝ] ℂ) =>
        graphDbarJet Φ (Jtilde H (J p)) Γ₀ w.1 w.2.1.1 ((cylWeight Γ₀ w.1)⁻¹ • w.2.1.2) (((cylWeight Γ₀ w.1)⁻¹) ^ 2 • w.2.2))
        ((ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) ×ˢ (ball (0 : ℂ × (ℂ [×1]→L[ℝ] ℂ)) c₁ ×ˢ univ))) ∧
      (∀ z ∈ (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)), ContDiffOn ℝ 3 (fun w : Λ × (ℂ × (ℂ [×1]→L[ℝ] ℂ)) × (ℂ [×2]→L[ℝ] ℂ) =>
        graphDbarJet Φ (Jtilde H (J w.1)) Γ₀ z w.2.1.1 ((cylWeight Γ₀ z)⁻¹ • w.2.1.2) (((cylWeight Γ₀ z)⁻¹) ^ 2 • w.2.2))
        (ball p₀ r ×ˢ (ball (0 : ℂ × (ℂ [×1]→L[ℝ] ℂ)) c₁ ×ˢ univ))) ∧
      ∀ k ≤ 3, ∀ z ∈ (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)), ∀ p ∈ ball p₀ r, ∀ a ∈ ball (0 : ℂ × (ℂ [×1]→L[ℝ] ℂ)) c₁, ∀ Q : (ℂ [×2]→L[ℝ] ℂ),
        ‖iteratedFDeriv ℝ k (fun w : Λ × (ℂ × (ℂ [×1]→L[ℝ] ℂ)) × (ℂ [×2]→L[ℝ] ℂ) =>
          graphDbarJet Φ (Jtilde H (J w.1)) Γ₀ z w.2.1.1 ((cylWeight Γ₀ z)⁻¹ • w.2.1.2) (((cylWeight Γ₀ z)⁻¹) ^ 2 • w.2.2)) (p, a, Q)‖ ≤ K * (1 + ‖Q‖) :=
  CBR.cbr_main H hH e ρ he z₀ hz₀ C hQ J δ hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ
