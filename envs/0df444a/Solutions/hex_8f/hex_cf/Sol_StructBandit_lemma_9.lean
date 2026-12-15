-- Prove2me | solution 1 for StructBandit.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:12:18.492687+00:00
-- url     : https://prove2.me/submissions/5835ce27-ab57-4cc4-9d84-626de60449f5

import Mathlib
import Definitions.hex_cc.hex_9e.Def_StructBandit_PPrime

open scoped BigOperators
open StructBandit

namespace SB9

variable {X : Type*} [Fintype X] [Nonempty X] {R : Finset ℝ}

lemma optArms_eq_singleton_iff (Q : R → X → ℝ) (x₀ : X) :
    optArms Q = {x₀} ↔ ∀ x, x ≠ x₀ → mean Q x < mean Q x₀ := by
  classical
  have hle : ∀ x, mean Q x ≤ rewStar Q := fun x => Finset.le_sup' (mean Q) (Finset.mem_univ x)
  constructor
  · intro h x hx
    have h0 : x₀ ∈ optArms Q := by rw [h]; exact Finset.mem_singleton_self _
    have hx' : x ∉ optArms Q := by rw [h]; simpa using hx
    unfold optArms at h0 hx'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h0 hx'
    rw [h0]
    exact lt_of_le_of_ne (hle x) hx'
  · intro h
    have hstar : rewStar Q = mean Q x₀ := by
      obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (mean Q)
      by_cases hyx : y = x₀
      · unfold rewStar; rw [hy, hyx]
      · have := h y hyx
        have h2 := hle x₀
        unfold rewStar at h2
        rw [hy] at h2
        linarith
    ext x
    unfold optArms
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [hstar]
    constructor
    · intro hx
      by_contra hne
      have := h x hne
      linarith
    · rintro rfl; rfl

lemma continuous_mean (x : X) : Continuous (fun Q : R → X → ℝ => mean Q x) := by
  unfold mean
  fun_prop

lemma isOpen_U (x₀ : X) : IsOpen {Q : R → X → ℝ | ∀ x, x ≠ x₀ → mean Q x < mean Q x₀} := by
  rw [Set.setOf_forall]
  refine isOpen_iInter_of_finite fun x => ?_
  by_cases hx : x = x₀
  · simp [hx]
  · simp only [ne_eq, hx, not_false_eq_true, forall_const]
    exact isOpen_lt (continuous_mean x) (continuous_mean x₀)

lemma mean_comb (a b : ℝ) (Q W : R → X → ℝ) (x : X) :
    mean (a • Q + b • W) x = a * mean Q x + b * mean W x := by
  unfold mean
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma mean_bounds (hr : ∀ r : R, 0 ≤ (r : ℝ)) {Q : R → X → ℝ} (hQ : Q ∈ POmega R X) (x : X) :
    0 ≤ mean Q x ∧ mean Q x ≤ ∑ r : R, (r : ℝ) := by
  unfold mean
  constructor
  · exact Finset.sum_nonneg fun r _ => mul_nonneg (hr r) (hQ.1 r x)
  · refine Finset.sum_le_sum fun r _ => ?_
    have h1 : Q r x ≤ 1 := by
      rw [← hQ.2 x]
      exact Finset.single_le_sum (f := fun r => Q r x) (fun r _ => hQ.1 r x) (Finset.mem_univ r)
    nlinarith [hr r, hQ.1 r x]

/-- transfer of a feasible point from one column to another -/
lemma transfer {S : Set (R → X → ℝ)} (hS : IsStructureSet S) {P : R → X → ℝ} {κ : ℝ}
    (hκ : ∀ Q' : R → X → ℝ, (∀ x, ∑ r, Q' r x = 1) → (∀ r x, |Q' r x - P r x| < κ) → Q' ∈ S)
    (hPS : P ∈ S) (x₀ x' : X) {ρ θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hρ : 3 * ρ < κ * θ)
    {Q₁ : R → X → ℝ} (hQ1 : Q₁ ∈ S) (c₂ : R → ℝ) (hc2 : ∑ r, c₂ r = 1)
    (h1 : ∀ r, |Q₁ r x₀ - P r x₀| ≤ ρ) (h2 : ∀ r, |c₂ r - P r x₀| ≤ ρ) :
    ∃ Q₂ ∈ S, (∀ r, Q₂ r x₀ = c₂ r) ∧ mean Q₁ x' - θ * ∑ r : R, (r : ℝ) ≤ mean Q₂ x' := by
  classical
  set w : R → ℝ := fun r => (c₂ r - Q₁ r x₀) / θ + (Q₁ r x₀ - P r x₀) with hw
  set W : R → X → ℝ := fun r x => P r x + if x = x₀ then w r else 0 with hW
  have hP1 := (hS.subset hPS).2
  have hQ11 := (hS.subset hQ1).2
  have hwsum : ∑ r, w r = 0 := by
    simp only [hw, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib, hc2, hQ11 x₀,
      hP1 x₀]
    simp
  have hWS : W ∈ S := by
    apply hκ
    · intro x
      simp only [hW, Finset.sum_add_distrib, hP1 x]
      by_cases hx : x = x₀
      · simp only [hx, if_true, hwsum, add_zero]
      · simp [hx]
    · intro r x
      simp only [hW, add_sub_cancel_left]
      have hρ0 : 0 ≤ ρ := le_trans (abs_nonneg _) (h1 r)
      have hκpos : 0 < κ := by nlinarith
      by_cases hx : x = x₀
      · simp only [hx, if_true, hw]
        have ha : |c₂ r - Q₁ r x₀| ≤ 2 * ρ := by
          have : c₂ r - Q₁ r x₀ = (c₂ r - P r x₀) - (Q₁ r x₀ - P r x₀) := by ring
          rw [this]
          have := abs_sub (c₂ r - P r x₀) (Q₁ r x₀ - P r x₀)
          linarith [h1 r, h2 r]
        have hb : |(c₂ r - Q₁ r x₀) / θ| ≤ 2 * ρ / θ := by
          rw [abs_div, abs_of_pos hθ0]
          exact div_le_div_of_nonneg_right ha hθ0.le
        have hc : 2 * ρ / θ + ρ < κ := by
          have : 2 * ρ / θ + ρ ≤ 3 * ρ / θ := by
            rw [div_add' _ _ _ hθ0.ne', div_le_div_iff_of_pos_right hθ0]
            nlinarith
          have : 3 * ρ / θ < κ := by rw [div_lt_iff₀ hθ0]; exact hρ
          linarith
        have := abs_add_le ((c₂ r - Q₁ r x₀) / θ) (Q₁ r x₀ - P r x₀)
        linarith [h1 r]
      · simp [hx, hκpos]
  refine ⟨(1 - θ) • Q₁ + θ • W, hS.convex hQ1 hWS (by linarith) hθ0.le (by ring), ?_, ?_⟩
  · intro r
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hW, hw, if_true]
    field_simp
    ring
  · rw [mean_comb]
    have b1 := mean_bounds hS.rewards_nonneg (hS.subset hQ1) x'
    have b2 := mean_bounds hS.rewards_nonneg (hS.subset hWS) x'
    nlinarith [mul_nonneg hθ0.le b2.1, mul_le_mul_of_nonneg_left b1.2 hθ0.le]

lemma rewMax_le {S : Set (R → X → ℝ)} (hS : IsStructureSet S) {P : R → X → ℝ} {κ : ℝ}
    (hκ : ∀ Q' : R → X → ℝ, (∀ x, ∑ r, Q' r x = 1) → (∀ r x, |Q' r x - P r x| < κ) → Q' ∈ S)
    (hPS : P ∈ S) (x₀ x' : X) {ρ θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hρ : 3 * ρ < κ * θ)
    {Qa Qb : R → X → ℝ} (ha : optArms Qa = {x₀}) (hb : optArms Qb = {x₀})
    (hbsum : ∑ r, Qb r x₀ = 1)
    (h1 : ∀ r, |Qa r x₀ - P r x₀| ≤ ρ) (h2 : ∀ r, |Qb r x₀ - P r x₀| ≤ ρ) :
    rewMax S x' Qa ≤ rewMax S x' Qb + ((θ * ∑ r : R, (r : ℝ) : ℝ) : EReal) := by
  unfold rewMax
  refine iSup₂_le fun Q₁ hQ₁ => ?_
  obtain ⟨hQ1S, hcol⟩ := hQ₁
  have hcol' : ∀ r, Q₁ r x₀ = Qa r x₀ := fun r => hcol x₀ (by rw [ha]; simp) r
  obtain ⟨Q₂, hQ2S, hQ2col, hm⟩ := transfer hS hκ hPS x₀ x' hθ0 hθ1 hρ hQ1S (fun r => Qb r x₀)
    hbsum (fun r => by rw [hcol' r]; exact h1 r) h2
  have hmem : Q₂ ∈ {Q : R → X → ℝ | Q ∈ S ∧ ∀ y ∈ optArms Qb, ∀ r, Q r y = Qb r y} := by
    refine ⟨hQ2S, fun y hy r => ?_⟩
    rw [hb, Finset.mem_singleton] at hy
    rw [hy]; exact hQ2col r
  have h3 : ((mean Q₁ x' : ℝ) : EReal) ≤ ((mean Q₂ x' : ℝ) : EReal) + ((θ * ∑ r : R, (r : ℝ) : ℝ) : EReal) := by
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
  refine le_trans h3 (add_le_add_left ?_ _)
  exact le_iSup₂ (f := fun (Q : R → X → ℝ)
    (_ : Q ∈ {Q : R → X → ℝ | Q ∈ S ∧ ∀ y ∈ optArms Qb, ∀ r, Q r y = Qb r y}) =>
      ((mean Q x' : ℝ) : EReal)) Q₂ hmem

end SB9

open SB9 in
theorem solution {X : Type*} [Fintype X] [Nonempty X] {R : Finset ℝ} {S : Set (R → X → ℝ)}
    (hS : IsStructureSet S) :
    (∀ x₀ : X, ∃ U : Set (R → X → ℝ), IsOpen U ∧
        {Q | Q ∈ POmega R X ∧ optArms Q = {x₀}} = U ∩ POmega R X) ∧
    (∀ P ∈ relInt S, ∀ x₀ : X, optArms P = {x₀} → ∀ x' : X,
        ContinuousWithinAt (fun Q => rewMax S x' Q) (POmega R X) P) := by
  classical
  constructor
  · intro x₀
    refine ⟨{Q | ∀ x, x ≠ x₀ → mean Q x < mean Q x₀}, isOpen_U x₀, ?_⟩
    ext Q
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, optArms_eq_singleton_iff]
    tauto
  · intro P hP x₀ hx₀ x'
    obtain ⟨hPS, κ, hκ0, hκ⟩ := hP
    set C : ℝ := ∑ r : R, (r : ℝ) with hC
    have hC0 : 0 ≤ C := Finset.sum_nonneg fun r _ => hS.rewards_nonneg r
    have hPsum := (hS.subset hPS).2
    -- the value at P is real
    have hlow : ((mean P x' : ℝ) : EReal) ≤ rewMax S x' P := by
      unfold rewMax
      exact le_iSup₂ (f := fun (Q : R → X → ℝ)
        (_ : Q ∈ {Q : R → X → ℝ | Q ∈ S ∧ ∀ y ∈ optArms P, ∀ r, Q r y = P r y}) =>
          ((mean Q x' : ℝ) : EReal)) P ⟨hPS, fun _ _ _ => rfl⟩
    have hup : rewMax S x' P ≤ ((C : ℝ) : EReal) := by
      unfold rewMax
      refine iSup₂_le fun Q hQ => ?_
      rw [EReal.coe_le_coe_iff]
      exact (mean_bounds hS.rewards_nonneg (hS.subset hQ.1) x').2
    obtain ⟨a, ha⟩ : ∃ a : ℝ, rewMax S x' P = (a : EReal) := by
      induction hfp : rewMax S x' P with
      | bot => rw [hfp] at hlow; exact absurd hlow (by simp)
      | top => rw [hfp] at hup; exact absurd hup (by simp)
      | coe a => exact ⟨a, rfl⟩
    -- neighbourhood estimate
    have hev : ∀ δ : ℝ, 0 < δ → ∀ᶠ Q in nhdsWithin P (POmega R X),
        rewMax S x' P ≤ rewMax S x' Q + ((δ : ℝ) : EReal) ∧
        rewMax S x' Q ≤ rewMax S x' P + ((δ : ℝ) : EReal) := by
      intro δ hδ
      set θ : ℝ := min 1 (δ / (C + 1)) with hθ
      have hθ0 : 0 < θ := lt_min one_pos (by positivity)
      have hθ1 : θ ≤ 1 := min_le_left _ _
      have hθC : θ * C ≤ δ := by
        have h1 : θ ≤ δ / (C + 1) := min_le_right _ _
        rw [le_div_iff₀ (by linarith)] at h1
        nlinarith
      set ρ : ℝ := κ * θ / 4 with hρ
      have hρ0 : 0 < ρ := by positivity
      have hρ3 : 3 * ρ < κ * θ := by rw [hρ]; nlinarith [mul_pos hκ0 hθ0]
      have hU : {Q : R → X → ℝ | ∀ x, x ≠ x₀ → mean Q x < mean Q x₀} ∈ nhds P :=
        (isOpen_U x₀).mem_nhds ((optArms_eq_singleton_iff P x₀).1 hx₀)
      have hB : Metric.ball P ρ ∈ nhds P := Metric.ball_mem_nhds P hρ0
      have hmem : {Q : R → X → ℝ | ∀ x, x ≠ x₀ → mean Q x < mean Q x₀} ∩ Metric.ball P ρ ∩
          POmega R X ∈ nhdsWithin P (POmega R X) :=
        Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Filter.inter_mem hU hB)) self_mem_nhdsWithin
      refine Filter.mem_of_superset hmem ?_
      rintro Q ⟨⟨hQU, hQB⟩, hQΩ⟩
      have hQopt : optArms Q = {x₀} := (optArms_eq_singleton_iff Q x₀).2 hQU
      have hQd : ∀ r, |Q r x₀ - P r x₀| ≤ ρ := by
        intro r
        have h1 : dist (Q r x₀) (P r x₀) ≤ dist (Q r) (P r) := dist_le_pi_dist (Q r) (P r) x₀
        have h2 : dist (Q r) (P r) ≤ dist Q P := dist_le_pi_dist Q P r
        have h3 : dist Q P < ρ := hQB
        rw [Real.dist_eq] at h1
        linarith
      have hPd : ∀ r, |P r x₀ - P r x₀| ≤ ρ := fun r => by simp [hρ0.le]
      have e1 := rewMax_le hS hκ hPS x₀ x' hθ0 hθ1 hρ3 hx₀ hQopt (hQΩ.2 x₀) hPd hQd
      have e2 := rewMax_le hS hκ hPS x₀ x' hθ0 hθ1 hρ3 hQopt hx₀ (hPsum x₀) hQd hPd
      have hcoe : ((θ * C : ℝ) : EReal) ≤ ((δ : ℝ) : EReal) := EReal.coe_le_coe_iff.2 hθC
      exact ⟨le_trans e1 (add_le_add_right hcoe _), le_trans e2 (add_le_add_right hcoe _)⟩
    show Filter.Tendsto (fun Q => rewMax S x' Q) (nhdsWithin P (POmega R X)) (nhds (rewMax S x' P))
    rw [tendsto_order]
    constructor
    · intro b hb
      rw [ha] at hb
      obtain ⟨z, hz1, hz2⟩ := EReal.lt_iff_exists_real_btwn.1 hb
      have hza : z < a := by exact_mod_cast hz2
      filter_upwards [hev ((a - z) / 2) (by linarith)] with Q hQ
      have h1 := hQ.1
      rw [ha] at h1
      refine lt_of_lt_of_le hz1 ?_
      induction hq : rewMax S x' Q with
      | bot => rw [hq, EReal.bot_add] at h1; exact absurd h1 (by simp)
      | top => exact le_top
      | coe q =>
        rw [hq, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
        rw [EReal.coe_le_coe_iff]; linarith
    · intro b hb
      rw [ha] at hb
      obtain ⟨z, hz1, hz2⟩ := EReal.lt_iff_exists_real_btwn.1 hb
      have hza : a < z := by exact_mod_cast hz1
      filter_upwards [hev ((z - a) / 2) (by linarith)] with Q hQ
      have h1 := hQ.2
      rw [ha, ← EReal.coe_add] at h1
      refine lt_of_le_of_lt h1 (lt_trans ?_ hz2)
      rw [EReal.coe_lt_coe_iff]; linarith
