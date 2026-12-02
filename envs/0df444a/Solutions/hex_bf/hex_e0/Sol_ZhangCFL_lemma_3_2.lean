-- Prove2me | solution 1 for ZhangCFL.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-01T13:17:48.742784+00:00
-- url     : https://prove2.me/submissions/95e4df3a-633b-48e3-8040-c7f795a5c390

import Mathlib

section ZhangCFLHelpers

private lemma ereal_add_le_add {u₁ u₂ v₁ v₂ : EReal} (h1 : u₁ ≤ u₂) (h2 : v₁ ≤ v₂) :
    u₁ + v₁ ≤ u₂ + v₂ := by
  induction u₁ using EReal.rec with
  | bot => simp
  | top =>
    have hu2 : u₂ = ⊤ := top_le_iff.mp h1
    subst hu2
    induction v₁ using EReal.rec with
    | bot => simp
    | coe r =>
      have hv2 : v₂ ≠ ⊥ := fun hb => by subst hb; simp at h2
      rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.top_add_of_ne_bot hv2]
    | top =>
      have hv2 : v₂ = ⊤ := top_le_iff.mp h2
      subst hv2
      simp
  | coe r₁ =>
    induction u₂ using EReal.rec with
    | bot => simp at h1
    | top =>
      induction v₁ using EReal.rec with
      | bot => simp
      | coe s₁ =>
        have hv2 : v₂ ≠ ⊥ := fun hb => by subst hb; simp at h2
        rw [EReal.top_add_of_ne_bot hv2]
        exact le_top
      | top =>
        have hv2 : v₂ = ⊤ := top_le_iff.mp h2
        subst hv2
        simp
    | coe r₂ =>
      have hr : r₁ ≤ r₂ := EReal.coe_le_coe_iff.mp h1
      induction v₁ using EReal.rec with
      | bot => simp
      | top =>
        have hv2 : v₂ = ⊤ := top_le_iff.mp h2
        subst hv2
        rw [add_comm (r₁ : EReal) ⊤, add_comm (r₂ : EReal) ⊤,
          EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
          EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      | coe s₁ =>
        induction v₂ using EReal.rec with
        | bot => simp at h2
        | top =>
          rw [add_comm (r₂ : EReal) ⊤, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
          exact le_top
        | coe s₂ =>
          have hs : s₁ ≤ s₂ := EReal.coe_le_coe_iff.mp h2
          rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
          linarith

private lemma ereal_mul_le_mul_of_nonneg_left {c : ℝ} (hc : 0 ≤ c) {u v : EReal} (h : u ≤ v) :
    (c : EReal) * u ≤ (c : EReal) * v := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · have hcE : (0 : EReal) < (c : EReal) := EReal.coe_pos.mpr hc_pos
    induction u using EReal.rec with
    | bot =>
      rw [EReal.mul_bot_of_pos hcE]
      exact bot_le
    | top =>
      have hv : v = ⊤ := top_le_iff.mp h
      subst hv
      exact le_rfl
    | coe r =>
      induction v using EReal.rec with
      | bot => simp at h
      | top =>
        rw [EReal.mul_top_of_pos hcE]
        exact le_top
      | coe s =>
        have hrs : r ≤ s := EReal.coe_le_coe_iff.mp h
        rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
        exact mul_le_mul_of_nonneg_left hrs hc

private lemma ereal_mul_neg (x y : EReal) : x * (-y) = -(x * y) := by
  rw [mul_comm, EReal.neg_mul, mul_comm]

private lemma ereal_coe_mul_ne_top {c : ℝ} (hc : 0 ≤ c) {u : EReal} (hu : u ≠ ⊤) :
    (c : EReal) * u ≠ ⊤ := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · have hcE : (0 : EReal) < (c : EReal) := EReal.coe_pos.mpr hc_pos
    induction u using EReal.rec with
    | bot => rw [EReal.mul_bot_of_pos hcE]; simp
    | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_top _
    | top => exact absurd rfl hu

private lemma ereal_coe_mul_ne_bot {c : ℝ} (hc : 0 ≤ c) {u : EReal} (hu : u ≠ ⊥) :
    (c : EReal) * u ≠ ⊥ := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · have hcE : (0 : EReal) < (c : EReal) := EReal.coe_pos.mpr hc_pos
    induction u using EReal.rec with
    | bot => exact absurd rfl hu
    | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
    | top => rw [EReal.mul_top_of_pos hcE]; simp

private lemma ereal_neg_add_neg_of_ne_top {u v : EReal} (hu : u ≠ ⊤) (hv : v ≠ ⊤) :
    -u + -v = -(u + v) := by
  induction u using EReal.rec with
  | bot => simp [EReal.top_add_of_ne_bot (EReal.neg_eq_bot_iff.not.mpr hv)]
  | top => exact absurd rfl hu
  | coe r =>
    induction v using EReal.rec with
    | bot =>
      rw [EReal.neg_bot, EReal.add_bot, EReal.neg_bot, ← EReal.coe_neg, add_comm, EReal.top_add_coe]
    | top => exact absurd rfl hv
    | coe s => rw [← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_neg]; ring_nf

private lemma le_biSup_coe {F : Type*} {Y : Set F} (h : F → ℝ) {y : F} (hy : y ∈ Y) :
    (h y : EReal) ≤ ⨆ z ∈ Y, (h z : EReal) :=
  le_iSup_of_le y (le_iSup (fun _ : y ∈ Y => (h y : EReal)) hy)

private lemma iInf_neg_eq_neg_iSup {F : Type*} (Y : Set F) (h : F → ℝ) :
    (⨅ y ∈ Y, ((-h y : ℝ) : EReal)) = -(⨆ y ∈ Y, (h y : EReal)) := by
  apply le_antisymm
  · rw [← EReal.neg_le_neg_iff, neg_neg]
    refine iSup₂_le fun y hy => ?_
    rw [← neg_neg (h y : EReal), EReal.neg_le_neg_iff, ← EReal.coe_neg]
    exact iInf₂_le y hy
  · refine le_iInf₂ fun y hy => ?_
    rw [← EReal.neg_le_neg_iff, neg_neg, EReal.coe_neg, neg_neg]
    exact le_biSup_coe h hy

private lemma iSup_neg_eq_neg_iInf {F : Type*} (Y : Set F) (h : F → ℝ) :
    (⨆ y ∈ Y, ((-h y : ℝ) : EReal)) = -(⨅ y ∈ Y, (h y : EReal)) := by
  rw [← neg_inj, neg_neg, ← iInf_neg_eq_neg_iSup]
  congr 1; ext y; congr 1; ext _; simp

private lemma sup_pointwise_convex {E F : Type*} [AddCommGroup E] [Module ℝ E]
    (X : Set E) (Y : Set F) (f : E → F → ℝ)
    (hf : ∀ y ∈ Y, ConvexOn ℝ X (fun x => f x y))
    {x₁ x₂ : E} (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (⨆ y ∈ Y, (f (a • x₁ + b • x₂) y : EReal)) ≤
      (a : EReal) * (⨆ y ∈ Y, (f x₁ y : EReal)) +
        (b : EReal) * (⨆ y ∈ Y, (f x₂ y : EReal)) := by
  rcases Y.eq_empty_or_nonempty with rfl | _
  · have hbot : (⨆ y ∈ (∅ : Set F), (f (a • x₁ + b • x₂) y : EReal)) = ⊥ :=
      le_antisymm (iSup₂_le fun y hy => absurd hy (Set.notMem_empty y)) bot_le
    rw [hbot]
    exact bot_le
  · refine iSup₂_le fun y hy => ?_
    have hconv : f (a • x₁ + b • x₂) y ≤ a * f x₁ y + b * f x₂ y := by
      simpa [smul_eq_mul] using (hf y hy).2 hx₁ hx₂ ha hb hab
    have hcoe : (f (a • x₁ + b • x₂) y : EReal) ≤
        (a : EReal) * (f x₁ y : EReal) + (b : EReal) * (f x₂ y : EReal) := by
      rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
      exact hconv
    refine hcoe.trans (ereal_add_le_add ?_ ?_)
    · exact ereal_mul_le_mul_of_nonneg_left ha (le_biSup_coe (f x₁) hy)
    · exact ereal_mul_le_mul_of_nonneg_left hb (le_biSup_coe (f x₂) hy)

private lemma inf_joint_convex {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F]
    (X : Set E) (Y : Set F) (hY : Convex ℝ Y) (f : E → F → ℝ)
    (hf : ConvexOn ℝ (X ×ˢ Y) (fun z => f z.1 z.2))
    {x₁ x₂ : E} (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (⨅ y ∈ Y, (f (a • x₁ + b • x₂) y : EReal)) ≤
      (a : EReal) * (⨅ y ∈ Y, (f x₁ y : EReal)) +
        (b : EReal) * (⨅ y ∈ Y, (f x₂ y : EReal)) := by
  rcases Y.eq_empty_or_nonempty with rfl | hYne
  · have htop1 : (⨅ y ∈ (∅ : Set F), (f x₁ y : EReal)) = ⊤ :=
      le_antisymm le_top (le_iInf₂ fun y hy => absurd hy (Set.notMem_empty y))
    have htop2 : (⨅ y ∈ (∅ : Set F), (f x₂ y : EReal)) = ⊤ :=
      le_antisymm le_top (le_iInf₂ fun y hy => absurd hy (Set.notMem_empty y))
    rw [htop1, htop2]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simp
    · have haE : (0 : EReal) < (a : EReal) := EReal.coe_pos.mpr ha_pos
      have hnb : (b : EReal) * ⊤ ≠ ⊥ := ereal_coe_mul_ne_bot hb (by simp)
      rw [EReal.mul_top_of_pos haE, EReal.top_add_of_ne_bot hnb]
      exact le_top
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simp
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1
      simp
    obtain ⟨y₀, hy₀⟩ := hYne
    let I₁ : EReal := ⨅ y ∈ Y, (f x₁ y : EReal)
    let I₂ : EReal := ⨅ y ∈ Y, (f x₂ y : EReal)
    let L : EReal := ⨅ y ∈ Y, (f (a • x₁ + b • x₂) y : EReal)
    have hI₁_ne_top : I₁ ≠ ⊤ := ne_of_lt ((iInf₂_le y₀ hy₀).trans_lt (EReal.coe_lt_top _))
    have hI₂_ne_top : I₂ ≠ ⊤ := ne_of_lt ((iInf₂_le y₀ hy₀).trans_lt (EReal.coe_lt_top _))
    have h_bot_case : ∀ {u₁ u₂ : E}, u₁ ∈ X → u₂ ∈ X → ∀ {c d : ℝ}, 0 < c → 0 < d → c + d = 1 →
        (⨅ y ∈ Y, (f u₁ y : EReal)) = ⊥ →
        (⨅ y ∈ Y, (f (c • u₁ + d • u₂) y : EReal)) = ⊥ := by
      intro u₁ u₂ hu₁ hu₂ c d hc_pos hd_pos hcd hbot
      refine eq_bot_iff.mpr ?_
      by_contra hnb
      have hlt_bot : (⊥ : EReal) < ⨅ y ∈ Y, (f (c • u₁ + d • u₂) y : EReal) := not_le.mp hnb
      obtain ⟨r, -, hr_lt⟩ := EReal.exists_between_coe_real hlt_bot
      let bound : ℝ := (r - d * f u₂ y₀) / c
      have hex : ∃ y₁ ∈ Y, (f u₁ y₁ : EReal) < (bound : EReal) := by
        by_contra hno
        push Not at hno
        have hle : (bound : EReal) ≤ ⨅ y ∈ Y, (f u₁ y : EReal) := le_iInf₂ fun y hy => hno y hy
        rw [hbot] at hle
        exact (EReal.coe_ne_bot bound) (le_bot_iff.mp hle)
      obtain ⟨y₁, hy₁, hy₁_lt⟩ := hex
      have hy₁_lt' : f u₁ y₁ < bound := EReal.coe_lt_coe_iff.mp hy₁_lt
      have hy_comb : c • y₁ + d • y₀ ∈ Y := hY hy₁ hy₀ hc_pos.le hd_pos.le hcd
      have hconv : f (c • u₁ + d • u₂) (c • y₁ + d • y₀) ≤ c * f u₁ y₁ + d * f u₂ y₀ := by
        have h := hf.2 (Set.mk_mem_prod hu₁ hy₁) (Set.mk_mem_prod hu₂ hy₀) hc_pos.le hd_pos.le hcd
        simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using h
      have hcalc : c * f u₁ y₁ + d * f u₂ y₀ < r := by
        have h1 : c * f u₁ y₁ < c * bound := mul_lt_mul_of_pos_left hy₁_lt' hc_pos
        dsimp [bound] at h1
        rw [mul_div_cancel₀ _ hc_pos.ne'] at h1
        linarith
      have hL_le : (⨅ y ∈ Y, (f (c • u₁ + d • u₂) y : EReal)) < (r : EReal) :=
        (iInf₂_le (c • y₁ + d • y₀) hy_comb).trans_lt
          (EReal.coe_lt_coe_iff.mpr (hconv.trans_lt hcalc))
      exact absurd (lt_trans hL_le hr_lt) (lt_irrefl _)
    induction h1 : I₁ using EReal.rec with
    | top => exact absurd h1 hI₁_ne_top
    | bot =>
      have hLbot : L = ⊥ := h_bot_case hx₁ hx₂ ha_pos hb_pos hab h1
      have hI1' : (⨅ y ∈ Y, (f x₁ y : EReal)) = ⊥ := h1
      rw [show (⨅ y ∈ Y, (f (a • x₁ + b • x₂) y : EReal)) = L from rfl, hLbot]
      exact bot_le
    | coe r₁ =>
      induction h2 : I₂ using EReal.rec with
      | top => exact absurd h2 hI₂_ne_top
      | bot =>
        have hcomm : a • x₁ + b • x₂ = b • x₂ + a • x₁ := add_comm _ _
        have hLbot : L = ⊥ := by
          dsimp [L]
          rw [hcomm]
          exact h_bot_case hx₂ hx₁ hb_pos ha_pos (by linarith) h2
        rw [show (⨅ y ∈ Y, (f (a • x₁ + b • x₂) y : EReal)) = L from rfl, hLbot]
        exact bot_le
      | coe r₂ =>
        change L ≤ (a : EReal) * I₁ + (b : EReal) * I₂
        rw [h1, h2, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
        by_contra hlt
        push Not at hlt
        obtain ⟨t, ht1, ht2⟩ := EReal.exists_between_coe_real hlt
        have ht1' : a * r₁ + b * r₂ < t := EReal.coe_lt_coe_iff.mp ht1
        let ε : ℝ := t - (a * r₁ + b * r₂)
        have hε : 0 < ε := sub_pos.mpr ht1'
        have hex₁ : ∃ y₁ ∈ Y, f x₁ y₁ < r₁ + ε / (2 * a) := by
          by_contra hno
          push Not at hno
          have hle : ((r₁ + ε / (2 * a) : ℝ) : EReal) ≤ I₁ :=
            le_iInf₂ fun y hy => EReal.coe_le_coe_iff.mpr (hno y hy)
          rw [h1, EReal.coe_le_coe_iff] at hle
          have hpos : 0 < ε / (2 * a) := div_pos hε (by positivity)
          linarith
        have hex₂ : ∃ y₂ ∈ Y, f x₂ y₂ < r₂ + ε / (2 * b) := by
          by_contra hno
          push Not at hno
          have hle : ((r₂ + ε / (2 * b) : ℝ) : EReal) ≤ I₂ :=
            le_iInf₂ fun y hy => EReal.coe_le_coe_iff.mpr (hno y hy)
          rw [h2, EReal.coe_le_coe_iff] at hle
          have hpos : 0 < ε / (2 * b) := div_pos hε (by positivity)
          linarith
        obtain ⟨y₁, hy₁, hy₁_lt⟩ := hex₁
        obtain ⟨y₂, hy₂, hy₂_lt⟩ := hex₂
        have hy_comb : a • y₁ + b • y₂ ∈ Y := hY hy₁ hy₂ ha hb hab
        have hconv : f (a • x₁ + b • x₂) (a • y₁ + b • y₂) ≤ a * f x₁ y₁ + b * f x₂ y₂ := by
          have h := hf.2 (Set.mk_mem_prod hx₁ hy₁) (Set.mk_mem_prod hx₂ hy₂) ha hb hab
          simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using h
        have hcalc : a * f x₁ y₁ + b * f x₂ y₂ < t := by
          have h1' : a * f x₁ y₁ < a * (r₁ + ε / (2 * a)) := mul_lt_mul_of_pos_left hy₁_lt ha_pos
          have h2' : b * f x₂ y₂ < b * (r₂ + ε / (2 * b)) := mul_lt_mul_of_pos_left hy₂_lt hb_pos
          have ha_d : a * (r₁ + ε / (2 * a)) = a * r₁ + ε / 2 := by
            field_simp [ha_pos.ne']
          have hb_d : b * (r₂ + ε / (2 * b)) = b * r₂ + ε / 2 := by
            field_simp [hb_pos.ne']
          dsimp [ε] at h1' h2' ha_d hb_d
          linarith
        have hL_lt : L < (t : EReal) :=
          (iInf₂_le (a • y₁ + b • y₂) hy_comb).trans_lt (EReal.coe_lt_coe_iff.mpr (hconv.trans_lt hcalc))
        exact absurd (lt_trans hL_lt ht2) (lt_irrefl _)

end ZhangCFLHelpers

theorem solution {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (X : Set E) (Y : Set F) (hX : Convex ℝ X) (hY : Convex ℝ Y) (f : E → F → ℝ) :
    ((∀ y ∈ Y, ConvexOn ℝ X (fun x => f x y)) →
      ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        (⨆ y ∈ Y, (f (a • x₁ + b • x₂) y : EReal)) ≤
          (a : EReal) * (⨆ y ∈ Y, (f x₁ y : EReal)) +
            (b : EReal) * (⨆ y ∈ Y, (f x₂ y : EReal))) ∧
    ((∀ y ∈ Y, ConcaveOn ℝ X (fun x => f x y)) →
      ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        (a : EReal) * (⨅ y ∈ Y, (f x₁ y : EReal)) +
            (b : EReal) * (⨅ y ∈ Y, (f x₂ y : EReal)) ≤
          (⨅ y ∈ Y, (f (a • x₁ + b • x₂) y : EReal))) ∧
    (ConvexOn ℝ (X ×ˢ Y) (fun z => f z.1 z.2) →
      ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        (⨅ y ∈ Y, (f (a • x₁ + b • x₂) y : EReal)) ≤
          (a : EReal) * (⨅ y ∈ Y, (f x₁ y : EReal)) +
            (b : EReal) * (⨅ y ∈ Y, (f x₂ y : EReal))) ∧
    (ConcaveOn ℝ (X ×ˢ Y) (fun z => f z.1 z.2) →
      ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        (a : EReal) * (⨆ y ∈ Y, (f x₁ y : EReal)) +
            (b : EReal) * (⨆ y ∈ Y, (f x₂ y : EReal)) ≤
          (⨆ y ∈ Y, (f (a • x₁ + b • x₂) y : EReal))) := by
  let _ := hX
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hf x₁ hx₁ x₂ hx₂ a b ha hb hab
    exact sup_pointwise_convex X Y f hf hx₁ hx₂ ha hb hab
  · intro hf x₁ hx₁ x₂ hx₂ a b ha hb hab
    rcases Y.eq_empty_or_nonempty with rfl | hYne
    · have htop : (⨅ y ∈ (∅ : Set F), (f (a • x₁ + b • x₂) y : EReal)) = ⊤ :=
        le_antisymm le_top (le_iInf₂ fun y hy => absurd hy (Set.notMem_empty y))
      rw [htop]
      exact le_top
    · obtain ⟨y₀, hy₀⟩ := hYne
      have hconv_g : ∀ y ∈ Y, ConvexOn ℝ X (fun x => -f x y) := fun y hy => (hf y hy).neg
      have h1 := sup_pointwise_convex X Y (fun x y => -f x y) hconv_g hx₁ hx₂ ha hb hab
      rw [iSup_neg_eq_neg_iInf, iSup_neg_eq_neg_iInf, iSup_neg_eq_neg_iInf] at h1
      rw [ereal_mul_neg, ereal_mul_neg] at h1
      have hI₁_ne_top : (⨅ y ∈ Y, (f x₁ y : EReal)) ≠ ⊤ :=
        ne_of_lt ((iInf₂_le y₀ hy₀).trans_lt (EReal.coe_lt_top _))
      have hI₂_ne_top : (⨅ y ∈ Y, (f x₂ y : EReal)) ≠ ⊤ :=
        ne_of_lt ((iInf₂_le y₀ hy₀).trans_lt (EReal.coe_lt_top _))
      rw [ereal_neg_add_neg_of_ne_top (ereal_coe_mul_ne_top ha hI₁_ne_top)
        (ereal_coe_mul_ne_top hb hI₂_ne_top)] at h1
      exact EReal.neg_le_neg_iff.mp h1
  · intro hf x₁ hx₁ x₂ hx₂ a b ha hb hab
    exact inf_joint_convex X Y hY f hf hx₁ hx₂ ha hb hab
  · intro hf x₁ hx₁ x₂ hx₂ a b ha hb hab
    rcases Y.eq_empty_or_nonempty with rfl | hYne
    · have hbot1 : (⨆ y ∈ (∅ : Set F), (f x₁ y : EReal)) = ⊥ :=
        le_antisymm (iSup₂_le fun y hy => absurd hy (Set.notMem_empty y)) bot_le
      have hbot2 : (⨆ y ∈ (∅ : Set F), (f x₂ y : EReal)) = ⊥ :=
        le_antisymm (iSup₂_le fun y hy => absurd hy (Set.notMem_empty y)) bot_le
      rw [hbot1, hbot2]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1
        simp
      · have haE : (0 : EReal) < (a : EReal) := EReal.coe_pos.mpr ha_pos
        rw [EReal.mul_bot_of_pos haE, EReal.bot_add]
        exact bot_le
    · obtain ⟨y₀, hy₀⟩ := hYne
      have hconv_g : ConvexOn ℝ (X ×ˢ Y) (fun z => -f z.1 z.2) := hf.neg
      have h3 := inf_joint_convex X Y hY (fun x y => -f x y) hconv_g hx₁ hx₂ ha hb hab
      rw [iInf_neg_eq_neg_iSup, iInf_neg_eq_neg_iSup, iInf_neg_eq_neg_iSup] at h3
      rw [ereal_mul_neg, ereal_mul_neg] at h3
      have hS₁_lt : (a : EReal) * (⨆ y ∈ Y, (f x₁ y : EReal)) ≠ ⊥ :=
        ereal_coe_mul_ne_bot ha (ne_of_gt ((EReal.bot_lt_coe _).trans_le (le_biSup_coe (f x₁) hy₀)))
      have hS₂_lt : (b : EReal) * (⨆ y ∈ Y, (f x₂ y : EReal)) ≠ ⊥ :=
        ereal_coe_mul_ne_bot hb (ne_of_gt ((EReal.bot_lt_coe _).trans_le (le_biSup_coe (f x₂) hy₀)))
      have hneg_add : -( (a : EReal) * (⨆ y ∈ Y, (f x₁ y : EReal)) +
          (b : EReal) * (⨆ y ∈ Y, (f x₂ y : EReal)) ) =
          -((a : EReal) * (⨆ y ∈ Y, (f x₁ y : EReal))) +
            -((b : EReal) * (⨆ y ∈ Y, (f x₂ y : EReal))) := by
        have hm1 : (-((a : EReal) * (⨆ y ∈ Y, (f x₁ y : EReal)))) ≠ ⊤ := by
          simpa [EReal.neg_eq_top_iff] using hS₁_lt
        have hm2 : (-((b : EReal) * (⨆ y ∈ Y, (f x₂ y : EReal)))) ≠ ⊤ := by
          simpa [EReal.neg_eq_top_iff] using hS₂_lt
        have h := ereal_neg_add_neg_of_ne_top hm1 hm2
        simpa [neg_neg] using congrArg Neg.neg h
      rw [← hneg_add] at h3
      exact EReal.neg_le_neg_iff.mp h3
