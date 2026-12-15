-- Prove2me | solution 1 for Tao2026ADMM.cycle_realization
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T21:46:14.465042+00:00
-- url     : https://prove2.me/submissions/a98beb54-e204-4287-b4fc-f05272918072

import Mathlib
import Definitions.hex_07.hex_78.Def_Tao2026ADMM_Defs
set_option autoImplicit false

set_option autoImplicit false

open scoped RealInnerProductSpace
open Filter Topology

namespace Tao2026ADMM
section Generic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem step_ineq (θ : E → ℝ) (β : ℝ) (y z xs : E)
    (h : IsSubgradient θ xs (z - β • (xs + y))) (x : E) :
    xObj θ β y z xs + β / 2 * ‖x - xs‖ ^ 2 ≤ xObj θ β y z x := by
  have h' := h x
  rw [inner_sub_left, real_inner_smul_left] at h'
  have e1 : x + y = (xs + y) + (x - xs) := by abel
  have hn : ‖x + y‖ ^ 2 = ‖xs + y‖ ^ 2 + 2 * ⟪xs + y, x - xs⟫ + ‖x - xs‖ ^ 2 := by
    rw [e1, norm_add_sq_real]
  have hi : ⟪z, x + y⟫ = ⟪z, xs + y⟫ + ⟪z, x - xs⟫ := by rw [e1, inner_add_right]
  unfold xObj
  rw [hn, hi]
  nlinarith

theorem step_unique (θ : E → ℝ) {β : ℝ} (hβ : 0 < β) (y z xs : E)
    (h : IsSubgradient θ xs (z - β • (xs + y))) :
    IsMinOn (xObj θ β y z) Set.univ xs ∧
      ∀ x', IsMinOn (xObj θ β y z) Set.univ x' → x' = xs := by
  refine ⟨isMinOn_univ_iff.2 fun x => ?_, fun x' hx' => ?_⟩
  · have := step_ineq θ β y z xs h x
    have : 0 ≤ β / 2 * ‖x - xs‖ ^ 2 := by positivity
    linarith
  · have h1 := step_ineq θ β y z xs h x'
    have h2 := isMinOn_univ_iff.1 hx' xs
    have h3 : β / 2 * ‖x' - xs‖ ^ 2 ≤ 0 := by linarith
    have h4 : ‖x' - xs‖ ^ 2 ≤ 0 := by
      by_contra hc
      push Not at hc
      have : 0 < β / 2 * ‖x' - xs‖ ^ 2 := by positivity
      linarith
    have h5 : ‖x' - xs‖ = 0 := by
      have := norm_nonneg (x' - xs)
      nlinarith
    exact sub_eq_zero.1 (norm_eq_zero.1 h5)

theorem yObj_eq_xObj (θ : E → ℝ) (β : ℝ) (x z : E) : yObj θ β x z = xObj θ β x z := by
  funext w
  unfold yObj xObj
  rw [add_comm w x]

theorem not_affineOrQuadratic (θ : E → ℝ) (h0 : ∀ᶠ w in 𝓝 0, θ w = 0) (h1 : ∃ w, θ w ≠ 0) :
    ¬ IsAffineOrQuadratic θ := by
  rintro ⟨Q, a, c, hθ⟩
  obtain ⟨w, hw⟩ := h1
  have hc1 : Tendsto (fun t : ℝ => t • w) (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous fun t : ℝ => t • w).tendsto' 0 0 (by simp)
  have hc2 : Tendsto (fun t : ℝ => (-t) • w) (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous fun t : ℝ => (-t) • w).tendsto' 0 0 (by simp)
  have hev := (hc1.eventually h0).and (hc2.eventually h0)
  obtain ⟨t, ⟨ht1, ht2⟩, ht0⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin :
      ∀ᶠ t in 𝓝[≠] (0 : ℝ), (θ (t • w) = 0 ∧ θ ((-t) • w) = 0) ∧ t ∈ ({0}ᶜ : Set ℝ)).exists
  have ht : t ≠ 0 := ht0
  have hz : θ 0 = 0 := h0.self_of_nhds
  rw [hθ] at ht1 ht2 hz hw
  simp only [map_smul, map_zero, inner_zero_right, real_inner_smul_left,
    real_inner_smul_right, zero_add] at ht1 ht2 hz
  rw [hz] at ht1 ht2 hw
  have hl : t * ⟪a, w⟫ = 0 := by linarith
  have hl' : ⟪a, w⟫ = 0 := (mul_eq_zero.1 hl).resolve_left ht
  rw [hl'] at ht1
  have hq : t * (t * ⟪Q w, w⟫) = 0 := by linarith
  have hq' : ⟪Q w, w⟫ = 0 := by
    rcases mul_eq_zero.1 hq with h | h
    · exact absurd h ht
    · exact (mul_eq_zero.1 h).resolve_left ht
  apply hw
  rw [hq', hl']
  ring

theorem periodic_not_tendsto {α : Type*} [TopologicalSpace α] [T2Space α] {N : ℕ} (hN : 1 < N)
    (s : ℕ → α) (hs : IsExactPeriod N s) : ¬ ∃ L, Tendsto s atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hper : ∀ m n, s (m + N * n) = s m := by
    intro m n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show m + N * (n + 1) = (m + N * n) + N by ring, hs.1, ih]
  have hlim : ∀ m, s m = L := by
    intro m
    have ht : Tendsto (fun n => m + N * n) atTop atTop := by
      apply tendsto_atTop_mono (fun n => ?_) tendsto_id
      simp only [id]
      nlinarith
    have h1 := hL.comp ht
    have h2 : (s ∘ fun n => m + N * n) = fun _ => s m := by
      funext n; exact hper m n
    rw [h2] at h1
    exact tendsto_nhds_unique tendsto_const_nhds h1
  exact hs.2 1 (by norm_num) hN (by rw [hlim 1, hlim 0])

theorem xObj_scale (θ : E → ℝ) (β : ℝ) (y z x : E) :
    xObj (β • θ) β y (β • z) x = β * xObj θ 1 y z x := by
  unfold xObj
  simp only [Pi.smul_apply, smul_eq_mul, real_inner_smul_left]
  ring

theorem cor_beta (θ₁ θ₂ : E → ℝ) (γ β : ℝ) (hβ : 0 < β) (x y z : ℕ → E)
    (h : IsADMMOrbit θ₁ θ₂ 1 γ x y z) (hu : HasUniqueUpdates θ₁ θ₂ 1 x y z) :
    IsADMMOrbit (β • θ₁) (β • θ₂) β γ x y (fun k => β • z k) ∧
      HasUniqueUpdates (β • θ₁) (β • θ₂) β x y (fun k => β • z k) := by
  have key : ∀ (θ : E → ℝ) (a b w : E),
      IsMinOn (xObj (β • θ) β a (β • b)) Set.univ w ↔ IsMinOn (xObj θ 1 a b) Set.univ w := by
    intro θ a b w
    simp only [isMinOn_univ_iff, xObj_scale]
    constructor
    · intro hw v
      exact le_of_mul_le_mul_left (hw v) hβ
    · intro hw v
      exact mul_le_mul_of_nonneg_left (hw v) hβ.le
  refine ⟨fun k => ?_, fun k => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := h k
    refine ⟨(key θ₁ _ _ _).2 h1, ?_, ?_⟩
    · rw [yObj_eq_xObj] at h2 ⊢
      exact (key θ₂ _ _ _).2 h2
    · simp only
      rw [h3, smul_sub, smul_smul, mul_one, mul_comm]
  · obtain ⟨h1, h2⟩ := hu k
    refine ⟨fun x' hx' => h1 x' ((key θ₁ _ _ _).1 hx'), fun y' hy' => h2 y' ?_⟩
    rw [yObj_eq_xObj] at hy' ⊢
    exact (key θ₂ _ _ _).1 hy'

end Generic
section MaxAffine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {κ : Type*} [Fintype κ]

theorem le_maxAffine (b s : κ → E) (w : E) (o : Option κ) :
    o.elim 0 (fun k => ⟪s k, w - b k⟫) ≤ maxAffine b s w :=
  Finset.le_sup' (fun o : Option κ => o.elim 0 (fun k => ⟪s k, w - b k⟫)) (Finset.mem_univ o)

theorem maxAffine_nonneg (b s : κ → E) (w : E) : 0 ≤ maxAffine b s w :=
  le_maxAffine b s w none

theorem piece_le_maxAffine (b s : κ → E) (w : E) (k : κ) : ⟪s k, w - b k⟫ ≤ maxAffine b s w :=
  le_maxAffine b s w (some k)

theorem maxAffine_le_iff (b s : κ → E) (w : E) (c : ℝ) :
    maxAffine b s w ≤ c ↔ 0 ≤ c ∧ ∀ k, ⟪s k, w - b k⟫ ≤ c := by
  unfold maxAffine
  rw [Finset.sup'_le_iff]
  constructor
  · intro h
    exact ⟨h none (Finset.mem_univ _), fun k => h (some k) (Finset.mem_univ _)⟩
  · rintro ⟨h0, h1⟩ o _
    cases o with
    | none => exact h0
    | some k => exact h1 k

theorem maxAffine_convex (b s : κ → E) : ConvexOn ℝ Set.univ (maxAffine b s) := by
  refine ⟨convex_univ, fun x _ y _ a c ha hc hac => ?_⟩
  rw [maxAffine_le_iff]
  refine ⟨by have := maxAffine_nonneg b s x; have := maxAffine_nonneg b s y; positivity,
    fun k => ?_⟩
  have e : a • x + c • y - b k = a • (x - b k) + c • (y - b k) := by
    rw [smul_sub, smul_sub, ← sub_eq_zero]
    have : b k = (a + c) • b k := by rw [hac, one_smul]
    rw [show a • x + c • y - b k - (a • x - a • b k + (c • y - c • b k))
        = (a • b k + c • b k) - b k by abel, ← add_smul, hac, one_smul, sub_self]
  rw [e, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have h1 := piece_le_maxAffine b s x k
  have h2 := piece_le_maxAffine b s y k
  simp only [smul_eq_mul]
  nlinarith

theorem maxAffine_continuous (b s : κ → E) : Continuous (maxAffine b s) := by
  unfold maxAffine
  have : (fun w => Finset.univ.sup' Finset.univ_nonempty
      (fun o : Option κ => o.elim 0 (fun k => ⟪s k, w - b k⟫))) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun (o : Option κ) (w : E) => o.elim 0 (fun k => ⟪s k, w - b k⟫)) := by
    funext w
    rw [Finset.sup'_apply]
  rw [this]
  refine Continuous.finset_sup' _ fun o _ => ?_
  cases o with
  | none => exact continuous_const
  | some k => exact (continuous_const.inner (continuous_id.sub continuous_const))

theorem maxAffine_polyhedral (b s : κ → E) : IsPolyhedral (maxAffine b s) := by
  classical
  let F : Option κ → E × ℝ := fun o => o.elim (0, 0) (fun k => (s k, -⟪s k, b k⟫))
  refine ⟨Finset.univ.image F, Finset.univ_nonempty.image F, fun w => ?_⟩
  rw [Finset.sup'_image]
  unfold maxAffine
  congr 1
  funext o
  cases o with
  | none => simp [F]
  | some k => simp [F, sub_eq_add_neg, inner_add_right, inner_neg_right]

theorem isSubgradient_convex (θ : E → ℝ) (u : E) : Convex ℝ {g | IsSubgradient θ u g} := by
  intro g₁ h₁ g₂ h₂ a c ha hc hac w
  have e1 := h₁ w
  have e2 := h₂ w
  have h3 : θ w = a * θ w + c * θ w := by rw [← add_mul, hac, one_mul]
  have h4 : θ u = a * θ u + c * θ u := by rw [← add_mul, hac, one_mul]
  have h5 := mul_le_mul_of_nonneg_left e1 ha
  have h6 := mul_le_mul_of_nonneg_left e2 hc
  show θ u + ⟪a • g₁ + c • g₂, w - u⟫ ≤ θ w
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  nlinarith

/-- At an anchor where the max-affine function vanishes, `0` and the anchored slopes are
subgradients. -/
theorem maxAffine_subgrad (b s : κ → E) (u : E) (hu : maxAffine b s u = 0) :
    IsSubgradient (maxAffine b s) u 0 ∧
      ∀ k, b k = u → IsSubgradient (maxAffine b s) u (s k) := by
  refine ⟨fun w => ?_, fun k hk w => ?_⟩
  · rw [hu, inner_zero_left, add_zero]; exact maxAffine_nonneg b s w
  · rw [hu, zero_add, ← hk]; exact piece_le_maxAffine b s w k

theorem maxAffine_eq_zero_of (b s : κ → E) (u : E) (h : ∀ k, ⟪s k, u - b k⟫ ≤ 0) :
    maxAffine b s u = 0 :=
  le_antisymm ((maxAffine_le_iff b s u 0).2 ⟨le_rfl, h⟩) (maxAffine_nonneg b s u)

theorem interp_lemma {ι : Type*} [Fintype ι] [Nonempty ι]
    (u : ι → E) (a : κ → ι) (s : κ → E) (hV : ∀ i, ∃ k, a k = i)
    (h31 : ∀ k j, j ≠ a k → 0 < ⟪s k, u (a k) - u j⟫)
    (h32 : ∀ k, 0 < ⟪s k, u (a k)⟫) :
    ConvexOn ℝ Set.univ (maxAffine (u ∘ a) s) ∧ Continuous (maxAffine (u ∘ a) s) ∧
      IsPolyhedral (maxAffine (u ∘ a) s) ∧
      (∀ i, ∀ g ∈ convexHull ℝ (insert 0 (s '' {k | a k = i})),
        IsSubgradient (maxAffine (u ∘ a) s) (u i) g) ∧
      (∀ᶠ w in 𝓝 0, maxAffine (u ∘ a) s w = 0) ∧ (∃ w, maxAffine (u ∘ a) s w ≠ 0) := by
  refine ⟨maxAffine_convex _ _, maxAffine_continuous _ _, maxAffine_polyhedral _ _,
    fun i => ?_, ?_, ?_⟩
  · have hz : maxAffine (u ∘ a) s (u i) = 0 := by
      apply maxAffine_eq_zero_of
      intro k
      by_cases hk : a k = i
      · simp [hk]
      · have := h31 k i (Ne.symm hk)
        have e : ⟪s k, u i - (u ∘ a) k⟫ = -⟪s k, u (a k) - u i⟫ := by
          rw [← inner_neg_right, neg_sub]; rfl
        rw [e]; linarith
    obtain ⟨h0, hs⟩ := maxAffine_subgrad (u ∘ a) s (u i) hz
    apply convexHull_min _ (isSubgradient_convex _ _)
    rintro g (rfl | ⟨k, hk, rfl⟩)
    · exact h0
    · exact hs k (by simp only [Function.comp]; rw [show a k = i from hk])
  · have hev : ∀ᶠ w in 𝓝 (0 : E), ∀ k, ⟪s k, w - (u ∘ a) k⟫ < 0 := by
      rw [Filter.eventually_all]
      intro k
      have hc : Continuous fun w : E => ⟪s k, w - (u ∘ a) k⟫ :=
        continuous_const.inner (continuous_id.sub continuous_const)
      have h0 : ⟪s k, (0 : E) - (u ∘ a) k⟫ < 0 := by
        rw [zero_sub, inner_neg_right]; have := h32 k; simp only [Function.comp]; linarith
      exact hc.continuousAt.eventually (gt_mem_nhds h0)
    filter_upwards [hev] with w hw
    exact maxAffine_eq_zero_of _ _ _ fun k => (hw k).le
  · obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨k, _⟩ := hV i
    refine ⟨(2 : ℝ) • u (a k), ne_of_gt ?_⟩
    have := piece_le_maxAffine (u ∘ a) s ((2 : ℝ) • u (a k)) k
    have e : (2 : ℝ) • u (a k) - (u ∘ a) k = u (a k) := by
      simp only [Function.comp]; rw [two_smul]; abel
    rw [e] at this
    linarith [h32 k]

end MaxAffine
section Orbit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem ofNat_succ' {N : ℕ} [NeZero N] (k : ℕ) : Fin.ofNat N (k + 1) = Fin.ofNat N k + 1 := by
  ext
  simp [Fin.val_add, Nat.add_mod]

theorem ofNat_add_self {N : ℕ} [NeZero N] (k : ℕ) : Fin.ofNat N (k + N) = Fin.ofNat N k := by
  ext
  simp

theorem ofNat_zero' {N : ℕ} [NeZero N] : Fin.ofNat N 0 = 0 := by
  ext
  simp

/-- Generic transition argument behind Proposition 3.2 and the proof of Theorem 2.2. -/
theorem orbit_of_subgrad {N : ℕ} [NeZero N] (θ₁ θ₂ : E → ℝ) (γ : ℝ) (x y z : Fin N → E)
    (h1 : ∀ i, IsSubgradient θ₁ (x i) (z i - (1 : ℝ) • (x i + y (i - 1))))
    (h2 : ∀ i, IsSubgradient θ₂ (y i) (z i - (1 : ℝ) • (y i + x i)))
    (h3 : ∀ i, z (i + 1) = z i - (γ * 1) • (x i + y i)) :
    IsADMMOrbit θ₁ θ₂ 1 γ (fun k => x (Fin.ofNat N k - 1)) (fun k => y (Fin.ofNat N k - 1))
        (fun k => z (Fin.ofNat N k)) ∧
      HasUniqueUpdates θ₁ θ₂ 1 (fun k => x (Fin.ofNat N k - 1)) (fun k => y (Fin.ofNat N k - 1))
        (fun k => z (Fin.ofNat N k)) ∧
      ∀ xs ys zs : ℕ → E, IsADMMOrbit θ₁ θ₂ 1 γ xs ys zs → ys 0 = y (-1) → zs 0 = z 0 →
        ∀ k : ℕ, xs (k + 1) = x (Fin.ofNat N k) ∧ ys k = y (Fin.ofNat N k - 1) ∧
          zs k = z (Fin.ofNat N k) := by
  have sx : ∀ i, IsMinOn (xObj θ₁ 1 (y (i - 1)) (z i)) Set.univ (x i) ∧
      ∀ x', IsMinOn (xObj θ₁ 1 (y (i - 1)) (z i)) Set.univ x' → x' = x i :=
    fun i => step_unique θ₁ one_pos _ _ _ (h1 i)
  have sy : ∀ i, IsMinOn (yObj θ₂ 1 (x i) (z i)) Set.univ (y i) ∧
      ∀ y', IsMinOn (yObj θ₂ 1 (x i) (z i)) Set.univ y' → y' = y i := by
    intro i
    rw [yObj_eq_xObj]
    exact step_unique θ₂ one_pos _ _ _ (h2 i)
  refine ⟨fun k => ?_, fun k => ?_, ?_⟩
  · simp only [ofNat_succ', add_sub_cancel_right]
    exact ⟨(sx _).1, (sy _).1, h3 _⟩
  · simp only [ofNat_succ', add_sub_cancel_right]
    exact ⟨(sx _).2, (sy _).2⟩
  · intro xs ys zs horb hy0 hz0
    have main : ∀ k, ys k = y (Fin.ofNat N k - 1) ∧ zs k = z (Fin.ofNat N k) := by
      intro k
      induction k with
      | zero => simp only [ofNat_zero', zero_sub]; exact ⟨hy0, hz0⟩
      | succ k ih =>
        obtain ⟨hx, hy, hz⟩ := horb k
        rw [ih.1, ih.2] at hx
        have ex := (sx _).2 _ hx
        rw [ih.2, ex] at hy
        have ey := (sy _).2 _ hy
        refine ⟨?_, ?_⟩
        · rw [ey, ofNat_succ', add_sub_cancel_right]
        · rw [hz, ih.2, ex, ey, ofNat_succ', h3]
    intro k
    refine ⟨?_, main k⟩
    obtain ⟨hx, _, _⟩ := horb k
    rw [(main k).1, (main k).2] at hx
    exact (sx _).2 _ hx

theorem cycleP_eq {N : ℕ} [NeZero N] (γ : ℝ) (y z : Fin N → E) (i : Fin N) :
    cycleP γ y z i = z i - (1 : ℝ) • (cycleX γ y z i + y (i - 1)) := by
  unfold cycleP cycleQ
  rw [one_smul]
  abel

theorem cycleQ_eq {N : ℕ} [NeZero N] (γ : ℝ) (y z : Fin N → E) (i : Fin N) :
    cycleQ γ y z i = z i - (1 : ℝ) • (y i + cycleX γ y z i) := by
  unfold cycleQ
  rw [one_smul]
  abel

theorem cycle_z_step {N : ℕ} [NeZero N] {γ : ℝ} (hγ : γ ≠ 0) (y z : Fin N → E) (i : Fin N) :
    z (i + 1) = z i - (γ * 1) • (cycleX γ y z i + y i) := by
  unfold cycleX
  rw [mul_one, sub_add_cancel, smul_smul, mul_inv_cancel₀ hγ, one_smul]
  abel

/-- Subgradient at an interpolation node, from strict (or weak) interpolation inequalities. -/
theorem node_subgrad {N : ℕ} (b s : Fin N → E) (h : ∀ i j, i ≠ j → 0 ≤ ⟪s i, b i - b j⟫)
    (j : Fin N) : IsSubgradient (maxAffine b s) (b j) (s j) := by
  have hz : maxAffine b s (b j) = 0 := by
    apply maxAffine_eq_zero_of
    intro k
    by_cases hk : k = j
    · subst hk; simp
    · have := h k j hk
      rw [← neg_sub, inner_neg_right]
      linarith
  exact (maxAffine_subgrad b s (b j) hz).2 j rfl

theorem cycle_realization_arch {N : ℕ} [NeZero N] {γ : ℝ} (hγ : 0 < γ) (y z : Fin N → E)
    (h1 : ∀ i j, i ≠ j → 0 < ⟪cycleP γ y z i, cycleX γ y z i - cycleX γ y z j⟫)
    (h2 : ∀ i j, i ≠ j → 0 < ⟪cycleQ γ y z i, y i - y j⟫)
    (h3 : ∀ i, 0 < ⟪cycleP γ y z i, cycleX γ y z i⟫)
    (h4 : ∀ i, 0 < ⟪cycleQ γ y z i, y i⟫) :
    (∃ xs ys zs : ℕ → E, IsADMMOrbit (maxAffine (cycleX γ y z) (cycleP γ y z))
        (maxAffine y (cycleQ γ y z)) 1 γ xs ys zs ∧ ys 0 = y (-1) ∧ zs 0 = z 0) ∧
    ∀ xs ys zs : ℕ → E, IsADMMOrbit (maxAffine (cycleX γ y z) (cycleP γ y z))
        (maxAffine y (cycleQ γ y z)) 1 γ xs ys zs → ys 0 = y (-1) → zs 0 = z 0 →
      ∀ k : ℕ, xs (k + 1) = cycleX γ y z (Fin.ofNat N k) ∧ ys k = y ((Fin.ofNat N k) - 1) ∧
        zs k = z (Fin.ofNat N k) := by
  have _h3 := h3
  have _h4 := h4
  have key := orbit_of_subgrad (maxAffine (cycleX γ y z) (cycleP γ y z))
    (maxAffine y (cycleQ γ y z)) γ (cycleX γ y z) y z
    (fun i => by
      rw [← cycleP_eq]
      exact node_subgrad _ _ (fun i j hij => (h1 i j hij).le) i)
    (fun i => by
      rw [← cycleQ_eq]
      exact node_subgrad _ _ (fun i j hij => (h2 i j hij).le) i)
    (fun i => cycle_z_step hγ.ne' y z i)
  refine ⟨⟨_, _, _, key.1, ?_, ?_⟩, key.2.2⟩
  · simp only [ofNat_zero', zero_sub]
  · simp only [ofNat_zero']

end Orbit
section GramData

/-- Integer sum over `Fin n` written as a list fold (kernel friendly). -/
def sumZ (n : ℕ) (f : Fin n → ℤ) : ℤ := (List.finRange n).foldr (fun i acc => f i + acc) 0

/-- Integer sum over `Fin n ⊕ Fin n`. -/
def sumSS (n : ℕ) (f : Fin n ⊕ Fin n → ℤ) : ℤ :=
  sumZ n (fun i => f (Sum.inl i)) + sumZ n (fun i => f (Sum.inr i))

/-- Integer bilinear form `aᵀ M b`. -/
def bilS {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ)
    (a b : Fin n ⊕ Fin n → ℤ) : ℤ :=
  sumSS n (fun k => a k * sumSS n (fun l => b l * M k l))

/-- Coordinate coefficient vector. -/
def ec {n : ℕ} (k : Fin n ⊕ Fin n) : Fin n ⊕ Fin n → ℤ := fun l => if l = k then 1 else 0

/-- Coefficients of `c • x_i`, with `x_i = (d / c) (z_i - z_{i+1}) - y_i` (`γ = c / d`). -/
def XA {n : ℕ} [NeZero n] (c d : ℤ) (i : Fin n) : Fin n ⊕ Fin n → ℤ :=
  d • ec (Sum.inr i) - d • ec (Sum.inr (i + 1)) - c • ec (Sum.inl i)

/-- Coefficients of `c • q_i`. -/
def QA {n : ℕ} [NeZero n] (c d : ℤ) (i : Fin n) : Fin n ⊕ Fin n → ℤ :=
  c • ec (Sum.inr i) - XA c d i - c • ec (Sum.inl i)

/-- Coefficients of `c • p_i`. -/
def PA {n : ℕ} [NeZero n] (c d : ℤ) (i : Fin n) : Fin n ⊕ Fin n → ℤ :=
  QA c d i + c • ec (Sum.inl i) - c • ec (Sum.inl (i - 1))

end GramData

section GramBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem sum_eq_sumZ (n : ℕ) (f : Fin n → ℤ) : ∑ i, f i = sumZ n f := by
  rw [Fin.sum_univ_def, List.sum_eq_foldr, List.foldr_map]
  rfl

theorem sum_eq_sumSS (n : ℕ) (f : Fin n ⊕ Fin n → ℤ) : ∑ k, f k = sumSS n f := by
  rw [Fintype.sum_sum_type, sum_eq_sumZ, sum_eq_sumZ]
  rfl

/-- Integer linear combination of the vectors `u`. -/
noncomputable def linC {n : ℕ} (u : Fin n ⊕ Fin n → E) (a : Fin n ⊕ Fin n → ℤ) : E :=
  ∑ k, (a k : ℝ) • u k

theorem linC_add {n : ℕ} (u : Fin n ⊕ Fin n → E) (a b : Fin n ⊕ Fin n → ℤ) :
    linC u (a + b) = linC u a + linC u b := by
  simp only [linC, Pi.add_apply, Int.cast_add, add_smul, Finset.sum_add_distrib]

theorem linC_sub {n : ℕ} (u : Fin n ⊕ Fin n → E) (a b : Fin n ⊕ Fin n → ℤ) :
    linC u (a - b) = linC u a - linC u b := by
  simp only [linC, Pi.sub_apply, Int.cast_sub, sub_smul, Finset.sum_sub_distrib]

theorem linC_smul {n : ℕ} (u : Fin n ⊕ Fin n → E) (c : ℤ) (a : Fin n ⊕ Fin n → ℤ) :
    linC u (c • a) = (c : ℝ) • linC u a := by
  simp only [linC, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Finset.smul_sum, smul_smul]

theorem linC_ec {n : ℕ} (u : Fin n ⊕ Fin n → E) (k : Fin n ⊕ Fin n) : linC u (ec k) = u k := by
  simp only [linC, ec]
  rw [Finset.sum_eq_single k]
  · simp
  · intro l _ hl; simp [hl]
  · intro h; exact absurd (Finset.mem_univ k) h

theorem inner_linC {n : ℕ} (u : Fin n ⊕ Fin n → E) (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ)
    (hu : ∀ k l, ⟪u k, u l⟫ = (M k l : ℝ)) (a b : Fin n ⊕ Fin n → ℤ) :
    ⟪linC u a, linC u b⟫ = (bilS M a b : ℝ) := by
  unfold bilS
  rw [← sum_eq_sumSS]
  simp_rw [← sum_eq_sumSS]
  unfold linC
  rw [sum_inner]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, hu]

theorem inner_scaled {n : ℕ} (u : Fin n ⊕ Fin n → E)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ) (hu : ∀ k l, ⟪u k, u l⟫ = (M k l : ℝ))
    {v w : E} {c d : ℝ} (A B : Fin n ⊕ Fin n → ℤ) (hv : c • v = linC u A)
    (hw : d • w = linC u B) (hc : c ≠ 0) (hd : d ≠ 0) :
    ⟪v, w⟫ = (bilS M A B : ℝ) / (c * d) := by
  rw [← inner_linC u M hu, ← hv, ← hw, real_inner_smul_left, real_inner_smul_right]
  field_simp

theorem inner_pos_of {n : ℕ} (u : Fin n ⊕ Fin n → E)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ) (hu : ∀ k l, ⟪u k, u l⟫ = (M k l : ℝ))
    {v w : E} {c d : ℝ} (A B : Fin n ⊕ Fin n → ℤ) (hv : c • v = linC u A)
    (hw : d • w = linC u B) (hc : 0 < c) (hd : 0 < d) (h : 0 < bilS M A B) :
    0 < ⟪v, w⟫ := by
  rw [inner_scaled u M hu A B hv hw hc.ne' hd.ne']
  have : (0 : ℝ) < bilS M A B := by exact_mod_cast h
  positivity

section Cycle

variable {n : ℕ} [NeZero n] (u : Fin n ⊕ Fin n → E)

theorem linC_XA (c d : ℤ) (i : Fin n) :
    linC u (XA c d i) = (d : ℝ) • u (Sum.inr i) - (d : ℝ) • u (Sum.inr (i + 1)) -
      (c : ℝ) • u (Sum.inl i) := by
  simp only [XA, linC_sub, linC_smul, linC_ec]

theorem linC_QA (c d : ℤ) (i : Fin n) :
    linC u (QA c d i) = (c : ℝ) • u (Sum.inr i) - linC u (XA c d i) -
      (c : ℝ) • u (Sum.inl i) := by
  simp only [QA, linC_sub, linC_smul, linC_ec]

theorem linC_PA (c d : ℤ) (i : Fin n) :
    linC u (PA c d i) = linC u (QA c d i) + (c : ℝ) • u (Sum.inl i) -
      (c : ℝ) • u (Sum.inl (i - 1)) := by
  simp only [PA, linC_sub, linC_add, linC_smul, linC_ec]

/-- With `γ = c / d`, the scaled cycle vectors are integer combinations. -/
theorem cycle_coeffs (c d : ℤ) (hc : (c : ℝ) ≠ 0) (hd : (d : ℝ) ≠ 0) (i : Fin n) :
    let y : Fin n → E := fun i => u (Sum.inl i)
    let z : Fin n → E := fun i => u (Sum.inr i)
    (c : ℝ) • cycleX ((c : ℝ) / d) y z i = linC u (XA c d i) ∧
    (c : ℝ) • cycleQ ((c : ℝ) / d) y z i = linC u (QA c d i) ∧
    (c : ℝ) • cycleP ((c : ℝ) / d) y z i = linC u (PA c d i) := by
  intro y z
  have hX : (c : ℝ) • cycleX ((c : ℝ) / d) y z i = linC u (XA c d i) := by
    rw [linC_XA]
    simp only [cycleX, y, z, inv_div, smul_sub, smul_smul]
    rw [show (c : ℝ) * ((d : ℝ) / c) = d by field_simp]
  have hQ : (c : ℝ) • cycleQ ((c : ℝ) / d) y z i = linC u (QA c d i) := by
    rw [linC_QA, ← hX]
    simp only [cycleQ, smul_sub, y, z]
  refine ⟨hX, hQ, ?_⟩
  rw [linC_PA, ← hQ]
  simp only [cycleP, smul_sub, smul_add, y]

end Cycle

end GramBridge
section SixData

/-- integer LDL certificate for six: P * M = Σ_k C_k g_k g_kᵀ -/
def sixG : Fin 12 → Fin 12 → ℤ := ![![50, -28, 12, -17, 12, -28, 224, -129, 152, -63, -34, -151],
  ![0, 858, -532, 62, -257, -92, -639, 3794, -1097, 2918, -2051, -2964],
  ![0, 0, 14554, -9602, 1178, -5389, -44448, -11129, 68774, -17807, 46886, -43017],
  ![0, 0, 0, 426055, -310954, -80654, -776436, -1541871, 139964, 2427035, -910014, 626875],
  ![0, 0, 0, 0, 490833, -441882, 1043987, -1074768, -1557803, 419980, 2662503, -1542850],
  ![0, 0, 0, 0, 0, 3969, -532, 7963, -1522, -13967, -9178, 13267],
  ![0, 0, 0, 0, 0, 0, 210419, -17681, -36751, -97586, -36751, -17681],
  ![0, 0, 0, 0, 0, 0, 0, 418700360, -41621074, -90081207, -201749933, -76625966],
  ![0, 0, 0, 0, 0, 0, 0, 0, 14911909694, -2894229043, -3926873357, -7714944114],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 111122554864, -50123871479, -55195282441],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 47516799, -42586127],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
def sixC : Fin 12 → ℤ := ![2559656673223466639096923267661247530652891035472, 5966565671849572585307513444431812425764314768, 20498026906175527639506367474343178596139600, 20639714456465248283316078080278892672880, 14994030358360548243754726983147599279280, 43457697988648322326482450372822791911113200, 153244773084070617036721865309855628997600, 38430110673483573763480394087874300, 29283102143322432986418552029700, 386176856581101941916674738625, 1590942042069937431091984758195579375, 706804598332732551609642050301513690877335911340000]
def sixP : ℤ := 127982833661173331954846163383062376532644551773600

theorem cert6_ok : ∀ i j : Fin 12, sumZ 12 (fun k => sixG k i * sixG k j * sixC k) =
    sixP * gramSix (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) := by
  decide

theorem sixP_pos : 0 < sixP := by decide

theorem sixC_nonneg : ∀ m, 0 ≤ sixC m := by decide

theorem dec6_1 : ∀ i j : Fin 6, i ≠ j →
    0 < bilS gramSix (PA 39 20 i) (XA 39 20 i - XA 39 20 j) := by
  decide

theorem dec6_2 : ∀ i j : Fin 6, i ≠ j →
    0 < bilS gramSix (QA 39 20 i) ((39 : ℤ) • ec (Sum.inl i) - (39 : ℤ) • ec (Sum.inl j)) := by
  decide

theorem dec6_3 : ∀ i : Fin 6, 0 < bilS gramSix (PA 39 20 i) (XA 39 20 i) := by
  decide

theorem dec6_4 : ∀ i : Fin 6, 0 < bilS gramSix (QA 39 20 i) ((39 : ℤ) • ec (Sum.inl i)) := by
  decide

theorem dec6_z : ∀ i j : Fin 6, i ≠ j →
    0 < bilS gramSix (ec (Sum.inr i) - ec (Sum.inr j)) (ec (Sum.inr i) - ec (Sum.inr j)) := by
  decide

theorem dec6_table :
    bilS gramSix (PA 39 20 0) (XA 39 20 0 - XA 39 20 1) = 667 ∧
    bilS gramSix (PA 39 20 0) (XA 39 20 0 - XA 39 20 2) = 3953 ∧
    bilS gramSix (PA 39 20 0) (XA 39 20 0 - XA 39 20 3) = 253146 ∧
    bilS gramSix (PA 39 20 0) (XA 39 20 0 - XA 39 20 4) = 3290 ∧
    bilS gramSix (PA 39 20 0) (XA 39 20 0 - XA 39 20 5) = 1339771 ∧
    bilS gramSix (QA 39 20 0) ((39 : ℤ) • ec (Sum.inl 0) - (39 : ℤ) • ec (Sum.inl 1)) = 2535 ∧
    bilS gramSix (QA 39 20 0) ((39 : ℤ) • ec (Sum.inl 0) - (39 : ℤ) • ec (Sum.inl 2)) = 208338 ∧
    bilS gramSix (QA 39 20 0) ((39 : ℤ) • ec (Sum.inl 0) - (39 : ℤ) • ec (Sum.inl 3)) = 138567 ∧
    bilS gramSix (QA 39 20 0) ((39 : ℤ) • ec (Sum.inl 0) - (39 : ℤ) • ec (Sum.inl 4)) = 1872 ∧
    bilS gramSix (QA 39 20 0) ((39 : ℤ) • ec (Sum.inl 0) - (39 : ℤ) • ec (Sum.inl 5)) = 42393 ∧
    bilS gramSix (PA 39 20 0) (XA 39 20 0) = 267058 ∧
    bilS gramSix (QA 39 20 0) ((39 : ℤ) • ec (Sum.inl 0)) = 65364 := by
  decide

end SixData
section Realize

theorem gram_realize {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ)
    (G : Fin (n + n) → Fin (n + n) → ℤ) (C : Fin (n + n) → ℤ) (P : ℤ) (hP : 0 < P)
    (hC : ∀ m, 0 ≤ C m)
    (hcert : ∀ i j : Fin (n + n), sumZ (n + n) (fun m => G m i * G m j * C m) =
      P * M (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)) :
    ∃ u : Fin n ⊕ Fin n → EuclideanSpace ℝ (Fin (n + n)), ∀ k l, ⟪u k, u l⟫ = (M k l : ℝ) := by
  refine ⟨fun k => WithLp.toLp 2
    (fun m => (G m (finSumFinEquiv k) : ℝ) * √((C m : ℝ) / P)), fun k l => ?_⟩
  have h := hcert (finSumFinEquiv k) (finSumFinEquiv l)
  simp only [Equiv.symm_apply_apply] at h
  rw [← sum_eq_sumZ] at h
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hr : ∀ m, √((C m : ℝ) / P) * √((C m : ℝ) / P) = C m / P := fun m =>
    Real.mul_self_sqrt (div_nonneg (by exact_mod_cast hC m) hP'.le)
  rw [PiLp.inner_apply]
  calc ∑ m, ⟪(G m (finSumFinEquiv k) : ℝ) * √((C m : ℝ) / P),
        (G m (finSumFinEquiv l) : ℝ) * √((C m : ℝ) / P)⟫
      = ∑ m, ((G m (finSumFinEquiv k) * G m (finSumFinEquiv l) * C m : ℤ) : ℝ) / P := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [real_inner_eq_re_inner, RCLike.inner_apply]
        simp only [conj_trivial, RCLike.re_to_real]
        push_cast
        linear_combination ((G m (finSumFinEquiv k) : ℝ) * (G m (finSumFinEquiv l) : ℝ)) * hr m
    _ = ((∑ m, G m (finSumFinEquiv k) * G m (finSumFinEquiv l) * C m : ℤ) : ℝ) / P := by
        rw [Int.cast_sum, Finset.sum_div]
    _ = (M k l : ℝ) := by
        rw [h]; push_cast; field_simp

end Realize

section SixCycle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem gamma_six : ((39 : ℤ) : ℝ) / ((20 : ℤ) : ℝ) = 39 / 20 := by norm_num

theorem six_coeffs (u : Fin 6 ⊕ Fin 6 → E) (i : Fin 6) :
    (39 : ℝ) • cycleX (39/20) (fun i => u (Sum.inl i)) (fun i => u (Sum.inr i)) i =
        linC u (XA 39 20 i) ∧
    (39 : ℝ) • cycleQ (39/20) (fun i => u (Sum.inl i)) (fun i => u (Sum.inr i)) i =
        linC u (QA 39 20 i) ∧
    (39 : ℝ) • cycleP (39/20) (fun i => u (Sum.inl i)) (fun i => u (Sum.inr i)) i =
        linC u (PA 39 20 i) := by
  have h := cycle_coeffs u 39 20 (by norm_num) (by norm_num) i
  simp only [gamma_six] at h
  exact_mod_cast h

theorem six_y_coeff (u : Fin 6 ⊕ Fin 6 → E) (i j : Fin 6) :
    (39 : ℝ) • (u (Sum.inl i) - u (Sum.inl j)) =
      linC u ((39 : ℤ) • ec (Sum.inl i) - (39 : ℤ) • ec (Sum.inl j)) := by
  rw [linC_sub, linC_smul, linC_smul, linC_ec, linC_ec, smul_sub]
  norm_num

theorem six_y_coeff' (u : Fin 6 ⊕ Fin 6 → E) (i : Fin 6) :
    (39 : ℝ) • u (Sum.inl i) = linC u ((39 : ℤ) • ec (Sum.inl i)) := by
  rw [linC_smul, linC_ec]
  norm_num

theorem six_certificate (u : Fin 6 ⊕ Fin 6 → E) (hu : ∀ k l, ⟪u k, u l⟫ = (gramSix k l : ℝ)) :
    let y : Fin 6 → E := fun i => u (Sum.inl i)
    let z : Fin 6 → E := fun i => u (Sum.inr i)
    (∀ i j, i ≠ j → 0 < ⟪cycleP (39/20) y z i, cycleX (39/20) y z i - cycleX (39/20) y z j⟫) ∧
    (∀ i j, i ≠ j → 0 < ⟪cycleQ (39/20) y z i, y i - y j⟫) ∧
    (∀ i, 0 < ⟪cycleP (39/20) y z i, cycleX (39/20) y z i⟫) ∧
    (∀ i, 0 < ⟪cycleQ (39/20) y z i, y i⟫) := by
  intro y z
  have c39 : (0 : ℝ) < 39 := by norm_num
  refine ⟨fun i j hij => ?_, fun i j hij => ?_, fun i => ?_, fun i => ?_⟩
  · refine inner_pos_of u gramSix hu (PA 39 20 i) (XA 39 20 i - XA 39 20 j)
      (six_coeffs u i).2.2 ?_ c39 c39 (dec6_1 i j hij)
    rw [smul_sub, (six_coeffs u i).1, (six_coeffs u j).1, linC_sub]
  · exact inner_pos_of u gramSix hu (QA 39 20 i) _ (six_coeffs u i).2.1
      (six_y_coeff u i j) c39 c39 (dec6_2 i j hij)
  · exact inner_pos_of u gramSix hu (PA 39 20 i) (XA 39 20 i) (six_coeffs u i).2.2
      (six_coeffs u i).1 c39 c39 (dec6_3 i)
  · exact inner_pos_of u gramSix hu (QA 39 20 i) _ (six_coeffs u i).2.1
      (six_y_coeff' u i) c39 c39 (dec6_4 i)

end SixCycle
section SixMain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem six_x_diff (u : Fin 6 ⊕ Fin 6 → E) (i j : Fin 6) :
    (39 : ℝ) • (cycleX (39/20) (fun i => u (Sum.inl i)) (fun i => u (Sum.inr i)) i -
      cycleX (39/20) (fun i => u (Sum.inl i)) (fun i => u (Sum.inr i)) j) =
      linC u (XA 39 20 i - XA 39 20 j) := by
  rw [smul_sub, (six_coeffs u i).1, (six_coeffs u j).1, linC_sub]

theorem table_one (u : Fin 6 ⊕ Fin 6 → E) (hu : ∀ k l, ⟪u k, u l⟫ = (gramSix k l : ℝ)) :
    let y : Fin 6 → E := fun i => u (Sum.inl i)
    let z : Fin 6 → E := fun i => u (Sum.inr i)
    let x := cycleX (39/20) y z
    let p := cycleP (39/20) y z
    let q := cycleQ (39/20) y z
    ⟪p 0, x 0 - x 1⟫ = 667/1521 ∧ ⟪p 0, x 0 - x 2⟫ = 3953/1521 ∧
    ⟪p 0, x 0 - x 3⟫ = 84382/507 ∧ ⟪p 0, x 0 - x 4⟫ = 3290/1521 ∧
    ⟪p 0, x 0 - x 5⟫ = 1339771/1521 ∧
    ⟪q 0, y 0 - y 1⟫ = 5/3 ∧ ⟪q 0, y 0 - y 2⟫ = 5342/39 ∧ ⟪q 0, y 0 - y 3⟫ = 3553/39 ∧
    ⟪q 0, y 0 - y 4⟫ = 16/13 ∧ ⟪q 0, y 0 - y 5⟫ = 1087/39 ∧
    ⟪p 0, x 0⟫ = 267058/1521 ∧ ⟪q 0, y 0⟫ = 1676/39 := by
  intro y z x p q
  have c : (39 : ℝ) ≠ 0 := by norm_num
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12⟩ := dec6_table
  have hP := (six_coeffs u 0).2.2
  have hQ := (six_coeffs u 0).2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [inner_scaled u gramSix hu _ _ hP (six_x_diff u 0 1) c c, t1]; norm_num
  · rw [inner_scaled u gramSix hu _ _ hP (six_x_diff u 0 2) c c, t2]; norm_num
  · rw [inner_scaled u gramSix hu _ _ hP (six_x_diff u 0 3) c c, t3]; norm_num
  · rw [inner_scaled u gramSix hu _ _ hP (six_x_diff u 0 4) c c, t4]; norm_num
  · rw [inner_scaled u gramSix hu _ _ hP (six_x_diff u 0 5) c c, t5]; norm_num
  · rw [inner_scaled u gramSix hu _ _ hQ (six_y_coeff u 0 1) c c, t6]; norm_num
  · rw [inner_scaled u gramSix hu _ _ hQ (six_y_coeff u 0 2) c c, t7]; norm_num
  · rw [inner_scaled u gramSix hu _ _ hQ (six_y_coeff u 0 3) c c, t8]; norm_num
  · rw [inner_scaled u gramSix hu _ _ hQ (six_y_coeff u 0 4) c c, t9]; norm_num
  · rw [inner_scaled u gramSix hu _ _ hQ (six_y_coeff u 0 5) c c, t10]; norm_num
  · rw [inner_scaled u gramSix hu _ _ hP (six_coeffs u 0).1 c c, t11]; norm_num
  · rw [inner_scaled u gramSix hu _ _ hQ (six_y_coeff' u 0) c c, t12]; norm_num

/-- Zero objective value and nonnegativity give a global solution and a KKT point at the origin. -/
theorem origin_facts (θ₁ θ₂ : E → ℝ) (h1 : ∀ w, 0 ≤ θ₁ w) (h2 : ∀ w, 0 ≤ θ₂ w)
    (h10 : θ₁ 0 = 0) (h20 : θ₂ 0 = 0) :
    IsGlobalSolution θ₁ θ₂ 0 0 ∧ IsKKTPoint θ₁ θ₂ 0 0 0 := by
  refine ⟨⟨add_zero 0, fun x' y' _ => ?_⟩, ⟨fun w => ?_, fun w => ?_, add_zero 0⟩⟩
  · rw [h10, h20, add_zero]; exact add_nonneg (h1 x') (h2 y')
  · rw [h10, inner_zero_left, add_zero]; exact h1 w
  · rw [h20, inner_zero_left, add_zero]; exact h2 w

theorem maxAffine_zero_at_origin {N : ℕ} (b s : Fin N → E) (h : ∀ k, 0 < ⟪s k, b k⟫) :
    maxAffine b s 0 = 0 := by
  apply maxAffine_eq_zero_of
  intro k
  rw [zero_sub, inner_neg_right]
  linarith [h k]

theorem maxAffine_not_quadratic {N : ℕ} [NeZero N] (b s : Fin N → E)
    (h1 : ∀ i j, i ≠ j → 0 < ⟪s i, b i - b j⟫) (h2 : ∀ k, 0 < ⟪s k, b k⟫) :
    ¬ IsAffineOrQuadratic (maxAffine b s) := by
  have L := interp_lemma b id s (fun i => ⟨i, rfl⟩) (fun k j hj => h1 k j (Ne.symm hj)) h2
  exact not_affineOrQuadratic _ L.2.2.2.2.1 L.2.2.2.2.2

theorem ofNat_ne_zero_of {N : ℕ} [NeZero N] (m : ℕ) (h0 : 0 < m) (h1 : m < N) :
    Fin.ofNat N m ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_ofNat, Fin.val_zero, Nat.mod_eq_of_lt h1] at this
  omega

theorem six_z_ne (u : Fin 6 ⊕ Fin 6 → E) (hu : ∀ k l, ⟪u k, u l⟫ = (gramSix k l : ℝ))
    (i j : Fin 6) (hij : i ≠ j) : u (Sum.inr i) ≠ u (Sum.inr j) := by
  intro h
  have hv : (1 : ℝ) • (u (Sum.inr i) - u (Sum.inr j)) =
      linC u (ec (Sum.inr i) - ec (Sum.inr j)) := by
    rw [one_smul, linC_sub, linC_ec, linC_ec]
  have := inner_pos_of u gramSix hu _ _ hv hv one_pos one_pos (dec6_z i j hij)
  rw [h, sub_self, inner_zero_left] at this
  exact lt_irrefl _ this

theorem six_cycle : ∃ θ₁ θ₂ : EuclideanSpace ℝ (Fin 12) → ℝ,
    Continuous θ₁ ∧ Continuous θ₂ ∧ IsPolyhedral θ₁ ∧ IsPolyhedral θ₂ ∧
    ConvexOn ℝ Set.univ θ₁ ∧ ConvexOn ℝ Set.univ θ₂ ∧
    IsGlobalSolution θ₁ θ₂ 0 0 ∧ IsKKTPoint θ₁ θ₂ 0 0 0 ∧
    ¬ IsAffineOrQuadratic θ₁ ∧ ¬ IsAffineOrQuadratic θ₂ ∧
    ∃ x y z : ℕ → EuclideanSpace ℝ (Fin 12),
      IsADMMOrbit θ₁ θ₂ 1 (39/20) x y z ∧ IsExactPeriod 6 (fun k => (x k, y k, z k)) ∧
      (¬ ∃ L, Tendsto (fun k => (x k, y k, z k)) atTop (𝓝 L)) ∧
      HasUniqueUpdates θ₁ θ₂ 1 x y z := by
  obtain ⟨u, hu⟩ := gram_realize gramSix sixG sixC sixP sixP_pos sixC_nonneg cert6_ok
  obtain ⟨h1, h2, h3, h4⟩ := six_certificate u hu
  set y : Fin 6 → EuclideanSpace ℝ (Fin 12) := fun i => u (Sum.inl i) with hy
  set z : Fin 6 → EuclideanSpace ℝ (Fin 12) := fun i => u (Sum.inr i) with hz
  set x := cycleX (39/20 : ℝ) y z with hx
  have key := orbit_of_subgrad (maxAffine x (cycleP (39/20) y z))
    (maxAffine y (cycleQ (39/20) y z)) (39/20) x y z
    (fun i => by
      rw [← cycleP_eq]
      exact node_subgrad _ _ (fun i j hij => (h1 i j hij).le) i)
    (fun i => by
      rw [← cycleQ_eq]
      exact node_subgrad _ _ (fun i j hij => (h2 i j hij).le) i)
    (fun i => cycle_z_step (by norm_num) y z i)
  have hθ := origin_facts (maxAffine x (cycleP (39/20) y z)) (maxAffine y (cycleQ (39/20) y z))
    (maxAffine_nonneg _ _) (maxAffine_nonneg _ _) (maxAffine_zero_at_origin _ _ h3)
    (maxAffine_zero_at_origin _ _ h4)
  have hper : IsExactPeriod 6 (fun k => (x (Fin.ofNat 6 k - 1), y (Fin.ofNat 6 k - 1),
      z (Fin.ofNat 6 k))) := by
    refine ⟨fun k => by simp only [ofNat_add_self], fun m hm0 hm6 h => ?_⟩
    have h' := congrArg (fun t => t.2.2) h
    simp only [ofNat_zero'] at h'
    exact six_z_ne u hu _ _ (ofNat_ne_zero_of m hm0 hm6) h'
  exact ⟨_, _, maxAffine_continuous _ _, maxAffine_continuous _ _, maxAffine_polyhedral _ _,
    maxAffine_polyhedral _ _, maxAffine_convex _ _, maxAffine_convex _ _, hθ.1, hθ.2,
    maxAffine_not_quadratic _ _ h1 h3, maxAffine_not_quadratic _ _ h2 h4,
    _, _, _, key.1, hper, periodic_not_tendsto (by norm_num) _ hper, key.2.1⟩

end SixMain
section TwelveData

/-- integer LDL certificate for twelve: P * M = Σ_k C_k g_k g_kᵀ -/
def twelveG : Fin 24 → Fin 24 → ℤ := ![![178, -97, 119, -63, 6, -28, -51, -28, 6, -63, 119, -97, 864, -342, 705, -202, 181, -202, -185, -340, -23, -477, 501, -480],
  ![0, 22275, -5723, 15071, -10632, -1648, -9931, -11794, -4402, -5043, 329, 11773, -1632, 120618, 7509, 105896, -18399, 12624, -53901, -65910, -62751, -50363, -36309, 42618],
  ![0, 0, 2008832, -737939, 2219538, -1039343, 573829, -585929, -1366907, 152337, -1627886, 419693, -1759137, -1720962, 8988369, -1205189, 12416916, -1085541, 5053734, -1555485, -5795916, -2089408, -9140469, -2106912],
  ![0, 0, 0, 173255389, -35878030, 197294913, -67976843, 62789511, -63652747, -103689407, -28081038, -132904227, -389732817, -214748130, -222555135, 743496011, -6487468, 1140251051, 41676614, 573598579, -135000460, -395439808, -352362981, -782695456],
  ![0, 0, 0, 0, 6149790656, -4952206403, 10155974424, -10074049753, 9569547168, -9987192167, 4110139304, -4795589181, -1631811185, -13654090725, 4952656344, -9149167692, 33262688407, -22514713652, 55497228658, -40020513626, 49738584968, -44716249781, 20411915944, -32176527660],
  ![0, 0, 0, 0, 0, 85551448675, -62015347096, 84053061753, -92705227040, 60833361735, -73390271272, 8817900829, -198537583023, -51438609211, -30905654808, 130712923020, -76795106679, 376586163188, -257080757746, 472462325786, -360486818248, 324905417749, -344228609896, 14806309868],
  ![0, 0, 0, 0, 0, 0, 4691180964, -3017855877, 4310993535, -4608456015, 2891434323, -3713273061, -1004063668, -10793105301, -4015985428, -2165736655, 6874744386, -3625208467, 20460517789, -12053695599, 24747809932, -17290717466, 15972056514, -17106616037],
  ![0, 0, 0, 0, 0, 0, 0, 8037714213, -3345263199, 3042652563, -5487584643, 2306167065, -14501258520, -7905195839, -7401025292, -1828823569, 381778906, 10900156039, -9957368769, 21881176835, -14448824296, 26287450858, -14357759902, 10949693549],
  ![0, 0, 0, 0, 0, 0, 0, 0, 352455605694, -84614529492, 103674812499, -216354386574, 266723053547, -585800547280, -569853889482, -441154523941, -158272889807, 33464363958, 585736227757, -247598451017, 938117708010, -411304757363, 991671888104, -401728182486],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 57559128480, -5496273891, 13557136869, 14381931779, 41816568617, -28368433440, -83950103491, -71831127368, -50851827051, -51647353859, 47511708052, -52898980251, 121215525571, -17497149301, 132119240742],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 53270663211, -4117063149, 99384465301, 14746999983, 15672054080, -31222778389, -82338984392, -60983029789, -28354769461, -32506032612, 51240578611, -39806917451, 100098017021, -5929602902],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8590977, 256610, 16047597, 3618504, 2807096, -4818359, -13651225, -10889798, -5414409, -5660715, 7826092, -5814829, 15693436],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 125621620, -24453811, 48549560, -88887519, 17542777, -41638526, 60744395, -41638526, 17542777, -88887519, 48549560, -24453811],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60489253143429, -7508787205660, 15638389592041, -42777714666883, 4723232752654, -14921383011525, 26344974743814, -19130324053223, 119974008581, -39756862032620, 21915878506229],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6653515573059160, 873082603262444, 1974561695409439, -4538741988761809, -610518361216194, -1204775142655500, 3119012653581554, -459807148602311, -702207467902999, -4689382959588044],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 92078161745687804, 10399157009459799, 45386430697786241, -64359968534224704, -40138309465759440, -44962303252034646, -2196671513006891, 25624973119511991, -2388563303092094],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 565961961864960578, 68050382647622505, 278806806687660291, -403031238579264334, -253281949809638192, -286817400394027996, -6269508437431961, 159270150795513417],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12812851853329810445, 1716475345469358477, 8839251090514572030, -8156552762545386388, -3438691719065749598, -8980776194857210285, -624977637624521693],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 72345222207232125948, 7235539278611416730, 49078788318178859128, -48415959305764118537, -17021953725370781360, -50355237581039078722],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 105291985549247464478, -13021606386070911092, 43418074513034265667, -40244330466225574094, -33837499066861096798],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 137416481344490196160, -37774965680516370481, 83498732130763746979, -64662515548387134801],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 279262440562083057841, 3957285008235405821, 171551094100229920081],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2264617268302, 19879030411],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
def twelveC : Fin 24 → ℤ := ![12682221876655846262803486523517945883257048068969149517369601648028236916503165134164551489209763731931008835073942321937525801720386556163071813272150723294568050072392616843915846758464418610096798897513449141644703781774080491324246400, 569347783463786588678046533042332026184379262355517374517153833805981455286337379760473691995948989087811844447763965070147061805629026090373594310758730563168038162621441833621362368505697805167084125589829366628269530045974432831616, 50449169197102601304983335033260671206362457736277644254996626107840127517367332657665905946977606916671233986566316039612161196855668689112130724378670809825764819032460975524385564145739518944212843261651361218773882708052962639, 6486120000951084090483925945102241241810514454332987736272087020347395026479420706212538387299030531563158113660549339578469854464151877261218765815907130535887177188745732058041140881028224665971810456373648909403841039091025, 2118694138155483931265546793297483178306858348500935447164419561220670313144510988717198036868376629954195637546747193035524485125324425986836163252237435649170056875253489347657381643125266508615522528560359158667194931300, 4290695046820586302534187589202247261402217331154119556612645028813085144926729840264423282340951368129748591487129374598259957395312887441891215216571574131318188704817601623573394098356888223422643370264222308501984924, 1411820606325551196982847904716517736597724083407162375762912513348851918323802495087444944836128765677384080758887998509119805680131502307148496289632065794668834774627282783903815350114143406035507213244030999949077282496, 179606420322836331270274250760953315409005893477914634531106708102860322040932501233726803836514069938257591197932490753728461476294390699280858461070179255158276569782398980858064774298710935759505305516796548535540116800, 85717285473545862791317140138737800409758429972019265886137633607583547210429333380460295360648736720942276221173263628658750762714606597955818168240325351084455691572493145970979903604992295752818424064515511638147200, 2002945916058746206982696195740998569160429739677309025121309004084108238528751180294735694697677863133686787563970477772138604813082485628447643302053125606012671897167961802366553634361622343143001130904961966744943880, 2208687588578259258534837015707186936884090563631111690250461206022272841201885697457313962012425862362391559544874343347615669181846093984664721782564319384406850543286064953813951193229315240399882880200507441294908920, 84415758753756577155880624397708997981068406122177140175535365163805944361456823690717094060538552170114005375770911456972804517994060960989025146617579205385676241044595228466269908862905353269986019441177593608691713211273600, 2091743380065238139571397226818496696583740916726175728815183462741388387803960340496584109903435074753856018873378900785585700012057327731589384295785613212245293474612422629453484555681798268354338222291874893022594703046080, 8679683763849032992146848811322108617929208898269939039628278475074640646286595938098333645817320760719021630967232321238664430193674051527474804850177355164519568265057611528181319408930589766969569521855100627520, 623222952916173570761333632788844237591187805995383270167212641284138832196725405499669792590865014230692651196648525022984987986662351147612479776719469677275123577613508949716255010184252896851508926559029920, 1637664794736510417870520623480006133816571639078837388982127736215474760322932869056006024900967628420432036716669573930830128309135186012781184831512804033842374743555395400390644880718476084145531198419680, 43318306063327652913605690511338510202020685383405599451457529202999285625545640181297229202460658080800270157158541134029452463474811415319991518986860824676698262482720992964359272704989023007075904061600, 77825569941552761327212735201809280139640400813897377967868831512612264714545552324033452663708203364603080403575210844543084900705088585251924454755844167665190584229006931592718512371741478075731782880, 2435340491246800475279978988675159164980712851541141927921351758419852365316426623796415967910547838091919910462131593736411440607751604472865690169459123640194468202473718408920420363353762497666182720, 592707161214393398389774998281646178640913233852666652925211164024174791231611906896120195815498866352022418278112044717853817532331897299129372182955541124025457225063755132899731686700923162553553600, 312040672722350476496953456998800152032748687519485416991554812345865463092370343335012715534928359343210992282146121974783728530157896504199135313492592914416977435936143065154124568922365111158319580, 58825279076072310977377862228895851548390985003964516505908422627658868667986110890924302990504047443617324481321610187384245298856572398947241123084104726550451464515891122039592557501814100801110820, 556971237232398982437082798186411412939732571459721859164499909336053621190133569687146639108598470677934976992893237926202005943923538962739714096953175121507640832412367066634528897174693059633256262051989320337600, 2856202082956010468699671948893850429320120872344143621877520689541723237045453818897819963119452051827062281620056477896597032631061911551567721348938522062704702599737078311975933701158956860205368574247298051753831766799628331984493940800]
def twelveP : ℤ := 2257435494044740634779020601186194367219754556276508614091789093349026171137563393881290165079337944283719572643161733304879592706228806997026782762442828746433112912885885798217020723006666512597230203757393947212757273155786327455715859200

theorem cert12_ok : ∀ i j : Fin 24, sumZ 24 (fun k => twelveG k i * twelveG k j * twelveC k) =
    twelveP * gramTwelve (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) := by
  decide +kernel

theorem twelveP_pos : 0 < twelveP := by decide

theorem twelveC_nonneg : ∀ m, 0 ≤ twelveC m := by decide

theorem dec12_px : ∀ i j : Fin 12, i ≠ j →
    0 < bilS gramTwelve (PA 19 10 i) (XA 19 10 i - XA 19 10 j) := by
  decide +kernel

theorem dec12_zx : ∀ i j : Fin 12, i ≠ j →
    0 < bilS gramTwelve (ec (Sum.inr i)) (XA 19 10 i - XA 19 10 j) := by
  decide +kernel

theorem dec12_qy : ∀ i j : Fin 12, i ≠ j →
    0 < bilS gramTwelve (QA 19 10 i) ((19 : ℤ) • ec (Sum.inl i) - (19 : ℤ) • ec (Sum.inl j)) := by
  decide +kernel

theorem dec12_zy : ∀ i j : Fin 12, i ≠ j →
    0 < bilS gramTwelve (ec (Sum.inr i)) (ec (Sum.inl i) - ec (Sum.inl j)) := by
  decide +kernel

theorem dec12_origin : ∀ i : Fin 12,
    0 < bilS gramTwelve (PA 19 10 i) (XA 19 10 i) ∧
    0 < bilS gramTwelve (ec (Sum.inr i)) (XA 19 10 i) ∧
    0 < bilS gramTwelve (QA 19 10 i) ((19 : ℤ) • ec (Sum.inl i)) ∧
    0 < bilS gramTwelve (ec (Sum.inr i)) (ec (Sum.inl i)) := by
  decide +kernel

theorem dec12_distinct : ∀ i j : Fin 12, i ≠ j →
    0 < bilS gramTwelve (XA 19 10 i - XA 19 10 j) (XA 19 10 i - XA 19 10 j) ∧
    0 < bilS gramTwelve (ec (Sum.inl i) - ec (Sum.inl j)) (ec (Sum.inl i) - ec (Sum.inl j)) ∧
    0 < bilS gramTwelve (ec (Sum.inr i) - ec (Sum.inr j)) (ec (Sum.inr i) - ec (Sum.inr j)) := by
  decide +kernel

end TwelveData
section TwelveMain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem gamma_twelve : ((19 : ℤ) : ℝ) / ((10 : ℤ) : ℝ) = 19 / 10 := by norm_num

theorem twelve_coeffs (u : Fin 12 ⊕ Fin 12 → E) (i : Fin 12) :
    (19 : ℝ) • cycleX (19/10) (fun i => u (Sum.inl i)) (fun i => u (Sum.inr i)) i =
        linC u (XA 19 10 i) ∧
    (19 : ℝ) • cycleQ (19/10) (fun i => u (Sum.inl i)) (fun i => u (Sum.inr i)) i =
        linC u (QA 19 10 i) ∧
    (19 : ℝ) • cycleP (19/10) (fun i => u (Sum.inl i)) (fun i => u (Sum.inr i)) i =
        linC u (PA 19 10 i) := by
  have h := cycle_coeffs u 19 10 (by norm_num) (by norm_num) i
  simp only [gamma_twelve] at h
  exact_mod_cast h

theorem twelve_x_diff (u : Fin 12 ⊕ Fin 12 → E) (i j : Fin 12) :
    (19 : ℝ) • (cycleX (19/10) (fun i => u (Sum.inl i)) (fun i => u (Sum.inr i)) i -
      cycleX (19/10) (fun i => u (Sum.inl i)) (fun i => u (Sum.inr i)) j) =
      linC u (XA 19 10 i - XA 19 10 j) := by
  rw [smul_sub, (twelve_coeffs u i).1, (twelve_coeffs u j).1, linC_sub]

theorem twelve_certificate (u : Fin 12 ⊕ Fin 12 → E)
    (hu : ∀ k l, ⟪u k, u l⟫ = (gramTwelve k l : ℝ)) :
    let y : Fin 12 → E := fun i => u (Sum.inl i)
    let z : Fin 12 → E := fun i => u (Sum.inr i)
    let x := cycleX (19/10) y z
    let p := cycleP (19/10) y z
    let q := cycleQ (19/10) y z
    (∀ i j, i ≠ j → 0 < ⟪p i, x i - x j⟫ ∧ 0 < ⟪z i, x i - x j⟫ ∧
      0 < ⟪q i, y i - y j⟫ ∧ 0 < ⟪z i, y i - y j⟫) ∧
    (∀ i, 0 < ⟪p i, x i⟫ ∧ 0 < ⟪z i, x i⟫ ∧ 0 < ⟪q i, y i⟫ ∧ 0 < ⟪z i, y i⟫) := by
  intro y z x p q
  have c19 : (0 : ℝ) < 19 := by norm_num
  have hz1 : ∀ i, (1 : ℝ) • z i = linC u (ec (Sum.inr i)) := fun i => by
    rw [one_smul, linC_ec]
  have hy19 : ∀ i j, (19 : ℝ) • (y i - y j) =
      linC u ((19 : ℤ) • ec (Sum.inl i) - (19 : ℤ) • ec (Sum.inl j)) := fun i j => by
    rw [linC_sub, linC_smul, linC_smul, linC_ec, linC_ec, smul_sub]; norm_num [y]
  have hy1 : ∀ i j, (1 : ℝ) • (y i - y j) = linC u (ec (Sum.inl i) - ec (Sum.inl j)) :=
    fun i j => by rw [one_smul, linC_sub, linC_ec, linC_ec]
  have hy19' : ∀ i, (19 : ℝ) • y i = linC u ((19 : ℤ) • ec (Sum.inl i)) := fun i => by
    rw [linC_smul, linC_ec]; norm_num [y]
  have hy1' : ∀ i, (1 : ℝ) • y i = linC u (ec (Sum.inl i)) := fun i => by
    rw [one_smul, linC_ec]
  refine ⟨fun i j hij => ⟨?_, ?_, ?_, ?_⟩, fun i => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact inner_pos_of u gramTwelve hu _ _ (twelve_coeffs u i).2.2 (twelve_x_diff u i j)
      c19 c19 (dec12_px i j hij)
  · exact inner_pos_of u gramTwelve hu _ _ (hz1 i) (twelve_x_diff u i j)
      one_pos c19 (dec12_zx i j hij)
  · exact inner_pos_of u gramTwelve hu _ _ (twelve_coeffs u i).2.1 (hy19 i j)
      c19 c19 (dec12_qy i j hij)
  · exact inner_pos_of u gramTwelve hu _ _ (hz1 i) (hy1 i j) one_pos one_pos (dec12_zy i j hij)
  · exact inner_pos_of u gramTwelve hu _ _ (twelve_coeffs u i).2.2 (twelve_coeffs u i).1
      c19 c19 (dec12_origin i).1
  · exact inner_pos_of u gramTwelve hu _ _ (hz1 i) (twelve_coeffs u i).1
      one_pos c19 (dec12_origin i).2.1
  · exact inner_pos_of u gramTwelve hu _ _ (twelve_coeffs u i).2.1 (hy19' i)
      c19 c19 (dec12_origin i).2.2.1
  · exact inner_pos_of u gramTwelve hu _ _ (hz1 i) (hy1' i) one_pos one_pos
      (dec12_origin i).2.2.2

/-- Two-slope max-affine function (5.8): slopes `s i` and `s i + (1/19) z i` anchored at `b i`. -/
noncomputable def twoSlope {N : ℕ} (b s z : Fin N → E) : E → ℝ :=
  maxAffine (fun k : Fin N × Bool => b k.1)
    (fun k => if k.2 then s k.1 + (1 / 19 : ℝ) • z k.1 else s k.1)

theorem twoSlope_node {N : ℕ} (b s z : Fin N → E)
    (h1 : ∀ i j, i ≠ j → 0 < ⟪s i, b i - b j⟫) (h2 : ∀ i j, i ≠ j → 0 < ⟪z i, b i - b j⟫)
    (j : Fin N) (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    IsSubgradient (twoSlope b s z) (b j) (s j + (τ / 19) • z j) := by
  have hz : twoSlope b s z (b j) = 0 := by
    apply maxAffine_eq_zero_of
    rintro ⟨k, c⟩
    by_cases hk : k = j
    · subst hk; simp
    · have e1 := h1 k j hk
      have e2 := h2 k j hk
      have : ⟪s k, b j - b k⟫ = -⟪s k, b k - b j⟫ := by rw [← inner_neg_right, neg_sub]
      have : ⟪z k, b j - b k⟫ = -⟪z k, b k - b j⟫ := by rw [← inner_neg_right, neg_sub]
      cases c
      · simp only [Bool.false_eq_true, ↓reduceIte]; linarith
      · simp only [↓reduceIte, inner_add_left, real_inner_smul_left]; nlinarith
  obtain ⟨_, hs⟩ := maxAffine_subgrad _ _ (b j) hz
  have hm := hs (j, false) rfl
  have hp := hs (j, true) rfl
  simp only [Bool.false_eq_true, ↓reduceIte] at hm hp
  have hc := isSubgradient_convex (twoSlope b s z) (b j) hm hp (sub_nonneg.2 hτ1) hτ0
    (by ring)
  have e : (1 - τ) • s j + τ • (s j + (1 / 19 : ℝ) • z j) = s j + (τ / 19) • z j := by
    rw [smul_add, smul_smul, ← add_assoc, ← add_smul]; congr 1
    · simp
    · congr 1; ring
  rw [e] at hc
  exact hc

theorem twoSlope_origin {N : ℕ} (b s z : Fin N → E) (h1 : ∀ i, 0 < ⟪s i, b i⟫)
    (h2 : ∀ i, 0 < ⟪z i, b i⟫) : twoSlope b s z 0 = 0 := by
  apply maxAffine_eq_zero_of
  rintro ⟨k, c⟩
  have e1 := h1 k
  have e2 := h2 k
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_sub, inner_neg_right]; linarith
  · simp only [↓reduceIte, zero_sub, inner_neg_right, inner_add_left, real_inner_smul_left]
    nlinarith

theorem twelve_cycle : ∃ f g : EuclideanSpace ℝ (Fin 24) → ℝ,
    IsPolyhedral f ∧ IsPolyhedral g ∧ ConvexOn ℝ Set.univ f ∧ ConvexOn ℝ Set.univ g ∧
    (∀ x, 0 ≤ f x) ∧ (∀ y, 0 ≤ g y) ∧ IsGlobalSolution f g 0 0 ∧
    ∃ xs ys : ℕ → EuclideanSpace ℝ (Fin 24), IsExactPeriod 12 xs ∧ IsExactPeriod 12 ys ∧
      ∀ γ ∈ Set.Ico (19/10 : ℝ) 2, ∃ zs : ℕ → EuclideanSpace ℝ (Fin 24),
        IsADMMOrbit f g 1 γ xs ys zs ∧ IsExactPeriod 12 zs ∧ HasUniqueUpdates f g 1 xs ys zs := by
  obtain ⟨u, hu⟩ := gram_realize gramTwelve twelveG twelveC twelveP twelveP_pos twelveC_nonneg
    cert12_ok
  obtain ⟨hA, hB⟩ := twelve_certificate u hu
  set y : Fin 12 → EuclideanSpace ℝ (Fin 24) := fun i => u (Sum.inl i) with hy
  set z : Fin 12 → EuclideanSpace ℝ (Fin 24) := fun i => u (Sum.inr i) with hz
  set x := cycleX (19/10 : ℝ) y z with hx
  set p := cycleP (19/10 : ℝ) y z with hp
  set q := cycleQ (19/10 : ℝ) y z with hq
  -- distinctness of the cycle points
  have hdist : ∀ i j : Fin 12, i ≠ j → x i ≠ x j ∧ y i ≠ y j ∧ z i ≠ z j := by
    intro i j hij
    obtain ⟨d1, d2, d3⟩ := dec12_distinct i j hij
    have v1 := twelve_x_diff u i j
    have v2 : (1 : ℝ) • (y i - y j) = linC u (ec (Sum.inl i) - ec (Sum.inl j)) := by
      rw [one_smul, linC_sub, linC_ec, linC_ec]
    have v3 : (1 : ℝ) • (z i - z j) = linC u (ec (Sum.inr i) - ec (Sum.inr j)) := by
      rw [one_smul, linC_sub, linC_ec, linC_ec]
    have c19 : (0 : ℝ) < 19 := by norm_num
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := inner_pos_of u gramTwelve hu _ _ v1 v1 c19 c19 d1
      have h' : cycleX (19/10) (fun i => u (Sum.inl i)) (fun i => u (Sum.inr i)) i =
          cycleX (19/10) (fun i => u (Sum.inl i)) (fun i => u (Sum.inr i)) j := h
      rw [h', sub_self, inner_zero_left] at this; exact lt_irrefl _ this
    · have := inner_pos_of u gramTwelve hu _ _ v2 v2 one_pos one_pos d2
      rw [h, sub_self, inner_zero_left] at this; exact lt_irrefl _ this
    · have := inner_pos_of u gramTwelve hu _ _ v3 v3 one_pos one_pos d3
      rw [h, sub_self, inner_zero_left] at this; exact lt_irrefl _ this
  have hne : ∀ m : ℕ, 0 < m → m < 12 → Fin.ofNat 12 m ≠ 0 :=
    fun m h0 h1 => ofNat_ne_zero_of m h0 h1
  refine ⟨twoSlope x p z, twoSlope y q z, maxAffine_polyhedral _ _, maxAffine_polyhedral _ _,
    maxAffine_convex _ _, maxAffine_convex _ _, maxAffine_nonneg _ _, maxAffine_nonneg _ _,
    (origin_facts _ _ (maxAffine_nonneg _ _) (maxAffine_nonneg _ _)
      (twoSlope_origin x p z (fun i => (hB i).1) (fun i => (hB i).2.1))
      (twoSlope_origin y q z (fun i => (hB i).2.2.1) (fun i => (hB i).2.2.2))).1,
    fun k => x (Fin.ofNat 12 k - 1), fun k => y (Fin.ofNat 12 k - 1), ?_, ?_, ?_⟩
  · refine ⟨fun k => by simp only [ofNat_add_self], fun m h0 h1 h => ?_⟩
    simp only [ofNat_zero'] at h
    exact (hdist _ _ (fun e => hne m h0 h1 (sub_left_inj.1 e))).1 h
  · refine ⟨fun k => by simp only [ofNat_add_self], fun m h0 h1 h => ?_⟩
    simp only [ofNat_zero'] at h
    exact (hdist _ _ (fun e => hne m h0 h1 (sub_left_inj.1 e))).2.1 h
  · rintro γ ⟨hγ1, hγ2⟩
    set τ : ℝ := 10 * γ - 19 with hτ
    have hτ0 : 0 ≤ τ := by rw [hτ]; linarith
    have hτ1 : τ ≤ 1 := by rw [hτ]; linarith
    let zg : Fin 12 → EuclideanSpace ℝ (Fin 24) := fun i => (10 * γ / 19) • z i
    have hx_step : ∀ i, x i + y i = (10 / 19 : ℝ) • (z i - z (i + 1)) := by
      intro i
      rw [hx]; unfold cycleX
      rw [sub_add_cancel]; norm_num
    have key := orbit_of_subgrad (twoSlope x p z) (twoSlope y q z) γ x y zg
      (fun i => by
        have h := twoSlope_node x p z (fun i j hij => (hA i j hij).1)
          (fun i j hij => (hA i j hij).2.1) i τ hτ0 hτ1
        convert h using 1
        rw [hp, cycleP_eq, ← hx]
        simp only [zg, hτ]
        module)
      (fun i => by
        have h := twoSlope_node y q z (fun i j hij => (hA i j hij).2.2.1)
          (fun i j hij => (hA i j hij).2.2.2) i τ hτ0 hτ1
        convert h using 1
        rw [hq, cycleQ_eq, ← hx]
        simp only [zg, hτ]
        module)
      (fun i => by
        simp only [zg]
        rw [hx_step]
        module)
    refine ⟨fun k => zg (Fin.ofNat 12 k), key.1, ⟨fun k => by simp only [ofNat_add_self],
      fun m h0 h1 h => ?_⟩, key.2.1⟩
    simp only [ofNat_zero', zg] at h
    have hc : (10 * γ / 19 : ℝ) ≠ 0 := by positivity
    exact (hdist _ _ (hne m h0 h1)).2.2 (smul_right_injective _ hc h)

end TwelveMain
section PosDef

theorem gram_posDef {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ)
    (G : Fin (n + n) → Fin (n + n) → ℤ) (C : Fin (n + n) → ℤ) (P : ℤ) (hP : 0 < P)
    (hC : ∀ m, 0 < C m) (htri : ∀ i j : Fin (n + n), j < i → G i j = 0)
    (hdiag : ∀ i, G i i ≠ 0)
    (hcert : ∀ i j : Fin (n + n), sumZ (n + n) (fun m => G m i * G m j * C m) =
      P * M (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)) :
    (M.map (Int.cast : ℤ → ℝ)).PosDef := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hr : ∀ m, √((C m : ℝ) / P) * √((C m : ℝ) / P) = C m / P := fun m =>
    Real.mul_self_sqrt (div_nonneg (by exact_mod_cast (hC m).le) hP'.le)
  have hr0 : ∀ m, √((C m : ℝ) / P) ≠ 0 := fun m =>
    (Real.sqrt_pos.2 (div_pos (by exact_mod_cast hC m) hP')).ne'
  let A : Matrix (Fin (n + n)) (Fin n ⊕ Fin n) ℝ :=
    Matrix.of fun m k => √((C m : ℝ) / P) * (G m (finSumFinEquiv k) : ℝ)
  have hAA : M.map (Int.cast : ℤ → ℝ) = A.conjTranspose * A := by
    ext k l
    have h := hcert (finSumFinEquiv k) (finSumFinEquiv l)
    simp only [Equiv.symm_apply_apply] at h
    rw [← sum_eq_sumZ] at h
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, A,
      Matrix.of_apply]
    calc (M k l : ℝ) = ((∑ m, G m (finSumFinEquiv k) * G m (finSumFinEquiv l) * C m : ℤ) : ℝ) / P := by
          rw [h]; push_cast; field_simp
      _ = ∑ m, √((C m : ℝ) / P) * (G m (finSumFinEquiv k) : ℝ) *
          (√((C m : ℝ) / P) * (G m (finSumFinEquiv l) : ℝ)) := by
          rw [Int.cast_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun m _ => ?_
          push_cast
          linear_combination (-(G m (finSumFinEquiv k) : ℝ) * (G m (finSumFinEquiv l) : ℝ)) * hr m
  rw [hAA]
  apply Matrix.PosDef.conjTranspose_mul_self
  let G' : Matrix (Fin (n + n)) (Fin (n + n)) ℝ := Matrix.of fun i j => (G i j : ℝ)
  have hG' : Function.Injective G'.mulVec := by
    rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det]
    have hdet : G'.det = ∏ i, (G i i : ℝ) := by
      rw [Matrix.det_of_isUpperTriangular]
      · rfl
      · intro i j hij
        simp only [G', Matrix.of_apply, htri i j hij, Int.cast_zero]
    rw [hdet]
    exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => by exact_mod_cast hdiag i)
  have hAv : ∀ v : Fin n ⊕ Fin n → ℝ, ∀ m, (A.mulVec v) m =
      √((C m : ℝ) / P) * (G'.mulVec (v ∘ finSumFinEquiv.symm)) m := by
    intro v m
    simp only [Matrix.mulVec, dotProduct, A, G', Matrix.of_apply, Function.comp, Finset.mul_sum]
    rw [← Equiv.sum_comp finSumFinEquiv]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Equiv.symm_apply_apply]
    ring
  intro v w hvw
  have h1 : G'.mulVec (v ∘ finSumFinEquiv.symm) = G'.mulVec (w ∘ finSumFinEquiv.symm) := by
    funext m
    have := congrFun hvw m
    rw [hAv, hAv] at this
    exact mul_left_cancel₀ (hr0 m) this
  have h2 := hG' h1
  funext k
  have := congrFun h2 (finSumFinEquiv k)
  simpa only [Function.comp, Equiv.symm_apply_apply] using this

theorem sixC_pos : ∀ m, 0 < sixC m := by decide

theorem sixG_tri : ∀ i j : Fin 12, j < i → sixG i j = 0 := by decide

theorem sixG_diag : ∀ i : Fin 12, sixG i i ≠ 0 := by decide

theorem gram_six_posDef : (gramSix.map (Int.cast : ℤ → ℝ)).PosDef :=
  gram_posDef gramSix sixG sixC sixP sixP_pos sixC_pos sixG_tri sixG_diag cert6_ok

theorem twelveC_pos : ∀ m, 0 < twelveC m := by decide +kernel

theorem twelveG_tri : ∀ i j : Fin 24, j < i → twelveG i j = 0 := by decide +kernel

theorem twelveG_diag : ∀ i : Fin 24, twelveG i i ≠ 0 := by decide +kernel

theorem gram_twelve_posDef : (gramTwelve.map (Int.cast : ℤ → ℝ)).PosDef :=
  gram_posDef gramTwelve twelveG twelveC twelveP twelveP_pos twelveC_pos twelveG_tri twelveG_diag
    cert12_ok

end PosDef
end Tao2026ADMM

open scoped RealInnerProductSpace
open Filter Topology

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Tao2026ADMM in
theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} [NeZero N] {γ : ℝ} (hγ : 0 < γ) (y z : Fin N → E)
    (h1 : ∀ i j, i ≠ j → 0 < ⟪cycleP γ y z i, cycleX γ y z i - cycleX γ y z j⟫)
    (h2 : ∀ i j, i ≠ j → 0 < ⟪cycleQ γ y z i, y i - y j⟫)
    (h3 : ∀ i, 0 < ⟪cycleP γ y z i, cycleX γ y z i⟫)
    (h4 : ∀ i, 0 < ⟪cycleQ γ y z i, y i⟫) :
    (∃ xs ys zs : ℕ → E, IsADMMOrbit (maxAffine (cycleX γ y z) (cycleP γ y z))
        (maxAffine y (cycleQ γ y z)) 1 γ xs ys zs ∧ ys 0 = y (-1) ∧ zs 0 = z 0) ∧
    ∀ xs ys zs : ℕ → E, IsADMMOrbit (maxAffine (cycleX γ y z) (cycleP γ y z))
        (maxAffine y (cycleQ γ y z)) 1 γ xs ys zs → ys 0 = y (-1) → zs 0 = z 0 →
      ∀ k : ℕ, xs (k + 1) = cycleX γ y z (Fin.ofNat N k) ∧ ys k = y ((Fin.ofNat N k) - 1) ∧
        zs k = z (Fin.ofNat N k) := by
  apply Tao2026ADMM.cycle_realization_arch <;> assumption
