-- Prove2me | solution 1 for DelegUnique.corollary_B_1
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-18T21:21:30.8003+00:00
-- url     : https://prove2.me/submissions/410e21a0-badc-4cb2-a326-7a1c9fab084d

import Mathlib
import Definitions.hex_34.hex_b9.Def_DelegUnique_IsZeroSumValue
namespace DelegUnique

/-- **Corollary B.1** (arXiv:2602.21470v1, p. 37). In a zero-sum game with finite pure-strategy
sets, payoffs `π₁ = −π₂ = π` and value `V`, if player 1 has a unique maximin strategy `σ₁`, then
player 2 has a maximin strategy `σ₂` with `supp(σ₂) = {s₂ : π₁(σ₁, s₂) = V}` and
`π₁(s₁, σ₂) < V` for every `s₁ ∉ supp(σ₁)`. -/
theorem _root_.solution {S₁ S₂ : Type*} [Fintype S₁] [Fintype S₂] (π : S₁ → S₂ → ℝ) (V : ℝ)
    (hV : IsZeroSumValue π V) (σ₁ : S₁ → ℝ) (hσ₁ : IsMaximin₁ π V σ₁)
    (huniq : ∀ σ : S₁ → ℝ, IsMaximin₁ π V σ → σ = σ₁) :
    ∃ σ₂ : S₂ → ℝ, IsMaximin₂ π V σ₂ ∧ {s₂ | σ₂ s₂ ≠ 0} = {s₂ | payoffRow π σ₁ s₂ = V} ∧
      ∀ s₁, σ₁ s₁ = 0 → payoffCol π s₁ σ₂ < V := by
  classical
  -- Step 1: Basic properties of P₂ = {σ₂ | IsMaximin₂ π V σ₂}
  have hP₂_ne : ∃ σ₂, IsMaximin₂ π V σ₂ := hV.2
  have hcomp_slack : ∀ σ₂, IsMaximin₂ π V σ₂ →
      (∀ s₂, σ₂ s₂ ≠ 0 → payoffRow π σ₁ s₂ = V) ∧
      (∀ s₁, σ₁ s₁ ≠ 0 → payoffCol π s₁ σ₂ = V) := by
    intro σ₂ hσ₂
    have hsum_eq : ∑ s₂, σ₂ s₂ * payoffRow π σ₁ s₂ = ∑ s₁, σ₁ s₁ * payoffCol π s₁ σ₂ := by
      simp only [payoffRow, payoffCol, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => by ring
    have hlhs : V ≤ ∑ s₂, σ₂ s₂ * payoffRow π σ₁ s₂ := by
      calc V = ∑ s₂, σ₂ s₂ * V := by rw [← Finset.sum_mul, hσ₂.1.2, one_mul]
        _ ≤ ∑ s₂, σ₂ s₂ * payoffRow π σ₁ s₂ :=
            Finset.sum_le_sum fun s₂ _ => mul_le_mul_of_nonneg_left (hσ₁.2 s₂) (hσ₂.1.1 s₂)
    have hrhs : ∑ s₁, σ₁ s₁ * payoffCol π s₁ σ₂ ≤ V := by
      calc ∑ s₁, σ₁ s₁ * payoffCol π s₁ σ₂
          ≤ ∑ s₁, σ₁ s₁ * V :=
            Finset.sum_le_sum fun s₁ _ => mul_le_mul_of_nonneg_left (hσ₂.2 s₁) (hσ₁.1.1 s₁)
        _ = V := by rw [← Finset.sum_mul, hσ₁.1.2, one_mul]
    have hlhs_eq : ∑ s₂, σ₂ s₂ * (payoffRow π σ₁ s₂ - V) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hσ₂.1.2, one_mul]
      linarith
    have hrhs_eq : ∑ s₁, σ₁ s₁ * (V - payoffCol π s₁ σ₂) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hσ₁.1.2, one_mul]
      linarith
    constructor
    · intro s₂ hs₂
      have hterm0 : σ₂ s₂ * (payoffRow π σ₁ s₂ - V) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
          mul_nonneg (hσ₂.1.1 x) (sub_nonneg.2 (hσ₁.2 x))).1 hlhs_eq s₂ (Finset.mem_univ s₂)
      have hsub0 : payoffRow π σ₁ s₂ - V = 0 := (mul_eq_zero.1 hterm0).resolve_left hs₂
      linarith
    · intro s₁ hs₁
      have hterm0 : σ₁ s₁ * (V - payoffCol π s₁ σ₂) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
          mul_nonneg (hσ₁.1.1 x) (sub_nonneg.2 (hσ₂.2 x))).1 hrhs_eq s₁ (Finset.mem_univ s₁)
      have hsub0 : V - payoffCol π s₁ σ₂ = 0 := (mul_eq_zero.1 hterm0).resolve_left hs₁
      linarith
  -- Helper: no nonzero feasible direction d at σ₁
  have hno_dir : ∀ d : S₁ → ℝ,
      (∑ s₁, d s₁ = 0) →
      (∀ s₁, σ₁ s₁ = 0 → 0 ≤ d s₁) →
      (∀ s₂, payoffRow π σ₁ s₂ = V → 0 ≤ payoffRow π d s₂) →
      d = 0 := by
    intro d hd_sum hd_nn hd_pay
    by_contra hd_ne
    -- Choose small t > 0 so σ₁ + t • d is IsMaximin₁
    let S_pos := Finset.univ.filter fun s₁ : S₁ => σ₁ s₁ ≠ 0
    let S_gap := Finset.univ.filter fun s₂ : S₂ => payoffRow π σ₁ s₂ ≠ V
    let M₁ : ℝ := ∑ s₁, |d s₁| + 1
    let M₂ : ℝ := ∑ s₂, |payoffRow π d s₂| + 1
    have hM₁_pos : 0 < M₁ := by
      have : 0 ≤ ∑ s₁, |d s₁| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    have hM₂_pos : 0 < M₂ := by
      have : 0 ≤ ∑ s₂, |payoffRow π d s₂| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    obtain ⟨t₁, ht₁_pos, ht₁_bd⟩ : ∃ t₁ : ℝ, 0 < t₁ ∧ ∀ s₁, σ₁ s₁ ≠ 0 → t₁ * M₁ ≤ σ₁ s₁ := by
      by_cases h : S_pos.Nonempty
      · set m := (S_pos.image σ₁).min' (h.image _)
        have hm_pos : 0 < m := by
          rcases Finset.mem_image.1 ((S_pos.image σ₁).min'_mem (h.image _)) with ⟨s₁, hs₁, hms⟩
          simp only [S_pos, Finset.mem_filter, Finset.mem_univ, true_and] at hs₁
          dsimp only [m]; rw [← hms]
          exact lt_of_le_of_ne (hσ₁.1.1 s₁) (Ne.symm hs₁)
        refine ⟨m / M₁, div_pos hm_pos hM₁_pos, fun s₁ hs₁ => ?_⟩
        rw [div_mul_cancel₀ _ hM₁_pos.ne']
        exact (S_pos.image σ₁).min'_le (σ₁ s₁) (Finset.mem_image.2 ⟨s₁, by simp [S_pos, hs₁], rfl⟩)
      · exact ⟨1, zero_lt_one, fun s₁ hs₁ => absurd ⟨s₁, by simp [S_pos, hs₁]⟩ h⟩
    obtain ⟨t₂, ht₂_pos, ht₂_bd⟩ : ∃ t₂ : ℝ, 0 < t₂ ∧
        ∀ s₂, payoffRow π σ₁ s₂ ≠ V → t₂ * M₂ ≤ payoffRow π σ₁ s₂ - V := by
      by_cases h : S_gap.Nonempty
      · set m := (S_gap.image (fun s₂ => payoffRow π σ₁ s₂ - V)).min' (h.image _)
        have hm_pos : 0 < m := by
          rcases Finset.mem_image.1 ((S_gap.image (fun s₂ => payoffRow π σ₁ s₂ - V)).min'_mem (h.image _)) with ⟨s₂, hs₂, hms⟩
          simp only [S_gap, Finset.mem_filter, Finset.mem_univ, true_and] at hs₂
          dsimp only [m]; rw [← hms]
          exact sub_pos.2 (lt_of_le_of_ne (hσ₁.2 s₂) (Ne.symm hs₂))
        refine ⟨m / M₂, div_pos hm_pos hM₂_pos, fun s₂ hs₂ => ?_⟩
        rw [div_mul_cancel₀ _ hM₂_pos.ne']
        exact (S_gap.image (fun s₂ => payoffRow π σ₁ s₂ - V)).min'_le (payoffRow π σ₁ s₂ - V) (Finset.mem_image.2 ⟨s₂, by simp [S_gap, hs₂], rfl⟩)
      · exact ⟨1, zero_lt_one, fun s₂ hs₂ => absurd ⟨s₂, by simp [S_gap, hs₂]⟩ h⟩
    let t : ℝ := min t₁ t₂
    have ht_pos : 0 < t := lt_min ht₁_pos ht₂_pos
    let σ' : S₁ → ℝ := fun s₁ => σ₁ s₁ + t * d s₁
    have hσ'_max : IsMaximin₁ π V σ' := by
      refine ⟨⟨fun s₁ => ?_, ?_⟩, fun s₂ => ?_⟩
      · by_cases hs₁ : σ₁ s₁ = 0
        · simp only [σ', hs₁, zero_add]; exact mul_nonneg ht_pos.le (hd_nn s₁ hs₁)
        · have hbd : -M₁ ≤ d s₁ := by
            have hle : |d s₁| ≤ M₁ := by
              have := Finset.single_le_sum (fun x _ => abs_nonneg (d x)) (Finset.mem_univ s₁)
              linarith
            linarith [(abs_le.1 hle).1]
          have ht1 : t * M₁ ≤ σ₁ s₁ :=
            (mul_le_mul_of_nonneg_right (min_le_left _ _) hM₁_pos.le).trans (ht₁_bd s₁ hs₁)
          dsimp only [σ']
          nlinarith
      · simp only [σ', Finset.sum_add_distrib, ← Finset.mul_sum, hσ₁.1.2, hd_sum, mul_zero, add_zero]
      · have hlin : payoffRow π σ' s₂ = payoffRow π σ₁ s₂ + t * payoffRow π d s₂ := by
          simp only [payoffRow, σ', add_mul, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun s₁ _ => by ring
        rw [hlin]
        by_cases hs₂ : payoffRow π σ₁ s₂ = V
        · rw [hs₂]; linarith [mul_nonneg ht_pos.le (hd_pay s₂ hs₂)]
        · have hbd : -M₂ ≤ payoffRow π d s₂ := by
            have hle : |payoffRow π d s₂| ≤ M₂ := by
              have := Finset.single_le_sum (fun x _ => abs_nonneg (payoffRow π d x)) (Finset.mem_univ s₂)
              linarith
            linarith [(abs_le.1 hle).1]
          have ht2 : t * M₂ ≤ payoffRow π σ₁ s₂ - V :=
            (mul_le_mul_of_nonneg_right (min_le_right _ _) hM₂_pos.le).trans (ht₂_bd s₂ hs₂)
          nlinarith
    have heq := huniq σ' hσ'_max
    apply hd_ne
    funext s₁
    have h1 := congr_fun heq s₁
    dsimp only [σ'] at h1
    have h2 : t * d s₁ = 0 := by linarith
    exact (mul_eq_zero.1 h2).resolve_left ht_pos.ne'
  -- Step 2: Compactness of Δ₂ and unit L1 sphere in S₁ → ℝ
  let Δ₂ : Set (S₂ → ℝ) := {σ₂ | IsMixed σ₂}
  have hΔ₂_comp : IsCompact Δ₂ := by
    have hcl : IsClosed Δ₂ := by
      have h1 : IsClosed {p : S₂ → ℝ | ∀ s₂, 0 ≤ p s₂} := by
        simpa [Set.setOf_forall] using isClosed_iInter fun s₂ =>
          isClosed_le continuous_const (continuous_apply s₂)
      have h2 : IsClosed {p : S₂ → ℝ | ∑ s₂, p s₂ = 1} :=
        isClosed_eq (continuous_finset_sum _ fun s₂ _ => continuous_apply s₂) continuous_const
      exact h1.inter h2
    have hsub : Δ₂ ⊆ Set.Icc (fun _ => (0 : ℝ)) (fun _ => (1 : ℝ)) := by
      rintro p ⟨hnn, hsum⟩
      exact ⟨hnn, fun s₂ => by
        have := Finset.single_le_sum (fun x _ => hnn x) (Finset.mem_univ s₂); linarith⟩
    exact isCompact_Icc.of_isClosed_subset hcl hsub
  have hΔ₂_conv : Convex ℝ Δ₂ := by
    rintro x hx y hy a b ha hb hab
    refine ⟨fun s₂ => add_nonneg (mul_nonneg ha (hx.1 s₂)) (mul_nonneg hb (hy.1 s₂)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2, hy.2, mul_one, hab]
  let Sph : Set (S₁ → ℝ) := {d | ∑ s₁, |d s₁| = 1}
  have hSph_comp : IsCompact Sph := by
    have hcl : IsClosed Sph :=
      isClosed_eq (continuous_finset_sum _ fun s₁ _ => (continuous_apply s₁).abs) continuous_const
    have hsub : Sph ⊆ Set.Icc (fun _ => (-1 : ℝ)) (fun _ => (1 : ℝ)) := by
      intro d hd
      simp only [Sph, Set.mem_setOf_eq] at hd
      refine ⟨fun s₁ => ?_, fun s₁ => ?_⟩
      · have hle : |d s₁| ≤ 1 := by
          have := Finset.single_le_sum (fun x _ => abs_nonneg (d x)) (Finset.mem_univ s₁)
          linarith [hd]
        exact (abs_le.1 hle).1
      · have hle : |d s₁| ≤ 1 := by
          have := Finset.single_le_sum (fun x _ => abs_nonneg (d x)) (Finset.mem_univ s₁)
          linarith [hd]
        exact (abs_le.1 hle).2
    exact isCompact_Icc.of_isClosed_subset hcl hsub
  -- Step 3: Lemma A: for each s₁₀ with σ₁ s₁₀ = 0, ∃ σ₂ ∈ P₂ with payoffCol π s₁₀ σ₂ < V
  have hLemA : ∀ s₁₀ : S₁, σ₁ s₁₀ = 0 → ∃ σ₂, IsMaximin₂ π V σ₂ ∧ payoffCol π s₁₀ σ₂ < V := by
    intro s₁₀ hs₁₀
    by_contra hno
    push Not at hno
    let Φ : (S₂ → ℝ) →ₗ[ℝ] (S₁ → ℝ) :=
      { toFun := fun σ₂ s₁ => payoffCol π s₁ σ₂ - V * ∑ s₂, σ₂ s₂
        map_add' := fun x y => by
          ext s₁; simp only [Pi.add_apply, payoffCol, add_mul, Finset.sum_add_distrib]; ring
        map_smul' := fun r x => by
          ext s₁; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, payoffCol]
          have h1 : ∑ s₂, r * x s₂ * π s₁ s₂ = r * ∑ s₂, x s₂ * π s₁ s₂ := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s₂ _ => by ring
          have h2 : ∑ s₂, r * x s₂ = r * ∑ s₂, x s₂ := by rw [← Finset.mul_sum]
          rw [h1, h2]; ring }
    let Rpos : Set (S₁ → ℝ) := {r | ∀ s₁, 0 ≤ r s₁}
    let Q : Set (S₁ → ℝ) := {w | ∃ k ∈ Φ '' Δ₂, ∃ r ∈ Rpos, k + r = w}
    have hQ_cl : IsClosed Q := by
      have hK : IsCompact (Φ '' Δ₂) := hΔ₂_comp.image Φ.continuous_of_finiteDimensional
      have hR : IsClosed Rpos := by
        simpa [Rpos, Set.setOf_forall] using isClosed_iInter fun s₁ =>
          isClosed_le continuous_const (continuous_apply s₁)
      rw [← isSeqClosed_iff_isClosed]
      intro u w hu hlim
      choose k hk r hr hkr using hu
      obtain ⟨k₀, hk₀, φ, hφ_mono, hφ⟩ := hK.tendsto_subseq hk
      have hrlim : Filter.Tendsto (fun n => r (φ n)) Filter.atTop (nhds (w - k₀)) := by
        have h1' : ∀ n, r (φ n) = u (φ n) - k (φ n) := fun n => eq_sub_of_add_eq' (hkr (φ n))
        simp_rw [h1']
        exact (hlim.comp hφ_mono.tendsto_atTop).sub hφ
      exact ⟨k₀, hk₀, w - k₀, hR.isSeqClosed (fun n => hr (φ n)) hrlim, by abel⟩
    have hQ_conv : Convex ℝ Q := by
      have hK : Convex ℝ (Φ '' Δ₂) := hΔ₂_conv.linear_image Φ
      rintro _ ⟨k₁, hk₁, r₁, hr₁, rfl⟩ _ ⟨k₂, hk₂, r₂, hr₂, rfl⟩ a b ha hb hab
      refine ⟨a • k₁ + b • k₂, hK hk₁ hk₂ ha hb hab, a • r₁ + b • r₂,
        fun s₁ => add_nonneg (mul_nonneg ha (hr₁ s₁)) (mul_nonneg hb (hr₂ s₁)), ?_⟩
      ext s₁; simp [smul_add]; ring
    have h0_Q : (0 : S₁ → ℝ) ∈ Q := by
      rcases hP₂_ne with ⟨σ₂₀, hσ₂₀⟩
      refine ⟨Φ σ₂₀, ⟨σ₂₀, hσ₂₀.1, rfl⟩, -Φ σ₂₀, ?_, by simp⟩
      intro s₁
      simp only [Pi.neg_apply, Φ, LinearMap.coe_mk, AddHom.coe_mk, hσ₂₀.1.2, mul_one]
      linarith [hσ₂₀.2 s₁]
    -- For every n : ℕ, construct d_n ∈ Sph
    have hseq : ∀ n : ℕ, ∃ d : S₁ → ℝ, d ∈ Sph ∧ ∑ s₁, d s₁ = 0 ∧
        (∀ s₁, σ₁ s₁ = 0 → 0 ≤ d s₁) ∧
        ∀ s₂, payoffRow π σ₁ s₂ = V → -((1 : ℝ) / ((n : ℝ) + 1)) ≤ payoffRow π d s₂ := by
      intro n
      set ε : ℝ := 1 / ((n : ℝ) + 1)
      have hε_pos : 0 < ε := by positivity
      have hnotmem : -(ε • Pi.single s₁₀ (1 : ℝ)) ∉ Q := by
        rintro ⟨_, ⟨σ₂, hσ₂, rfl⟩, r, hr, heq⟩
        have hmax : IsMaximin₂ π V σ₂ := by
          refine ⟨hσ₂, fun s₁ => ?_⟩
          have h1 := congr_fun heq s₁
          simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
            Φ, LinearMap.coe_mk, AddHom.coe_mk, hσ₂.2, mul_one] at h1
          have hr1 := hr s₁
          by_cases h : s₁ = s₁₀
          · subst h; simp at h1; linarith
          · simp [h] at h1; linarith
        have h1 := congr_fun heq s₁₀
        simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
          ↓reduceIte, mul_one, Φ, LinearMap.coe_mk, AddHom.coe_mk, hσ₂.2] at h1
        have hge := hno σ₂ hmax
        have hr0 := hr s₁₀
        linarith
      obtain ⟨f, c, hfc, hQgt⟩ :=
        geometric_hahn_banach_point_closed hQ_conv hQ_cl hnotmem
      have hc_neg : c < 0 := by
        have := hQgt 0 h0_Q; simp only [map_zero] at this; exact this
      let x : S₁ → ℝ := fun s₁ => f (Pi.single s₁ 1)
      have hx_nn : ∀ s₁, 0 ≤ x s₁ := by
        intro s₁
        by_contra hlt; push Not at hlt
        let t : ℝ := (|c| + 1) / (-x s₁)
        have ht_pos : 0 < t := div_pos (by positivity) (by linarith)
        have hmem : t • Pi.single s₁ (1 : ℝ) ∈ Q := by
          rcases hP₂_ne with ⟨σ₂₀, hσ₂₀⟩
          refine ⟨Φ σ₂₀, ⟨σ₂₀, hσ₂₀.1, rfl⟩, -Φ σ₂₀ + t • Pi.single s₁ 1, fun s => ?_, by abel⟩
          simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
            Φ, LinearMap.coe_mk, AddHom.coe_mk, hσ₂₀.1.2, mul_one]
          have h1 : 0 ≤ -(payoffCol π s σ₂₀ - V) := by linarith [hσ₂₀.2 s]
          split_ifs
          · linarith
          · linarith
        have hgt := hQgt _ hmem
        rw [map_smul, smul_eq_mul] at hgt
        have hne : f (Pi.single s₁ 1) ≠ 0 := by dsimp only [x] at hlt; linarith
        have hval : t * x s₁ = -(|c| + 1) := by dsimp only [t, x]; field_simp [hne]
        have : -(|c| + 1) ≤ c := by linarith [neg_abs_le c]
        linarith
      have hf_eq : ∀ v : S₁ → ℝ, f v = ∑ s₁, x s₁ * v s₁ := by
        intro v
        have hv : v = ∑ s₁, v s₁ • Pi.single s₁ (1 : ℝ) := by
          ext s₁'
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
          rw [Finset.sum_eq_single s₁']
          · simp
          · intro s₁ _ hs₁; simp [hs₁.symm]
          · simp
        conv_lhs => rw [hv]
        rw [map_sum]
        exact Finset.sum_congr rfl fun s₁ _ => by rw [map_smul, smul_eq_mul]; ring
      have hx0_pos : 0 < x s₁₀ := by
        rw [map_neg, map_smul, smul_eq_mul] at hfc
        dsimp only [x]; nlinarith
      let Sx : ℝ := ∑ s₁, x s₁
      have hSx_pos : 0 < Sx :=
        lt_of_lt_of_le hx0_pos (Finset.single_le_sum (fun s₁ _ => hx_nn s₁) (Finset.mem_univ s₁₀))
      let τ : S₁ → ℝ := fun s₁ => x s₁ / Sx
      have hτ_mix : IsMixed τ :=
        ⟨fun s₁ => div_nonneg (hx_nn s₁) hSx_pos.le, by dsimp only [τ]; rw [← Finset.sum_div]; exact div_self hSx_pos.ne'⟩
      have hτ_ne : τ ≠ σ₁ := by
        intro heq
        have h1 := congr_fun heq s₁₀
        rw [hs₁₀] at h1
        have h2 : 0 < τ s₁₀ := div_pos hx0_pos hSx_pos
        linarith
      let α : ℝ := ∑ s₁, |τ s₁ - σ₁ s₁|
      have hα_pos : 0 < α := by
        have hex : ∃ s₁, τ s₁ ≠ σ₁ s₁ := by
          by_contra hall; push Not at hall; exact hτ_ne (funext hall)
        rcases hex with ⟨s₁, hs₁⟩
        exact lt_of_lt_of_le (abs_pos.2 (sub_ne_zero.2 hs₁))
          (Finset.single_le_sum (f := fun s => |τ s - σ₁ s|) (fun s _ => abs_nonneg _) (Finset.mem_univ s₁))
      let d : S₁ → ℝ := fun s₁ => (τ s₁ - σ₁ s₁) / α
      refine ⟨d, ?_, ?_, ?_, ?_⟩
      · simp only [Sph, Set.mem_setOf_eq]; dsimp only [d]
        have : ∀ s₁, |(τ s₁ - σ₁ s₁) / α| = |τ s₁ - σ₁ s₁| / α := fun s₁ => by
          rw [abs_div, abs_of_pos hα_pos]
        simp_rw [this]; rw [← Finset.sum_div]; exact div_self hα_pos.ne'
      · simp only [d, ← Finset.sum_div, Finset.sum_sub_distrib, hτ_mix.2, hσ₁.1.2, sub_self, zero_div]
      · intro s₁ hs₁; simp only [d, hs₁, sub_zero]; exact div_nonneg (hτ_mix.1 s₁) hα_pos.le
      · intro s₂ hs₂
        -- pureLottery s₂ ∈ Δ₂ so Φ (pureLottery s₂) ∈ Q
        let e₂ : S₂ → ℝ := fun s => if s = s₂ then 1 else 0
        have he₂_mem : Φ e₂ ∈ Q := by
          refine ⟨Φ e₂, ⟨e₂, ⟨fun s => by simp only [e₂]; split_ifs <;> norm_num,
            by simp only [e₂]; rw [Finset.sum_eq_single s₂ (fun s _ hs => if_neg hs) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]⟩, rfl⟩,
            0, fun _ => le_refl 0, by simp⟩
        have hgt := hQgt _ he₂_mem
        rw [hf_eq] at hgt
        have hΦe₂ : ∀ s₁, Φ e₂ s₁ = π s₁ s₂ - V := by
          intro s₁
          simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, payoffCol, e₂, ite_mul, one_mul, zero_mul]
          rw [Finset.sum_eq_single s₂ (fun s _ hs => if_neg hs) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl,
              Finset.sum_eq_single s₂ (fun s _ hs => if_neg hs) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, mul_one]
        simp_rw [hΦe₂] at hgt
        have hsum_x : ∑ s₁, x s₁ * (π s₁ s₂ - V) = Sx * (payoffRow π τ s₂ - V) := by
          simp only [payoffRow, τ, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun s₁ _ => ?_
          field_simp [hSx_pos.ne']
        rw [hsum_x] at hgt
        rw [map_neg, map_smul, smul_eq_mul] at hfc
        have h1 : -(ε * x s₁₀) < Sx * (payoffRow π τ s₂ - V) := by dsimp only [x]; linarith
        have h2 : -(ε * τ s₁₀) < payoffRow π τ s₂ - V := by
          have : -(ε * (x s₁₀ / Sx)) * Sx < (payoffRow π τ s₂ - V) * Sx := by
            have h3 : -(ε * (x s₁₀ / Sx)) * Sx = -(ε * x s₁₀) := by field_simp [hSx_pos.ne']
            rw [h3]; linarith
          exact lt_of_mul_lt_mul_right this hSx_pos.le
        have hpay_d : payoffRow π d s₂ = (payoffRow π τ s₂ - V) / α := by
          rw [← hs₂]
          simp only [payoffRow, d, sub_div, div_mul_eq_mul_div, ← Finset.sum_div, sub_mul, Finset.sum_sub_distrib]
        rw [hpay_d]
        have hτ0_le : τ s₁₀ ≤ α := by
          have h1' : |τ s₁₀ - σ₁ s₁₀| ≤ α :=
            Finset.single_le_sum (f := fun s => |τ s - σ₁ s|) (fun s _ => abs_nonneg _) (Finset.mem_univ s₁₀)
          rw [hs₁₀, sub_zero, abs_of_nonneg (hτ_mix.1 s₁₀)] at h1'
          exact h1'
        have h3 : -ε ≤ -(ε * τ s₁₀) / α := by
          rw [le_div_iff₀ hα_pos]; nlinarith
        have h4 : -(ε * τ s₁₀) / α < (payoffRow π τ s₂ - V) / α :=
          div_lt_div_of_pos_right h2 hα_pos
        linarith
    choose d hd_sph hd_sum hd_nn hd_pay using hseq
    obtain ⟨dLim, hdLim_mem, φ, hφ_mono, hφ_tend⟩ := hSph_comp.tendsto_subseq hd_sph
    have hdLim_sum : ∑ s₁, dLim s₁ = 0 := by
      have ht : Filter.Tendsto (fun k => ∑ s₁, d (φ k) s₁) Filter.atTop (nhds (∑ s₁, dLim s₁)) :=
        tendsto_finset_sum _ fun s₁ _ => (continuous_apply s₁).continuousAt.tendsto.comp hφ_tend
      have ht0 : Filter.Tendsto (fun k => ∑ s₁, d (φ k) s₁) Filter.atTop (nhds 0) := by
        simp_rw [hd_sum]; exact tendsto_const_nhds
      exact tendsto_nhds_unique ht ht0
    have hdLim_nn : ∀ s₁, σ₁ s₁ = 0 → 0 ≤ dLim s₁ := by
      intro s₁ hs₁
      exact ge_of_tendsto ((continuous_apply s₁).continuousAt.tendsto.comp hφ_tend)
        (Filter.Eventually.of_forall fun k => hd_nn (φ k) s₁ hs₁)
    have hdLim_pay : ∀ s₂, payoffRow π σ₁ s₂ = V → 0 ≤ payoffRow π dLim s₂ := by
      intro s₂ hs₂
      have ht : Filter.Tendsto (fun k => payoffRow π (d (φ k)) s₂) Filter.atTop (nhds (payoffRow π dLim s₂)) :=
        tendsto_finset_sum _ fun s₁ _ => ((continuous_apply s₁).continuousAt.tendsto.comp hφ_tend).mul tendsto_const_nhds
      have hε0 : Filter.Tendsto (fun k => -((1 : ℝ) / ((φ k : ℝ) + 1))) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h2 := h1.comp hφ_mono.tendsto_atTop
        simpa using h2.neg
      exact le_of_tendsto_of_tendsto hε0 ht (Filter.Eventually.of_forall fun k => hd_pay (φ k) s₂ hs₂)
    have hdLim_zero := hno_dir dLim hdLim_sum hdLim_nn hdLim_pay
    simp only [Sph, Set.mem_setOf_eq, hdLim_zero, Pi.zero_apply, abs_zero, Finset.sum_const_zero] at hdLim_mem
    norm_num at hdLim_mem
  -- Step 4: Lemma B: for each s₂₀ with payoffRow π σ₁ s₂₀ = V, ∃ σ₂ ∈ P₂ with σ₂ s₂₀ > 0
  have hLemB : ∀ s₂₀ : S₂, payoffRow π σ₁ s₂₀ = V → ∃ σ₂, IsMaximin₂ π V σ₂ ∧ 0 < σ₂ s₂₀ := by
    intro s₂₀ hs₂₀
    by_contra hno
    push Not at hno
    let ΦB : (S₂ → ℝ) →ₗ[ℝ] (S₁ → ℝ) × ℝ :=
      { toFun := fun σ₂ => (fun s₁ => payoffCol π s₁ σ₂ - V * ∑ s₂, σ₂ s₂, -σ₂ s₂₀)
        map_add' := fun x y => by
          ext s₁
          · simp only [Prod.fst_add, Pi.add_apply, payoffCol, add_mul, Finset.sum_add_distrib]; ring
          · simp only [Prod.snd_add, Pi.add_apply]; ring
        map_smul' := fun r x => by
          ext s₁
          · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, payoffCol]
            have h1 : ∑ s₂, r * x s₂ * π s₁ s₂ = r * ∑ s₂, x s₂ * π s₁ s₂ := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s₂ _ => by ring
            have h2 : ∑ s₂, r * x s₂ = r * ∑ s₂, x s₂ := by rw [← Finset.mul_sum]
            rw [h1, h2]; ring
          · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    let RB : Set ((S₁ → ℝ) × ℝ) := {p | (∀ s₁, 0 ≤ p.1 s₁) ∧ 0 ≤ p.2}
    let QB : Set ((S₁ → ℝ) × ℝ) := {w | ∃ k ∈ ΦB '' Δ₂, ∃ r ∈ RB, k + r = w}
    have hQB_cl : IsClosed QB := by
      have hK : IsCompact (ΦB '' Δ₂) := hΔ₂_comp.image ΦB.continuous_of_finiteDimensional
      have hR : IsClosed RB := by
        have h1 : IsClosed {p : (S₁ → ℝ) × ℝ | ∀ s₁, 0 ≤ p.1 s₁} := by
          simpa [Set.setOf_forall] using isClosed_iInter fun s₁ =>
            isClosed_le continuous_const (by fun_prop : Continuous fun p : (S₁ → ℝ) × ℝ => p.1 s₁)
        have h2 : IsClosed {p : (S₁ → ℝ) × ℝ | 0 ≤ p.2} := isClosed_le continuous_const continuous_snd
        exact h1.inter h2
      rw [← isSeqClosed_iff_isClosed]
      intro u w hu hlim
      choose k hk r hr hkr using hu
      obtain ⟨k₀, hk₀, φ, hφ_mono, hφ⟩ := hK.tendsto_subseq hk
      have hrlim : Filter.Tendsto (fun n => r (φ n)) Filter.atTop (nhds (w - k₀)) := by
        have h1' : ∀ n, r (φ n) = u (φ n) - k (φ n) := fun n => eq_sub_of_add_eq' (hkr (φ n))
        simp_rw [h1']
        exact (hlim.comp hφ_mono.tendsto_atTop).sub hφ
      exact ⟨k₀, hk₀, w - k₀, hR.isSeqClosed (fun n => hr (φ n)) hrlim, by abel⟩
    have hQB_conv : Convex ℝ QB := by
      have hK : Convex ℝ (ΦB '' Δ₂) := hΔ₂_conv.linear_image ΦB
      rintro _ ⟨k₁, hk₁, r₁, hr₁, rfl⟩ _ ⟨k₂, hk₂, r₂, hr₂, rfl⟩ a b ha hb hab
      refine ⟨a • k₁ + b • k₂, hK hk₁ hk₂ ha hb hab, a • r₁ + b • r₂,
        ⟨fun s₁ => add_nonneg (mul_nonneg ha (hr₁.1 s₁)) (mul_nonneg hb (hr₂.1 s₁)),
         add_nonneg (mul_nonneg ha hr₁.2) (mul_nonneg hb hr₂.2)⟩, ?_⟩
      ext s₁
      · simp [smul_add]; ring
      · simp [smul_add]; ring
    have h0_QB : ((0 : S₁ → ℝ), (0 : ℝ)) ∈ QB := by
      rcases hP₂_ne with ⟨σ₂₀, hσ₂₀⟩
      refine ⟨ΦB σ₂₀, ⟨σ₂₀, hσ₂₀.1, rfl⟩, -ΦB σ₂₀, ⟨fun s₁ => ?_, ?_⟩, by rw [add_neg_cancel]; rfl⟩
      · simp only [Prod.fst_neg, Pi.neg_apply, ΦB, LinearMap.coe_mk, AddHom.coe_mk, hσ₂₀.1.2, mul_one]
        linarith [hσ₂₀.2 s₁]
      · simp only [Prod.snd_neg, ΦB, LinearMap.coe_mk, AddHom.coe_mk, neg_neg]
        exact hσ₂₀.1.1 s₂₀
    let M : ℝ := ∑ s₁, |π s₁ s₂₀| + 1
    have hM_pos : 0 < M := by
      have : 0 ≤ ∑ s₁, |π s₁ s₂₀| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    have hseq : ∀ n : ℕ, ∃ d : S₁ → ℝ, d ∈ Sph ∧ ∑ s₁, d s₁ = 0 ∧
        (∀ s₁, σ₁ s₁ = 0 → 0 ≤ d s₁) ∧
        ∀ s₂, payoffRow π σ₁ s₂ = V → -(2 * M / ((n : ℝ) + 2)) ≤ payoffRow π d s₂ := by
      intro n
      set ε : ℝ := 1 / ((n : ℝ) + 2)
      have hε_pos : 0 < ε := by positivity
      have hε_le : ε ≤ 1 / 2 := by
        dsimp only [ε]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hnotmem : ((0 : S₁ → ℝ), -ε) ∉ QB := by
        rintro ⟨_, ⟨σ₂, hσ₂, rfl⟩, r, hr, heq⟩
        have h1 := congr_arg Prod.fst heq
        have h2 := congr_arg Prod.snd heq
        have hmax : IsMaximin₂ π V σ₂ := by
          refine ⟨hσ₂, fun s₁ => ?_⟩
          have hs := congr_fun h1 s₁
          simp only [Prod.fst_add, Pi.add_apply, Pi.zero_apply, ΦB, LinearMap.coe_mk, AddHom.coe_mk,
            hσ₂.2, mul_one] at hs
          linarith [hr.1 s₁]
        simp only [Prod.snd_add] at h2; dsimp only [ΦB, LinearMap.coe_mk, AddHom.coe_mk] at h2
        have hle0 := hno σ₂ hmax
        linarith [hr.2]
      obtain ⟨f, c, hfc, hQgt⟩ :=
        geometric_hahn_banach_point_closed hQB_conv hQB_cl hnotmem
      have hc_neg : c < 0 := by
        have := hQgt (0, 0) h0_QB; change c < f 0 at this; simp only [map_zero] at this; exact this
      let x : S₁ → ℝ := fun s₁ => f (Pi.single s₁ 1, 0)
      let lam : ℝ := f (0, 1)
      have hx_nn : ∀ s₁, 0 ≤ x s₁ := by
        intro s₁
        by_contra hlt; push Not at hlt
        let t : ℝ := (|c| + 1) / (-x s₁)
        have ht_pos : 0 < t := div_pos (by positivity) (by linarith)
        have hmem : t • (Pi.single s₁ (1 : ℝ), (0 : ℝ)) ∈ QB := by
          rcases hP₂_ne with ⟨σ₂₀, hσ₂₀⟩
          refine ⟨ΦB σ₂₀, ⟨σ₂₀, hσ₂₀.1, rfl⟩, -ΦB σ₂₀ + t • (Pi.single s₁ 1, 0), ⟨fun s => ?_, ?_⟩, by abel⟩
          · simp only [Prod.fst_add, Prod.fst_neg, Prod.smul_fst, Pi.add_apply, Pi.neg_apply,
              Pi.smul_apply, smul_eq_mul, Pi.single_apply, ΦB, LinearMap.coe_mk, AddHom.coe_mk,
              hσ₂₀.1.2, mul_one]
            have h1 : 0 ≤ -(payoffCol π s σ₂₀ - V) := by linarith [hσ₂₀.2 s]
            split_ifs <;> linarith
          · simp only [Prod.snd_add, Prod.snd_neg, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero,
              ΦB, LinearMap.coe_mk, AddHom.coe_mk, neg_neg]
            exact hσ₂₀.1.1 s₂₀
        have hgt := hQgt _ hmem
        rw [map_smul, smul_eq_mul] at hgt
        have hne : f (Pi.single s₁ 1, 0) ≠ 0 := by dsimp only [x] at hlt; linarith
        have hval : t * x s₁ = -(|c| + 1) := by dsimp only [t, x]; field_simp [hne]
        have : -(|c| + 1) ≤ c := by linarith [neg_abs_le c]
        linarith
      have hlam_pos : 0 < lam := by
        have h1 : f (0, -ε) = (-ε) * lam := by
          have : ((0 : S₁ → ℝ), -ε) = (-ε) • ((0 : S₁ → ℝ), (1 : ℝ)) := by ext <;> simp
          rw [this, map_smul, smul_eq_mul]
        rw [h1] at hfc; nlinarith
      have hf_eq : ∀ (v : S₁ → ℝ) (y : ℝ), f (v, y) = ∑ s₁, x s₁ * v s₁ + lam * y := by
        intro v y
        have hvy : (v, y) = ∑ s₁, v s₁ • (Pi.single s₁ (1 : ℝ), (0 : ℝ)) + y • ((0 : S₁ → ℝ), (1 : ℝ)) := by
          ext s₁'
          · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.add_apply,
              Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, Pi.zero_apply, add_zero]
            rw [Finset.sum_eq_single s₁']
            · simp
            · intro s₁ _ hs₁; simp [hs₁.symm]
            · simp
          · simp [Prod.snd_add, Prod.snd_sum, Prod.smul_snd]
        conv_lhs => rw [hvy]
        rw [map_add, map_sum, map_smul, smul_eq_mul]
        congr 1
        · exact Finset.sum_congr rfl fun s₁ _ => by rw [map_smul, smul_eq_mul]; ring
        · ring
      -- Evaluate on pureLottery s₂ for every s₂
      have heval : ∀ s₂ : S₂,
          -(ε * lam) < ∑ s₁, x s₁ * (π s₁ s₂ - V) - lam * (if s₂ = s₂₀ then 1 else 0) := by
        intro s₂
        let e₂ : S₂ → ℝ := fun s => if s = s₂ then 1 else 0
        have he₂_mem : ΦB e₂ ∈ QB := by
          refine ⟨ΦB e₂, ⟨e₂, ⟨fun s => by simp only [e₂]; split_ifs <;> norm_num,
            by simp only [e₂]; rw [Finset.sum_eq_single s₂ (fun s _ hs => if_neg hs) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]⟩, rfl⟩,
            (0, 0), ⟨fun _ => le_refl 0, le_refl 0⟩, by simp⟩
        have hgt := hQgt _ he₂_mem
        have hΦe₂ : ΦB e₂ = (fun s₁ => π s₁ s₂ - V, -(if s₂₀ = s₂ then 1 else 0)) := by
          ext s₁
          · simp only [ΦB, LinearMap.coe_mk, AddHom.coe_mk, payoffCol, e₂, ite_mul, one_mul, zero_mul]
            rw [Finset.sum_eq_single s₂ (fun s _ hs => if_neg hs) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl,
                Finset.sum_eq_single s₂ (fun s _ hs => if_neg hs) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, mul_one]
          · simp only [ΦB, LinearMap.coe_mk, AddHom.coe_mk, e₂]
        rw [hΦe₂, hf_eq] at hgt
        have h1 : f (0, -ε) = -(ε * lam) := by
          have : ((0 : S₁ → ℝ), -ε) = (-ε) • ((0 : S₁ → ℝ), (1 : ℝ)) := by ext <;> simp
          rw [this, map_smul, smul_eq_mul]; ring
        rw [h1] at hfc
        have hite : (if s₂₀ = s₂ then (1 : ℝ) else 0) = if s₂ = s₂₀ then 1 else 0 := by
          by_cases h : s₂ = s₂₀
          · subst h; simp
          · simp [h, Ne.symm h]
        rw [hite] at hgt
        linarith
      let Sx : ℝ := ∑ s₁, x s₁
      have hSx_pos : 0 < Sx := by
        by_contra hle
        have hSx0 : Sx = 0 := le_antisymm (not_lt.1 hle) (Finset.sum_nonneg fun s₁ _ => hx_nn s₁)
        have hx0 : ∀ s₁, x s₁ = 0 := fun s₁ =>
          (Finset.sum_eq_zero_iff_of_nonneg fun s _ => hx_nn s).1 hSx0 s₁ (Finset.mem_univ s₁)
        have h0 := heval s₂₀
        simp only [hx0, zero_mul, Finset.sum_const_zero, ↓reduceIte, mul_one, zero_sub] at h0
        nlinarith
      let τ : S₁ → ℝ := fun s₁ => x s₁ / Sx
      have hτ_mix : IsMixed τ :=
        ⟨fun s₁ => div_nonneg (hx_nn s₁) hSx_pos.le, by dsimp only [τ]; rw [← Finset.sum_div]; exact div_self hSx_pos.ne'⟩
      let β : ℝ := lam / Sx
      have hβ_pos : 0 < β := div_pos hlam_pos hSx_pos
      have heval_τ : ∀ s₂ : S₂, -(ε * β) < payoffRow π τ s₂ - V - β * (if s₂ = s₂₀ then 1 else 0) := by
        intro s₂
        have h1 := heval s₂
        have hsum_x : ∑ s₁, x s₁ * (π s₁ s₂ - V) = Sx * (payoffRow π τ s₂ - V) := by
          simp only [payoffRow, τ, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun s₁ _ => by field_simp [hSx_pos.ne']
        rw [hsum_x] at h1
        have h2 : (-(ε * β)) * Sx < (payoffRow π τ s₂ - V - β * (if s₂ = s₂₀ then 1 else 0)) * Sx := by
          have hl : (-(ε * β)) * Sx = -(ε * lam) := by dsimp only [β]; field_simp [hSx_pos.ne']
          have hr : (payoffRow π τ s₂ - V - β * (if s₂ = s₂₀ then 1 else 0)) * Sx =
              Sx * (payoffRow π τ s₂ - V) - lam * (if s₂ = s₂₀ then 1 else 0) := by
            dsimp only [β]; field_simp [hSx_pos.ne']
          rw [hl, hr]; exact h1
        exact lt_of_mul_lt_mul_right h2 hSx_pos.le
      have hτ_s₂₀ : β * (1 - ε) < payoffRow π τ s₂₀ - V := by
        have := heval_τ s₂₀; simp only [↓reduceIte, mul_one] at this; linarith
      have hτ_ne : τ ≠ σ₁ := by
        intro heq; rw [heq, hs₂₀, sub_self] at hτ_s₂₀; nlinarith
      let α : ℝ := ∑ s₁, |τ s₁ - σ₁ s₁|
      have hα_pos : 0 < α := by
        have hex : ∃ s₁, τ s₁ ≠ σ₁ s₁ := by
          by_contra hall; push Not at hall; exact hτ_ne (funext hall)
        rcases hex with ⟨s₁, hs₁⟩
        exact lt_of_lt_of_le (abs_pos.2 (sub_ne_zero.2 hs₁))
          (Finset.single_le_sum (f := fun s => |τ s - σ₁ s|) (fun s _ => abs_nonneg _) (Finset.mem_univ s₁))
      let d : S₁ → ℝ := fun s₁ => (τ s₁ - σ₁ s₁) / α
      have hβ_bd : β ≤ 2 * M * α := by
        have hpay_bd : payoffRow π τ s₂₀ - V ≤ M * α := by
          rw [← hs₂₀]
          have hrew : payoffRow π τ s₂₀ - payoffRow π σ₁ s₂₀ = ∑ s₁, (τ s₁ - σ₁ s₁) * π s₁ s₂₀ := by
            simp only [payoffRow, ← Finset.sum_sub_distrib, sub_mul]
          rw [hrew]
          calc ∑ s₁, (τ s₁ - σ₁ s₁) * π s₁ s₂₀
              ≤ ∑ s₁, |(τ s₁ - σ₁ s₁) * π s₁ s₂₀| := Finset.sum_le_sum fun _ _ => le_abs_self _
            _ = ∑ s₁, |τ s₁ - σ₁ s₁| * |π s₁ s₂₀| := Finset.sum_congr rfl fun _ _ => abs_mul _ _
            _ ≤ ∑ s₁, |τ s₁ - σ₁ s₁| * M :=
                Finset.sum_le_sum fun s₁ _ => mul_le_mul_of_nonneg_left (by
                  have := Finset.single_le_sum (fun x _ => abs_nonneg (π x s₂₀)) (Finset.mem_univ s₁); linarith) (abs_nonneg _)
            _ = M * α := by rw [← Finset.sum_mul]; ring
        nlinarith
      refine ⟨d, ?_, ?_, ?_, ?_⟩
      · simp only [Sph, Set.mem_setOf_eq]; dsimp only [d]
        have : ∀ s₁, |(τ s₁ - σ₁ s₁) / α| = |τ s₁ - σ₁ s₁| / α := fun s₁ => by
          rw [abs_div, abs_of_pos hα_pos]
        simp_rw [this]; rw [← Finset.sum_div]; exact div_self hα_pos.ne'
      · simp only [d, ← Finset.sum_div, Finset.sum_sub_distrib, hτ_mix.2, hσ₁.1.2, sub_self, zero_div]
      · intro s₁ hs₁; simp only [d, hs₁, sub_zero]; exact div_nonneg (hτ_mix.1 s₁) hα_pos.le
      · intro s₂ hs₂
        have hpay_d : payoffRow π d s₂ = (payoffRow π τ s₂ - V) / α := by
          rw [← hs₂]
          simp only [payoffRow, d, sub_div, div_mul_eq_mul_div, ← Finset.sum_div, sub_mul, Finset.sum_sub_distrib]
        rw [hpay_d, le_div_iff₀ hα_pos]
        have h1 := heval_τ s₂
        have h2 : 0 ≤ β * (if s₂ = s₂₀ then 1 else 0) :=
          mul_nonneg hβ_pos.le (by split_ifs <;> norm_num)
        have h3 : -(2 * M / ((n : ℝ) + 2)) * α = -(ε * (2 * M * α)) := by dsimp only [ε]; ring
        rw [h3]; nlinarith
    choose d hd_sph hd_sum hd_nn hd_pay using hseq
    obtain ⟨dLim, hdLim_mem, φ, hφ_mono, hφ_tend⟩ := hSph_comp.tendsto_subseq hd_sph
    have hdLim_sum : ∑ s₁, dLim s₁ = 0 := by
      have ht : Filter.Tendsto (fun k => ∑ s₁, d (φ k) s₁) Filter.atTop (nhds (∑ s₁, dLim s₁)) :=
        tendsto_finset_sum _ fun s₁ _ => (continuous_apply s₁).continuousAt.tendsto.comp hφ_tend
      have ht0 : Filter.Tendsto (fun k => ∑ s₁, d (φ k) s₁) Filter.atTop (nhds 0) := by
        simp_rw [hd_sum]; exact tendsto_const_nhds
      exact tendsto_nhds_unique ht ht0
    have hdLim_nn : ∀ s₁, σ₁ s₁ = 0 → 0 ≤ dLim s₁ := by
      intro s₁ hs₁
      exact ge_of_tendsto ((continuous_apply s₁).continuousAt.tendsto.comp hφ_tend)
        (Filter.Eventually.of_forall fun k => hd_nn (φ k) s₁ hs₁)
    have hdLim_pay : ∀ s₂, payoffRow π σ₁ s₂ = V → 0 ≤ payoffRow π dLim s₂ := by
      intro s₂ hs₂
      have ht : Filter.Tendsto (fun k => payoffRow π (d (φ k)) s₂) Filter.atTop (nhds (payoffRow π dLim s₂)) :=
        tendsto_finset_sum _ fun s₁ _ => ((continuous_apply s₁).continuousAt.tendsto.comp hφ_tend).mul tendsto_const_nhds
      have hε0 : Filter.Tendsto (fun k => -(2 * M / ((φ k : ℝ) + 2))) Filter.atTop (nhds 0) := by
        have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
        have h2 := ((h1.comp hφ_mono.tendsto_atTop).const_mul (2 * M)).neg
        have h3 : (fun k => -(2 * M / ((φ k : ℝ) + 2))) = (fun k => -(2 * M * ((1 : ℝ) / (((φ k + 1 : ℕ) : ℝ) + 1)))) := by
          funext k; push_cast; ring
        rw [h3]
        simpa using h2
      exact le_of_tendsto_of_tendsto hε0 ht (Filter.Eventually.of_forall fun k => hd_pay (φ k) s₂ hs₂)
    have hdLim_zero := hno_dir dLim hdLim_sum hdLim_nn hdLim_pay
    simp only [Sph, Set.mem_setOf_eq, hdLim_zero, Pi.zero_apply, abs_zero, Finset.sum_const_zero] at hdLim_mem
    norm_num at hdLim_mem
  -- Step 5: Average the witnesses over I = {s₁ // σ₁ s₁ = 0} ⊕ {s₂ // payoffRow π σ₁ s₂ = V}
  let I := {s₁ : S₁ // σ₁ s₁ = 0} ⊕ {s₂ : S₂ // payoffRow π σ₁ s₂ = V}
  have hI_ne : Nonempty I := by
    rcases hP₂_ne with ⟨σ₂₀, hσ₂₀⟩
    have hex : ∃ s₂, σ₂₀ s₂ ≠ 0 := by
      by_contra hall; push Not at hall
      have := hσ₂₀.1.2
      simp [hall] at this
    rcases hex with ⟨s₂, hs₂⟩
    exact ⟨Sum.inr ⟨s₂, (hcomp_slack σ₂₀ hσ₂₀).1 s₂ hs₂⟩⟩
  have hwit : ∀ i : I, ∃ σ₂ : S₂ → ℝ, IsMaximin₂ π V σ₂ ∧
      match i with
      | Sum.inl s₁ => payoffCol π s₁.1 σ₂ < V
      | Sum.inr s₂ => 0 < σ₂ s₂.1 := by
    rintro (⟨s₁, hs₁⟩ | ⟨s₂, hs₂⟩)
    · exact hLemA s₁ hs₁
    · exact hLemB s₂ hs₂
  choose w hw_max hw_strict using hwit
  let N : ℝ := (Fintype.card I : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  let σ₂ : S₂ → ℝ := fun s₂ => (∑ i : I, w i s₂) / N
  have hσ₂_max : IsMaximin₂ π V σ₂ := by
    refine ⟨⟨fun s₂ => div_nonneg (Finset.sum_nonneg fun i _ => (hw_max i).1.1 s₂) hN_pos.le, ?_⟩, fun s₁ => ?_⟩
    · simp only [σ₂, ← Finset.sum_div]
      rw [Finset.sum_comm]
      have : ∑ i : I, ∑ s₂ : S₂, w i s₂ = N := by
        simp_rw [fun i => (hw_max i).1.2]
        simp [N]
      rw [this, div_self hN_pos.ne']
    · have hrew : payoffCol π s₁ σ₂ = (∑ i : I, payoffCol π s₁ (w i)) / N := by
        simp only [payoffCol, σ₂, div_mul_eq_mul_div, ← Finset.sum_div]
        congr 1
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [hrew, div_le_iff₀ hN_pos]
      calc ∑ i : I, payoffCol π s₁ (w i)
          ≤ ∑ _i : I, V := Finset.sum_le_sum fun i _ => (hw_max i).2 s₁
        _ = V * N := by simp [N, mul_comm]
  refine ⟨σ₂, hσ₂_max, ?_, ?_⟩
  · ext s₂
    simp only [Set.mem_setOf_eq]
    constructor
    · exact (hcomp_slack σ₂ hσ₂_max).1 s₂
    · intro hs₂
      have hpos : 0 < σ₂ s₂ := by
        apply div_pos _ hN_pos
        exact lt_of_lt_of_le (hw_strict (Sum.inr ⟨s₂, hs₂⟩))
          (Finset.single_le_sum (f := fun i : I => w i s₂) (fun i _ => (hw_max i).1.1 s₂) (Finset.mem_univ (Sum.inr ⟨s₂, hs₂⟩ : I)))
      exact hpos.ne'
  · intro s₁ hs₁
    have hrew : payoffCol π s₁ σ₂ = (∑ i : I, payoffCol π s₁ (w i)) / N := by
      simp only [payoffCol, σ₂, div_mul_eq_mul_div, ← Finset.sum_div]
      congr 1
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hrew, div_lt_iff₀ hN_pos]
    have hlt : ∑ i : I, payoffCol π s₁ (w i) < ∑ _i : I, V := by
      refine Finset.sum_lt_sum (fun i _ => (hw_max i).2 s₁) ⟨Sum.inl (⟨s₁, hs₁⟩ : {x : S₁ // σ₁ x = 0}), Finset.mem_univ _, hw_strict (Sum.inl ⟨s₁, hs₁⟩)⟩
    simpa [N, mul_comm] using hlt

end DelegUnique

