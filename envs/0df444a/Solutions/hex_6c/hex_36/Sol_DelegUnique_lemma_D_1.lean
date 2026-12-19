-- Prove2me | solution 1 for DelegUnique.lemma_D_1
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-18T15:16:48.238776+00:00
-- url     : https://prove2.me/submissions/a84f912f-cbbc-4262-bd8a-a1f8a10533aa

import Mathlib
import Definitions.hex_39.hex_1b.Def_DelegUnique_CCE
import Definitions.hex_b6.hex_34.Def_DelegUnique_IsEnforcementGame
import Definitions.hex_35.hex_bf.Def_DelegUnique_IsStrictFractionalGUE
namespace DelegUnique

/-- **Lemma D.1** (arXiv:2602.21470v1, p. 42; proof pp. 42–43). A finite game `G` is affinely
equivalent to an enforcement game if and only if it admits a strict fractional GUE. -/
theorem _root_.solution {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (u : ι → (∀ i, A i) → ℝ) :
    (∃ (v : ι → (∀ i, A i) → ℝ) (aStar : ∀ i, A i), IsEnforcementGame v aStar ∧ AffEquiv u v) ↔
      ∃ aStar : ∀ i, A i, IsStrictFractionalGUE u aStar := by
  constructor
  · rintro ⟨v, aStar, ⟨h0, hge, hlt⟩, ⟨γ, β, hγ, hv⟩⟩
    have hβ : ∀ i, β i = - u i aStar := by
      intro i
      have h1 := hv i aStar
      rw [h0 i] at h1
      have hgi := hγ i
      nlinarith
    have hv' : ∀ i a, v i a = γ i * (u i a - u i aStar) := by
      intro i a; rw [hv i a, hβ i]; ring
    have hexp_v : ∀ (μ : (∀ i, A i) → ℝ), IsDist μ → ∀ i,
        expU v μ i = γ i * (expU u μ i - u i aStar) := by
      intro μ hμ i
      simp only [expU, hv']
      calc ∑ a, μ a * (γ i * (u i a - u i aStar))
          = ∑ a, (γ i * (μ a * u i a) - γ i * u i aStar * μ a) :=
            Finset.sum_congr rfl fun a _ => by ring
        _ = γ i * ∑ a, μ a * u i a - γ i * u i aStar * ∑ a, μ a := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = γ i * (∑ a, μ a * u i a - u i aStar) := by rw [hμ.2]; ring
    have hsum_nonpos : ∀ (μ : (∀ i, A i) → ℝ), IsDist μ → ∑ i, expU v μ i ≤ 0 := by
      intro μ hμ
      have hrew : ∑ i, expU v μ i = ∑ a, μ a * ∑ i, v i a := by
        simp only [expU]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
      rw [hrew]
      refine Finset.sum_nonpos fun a _ => ?_
      by_cases ha : a = aStar
      · subst ha; simp [h0]
      · exact mul_nonpos_of_nonneg_of_nonpos (hμ.1 a) (hlt a ha).le
    refine ⟨aStar, ?_, ?_, ?_⟩
    · rintro ⟨μ, hμ, hle, i₀, hlt_i0⟩
      have hsum_pos : 0 < ∑ i, expU v μ i := by
        have := Finset.sum_lt_sum (s := Finset.univ) (f := fun _ => (0 : ℝ)) (g := fun i => expU v μ i)
          (fun i _ => by rw [hexp_v μ hμ i]; exact mul_nonneg (hγ i).le (sub_nonneg.2 (hle i)))
          ⟨i₀, Finset.mem_univ i₀, by rw [hexp_v μ hμ i₀]; exact mul_pos (hγ i₀) (sub_pos.2 hlt_i0)⟩
        simpa using this
      linarith [hsum_nonpos μ hμ]
    · intro μ hμ heq
      have hsum0 : ∑ a, μ a * ∑ i, v i a = 0 := by
        have hrew : ∑ i, expU v μ i = ∑ a, μ a * ∑ i, v i a := by
          simp only [expU]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
        rw [← hrew]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hexp_v μ hμ i, heq i, sub_self, mul_zero]
      have hterm : ∀ a, μ a * ∑ i, v i a ≤ 0 := fun a => by
        by_cases ha : a = aStar
        · subst ha; simp [h0]
        · exact mul_nonpos_of_nonneg_of_nonpos (hμ.1 a) (hlt a ha).le
      have hzero : ∀ a, a ≠ aStar → μ a = 0 := by
        intro a ha
        by_contra hne
        have hpos : 0 < μ a := lt_of_le_of_ne (hμ.1 a) (Ne.symm hne)
        have hsum_lt : ∑ b, μ b * ∑ i, v i b < 0 := by
          have := Finset.sum_lt_sum (s := Finset.univ) (f := fun b => μ b * ∑ i, v i b)
            (g := fun _ => (0 : ℝ)) (fun b _ => hterm b)
            ⟨a, Finset.mem_univ a, mul_neg_of_pos_of_neg hpos (hlt a ha)⟩
          simpa using this
        linarith
      funext a
      simp only [pureDist]
      split_ifs with ha
      · have h1 := hμ.2
        rw [Finset.sum_eq_single aStar (fun b _ hb => hzero b hb) (by simp)] at h1
        rw [ha]; exact h1
      · exact hzero a ha
    · intro i a
      have h1 := hge i a
      rw [hv'] at h1
      have hgi := hγ i
      nlinarith
  · rintro ⟨aStar, hpareto, huniq, hsec⟩
    -- Simplex Δ₀ of distributions with μ aStar = 0
    let Δ₀ : Set ((∀ i, A i) → ℝ) := {μ | (∀ a, 0 ≤ μ a) ∧ ∑ a, μ a = 1 ∧ μ aStar = 0}
    have hΔ₀_closed : IsClosed Δ₀ := by
      have h1 : IsClosed {μ : (∀ i, A i) → ℝ | ∀ a, 0 ≤ μ a} := by
        simpa [Set.setOf_forall] using isClosed_iInter fun a =>
          isClosed_le continuous_const (continuous_apply a)
      have h2 : IsClosed {μ : (∀ i, A i) → ℝ | ∑ a, μ a = 1} :=
        isClosed_eq (continuous_finset_sum _ fun a _ => continuous_apply a) continuous_const
      have h3 : IsClosed {μ : (∀ i, A i) → ℝ | μ aStar = 0} :=
        isClosed_eq (continuous_apply aStar) continuous_const
      exact h1.inter (h2.inter h3)
    have hΔ₀_sub : Δ₀ ⊆ Set.Icc (fun _ => (0 : ℝ)) (fun _ => (1 : ℝ)) := by
      rintro μ ⟨hnn, hsum, _⟩
      refine ⟨hnn, fun a => ?_⟩
      have hle : μ a ≤ ∑ b, μ b :=
        Finset.single_le_sum (fun b _ => hnn b) (Finset.mem_univ a)
      linarith
    have hΔ₀_compact : IsCompact Δ₀ := isCompact_Icc.of_isClosed_subset hΔ₀_closed hΔ₀_sub
    have hΔ₀_convex : Convex ℝ Δ₀ := by
      rintro μ₁ ⟨hnn1, hsum1, h01⟩ μ₂ ⟨hnn2, hsum2, h02⟩ t₁ t₂ ht₁ ht₂ ht12
      refine ⟨fun a => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; exact add_nonneg (mul_nonneg ht₁ (hnn1 a)) (mul_nonneg ht₂ (hnn2 a)), ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
          hsum1, hsum2, mul_one]; exact ht12
      · simp [h01, h02]
    let L : ((∀ i, A i) → ℝ) →ₗ[ℝ] (ι → ℝ) :=
      { toFun := fun μ i => ∑ a, μ a * (u i a - u i aStar)
        map_add' := fun μ₁ μ₂ => by
          ext i; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c μ => by
          ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
    have hL_cont : Continuous L :=
      continuous_pi fun i => continuous_finset_sum _ fun a _ =>
        (continuous_apply a).mul continuous_const
    let K : Set (ι → ℝ) := L '' Δ₀
    have hK_compact : IsCompact K := hΔ₀_compact.image hL_cont
    have hK_convex : Convex ℝ K := hΔ₀_convex.linear_image L
    let C : Set (ι → ℝ) := {x | ∀ i, 0 ≤ x i}
    have hC_closed : IsClosed C := by
      simpa [C, Set.setOf_forall] using isClosed_iInter fun i =>
        isClosed_le continuous_const (continuous_apply i)
    have hC_convex : Convex ℝ C := by
      rintro x hx y hy t₁ t₂ ht₁ ht₂ _ i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ht₁ (hx i)) (mul_nonneg ht₂ (hy i))
    have hdisj : Disjoint K C := by
      rw [Set.disjoint_left]
      rintro x ⟨μ, ⟨hnn, hsum, h0⟩, rfl⟩ hxC
      have hμ : IsDist μ := ⟨hnn, hsum⟩
      have hL_eq : ∀ i, L μ i = expU u μ i - u i aStar := by
        intro i
        simp only [L, LinearMap.coe_mk, AddHom.coe_mk, expU]
        calc ∑ a, μ a * (u i a - u i aStar)
            = ∑ a, μ a * u i a - u i aStar * ∑ a, μ a := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun a _ => by ring
          _ = ∑ a, μ a * u i a - u i aStar := by rw [hsum, mul_one]
      have hge_all : ∀ i, u i aStar ≤ expU u μ i := fun i => by
        have := hxC i; rw [hL_eq i] at this; linarith
      by_cases hex : ∃ i, u i aStar < expU u μ i
      · exact hpareto ⟨μ, hμ, hge_all, hex⟩
      · push Not at hex
        have heq_all : ∀ i, expU u μ i = u i aStar := fun i => le_antisymm (hex i) (hge_all i)
        have hμ_eq : μ = pureDist aStar := huniq μ hμ heq_all
        have h1 : μ aStar = 1 := by rw [hμ_eq]; simp [pureDist]
        linarith
    rcases geometric_hahn_banach_compact_closed hK_convex hK_compact hC_convex hC_closed hdisj with
      ⟨f, s, t, hs, hst, ht⟩
    let γ₀ : ι → ℝ := fun i => f (Pi.single i 1)
    have hf_eq : ∀ x : ι → ℝ, f x = ∑ i, γ₀ i * x i := by
      intro x
      have hx : x = ∑ i, x i • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]; ring
    have hs_neg : s < 0 := by
      have h0C : (0 : ι → ℝ) ∈ C := fun _ => le_refl 0
      have h0t : t < f 0 := ht 0 h0C
      rw [map_zero] at h0t
      linarith
    have hγ₀_nonneg : ∀ i, 0 ≤ γ₀ i := by
      intro i
      by_contra hneg
      push Not at hneg
      set M := (|t| + 1) / (- γ₀ i)
      have hM_pos : 0 < M := div_pos (by positivity) (by linarith)
      have hmem : M • Pi.single i (1 : ℝ) ∈ C := by
        intro j; simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        split_ifs <;> positivity
      have hlt_M := ht _ hmem
      rw [map_smul, smul_eq_mul] at hlt_M
      have hval : M * f (Pi.single i 1) = -(|t| + 1) := by
        have hne : γ₀ i ≠ 0 := by linarith
        change ((|t| + 1) / (-γ₀ i)) * γ₀ i = -(|t| + 1)
        field_simp [hne]
      rw [hval] at hlt_M
      have : -|t| ≤ t := neg_abs_le t
      linarith
    let B : ℝ := 1 + ∑ a : ∀ i, A i, ∑ i, |u i a - u i aStar|
    have hB_pos : 0 < B := by
      have : 0 ≤ ∑ a : ∀ i, A i, ∑ i, |u i a - u i aStar| :=
        Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun i _ => abs_nonneg _
      linarith
    let ε : ℝ := (-s) / (2 * B)
    have hε_pos : 0 < ε := div_pos (by linarith) (by linarith)
    let γ : ι → ℝ := fun i => γ₀ i + ε
    have hγ_pos : ∀ i, 0 < γ i := fun i => by linarith [hγ₀_nonneg i]
    refine ⟨fun i a => γ i * (u i a - u i aStar), aStar, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro i; simp
    · intro i a; exact mul_nonneg (hγ_pos i).le (sub_nonneg.2 (hsec i a))
    · intro a ha
      have ha_mem : L (pureDist a) ∈ K := by
        refine ⟨pureDist a, ⟨fun b => by simp only [pureDist]; split_ifs <;> norm_num,
          by simp [pureDist], by simp [pureDist, ha.symm]⟩, rfl⟩
      have hLa : L (pureDist a) = fun i => u i a - u i aStar := by
        ext i; simp [L, pureDist]
      have hfa : ∑ i, γ₀ i * (u i a - u i aStar) < s := by
        rw [← hf_eq, ← hLa]; exact hs _ ha_mem
      have hbound : ∑ i, (u i a - u i aStar) ≤ B := by
        calc ∑ i, (u i a - u i aStar)
            ≤ ∑ i, |u i a - u i aStar| := Finset.sum_le_sum fun i _ => le_abs_self _
          _ ≤ ∑ b : ∀ i, A i, ∑ i, |u i b - u i aStar| :=
              Finset.single_le_sum (f := fun b => ∑ i, |u i b - u i aStar|) (fun b _ => Finset.sum_nonneg fun i _ => abs_nonneg _) (Finset.mem_univ a)
          _ ≤ B := by dsimp only [B]; linarith
      have hexp_sum : ∑ i, γ i * (u i a - u i aStar) =
          (∑ i, γ₀ i * (u i a - u i aStar)) + ε * ∑ i, (u i a - u i aStar) := by
        simp only [γ, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      rw [hexp_sum]
      have hεB : ε * B = (-s) / 2 := by
        dsimp only [ε]; field_simp [hB_pos.ne']
      have hmul_le : ε * ∑ i, (u i a - u i aStar) ≤ ε * B :=
        mul_le_mul_of_nonneg_left hbound hε_pos.le
      linarith
    · refine ⟨γ, fun i => - u i aStar, hγ_pos, fun i a => by ring⟩

end DelegUnique

