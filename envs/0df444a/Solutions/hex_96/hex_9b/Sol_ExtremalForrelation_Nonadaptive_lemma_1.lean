-- Prove2me | solution 1 for ExtremalForrelation.Nonadaptive.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:02:32.50412+00:00
-- url     : https://prove2.me/submissions/30ff8de9-ff1e-43d5-b136-4b528d429db1

import Mathlib
import Definitions.hex_05.hex_70.Def_ExtremalForrelation_Nonadaptive_Pinning
import Definitions.hex_83.hex_0e.Def_ExtremalForrelation_Nonadaptive_Algorithm
import Theorems.hex_b7.hex_57.Thm_ExtremalForrelation_Nonadaptive_orth_basics

open Classical
namespace ExtremalForrelation.Nonadaptive.Lemma1Aux
open ExtremalForrelation.Nonadaptive

lemma minBin_mem {n : ℕ} (s : Finset (V n)) (hs : s.Nonempty) : minBin s ∈ s := by
  unfold minBin; rw [dif_pos hs]; exact (s.exists_min_image binVal hs).choose_spec.1

lemma rep_mk {n : ℕ} (W : Submodule (ZMod 2) (V n)) (c : V n ⧸ W) :
    Submodule.Quotient.mk (rep W c) = c := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective W c
  have h := minBin_mem (Finset.univ.filter (fun y : V n => (Submodule.Quotient.mk y : V n ⧸ W) =
    Submodule.Quotient.mk x)) ⟨x, by simp⟩
  unfold rep
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
  convert h

lemma dot_add_left {n : ℕ} (a b c : V n) : dot (a + b) c = dot a c + dot b c := by
  simp [dot, add_mul, Finset.sum_add_distrib]

lemma dot_add_right {n : ℕ} (a b c : V n) : dot a (b + c) = dot a b + dot a c := by
  simp [dot, mul_add, Finset.sum_add_distrib]

lemma dot_comm {n : ℕ} (a b : V n) : dot a b = dot b a := by
  unfold dot; exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

lemma dot_zero_left {n : ℕ} (a : V n) : dot 0 a = 0 := by simp [dot]

lemma sub_eq_add' {n : ℕ} (a b : V n) : a - b = a + b := by
  funext k; simp only [Pi.sub_apply, Pi.add_apply]
  generalize a k = x; generalize b k = y
  fin_cases x <;> fin_cases y <;> rfl

lemma add_self' {n : ℕ} (a : V n) : a + a = 0 := by
  funext k; simp only [Pi.add_apply, Pi.zero_apply]
  generalize a k = x; fin_cases x <;> rfl

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl

lemma neg_one_pow_add (a b : ZMod 2) :
    (-1 : ℝ) ^ (a + b).val = (-1 : ℝ) ^ a.val * (-1 : ℝ) ^ b.val := by
  rw [ZMod.val_add, ← pow_add]
  rcases Nat.even_or_odd (a.val + b.val) with h | h
  · rw [h.neg_one_pow, (Nat.even_iff.mp h ▸ (by norm_num : Even 0) : Even ((a.val + b.val) % 2)).neg_one_pow]
  · rw [h.neg_one_pow, (Nat.odd_iff.mp h ▸ (by norm_num : Odd 1) : Odd ((a.val + b.val) % 2)).neg_one_pow]

lemma neg_one_pow_sq (a : ZMod 2) : (-1 : ℝ) ^ a.val * (-1 : ℝ) ^ a.val = 1 := by
  rw [← neg_one_pow_add, zmod2_add_self]; simp

lemma mk_eq_iff_add_mem {n : ℕ} (W : Submodule (ZMod 2) (V n)) (x y : V n) :
    (Submodule.Quotient.mk x : V n ⧸ W) = Submodule.Quotient.mk y ↔ x + y ∈ W := by
  rw [Submodule.Quotient.eq, sub_eq_add']

lemma two_rpow_neg_half {n : ℕ} (hn : 2 ∣ n) :
    (2 : ℝ) ^ (-(n : ℝ) / 2) = ((2 : ℝ) ^ (n / 2))⁻¹ := by
  obtain ⟨k, rfl⟩ := hn
  rw [show (2 * k) / 2 = k by omega, show (-((2 * k : ℕ) : ℝ) / 2) = -(k : ℝ) by push_cast; ring,
    Real.rpow_neg (by norm_num), Real.rpow_natCast]

lemma dot_smul_left {n : ℕ} (c : ZMod 2) (a b : V n) : dot (c • a) b = c * dot a b := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => by ring)

lemma dot_smul_right {n : ℕ} (c : ZMod 2) (a b : V n) : dot a (c • b) = c * dot a b := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => by ring)

/-- `y ↦ (⟨u_ℓ, y⟩)_ℓ`. -/
noncomputable def Lmap {n t : ℕ} (u : Fin t → V n) : V n →ₗ[ZMod 2] (Fin t → ZMod 2) where
  toFun y ℓ := dot (u ℓ) y
  map_add' a b := by funext ℓ; simp [dot_add_right]
  map_smul' c a := by funext ℓ; simp [dot_smul_right]

lemma Lmap_apply {n t : ℕ} (u : Fin t → V n) (y : V n) (ℓ : Fin t) : Lmap u y ℓ = dot (u ℓ) y := rfl

lemma dot_span_zero {n t : ℕ} (u : Fin t → V n) (z : V n) (hz : ∀ ℓ, dot (u ℓ) z = 0) :
    ∀ x ∈ Submodule.span (ZMod 2) (Set.range u), dot x z = 0 := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨ℓ, rfl⟩ := hx; exact hz ℓ
  | zero => exact dot_zero_left z
  | add a b _ _ ha hb => rw [dot_add_left, ha, hb, add_zero]
  | smul c a _ ha => rw [dot_smul_left, ha, mul_zero]

lemma ker_Lmap {n t : ℕ} (u : Fin t → V n) :
    LinearMap.ker (Lmap u) = orth (Submodule.span (ZMod 2) (Set.range u)) := by
  ext y
  rw [LinearMap.mem_ker]
  constructor
  · intro hy x hx
    exact dot_span_zero u y (fun ℓ => by have := congrFun hy ℓ; simpa [Lmap_apply] using this) x hx
  · intro hy; funext ℓ
    exact hy (u ℓ) (Submodule.subset_span ⟨ℓ, rfl⟩)

lemma Lmap_surj {n t : ℕ} (u : Fin t → V n) (hu : LinearIndependent (ZMod 2) u) :
    Function.Surjective (Lmap u) := by
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  have h1 := LinearMap.finrank_range_add_finrank_ker (Lmap u)
  rw [ker_Lmap, (orth_basics _).1, finrank_span_eq_card hu] at h1
  have ht : t ≤ n := by
    have := hu.fintype_card_le_finrank; simpa using this
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1 ⊢
  omega

section general
variable {n : ℕ} (W : Submodule (ZMod 2) (V n))

lemma part1 : ∀ u ∈ W, ∀ D : V n ⧸ orth W, ∀ y₁ y₂ : V n,
    Submodule.Quotient.mk y₁ = D → Submodule.Quotient.mk y₂ = D → dot u y₁ = dot u y₂ := by
  intro u hu D y₁ y₂ h1 h2
  have : y₁ + y₂ ∈ orth W := by rw [← mk_eq_iff_add_mem, h1, h2]
  have h := this u hu
  rw [dot_add_right] at h
  have : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
  exact this _ _ h

lemma part2 (hW : Module.finrank (ZMod 2) W = n / 2) :
    ∀ D₁ D₂ : V n ⧸ orth W, D₁ ≠ D₂ → ∀ u : Fin (n / 2) → V n, (∀ ℓ, u ℓ ∈ W) →
      LinearIndependent (ZMod 2) u →
      ∃ ℓ, ∀ y₁ y₂ : V n, Submodule.Quotient.mk y₁ = D₁ → Submodule.Quotient.mk y₂ = D₂ →
        dot (u ℓ) y₁ ≠ dot (u ℓ) y₂ := by
  intro D₁ D₂ hne u huW hu
  obtain ⟨z₁, rfl⟩ := Submodule.Quotient.mk_surjective (orth W) D₁
  obtain ⟨z₂, rfl⟩ := Submodule.Quotient.mk_surjective (orth W) D₂
  have hspan : Submodule.span (ZMod 2) (Set.range u) = W := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]; rintro _ ⟨ℓ, rfl⟩; exact huW ℓ
    · rw [finrank_span_eq_card hu, hW]; simp
  have hnot : z₁ + z₂ ∉ orth W := by
    rw [← mk_eq_iff_add_mem]; exact hne
  have : ∃ ℓ, dot (u ℓ) (z₁ + z₂) ≠ 0 := by
    by_contra hc; push Not at hc
    apply hnot
    rw [← hspan]
    intro x hx
    exact dot_span_zero u _ hc x hx
  obtain ⟨ℓ, hℓ⟩ := this
  refine ⟨ℓ, fun y₁ y₂ h1 h2 => ?_⟩
  rw [part1 W (u ℓ) (huW ℓ) _ y₁ z₁ h1 rfl, part1 W (u ℓ) (huW ℓ) _ y₂ z₂ h2 rfl]
  intro heq
  apply hℓ
  rw [dot_add_right, heq, zmod2_add_self]

lemma part3 (hn : 2 ∣ n) (hW : Module.finrank (ZMod 2) W = n / 2) :
    ∀ (t : ℕ) (u : Fin t → V n), (∀ ℓ, u ℓ ∈ W) → LinearIndependent (ZMod 2) u →
      ∀ b : Fin t → ZMod 2,
      ((Finset.univ.filter (fun D : V n ⧸ orth W =>
          ∀ ℓ, ∀ y : V n, Submodule.Quotient.mk y = D → dot (u ℓ) y = b ℓ)).card : ℝ) =
        (2 : ℝ) ^ (n / 2) / 2 ^ t := by
  intro t u huW hu b
  have hle : orth W ≤ LinearMap.ker (Lmap u) := by
    intro y hy; rw [LinearMap.mem_ker]; funext ℓ; exact hy (u ℓ) (huW ℓ)
  set L' := (orth W).liftQ (Lmap u) hle with hL'
  have hL'mk : ∀ y : V n, L' (Submodule.Quotient.mk y) = Lmap u y := fun y => rfl
  have hsurj : Function.Surjective L' := by
    intro c
    obtain ⟨y, hy⟩ := Lmap_surj u hu c
    exact ⟨Submodule.Quotient.mk y, by rw [hL'mk, hy]⟩
  have hfilt : ∀ c : Fin t → ZMod 2,
      Finset.univ.filter (fun D : V n ⧸ orth W =>
        ∀ ℓ, ∀ y : V n, Submodule.Quotient.mk y = D → dot (u ℓ) y = c ℓ) =
      Finset.univ.filter (fun D => L' D = c) := by
    intro c
    ext D
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨y₀, rfl⟩ := Submodule.Quotient.mk_surjective (orth W) D
    constructor
    · intro h; rw [hL'mk]; funext ℓ; exact h ℓ y₀ rfl
    · intro h ℓ y hy
      rw [← Lmap_apply, ← hL'mk, hy, h]
  -- all fibers have the same size
  have hfib : ∀ c : Fin t → ZMod 2, (Finset.univ.filter (fun D => L' D = c)).card =
      (Finset.univ.filter (fun D => L' D = 0)).card := by
    intro c
    obtain ⟨D₀, hD₀⟩ := hsurj c
    apply Finset.card_bij (fun D _ => D - D₀)
    · intro D hD
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD ⊢
      rw [map_sub, hD, hD₀, sub_self]
    · intro a _ b _ h; exact sub_left_injective h
    · intro D hD
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD
      refine ⟨D + D₀, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [map_add, hD, hD₀, zero_add]
  have htot : ∑ c : Fin t → ZMod 2, (Finset.univ.filter (fun D => L' D = c)).card =
      Fintype.card (V n ⧸ orth W) := by
    rw [← Finset.card_eq_sum_card_fiberwise (fun D _ => Finset.mem_univ (L' D))]
    rfl
  simp_rw [hfib] at htot
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at htot
  have hcardQ : Fintype.card (V n ⧸ orth W) = 2 ^ (n / 2) := by
    rw [← Nat.card_eq_fintype_card, (orth_basics (orth W)).2.2.2, (orth_basics W).1, hW]
    congr 1; omega
  rw [hcardQ] at htot
  have hct : Fintype.card (Fin t → ZMod 2) = 2 ^ t := by simp
  rw [hct] at htot
  rw [hfilt, hfib]
  rw [eq_div_iff (by positivity)]
  have : ((2 ^ t * (Finset.univ.filter (fun D => L' D = 0)).card : ℕ) : ℝ) = ((2 ^ (n / 2) : ℕ) : ℝ) := by
    rw [htot]
  push_cast at this
  linarith

end general

end ExtremalForrelation.Nonadaptive.Lemma1Aux

open ExtremalForrelation.Nonadaptive ExtremalForrelation.Nonadaptive.Lemma1Aux in
theorem solution {n : ℕ} (hn : 4 ∣ n) (K : Submodule (ZMod 2) (V n))
    (hK : Module.finrank (ZMod 2) K = n / 2) :
    -- (1)
    (∀ u ∈ K, ∀ D : V n ⧸ orth K, ∀ y₁ y₂ : V n,
      Submodule.Quotient.mk y₁ = D → Submodule.Quotient.mk y₂ = D → dot u y₁ = dot u y₂) ∧
    -- (2)
    (∀ D₁ D₂ : V n ⧸ orth K, D₁ ≠ D₂ → ∀ u : Fin (n / 2) → V n, (∀ ℓ, u ℓ ∈ K) →
      LinearIndependent (ZMod 2) u →
      ∃ ℓ, ∀ y₁ y₂ : V n, Submodule.Quotient.mk y₁ = D₁ → Submodule.Quotient.mk y₂ = D₂ →
        dot (u ℓ) y₁ ≠ dot (u ℓ) y₂) ∧
    -- (3)
    (∀ (t : ℕ) (u : Fin t → V n), (∀ ℓ, u ℓ ∈ K) → LinearIndependent (ZMod 2) u →
      ∀ b : Fin t → ZMod 2,
      ((Finset.univ.filter (fun D : V n ⧸ orth K =>
          ∀ ℓ, ∀ y : V n, Submodule.Quotient.mk y = D → dot (u ℓ) y = b ℓ)).card : ℝ) =
        (2 : ℝ) ^ (n / 2) / 2 ^ t) ∧
    -- (1) with `K` and `K^⊥` interchanged
    (∀ u ∈ orth K, ∀ C : V n ⧸ K, ∀ x₁ x₂ : V n,
      Submodule.Quotient.mk x₁ = C → Submodule.Quotient.mk x₂ = C → dot u x₁ = dot u x₂) ∧
    -- (2) with `K` and `K^⊥` interchanged
    (∀ C₁ C₂ : V n ⧸ K, C₁ ≠ C₂ → ∀ u : Fin (n / 2) → V n, (∀ ℓ, u ℓ ∈ orth K) →
      LinearIndependent (ZMod 2) u →
      ∃ ℓ, ∀ x₁ x₂ : V n, Submodule.Quotient.mk x₁ = C₁ → Submodule.Quotient.mk x₂ = C₂ →
        dot (u ℓ) x₁ ≠ dot (u ℓ) x₂) ∧
    -- (3) with `K` and `K^⊥` interchanged
    (∀ (t : ℕ) (u : Fin t → V n), (∀ ℓ, u ℓ ∈ orth K) → LinearIndependent (ZMod 2) u →
      ∀ b : Fin t → ZMod 2,
      ((Finset.univ.filter (fun C : V n ⧸ K =>
          ∀ ℓ, ∀ x : V n, Submodule.Quotient.mk x = C → dot (u ℓ) x = b ℓ)).card : ℝ) =
        (2 : ℝ) ^ (n / 2) / 2 ^ t) := by
  have h2 : 2 ∣ n := dvd_trans (by norm_num) hn
  have horth := (orth_basics K).2.1
  have hKo : Module.finrank (ZMod 2) (orth K) = n / 2 := by
    rw [(orth_basics K).1, hK]; omega
  have p1 := part1 (orth K)
  have p2 := part2 (orth K) hKo
  have p3 := part3 (orth K) h2 hKo
  rw [horth] at p1 p2 p3
  exact ⟨part1 K, part2 K hK, part3 K h2 hK, p1, p2, p3⟩
