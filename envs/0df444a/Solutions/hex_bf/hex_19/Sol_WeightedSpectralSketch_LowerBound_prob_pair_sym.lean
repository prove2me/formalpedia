-- Prove2me | solution 1 for WeightedSpectralSketch.LowerBound.prob_pair_sym
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:39:01.017684+00:00
-- url     : https://prove2.me/submissions/09540d7a-cf80-4081-9f9b-d48a0ce7e40b

import Mathlib
import Definitions.hex_b8.hex_7a.Def_WeightedSpectralSketch_LowerBound_Stat

namespace WeightedSpectralSketch.LowerBound.SYMAux

open Classical

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- Permutations of `X` supported in `S`. -/
noncomputable def permH (S : Finset X) : Finset (Equiv.Perm X) :=
  Finset.univ.filter (fun τ => ∀ x, x ∉ S → τ x = x)

lemma mem_permH {S : Finset X} {τ : Equiv.Perm X} : τ ∈ permH S ↔ ∀ x, x ∉ S → τ x = x := by
  simp [permH]

lemma one_mem_permH (S : Finset X) : (1 : Equiv.Perm X) ∈ permH S := by
  rw [mem_permH]; intro x _; rfl

lemma mul_mem_permH {S : Finset X} {τ μ : Equiv.Perm X} (h1 : τ ∈ permH S) (h2 : μ ∈ permH S) :
    τ * μ ∈ permH S := by
  rw [mem_permH] at *; intro x hx
  simp [Equiv.Perm.mul_apply, h2 x hx, h1 x hx]

lemma inv_mem_permH {S : Finset X} {τ : Equiv.Perm X} (h1 : τ ∈ permH S) : τ⁻¹ ∈ permH S := by
  rw [mem_permH] at *; intro x hx
  have := h1 x hx
  rw [Equiv.Perm.inv_eq_iff_eq]; exact this.symm

lemma swap_mem_permH {S : Finset X} {a b : X} (ha : a ∈ S) (hb : b ∈ S) :
    Equiv.swap a b ∈ permH S := by
  rw [mem_permH]; intro x hx
  apply Equiv.swap_apply_of_ne_of_ne
  · rintro rfl; exact hx ha
  · rintro rfl; exact hx hb

lemma permH_mapsTo {S : Finset X} {τ : Equiv.Perm X} (h : τ ∈ permH S) {a : X} (ha : a ∈ S) :
    τ a ∈ S := by
  by_contra hc
  rw [mem_permH] at h
  have := h _ hc
  have : τ a = a := τ.injective this
  rw [this] at hc; exact hc ha

lemma sum_trans (τ : Equiv.Perm X) (F : (X ≃ Y) → ℝ) :
    ∑ σ : X ≃ Y, F (τ.trans σ) = ∑ σ, F σ := by
  let e : (X ≃ Y) ≃ (X ≃ Y) :=
    ⟨fun σ => τ.trans σ, fun σ => τ.symm.trans σ, fun σ => by ext; simp, fun σ => by ext; simp⟩
  exact Equiv.sum_comp e F

/-- Fibers of a position map have equal sizes, given a left translation. -/
lemma fiber_card_eq {S : Finset X} {P : Type*} [DecidableEq P] (φ : Equiv.Perm X → P)
    (k : Equiv.Perm X) (hk : k ∈ permH S) (p p' : P)
    (hφ : ∀ τ, φ τ = p → φ (k * τ) = p') (hφ' : ∀ τ, φ τ = p' → φ (k⁻¹ * τ) = p) :
    ((permH S).filter (fun τ => φ τ = p)).card = ((permH S).filter (fun τ => φ τ = p')).card := by
  apply Finset.card_bij' (fun τ _ => k * τ) (fun τ _ => k⁻¹ * τ)
  · intro τ hτ; simp only [Finset.mem_filter] at hτ ⊢
    exact ⟨mul_mem_permH hk hτ.1, hφ τ hτ.2⟩
  · intro τ hτ; simp only [Finset.mem_filter] at hτ ⊢
    exact ⟨mul_mem_permH (inv_mem_permH hk) hτ.1, hφ' τ hτ.2⟩
  · intro τ _; simp
  · intro τ _; simp

/-- General averaging. -/
lemma avg_core (S : Finset X) {P : Type*} [DecidableEq P] (T : Finset P)
    (φ : Equiv.Perm X → P) (hφ : ∀ τ ∈ permH S, φ τ ∈ T) (c : ℕ)
    (hc : ∀ p ∈ T, ((permH S).filter (fun τ => φ τ = p)).card = c)
    (V : (X ≃ Y) → ℝ) (G : (X ≃ Y) → P → ℝ)
    (hVG : ∀ τ ∈ permH S, ∀ σ, V (τ.trans σ) = G σ (φ τ)) :
    ∑ σ, V σ = ∑ σ, (∑ p ∈ T, G σ p) / T.card := by
  have hH : (permH S).card = c * T.card := by
    rw [Finset.card_eq_sum_card_fiberwise hφ, Finset.sum_congr rfl hc]; simp [mul_comm]
  have hHpos : 0 < (permH S).card := Finset.card_pos.2 ⟨1, one_mem_permH S⟩
  have hfib : ∀ σ, ∑ τ ∈ permH S, G σ (φ τ) = c * ∑ p ∈ T, G σ p := by
    intro σ
    rw [← Finset.sum_fiberwise_of_maps_to hφ, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro p hp
    rw [Finset.sum_congr rfl (g := fun _ => G σ p)]
    · simp [hc p hp]
    · intro τ hτ; simp only [Finset.mem_filter] at hτ; rw [hτ.2]
  have key : ((permH S).card : ℝ) * ∑ σ, V σ = ∑ σ, (c : ℝ) * ∑ p ∈ T, G σ p := by
    calc ((permH S).card : ℝ) * ∑ σ, V σ = ∑ τ ∈ permH S, ∑ σ, V σ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ τ ∈ permH S, ∑ σ, G σ (φ τ) := by
          apply Finset.sum_congr rfl; intro τ hτ
          rw [← sum_trans τ]; exact Finset.sum_congr rfl (fun σ _ => hVG τ hτ σ)
      _ = ∑ σ, ∑ τ ∈ permH S, G σ (φ τ) := Finset.sum_comm
      _ = ∑ σ, (c : ℝ) * ∑ p ∈ T, G σ p := Finset.sum_congr rfl (fun σ _ => hfib σ)
  have hc0 : (c : ℝ) ≠ 0 := by
    have : 0 < c * T.card := hH ▸ hHpos
    exact_mod_cast (Nat.pos_of_mul_pos_right this).ne'
  have hT0 : (T.card : ℝ) ≠ 0 := by
    have : 0 < c * T.card := hH ▸ hHpos
    exact_mod_cast (Nat.pos_of_mul_pos_left this).ne'
  have key' : (T.card : ℝ) * ∑ σ, V σ = ∑ σ, ∑ p ∈ T, G σ p := by
    rw [hH, ← Finset.mul_sum] at key; push_cast at key
    apply mul_left_cancel₀ hc0; rw [← mul_assoc]; exact key
  rw [← Finset.sum_div, eq_div_iff hT0, mul_comm]; exact key'

lemma prob_eq_sum (E : (X ≃ Y) → Prop) :
    WeightedSpectralSketch.LowerBound.prob E =
      (∑ σ : X ≃ Y, if E σ then (1 : ℝ) else 0) / Fintype.card (X ≃ Y) := by
  unfold WeightedSpectralSketch.LowerBound.prob
  rw [Finset.sum_boole]

theorem slot_sym (S : Finset X) (s : X) (hs : s ∈ S) (Q : (X ≃ Y) → Y → Prop)
    (hQ : ∀ τ : Equiv.Perm X, (∀ x, x ∉ S → τ x = x) → ∀ σ : X ≃ Y, Q (τ.trans σ) = Q σ) :
    WeightedSpectralSketch.LowerBound.prob (fun σ : X ≃ Y => Q σ (σ s)) =
      WeightedSpectralSketch.LowerBound.avg (fun σ : X ≃ Y =>
        (((S.map σ.toEmbedding).filter (Q σ)).card : ℝ) / S.card) := by
  rw [prob_eq_sum]; unfold WeightedSpectralSketch.LowerBound.avg; congr 1
  have hc : ∀ p ∈ S, ((permH S).filter (fun τ => τ s = p)).card =
      ((permH S).filter (fun τ => τ s = s)).card := by
    intro a ha
    refine (fiber_card_eq (fun τ => τ s) (Equiv.swap s a) (swap_mem_permH hs ha) s a ?_ ?_).symm
    · intro τ h; simp [Equiv.Perm.mul_apply, h]
    · intro τ h; simp [Equiv.Perm.mul_apply, h, Equiv.swap_inv]
  rw [avg_core S S (fun τ => τ s) (fun τ hτ => permH_mapsTo hτ hs) _ hc
    (fun σ => if Q σ (σ s) then (1 : ℝ) else 0) (fun σ a => if Q σ (σ a) then (1 : ℝ) else 0)]
  · apply Finset.sum_congr rfl; intro σ _
    congr 1
    rw [Finset.filter_map, Finset.card_map, Finset.card_filter]; push_cast; rfl
  · intro τ hτ σ
    rw [hQ τ (mem_permH.1 hτ) σ]; rfl

theorem pair_sym (S : Finset X) (s₁ s₂ : X) (h₁ : s₁ ∈ S) (h₂ : s₂ ∈ S) (h₁₂ : s₁ ≠ s₂)
    (Q : (X ≃ Y) → Y → Y → Prop)
    (hQ : ∀ τ : Equiv.Perm X, (∀ x, x ∉ S → τ x = x) → ∀ σ : X ≃ Y, Q (τ.trans σ) = Q σ) :
    WeightedSpectralSketch.LowerBound.prob (fun σ : X ≃ Y => Q σ (σ s₁) (σ s₂)) =
      WeightedSpectralSketch.LowerBound.avg (fun σ : X ≃ Y =>
        (((S.map σ.toEmbedding).offDiag.filter (fun p => Q σ p.1 p.2)).card : ℝ) /
          (S.card * (S.card - 1) : ℕ)) := by
  rw [prob_eq_sum]; unfold WeightedSpectralSketch.LowerBound.avg; congr 1
  have hφ : ∀ τ ∈ permH S, (τ s₁, τ s₂) ∈ S.offDiag := by
    intro τ hτ
    simp only [Finset.mem_offDiag]
    exact ⟨permH_mapsTo hτ h₁, permH_mapsTo hτ h₂, fun h => h₁₂ (τ.injective h)⟩
  have hc : ∀ p ∈ S.offDiag, ((permH S).filter (fun τ => (τ s₁, τ s₂) = p)).card =
      ((permH S).filter (fun τ => (τ s₁, τ s₂) = (s₁, s₂))).card := by
    rintro ⟨a, b⟩ hp
    simp only [Finset.mem_offDiag] at hp
    obtain ⟨ha, hb, hab⟩ := hp
    set k1 := Equiv.swap s₁ a
    set k := Equiv.swap (k1 s₂) b * k1
    have hk1 : k1 s₁ = a := by simp [k1]
    have hne : k1 s₂ ≠ a := by rw [← hk1]; exact fun h => h₁₂ (k1.injective h).symm
    have hks₁ : k s₁ = a := by
      simp only [k, Equiv.Perm.mul_apply, hk1]
      exact Equiv.swap_apply_of_ne_of_ne hne.symm hab
    have hks₂ : k s₂ = b := by simp [k, Equiv.Perm.mul_apply]
    have hkH : k ∈ permH S :=
      mul_mem_permH (swap_mem_permH (permH_mapsTo (swap_mem_permH h₁ ha) h₂) hb)
        (swap_mem_permH h₁ ha)
    refine (fiber_card_eq (fun τ => (τ s₁, τ s₂)) k hkH (s₁, s₂) (a, b) ?_ ?_).symm
    · intro τ h; simp only [Prod.mk.injEq] at h ⊢
      simp [Equiv.Perm.mul_apply, h.1, h.2, hks₁, hks₂]
    · intro τ h; simp only [Prod.mk.injEq] at h ⊢
      simp only [Equiv.Perm.mul_apply, h.1, h.2]
      exact ⟨(Equiv.Perm.inv_eq_iff_eq).2 hks₁.symm, (Equiv.Perm.inv_eq_iff_eq).2 hks₂.symm⟩
  rw [avg_core S S.offDiag (fun τ => (τ s₁, τ s₂)) hφ _ hc
    (fun σ => if Q σ (σ s₁) (σ s₂) then (1 : ℝ) else 0)
    (fun σ p => if Q σ (σ p.1) (σ p.2) then (1 : ℝ) else 0)]
  · apply Finset.sum_congr rfl; intro σ _
    have hcard : (S.offDiag.card : ℝ) = ((S.card * (S.card - 1) : ℕ) : ℝ) := by
      rw [Finset.offDiag_card, Nat.mul_sub_one]
    rw [hcard]; congr 1
    have hc2 : ((S.map σ.toEmbedding).offDiag.filter (fun p => Q σ p.1 p.2)).card =
        (S.offDiag.filter (fun p => Q σ (σ p.1) (σ p.2))).card := by
      apply Finset.card_nbij' (fun p => (σ.symm p.1, σ.symm p.2)) (fun p => (σ p.1, σ p.2))
      · intro p hp
        simp only [Finset.coe_filter, Finset.mem_offDiag, Finset.mem_map_equiv,
          Set.mem_setOf_eq] at hp ⊢
        simp only [Equiv.apply_symm_apply]
        exact ⟨⟨hp.1.1, hp.1.2.1, fun h => hp.1.2.2 (σ.symm.injective h)⟩, hp.2⟩
      · intro p hp
        simp only [Finset.coe_filter, Finset.mem_offDiag, Finset.mem_map_equiv,
          Set.mem_setOf_eq] at hp ⊢
        simp only [Equiv.symm_apply_apply]
        exact ⟨⟨hp.1.1, hp.1.2.1, fun h => hp.1.2.2 (σ.injective h)⟩, hp.2⟩
      · intro p _; simp
      · intro p _; simp
    rw [hc2, Finset.card_filter]; push_cast; rfl
  · intro τ hτ σ
    rw [hQ τ (mem_permH.1 hτ) σ]; rfl

end WeightedSpectralSketch.LowerBound.SYMAux

open WeightedSpectralSketch.LowerBound in
open Classical in
theorem solution {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (S : Finset X) (s₁ s₂ : X) (h₁ : s₁ ∈ S) (h₂ : s₂ ∈ S) (h₁₂ : s₁ ≠ s₂)
    (Q : (X ≃ Y) → Y → Y → Prop)
    (hQ : ∀ τ : Equiv.Perm X, (∀ x, x ∉ S → τ x = x) → ∀ σ : X ≃ Y, Q (τ.trans σ) = Q σ) :
    prob (fun σ : X ≃ Y => Q σ (σ s₁) (σ s₂)) =
      avg (fun σ : X ≃ Y =>
        (((S.map σ.toEmbedding).offDiag.filter (fun p => Q σ p.1 p.2)).card : ℝ) /
          (S.card * (S.card - 1) : ℕ)) :=
  WeightedSpectralSketch.LowerBound.SYMAux.pair_sym S s₁ s₂ h₁ h₂ h₁₂ Q hQ
