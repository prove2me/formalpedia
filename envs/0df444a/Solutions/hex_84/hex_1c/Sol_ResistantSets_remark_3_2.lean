-- Prove2me | solution 1 for ResistantSets.remark_3_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T16:29:39.255617+00:00
-- url     : https://prove2.me/submissions/7d7d0c0a-8531-4edc-980b-3e2b594a10d9

import Mathlib
import Definitions.hex_95.hex_c9.Def_ResistantSets_IsResistant
import Definitions.hex_5e.hex_af.Def_ResistantSets_minor

/-!
Informal proof. Let T = minor S ι a J and fix x' ∈ {0,1}ᵐ. Put X = extend ι x' a, so X agrees
with x' on the kept coordinates and with a elsewhere. Lift: for a minimal point c of T △ x',
c △ x' = x ∘ ι with x ∈ S agreeing with a on the fixed coordinates, so w = x △ X ∈ S △ X has
w ∘ ι = c and vanishes on the fixed coordinates. Take a minimal point b ≤ w of S △ X. Then b
vanishes on the fixed coordinates, so (b ∘ ι) △ x' ∈ T, and b ∘ ι ≤ c, hence b ∘ ι = c.
Two distinct minimal points c₁, c₂ of T △ x' lift to minimal points b₁ ≠ b₂ of S △ X, which
are disjoint by resistance of S; so c₁, c₂ are disjoint.
-/

namespace ResistantSets.Common
open ResistantSets

theorem rs_mem_twist {n : ℕ} (S : Finset (Fin n → Bool)) (x y : Fin n → Bool) :
    y ∈ twist S x ↔ vxor y x ∈ S := by
  unfold twist
  constructor
  · intro h
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
    have : vxor (vxor z x) x = z := by funext j; simp [vxor]
    rwa [this]
  · intro h
    exact Finset.mem_image.2 ⟨vxor y x, h, by funext j; simp [vxor]⟩

@[simp] theorem rs_vxor_apply {n : ℕ} (x y : Fin n → Bool) (j : Fin n) :
    vxor x y j = xor (x j) (y j) := rfl

theorem rs_le_iff {n : ℕ} (c a : Fin n → Bool) : c ≤ a ↔ ∀ i, c i = true → a i = true := by
  simp only [Pi.le_def, Bool.le_iff_imp]

theorem rs_isMinimalPoint_iff {n : ℕ} (T : Finset (Fin n → Bool)) (a : Fin n → Bool) :
    IsMinimalPoint T a ↔ Minimal (· ∈ T) a := by
  unfold IsMinimalPoint
  constructor
  · rintro ⟨ha, h⟩
    exact ⟨ha, fun c hc hca => (h c hc ((rs_le_iff c a).1 hca)).ge⟩
  · rintro ⟨ha, h⟩
    exact ⟨ha, fun c hc hca => le_antisymm ((rs_le_iff c a).2 hca) (h hc ((rs_le_iff c a).2 hca))⟩

theorem rs_exists_minimalPoint_le {n : ℕ} (T : Finset (Fin n → Bool)) (a : Fin n → Bool)
    (ha : a ∈ T) : ∃ b, IsMinimalPoint T b ∧ ∀ i, b i = true → a i = true := by
  obtain ⟨b, hba, hb⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ T) a ha
  exact ⟨b, (rs_isMinimalPoint_iff T b).2 hb, (rs_le_iff b a).1 hba⟩

theorem rs_isMinimalPoint_twist {n : ℕ} (S : Finset (Fin n → Bool)) (x a : Fin n → Bool) :
    IsMinimalPoint (twist S x) a ↔
      vxor a x ∈ S ∧ ∀ c, vxor c x ∈ S → (∀ i, c i = true → a i = true) → c = a := by
  unfold IsMinimalPoint
  simp only [rs_mem_twist]

/-- A minimal point of a minor's twist `minor S ι a J △ x'` is the kept part of a minimal point
of `S △ X`, where `X = extend ι x' a`. -/
theorem rs_minor_minimalPoint_lift {n m : ℕ} (S : Finset (Fin n → Bool)) (ι : Fin m ↪ Fin n)
    (a : Fin n → Bool) (J : Finset (Fin n)) (x' c : Fin m → Bool)
    (hc : IsMinimalPoint (twist (minor S ι a J) x') c) :
    ∃ b, IsMinimalPoint (twist S (Function.extend ι x' a)) b ∧ ∀ k, b (ι k) = c k := by
  set X := Function.extend ι x' a with hXdef
  have hXk : ∀ k, X (ι k) = x' k := fun k => ι.injective.extend_apply x' a k
  have hXj : ∀ j, (∀ k, ι k ≠ j) → X j = a j := fun j hj =>
    Function.extend_apply' x' a j (fun ⟨k, hk⟩ => hj k hk)
  rw [rs_isMinimalPoint_twist] at hc
  obtain ⟨hcT, hcmin⟩ := hc
  unfold minor at hcT
  obtain ⟨x, hxS, hxk, hxj⟩ := (Finset.mem_filter.1 hcT).2
  have hw : vxor (vxor x X) X ∈ S := by
    rw [show vxor (vxor x X) X = x by funext j; simp]; exact hxS
  obtain ⟨b, hbmin, hble⟩ := rs_exists_minimalPoint_le (twist S X) (vxor x X)
    ((rs_mem_twist S X _).2 hw)
  refine ⟨b, hbmin, ?_⟩
  have hbS : vxor b X ∈ S := (rs_mem_twist S X b).1 hbmin.1
  have hbfix : ∀ j, (∀ k, ι k ≠ j) → j ∉ J → b j = false := by
    intro j hj hjJ
    by_contra hb
    have := hble j (by simpa using hb)
    simp [hxj j hj hjJ, hXj j hj] at this
  have hmem : vxor (fun k => b (ι k)) x' ∈ minor S ι a J := by
    unfold minor
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, vxor b X, hbS, ?_, ?_⟩
    · intro k; simp [hXk]
    · intro j hj hjJ; simp [hbfix j hj hjJ, hXj j hj]
  have hle : ∀ k, b (ι k) = true → c k = true := by
    intro k hk
    have := hble (ι k) hk
    have h2 := hxk k
    simp only [rs_vxor_apply, hXk] at this h2
    rw [h2] at this
    simpa using this
  have := hcmin (fun k => b (ι k)) hmem hle
  intro k; exact congrFun this k

end ResistantSets.Common

open ResistantSets ResistantSets.Common in
theorem solution {n m : ℕ} (S : Finset (Fin n → Bool)) (hS : IsResistant S) (_hm : 1 ≤ m)
    (ι : Fin m ↪ Fin n) (a : Fin n → Bool) (J : Finset (Fin n)) :
    IsResistant (minor S ι a J) := by
  intro x' c₁ c₂ h₁ h₂ hne i ⟨hi₁, hi₂⟩
  obtain ⟨b₁, hb₁, hb₁k⟩ := rs_minor_minimalPoint_lift S ι a J x' c₁ h₁
  obtain ⟨b₂, hb₂, hb₂k⟩ := rs_minor_minimalPoint_lift S ι a J x' c₂ h₂
  have hbne : b₁ ≠ b₂ := by
    rintro rfl
    exact hne (funext fun k => (hb₁k k).symm.trans (hb₂k k))
  exact hS _ b₁ b₂ hb₁ hb₂ hbne (ι i) ⟨(hb₁k i).trans hi₁, (hb₂k i).trans hi₂⟩
