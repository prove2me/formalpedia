-- Prove2me | solution 1 for SSNonExt.display_2
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T11:13:57.556296+00:00
-- url     : https://prove2.me/submissions/b772cce6-d180-4df6-9236-5a4278ac3c0e

import Definitions.hex_9b.hex_35.Def_SSNonExt_TV
import Definitions.hex_bd.hex_70.Def_SSNonExt_sourceClass

open SSNonExt

private theorem disjointTags {b : ℕ} (s t : Finset (V b)) {u v : Branch} (h : u ≠ v) :
    Disjoint (s.image (Prod.mk u)) (t.image (Prod.mk v)) := by
  rw [Finset.disjoint_left]
  rintro x hx hy
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, _, e⟩ := Finset.mem_image.mp hy
  exact h (congrArg Prod.fst e.symm)

private theorem entropy_uniform {X : Type*} [Fintype X] [Nonempty X]
    (s : Finset X) (hs : s.Nonempty) :
    minEntropy (PMF.uniformOfFinset s hs) = Real.logb 2 s.card := by
  classical
  unfold minEntropy
  have hmax : (Finset.univ.sup' Finset.univ_nonempty fun x =>
      (PMF.uniformOfFinset s hs x).toReal) = (s.card : ℝ)⁻¹ := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro x _
      by_cases hx : x ∈ s <;> simp [PMF.uniformOfFinset_apply, hx]
    · let x := hs.choose
      have hx : x ∈ s := hs.choose_spec
      calc
        (s.card : ℝ)⁻¹ = (PMF.uniformOfFinset s hs x).toReal := by
          rw [PMF.uniformOfFinset_apply_of_mem hs hx]
          simp
        _ ≤ _ := Finset.le_sup' (fun y => (PMF.uniformOfFinset s hs y).toReal) (Finset.mem_univ x)
  rw [hmax, Real.logb_inv, neg_neg]

theorem solution (b : ℕ) (hb : 2 ≤ b) (T : Finset (V b)) :
    (Omega T).card = 2 * 2 ^ b - T.card ∧
      2 ^ b ≤ (Omega T).card ∧ (Omega T).card ≤ 2 * 2 ^ b ∧
      IsFlat (srcP T) ∧ (b : ℝ) ≤ minEntropy (srcP T) := by
  classical
  have hV : Fintype.card (V b) = 2 ^ b := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 b (by omega)
  have hinj (u : Branch) : Function.Injective (Prod.mk u : V b → Key b) :=
    fun _ _ e => congrArg Prod.snd e
  have hsize : (Omega T).card = T.card + Tᶜ.card + Tᶜ.card := by
    unfold Omega
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨disjointTags T Tᶜ (u := .C) (v := .R) (by decide),
       disjointTags Tᶜ Tᶜ (u := .L) (v := .R) (by decide)⟩),
      Finset.card_union_of_disjoint (disjointTags T Tᶜ (u := .C) (v := .L) (by decide))]
    simp only [Finset.card_image_of_injective _ (hinj _)]
  have hT := Finset.card_le_univ T
  rw [Finset.card_compl, hV] at hsize
  rw [hV] at hT
  have hlow : 2 ^ b ≤ (Omega T).card := by omega
  refine ⟨by omega, hlow, by omega, ⟨Omega T, Omega_nonempty T, rfl⟩, ?_⟩
  rw [srcP, entropy_uniform]
  calc
    (b : ℝ) = Real.logb 2 ((2 : ℝ) ^ b) := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hlow)
