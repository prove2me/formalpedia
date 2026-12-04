-- Prove2me | solution 1 for SSNonExt.lemma_3_3_error_identity
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T11:45:07.338688+00:00
-- url     : https://prove2.me/submissions/fad2c911-269c-49f8-88bb-ad35aa90e91d

import Definitions.hex_9b.hex_35.Def_SSNonExt_TV
import Definitions.hex_20.hex_6b.Def_SSNonExt_Hsum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open SSNonExt

private theorem disjointTags {b : ℕ} (s t : Finset (V b)) {u v : Branch} (h : u ≠ v) :
    Disjoint (s.image (Prod.mk u)) (t.image (Prod.mk v)) := by
  rw [Finset.disjoint_left]
  rintro x hx hy
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, _, e⟩ := Finset.mem_image.mp hy
  exact h (congrArg Prod.fst e.symm)

private theorem massBit {X : Type*} (s : Finset X) (hs : s.Nonempty) (f : X → Bool) (q : Bool) :
    (((PMF.uniformOfFinset s hs).map f) q).toReal =
      ((s.filter fun x => f x = q).card : ℝ) / s.card := by
  classical
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_uniformOfFinset_apply]
  simp [ENNReal.toReal_div]

set_option linter.unusedVariables false in
theorem solution (b : ℕ) (hb : 2 ≤ b) (Ext : Key b → Bool) (T : Finset (V b)) :
    Hsum Ext T = ∑ i ∈ T, hSign Ext (Branch.C, i) +
        ∑ i ∈ Tᶜ, (hSign Ext (Branch.L, i) + hSign Ext (Branch.R, i)) ∧
      TV ((srcP T).map Ext) (PMF.uniformOfFintype Bool) =
        |(Hsum Ext T : ℝ)| / (2 * ((Omega T).card : ℝ)) := by
  classical
  constructor
  · have hinj (u : Branch) : Function.Injective (Prod.mk u : V b → Key b) :=
      fun _ _ e => congrArg Prod.snd e
    unfold Hsum Omega
    rw [Finset.sum_union (Finset.disjoint_union_left.mpr
      ⟨disjointTags T Tᶜ (u := .C) (v := .R) (by decide),
       disjointTags Tᶜ Tᶜ (u := .L) (v := .R) (by decide)⟩),
      Finset.sum_union (disjointTags T Tᶜ (u := .C) (v := .L) (by decide))]
    simp only [Finset.sum_image (hinj _).injOn, Finset.sum_add_distrib, add_assoc]
  · let s := Omega T
    let n (q : Bool) : ℕ := (s.filter fun k => Ext k = q).card
    have hcount : n true + n false = s.card := by
      simpa [n] using s.card_filter_add_card_filter_not (fun k => Ext k = true)
    have hsign : Hsum Ext T = (n false : ℤ) - n true := by
      change (∑ k ∈ s, if Ext k = true then (-1 : ℤ) else 1) = _
      simp [Finset.sum_ite, n, sub_eq_add_neg, add_comm]
    have hpos : 0 < (s.card : ℝ) := by exact_mod_cast (Omega_nonempty T).card_pos
    have hcountR : (n true : ℝ) + n false = s.card := by exact_mod_cast hcount
    have hcenter (u v : ℝ) (h : u + v = s.card) :
        u / s.card - (2 : ℝ)⁻¹ = (u - v) / (2 * s.card) := by
      field_simp [hpos.ne']
      linarith
    change TV ((PMF.uniformOfFinset s (Omega_nonempty T)).map Ext) _ = _
    rw [TV, IsingLTL.BeliefProp.tvDist, Fintype.sum_bool]
    simp only [massBit, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, hsign, Int.cast_sub, Int.cast_natCast]
    change (|(n true : ℝ) / s.card - 2⁻¹| + |(n false : ℝ) / s.card - 2⁻¹|) / 2 =
      |(n false : ℝ) - n true| / (2 * s.card)
    rw [hcenter _ _ hcountR, hcenter (n false) (n true) (by rw [add_comm]; exact hcountR),
      abs_div, abs_div, abs_of_pos (mul_pos (by norm_num) hpos), abs_sub_comm (n true : ℝ)]
    ring
