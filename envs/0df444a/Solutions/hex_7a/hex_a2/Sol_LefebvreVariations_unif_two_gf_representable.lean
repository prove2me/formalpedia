-- Prove2me | solution 1 for LefebvreVariations.unif_two_gf_representable
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T16:52:26.965049+00:00
-- url     : https://prove2.me/submissions/12a51325-e090-4954-ae85-ac86c319cde0

import Mathlib
import Definitions.hex_94.hex_0e.Def_TenChallenges_MatroidRepresentability

open Set

/-- Points of the projective line over `F`: `some a ↦ (1, a)`, `none ↦ (0, 1)`. -/
def projPt {F : Type*} [Field F] : Option F → F × F
  | some a => (1, a)
  | none => (0, 1)

lemma projPt_ne_zero {F : Type*} [Field F] (u : Option F) : projPt u ≠ 0 := by
  cases u <;> simp [projPt, Prod.ext_iff]

lemma projPt_indep {F : Type*} [Field F] {u w : Option F} (h : u ≠ w) (c : F) :
    c • projPt u ≠ projPt w := by
  intro hc
  cases u <;> cases w <;> simp only [projPt, Prod.ext_iff, Prod.smul_mk, smul_eq_mul] at hc
  · exact h rfl
  · simp at hc
  · rcases hc with ⟨h1, h2⟩; rw [mul_one] at h1; subst h1; simp at h2
  · rcases hc with ⟨h1, h2⟩; rw [mul_one] at h1; subst h1; exact h (by simpa using h2)

theorem solution (p m : ℕ) [Fact p.Prime] (hm : 0 < m)
    {α : Type*} (M : Matroid α)
    (hE : M.E.encard ≤ ((p ^ m + 1 : ℕ) : ℕ∞))
    (hI : ∀ I : Set α, M.Indep I ↔ I ⊆ M.E ∧ I.encard ≤ 2) :
    IsGFRepresentable p m M := by
  classical
  let _ := Fintype.ofFinite (GaloisField p m)
  have hcard : Nat.card (GaloisField p m) = p ^ m := GaloisField.card p m hm.ne'
  have hfin : M.E.Finite := Set.finite_of_encard_le_coe hE
  have huniv : (univ : Set (Option (GaloisField p m))).encard = ((p ^ m + 1 : ℕ) : ℕ∞) := by
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_option,
      ← Nat.card_eq_fintype_card, hcard]
  obtain ⟨f, -, hf⟩ := hfin.exists_injOn_of_encard_le
    (t := (univ : Set (Option (GaloisField p m)))) (hE.trans huniv.ge)
  let v : α → GaloisField p m × GaloisField p m :=
    fun x => if x ∈ M.E then projPt (f x) else 0
  refine ⟨GaloisField p m × GaloisField p m, inferInstance, inferInstance, v, fun I => ?_⟩
  rw [hI]
  constructor
  · rintro ⟨hIE, hI2⟩
    rcases (show I.encard = 0 ∨ I.encard = 1 ∨ I.encard = 2 by
      obtain ⟨k, hk⟩ : ∃ k : ℕ, I.encard = k :=
        ⟨I.ncard, (Set.finite_of_encard_le_coe hI2).cast_ncard_eq.symm⟩
      rw [hk] at hI2 ⊢; norm_cast at hI2 ⊢; omega) with h | h | h
    · rw [Set.encard_eq_zero] at h; subst h; exact linearIndepOn_empty _ _
    · obtain ⟨x, rfl⟩ := Set.encard_eq_one.1 h
      rw [linearIndepOn_singleton_iff]
      have hx : x ∈ M.E := hIE rfl
      simp only [v, hx, if_true]; exact projPt_ne_zero _
    · obtain ⟨x, y, hxy, rfl⟩ := Set.encard_eq_two.1 h
      have hx : x ∈ M.E := hIE (by simp)
      have hy : y ∈ M.E := hIE (by simp)
      rw [linearIndepOn_pair_iff _ hxy (by simp only [v, hx, if_true]; exact projPt_ne_zero _)]
      intro c
      simp only [v, hx, hy, if_true]
      exact projPt_indep (fun h => hxy (hf hx hy h)) c
  · intro hli
    have hIE : I ⊆ M.E := by
      intro x hx
      by_contra hxE
      exact hli.ne_zero hx (by simp [v, hxE])
    refine ⟨hIE, ?_⟩
    have := hli.encard_le_toENat_rank
    simp only [rank_prod', Module.rank_self, map_add, map_one] at this
    exact this.trans (by norm_num)
