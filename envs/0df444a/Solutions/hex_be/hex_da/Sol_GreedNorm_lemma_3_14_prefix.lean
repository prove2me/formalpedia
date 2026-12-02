-- Prove2me | solution 1 for GreedNorm.lemma_3_14_prefix
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:12:22.884583+00:00
-- url     : https://prove2.me/submissions/1314ae86-5ba0-42d4-bf21-bfcdfd9e5b28

import Definitions.hex_ab.hex_48.Def_SymNormLoad_IsMonotoneSymmetricNorm
import Definitions.hex_cf.hex_f1.Def_GreedNorm_vecOn

set_option autoImplicit false

open GreedNorm

theorem solution {n : ℕ} (v : Fin n → ℝ) (hv : ∀ j, 0 ≤ v j)
    (f : (Fin n → ℝ) → ℝ) (hf : SymNormLoad.IsMonotoneSymmetricNorm f) :
    (∀ k ≤ n, ∃ S : Finset (Fin n), S.card = k ∧ ∀ a ∈ S, ∀ b ∉ S, v a ≤ v b) ∧
      (∀ S : Finset (Fin n), (∀ a ∈ S, ∀ b ∉ S, v a ≤ v b) →
        ∀ S' : Finset (Fin n), S'.card = S.card → f (vecOn v S) ≤ f (vecOn v S')) ∧
      (∀ (B : ℝ) (S' : Finset (Fin n)), f (vecOn v S') ≤ B →
        ∀ S : Finset (Fin n), S.card = S'.card → (∀ a ∈ S, ∀ b ∉ S, v a ≤ v b) →
          f (vecOn v S) ≤ B) := by
  classical
  have hminimum (S : Finset (Fin n))
      (hS : ∀ a ∈ S, ∀ b ∉ S, v a ≤ v b)
      (R : Finset (Fin n)) (hRS : R.card = S.card) : f (vecOn v S) ≤ f (vecOn v R) := by
    obtain ⟨e, he⟩ := Equiv.Perm.exists_map_finset_eq (S \ R) (R \ S)
      (Finset.card_sdiff_comm hRS.symm)
    have hed (a : Fin n) (ha : a ∈ S \ R) : e a ∈ R \ S := by
      rw [← he]
      exact Finset.mem_map.mpr ⟨a, ha, rfl⟩
    let φ : S → Fin n := fun a => if (a : Fin n) ∈ R then a else e a
    have hφmem (a : S) : φ a ∈ R := by
      by_cases ha : (a : Fin n) ∈ R
      · simpa [φ, ha] using ha
      · simpa [φ, ha] using (Finset.mem_sdiff.mp (hed a (Finset.mem_sdiff.mpr ⟨a.2, ha⟩))).1
    have hφle (a : S) : v a ≤ v (φ a) := by
      by_cases ha : (a : Fin n) ∈ R
      · simp [φ, ha]
      · simpa [φ, ha] using
          hS a a.2 (e a) (Finset.mem_sdiff.mp (hed a (Finset.mem_sdiff.mpr ⟨a.2, ha⟩))).2
    have hφinj : Function.Injective φ := by
      intro a b hab
      apply Subtype.ext
      by_cases ha : (a : Fin n) ∈ R
      · by_cases hb : (b : Fin n) ∈ R
        · simpa [φ, ha, hb] using hab
        · have hbe : e b ∉ S :=
            (Finset.mem_sdiff.mp (hed b (Finset.mem_sdiff.mpr ⟨b.2, hb⟩))).2
          have hab' : (a : Fin n) = e b := by simpa [φ, ha, hb] using hab
          exact (hbe (hab' ▸ a.2)).elim
      · by_cases hb : (b : Fin n) ∈ R
        · have hae : e a ∉ S :=
            (Finset.mem_sdiff.mp (hed a (Finset.mem_sdiff.mpr ⟨a.2, ha⟩))).2
          have hab' : e a = (b : Fin n) := by simpa [φ, ha, hb] using hab
          exact (hae (hab'.symm ▸ b.2)).elim
        · apply e.injective
          simpa [φ, ha, hb] using hab
    obtain ⟨p, hp⟩ := Equiv.Perm.exists_extending_pair
      (fun a : S => (a : Fin n)) φ Subtype.val_injective hφinj
    have hdom : vecOn v S ≤ vecOn v R ∘ p := by
      intro a
      by_cases ha : a ∈ S
      · have hpa : p a = φ ⟨a, ha⟩ := hp ⟨a, ha⟩
        have hpaR : p a ∈ R := by rw [hpa]; exact hφmem ⟨a, ha⟩
        simp only [vecOn, Function.comp_apply, if_pos ha, if_pos hpaR]
        rw [hpa]
        exact hφle ⟨a, ha⟩
      · simp only [vecOn, Function.comp_apply, if_neg ha]
        split_ifs
        · exact hv _
        · exact le_rfl
    calc
      f (vecOn v S) ≤ f (vecOn v R ∘ p) := by
        apply hf.mono _ _ ?_ hdom
        intro a
        simp only [vecOn]
        split_ifs
        · exact hv a
        · exact le_rfl
      _ = f (vecOn v R) := hf.perm p _
  refine ⟨?_, hminimum, ?_⟩
  · intro k hk
    let p : Equiv.Perm (Fin n) := Tuple.sort v
    let E : Fin k ↪ Fin n := (Fin.castLEEmb hk).trans p.toEmbedding
    let S : Finset (Fin n) := Finset.univ.map E
    refine ⟨S, by simp [S], ?_⟩
    intro a ha b hb
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp ha
    have hkb : k ≤ (p.symm b).val := by
      by_contra! hlt
      apply hb
      apply Finset.mem_map.mpr
      refine ⟨⟨(p.symm b).val, hlt⟩, Finset.mem_univ _, ?_⟩
      change p (Fin.castLE hk ⟨(p.symm b).val, hlt⟩) = b
      have hh : Fin.castLE hk ⟨(p.symm b).val, hlt⟩ = p.symm b := Fin.ext rfl
      rw [hh]
      exact p.apply_symm_apply b
    have hjb : Fin.castLE hk j ≤ p.symm b := by
      exact (Nat.le_of_lt j.isLt).trans hkb
    have hsort := (Tuple.monotone_sort v) hjb
    simpa [p, E] using hsort
  · intro B R hR S hSR hS
    exact (hminimum S hS R hSR.symm).trans hR
