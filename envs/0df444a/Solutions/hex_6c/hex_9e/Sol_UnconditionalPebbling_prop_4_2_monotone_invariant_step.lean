-- Prove2me | solution 1 for UnconditionalPebbling.prop_4_2_monotone_invariant_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:00:43.585031+00:00
-- url     : https://prove2.me/submissions/c205b232-794d-4e73-9472-97d00bbc6af3

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV
import Theorems.hex_16.hex_2c.Thm_UnconditionalPebbling_natSum_add
import Theorems.hex_f3.hex_48.Thm_UnconditionalPebbling_natSum_congr
import Theorems.hex_79.hex_8e.Thm_UnconditionalPebbling_natSum_le_of_le
import Theorems.hex_80.hex_85.Thm_UnconditionalPebbling_natSum_single
import Theorems.hex_3d.hex_c6.Thm_UnconditionalPebbling_prop_4_2_indep_potential_step

open UnconditionalPebbling

theorem solution {n : Nat} {G : SimpleGraph n}
    (I : Nat → Bool) (hind : ∀ u v, u < n → v < n → G.adj u v → I u = true → I v = false)
    {c c' : Config} (hs : PebStep G c c') :
    indepWeight n I c' + 3 * evenInI n I c' ≤ indepWeight n I c + 3 * evenInI n I c := by
  have hne : hs.u ≠ hs.v := fun h => G.loopless hs.u (h ▸ hs.hadj)
  have hstep := prop_4_2_indep_potential_step I hind hs
  rcases hstep with ⟨huI, hW⟩ | ⟨huI, hvI, hW⟩ | ⟨huI, hvI, hW⟩
  · -- `u ∈ I`, `v ∉ I`: parity of EVERY vertex in `I` is UNCHANGED!
    have hvI : I hs.v = false := hind hs.u hs.v hs.hu hs.hv hs.hadj huI
    have hE : evenInI n I c' = evenInI n I c := by
      unfold evenInI
      apply natSum_congr; intro i hi
      rw [hs.heq i hi]; unfold moveCfg
      by_cases hiu : i = hs.u
      · subst hiu; simp only [↓reduceIte, huI]
        have hpar : (c hs.u - 2) % 2 = c hs.u % 2 := by have := hs.hge; omega
        rw [hpar]
      · by_cases hiv : i = hs.v
        · subst hiv; simp [hiu, hvI]
        · simp [hiu, hiv]
    omega
  · -- `u ∉ I`, `v ∈ I`: only `v` changes parity in `I`, so `evenInI c' ≤ evenInI c + 1`!
    have hE : evenInI n I c' ≤ evenInI n I c + 1 := by
      unfold evenInI
      have hle : natSum n (fun i => if I i = true ∧ c' i % 2 = 0 then 1 else 0) ≤
          natSum n (fun i => (if I i = true ∧ c i % 2 = 0 then 1 else 0) + (if i = hs.v then 1 else 0)) := by
        apply natSum_le_of_le; intro i hi
        rw [hs.heq i hi]; unfold moveCfg
        by_cases hiv : i = hs.v
        · subst hiv; simp [hne.symm, hvI]; split <;> split <;> omega
        · by_cases hiu : i = hs.u
          · subst hiu; simp [huI, hiv]
          · simp [hiu, hiv]
      rw [natSum_add, natSum_single n hs.v 1 hs.hv] at hle
      exact hle
    omega
  · -- `u ∉ I`, `v ∉ I`: `I` completely untouched!
    have hE : evenInI n I c' = evenInI n I c := by
      unfold evenInI
      apply natSum_congr; intro i hi
      rw [hs.heq i hi]; unfold moveCfg
      by_cases hiu : i = hs.u
      · subst hiu; simp [huI]
      · by_cases hiv : i = hs.v
        · subst hiv; simp [hiu, hvI]
        · simp [hiu, hiv]
    omega
