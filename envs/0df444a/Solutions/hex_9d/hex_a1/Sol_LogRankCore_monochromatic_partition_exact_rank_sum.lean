-- Prove2me | solution 1 for LogRankCore.monochromatic_partition_exact_rank_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:11:31.262489+00:00
-- url     : https://prove2.me/submissions/f5835c45-7b88-4bc4-856e-b038f8b34a38

import Definitions.hex_ed.hex_ff.Def_LogRankCore_95WSCZ

open LogRankCore

theorem solution {X Y : Type} {t : Nat}
    (M : X → Y → Bool) (A : Fin t → X → Bool) (B : Fin t → Y → Bool)
    (hcover1 : ∀ x y, M x y = true →
      ∃ k0 : Fin t, (A k0 x = true ∧ B k0 y = true) ∧
        ∀ k : Fin t, A k x = true → B k y = true → k = k0)
    (hcover0 : ∀ x y, M x y = false →
      ∀ k : Fin t, ¬ (A k x = true ∧ B k y = true)) :
    ∀ x y, (if M x y then (1 : Int) else 0) = sumFin (fun k => rectInd (A k) (B k) x y) := by
  -- Helper: sumFin of all zeros is 0
  have hsum_zero : ∀ {m : Nat} (f : Fin m → Int), (∀ k, f k = 0) → sumFin f = 0 := by
    intro m
    induction m with
    | zero => intros; rfl
    | succ m ih =>
      intro f hf
      unfold sumFin
      rw [ih (fun k => f k.castSucc) (fun k => hf k.castSucc), hf (Fin.last m)]
      omega
  -- Helper: sumFin of a single 1 at k0 and 0 elsewhere equals 1
  have hsum_one : ∀ {m : Nat} (f : Fin m → Int) (k0 : Fin m),
      f k0 = 1 → (∀ k, k ≠ k0 → f k = 0) → sumFin f = 1 := by
    intro m
    induction m with
    | zero => intro _ k0; exact Fin.elim0 k0
    | succ m ih =>
      intro f k0 hk0 hrest
      unfold sumFin
      by_cases hlast : k0 = Fin.last m
      · subst hlast
        have hz : sumFin (fun k : Fin m => f k.castSucc) = 0 := by
          apply hsum_zero
          intro k
          apply hrest k.castSucc
          intro heq
          have hv := congrArg Fin.val heq
          dsimp [Fin.castSucc, Fin.last] at hv
          omega
        rw [hz, hk0]; omega
      · have hlt : k0.val < m := by
          have hklt := k0.isLt
          have hne : k0.val ≠ m := by
            intro hv; apply hlast; apply Fin.ext; exact hv
          omega
        let k0' : Fin m := ⟨k0.val, hlt⟩
        have hk0_eq : k0'.castSucc = k0 := by apply Fin.ext; rfl
        have h1 : sumFin (fun k : Fin m => f k.castSucc) = 1 := by
          apply ih (fun k => f k.castSucc) k0'
          · rw [hk0_eq]; exact hk0
          · intro k hkne
            apply hrest k.castSucc
            intro heq
            apply hkne
            apply Fin.ext
            have hv := congrArg Fin.val heq
            dsimp [Fin.castSucc, k0'] at hv
            exact hv
        have h2 : f (Fin.last m) = 0 := hrest (Fin.last m) (fun h => hlast h.symm)
        rw [h1, h2]; omega
  intro x y
  cases hM : M x y
  · simp only [Bool.false_eq_true, ↓reduceIte]
    symm
    apply hsum_zero
    intro k
    unfold rectInd
    have hno := hcover0 x y hM k
    cases hA : A k x <;> cases hB : B k y <;> simp_all
  · simp only [↓reduceIte]
    symm
    rcases hcover1 x y hM with ⟨k0, ⟨hA0, hB0⟩, huniq⟩
    apply hsum_one _ k0
    · unfold rectInd; simp [hA0, hB0]
    · intro k hkne
      unfold rectInd
      cases hA : A k x <;> cases hB : B k y <;> simp
      exact absurd (huniq k hA hB) hkne
