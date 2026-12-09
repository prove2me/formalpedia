-- Prove2me | solution 1 for AlmostLinearSSSPCore.pband_partition_conservation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:45:31.752118+00:00
-- url     : https://prove2.me/submissions/472b0f9e-a7bd-41da-a4cb-27ed7a6844ce

import Definitions.hex_0b.hex_0d.Def_AlmostLinearSSSPCore_8M7SSF

open AlmostLinearSSSPCore

theorem solution (N p : Nat) (band : Fin N → Fin p) :
    sumFin (fun b : Fin p => sumFin (fun v : Fin N => if band v = b then 1 else 0)) = N := by
  have hcomm : ∀ {m k : Nat} (M : Fin m → Fin k → Nat),
      sumFin (fun i => sumFin (fun j => M i j)) = sumFin (fun j => sumFin (fun i => M i j)) := by
    intro m k M
    have hzero : ∀ {q : Nat}, sumFin (fun _ : Fin q => (0 : Nat)) = 0 := by
      intro q; induction q with
      | zero => rfl
      | succ q ih => unfold sumFin; dsimp only; rw [ih]
    have hadd : ∀ {q : Nat} (f g : Fin q → Nat),
        sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
      intro q f g; induction q with
      | zero => rfl
      | succ q ih => unfold sumFin; dsimp only; rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]; omega
    induction m with
    | zero => exact hzero.symm
    | succ m ihm =>
      change sumFin (fun i : Fin m => sumFin (fun j => M i.castSucc j)) +
             sumFin (fun j => M (Fin.last m) j) =
             sumFin (fun j => sumFin (fun i : Fin m => M i.castSucc j) + M (Fin.last m) j)
      rw [ihm (fun i j => M i.castSucc j)]
      exact (hadd _ _).symm
  have hzero_all : ∀ {r : Nat} (f : Fin r → Nat), (∀ b, f b = 0) → sumFin f = 0 := by
    intro r
    induction r with
    | zero => intro f _; rfl
    | succ m ihm =>
      intro f hf
      unfold sumFin
      rw [ihm (fun b => f b.castSucc) (fun b => hf b.castSucc), hf (Fin.last m)]
  have hrow1 : ∀ (q : Nat) (target : Fin q),
      sumFin (fun b : Fin q => if target = b then 1 else 0) = 1 := by
    intro q
    induction q with
    | zero => intro target; exact Fin.elim0 target
    | succ q ih =>
      intro target
      unfold sumFin
      dsimp only
      by_cases hlast : target = Fin.last q
      · subst hlast
        have hz : sumFin (fun b : Fin q => if Fin.last q = b.castSucc then 1 else 0) = 0 := by
          apply hzero_all
          intro b
          have hne : Fin.last q ≠ b.castSucc := by
            intro heq; have hv := congrArg Fin.val heq; dsimp [Fin.last, Fin.castSucc] at hv; omega
          simp [hne]
        rw [hz]; simp
      · have hlt : target.val < q := by
          have := target.isLt
          have hne : target.val ≠ q := by intro hv; apply hlast; apply Fin.ext; exact hv
          omega
        let t' : Fin q := ⟨target.val, hlt⟩
        have hpre : sumFin (fun b : Fin q => if target = b.castSucc then 1 else 0) =
            sumFin (fun b : Fin q => if t' = b then 1 else 0) := by
          congr 1; funext b
          have hiff : (target = b.castSucc) ↔ (t' = b) := by
            constructor
            · intro heq
              have hv : target.val = b.val := congrArg Fin.val heq
              exact Fin.ext hv
            · intro heq
              have hv : target.val = b.val := congrArg Fin.val heq
              exact Fin.ext hv
          by_cases h : t' = b
          · have h2 := hiff.mpr h; simp [h, h2]
          · have h2 : target ≠ b.castSucc := fun hh => h (hiff.mp hh)
            simp [h, h2]
        rw [hpre, ih t']
        simp [hlast]
  have hsum1 : ∀ m : Nat, sumFin (fun _ : Fin m => (1 : Nat)) = m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => unfold sumFin; dsimp only; rw [ih]
  rw [hcomm]
  have hconst1 : sumFin (fun v : Fin N => sumFin (fun b : Fin p => if band v = b then 1 else 0)) =
      sumFin (fun _ : Fin N => (1 : Nat)) := by
    congr 1; funext v; exact hrow1 p (band v)
  rw [hconst1, hsum1 N]
