-- Prove2me | solution 1 for Airr_80HVKY.PermanentCat0Cartier.cat0_hypercube_enflo_inequality
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:55:21.475619+00:00
-- url     : https://prove2.me/submissions/c8ff6b35-a6de-450c-b12b-85f44d3e119a

import Definitions.hex_fd.hex_38.Def_PermanentCat0Cartier_80HVKY
import Theorems.hex_6c.hex_3c.Thm_Airr_80HVKY_PermanentCat0Cartier_cubeSum_add
import Theorems.hex_36.hex_cc.Thm_Airr_80HVKY_PermanentCat0Cartier_cubeSum_antipode
import Theorems.hex_7d.hex_40.Thm_Airr_80HVKY_PermanentCat0Cartier_cubeSum_le
import Theorems.hex_34.hex_9c.Thm_Airr_80HVKY_PermanentCat0Cartier_fin_cases_antipode

open Airr_80HVKY.PermanentCat0Cartier Airr_80HVKY.PermanentCat0Cartier.CommRing Airr_80HVKY PermanentCat0Cartier CommRing

theorem solution {X : Type} (S : Cat0Space X) :
    ∀ (dim : Nat) (f : (Fin dim → Bool) → X),
      cubeAntipodal S dim f ≤ cubeDirichlet S dim f
  | 0, f => by
      unfold cubeAntipodal cubeDirichlet cubeSum
      have heq : antipode (fun i : Fin 0 => Fin.elim0 i) = (fun i : Fin 0 => Fin.elim0 i) := by
        funext i; exact Fin.elim0 i
      dsimp only
      rw [heq, S.d2_self]
      exact Int.le_refl 0
  | d + 1, f => by
      let f0 : (Fin d → Bool) → X := fun x => f (Fin.cases false x)
      let f1 : (Fin d → Bool) → X := fun x => f (Fin.cases true x)
      have ih0 := solution S d f0
      have ih1 := solution S d f1
      -- Expand cubeAntipodal S (d + 1) f as cubeSum d (fun x => d2(f0 x, f1 (¬x)) + d2(f1 x, f0 (¬x)))
      have hant : cubeAntipodal S (d + 1) f
                = cubeSum d (fun x => S.d2 (f0 x) (f1 (antipode x)) + S.d2 (f1 x) (f0 (antipode x))) := by
        unfold cubeAntipodal
        simp only [cubeSum]
        have hf0 : (fun x => S.d2 (f (Fin.cases false x)) (f (antipode (Fin.cases false x))))
                 = (fun x => S.d2 (f0 x) (f1 (antipode x))) := by
          funext x; rw [fin_cases_antipode]; rfl
        have hf1 : (fun x => S.d2 (f (Fin.cases true x)) (f (antipode (Fin.cases true x))))
                 = (fun x => S.d2 (f1 x) (f0 (antipode x))) := by
          funext x; rw [fin_cases_antipode]; rfl
        rw [hf0, hf1, ← cubeSum_add]
      -- Apply Reshetnyak 4-point inequality pointwise to (a = f0 x, b = f1 x, c = f1 (¬x), d = f0 (¬x)):
      --   d2(f0 x, f1 (¬x)) + d2(f1 x, f0 (¬x))
      --   <= d2(f0 x, f1 x) + d2(f1 x, f1 (¬x)) + d2(f1 (¬x), f0 (¬x)) + d2(f0 (¬x), f0 x)
      have hpt : ∀ x : Fin d → Bool,
          S.d2 (f0 x) (f1 (antipode x)) + S.d2 (f1 x) (f0 (antipode x))
          ≤ (S.d2 (f0 x) (f0 (antipode x)) + S.d2 (f1 x) (f1 (antipode x))) +
            (S.d2 (f0 x) (f1 x) + S.d2 (f1 (antipode x)) (f0 (antipode x))) := by
        intro x
        have h4 := S.reshetnyak_4pt (f0 x) (f1 x) (f1 (antipode x)) (f0 (antipode x))
        rw [S.d2_symm (f0 (antipode x)) (f0 x)] at h4
        omega
      have hsum := cubeSum_le d _ _ hpt
      rw [← hant] at hsum
      rw [cubeSum_add, cubeSum_add, cubeSum_add] at hsum
      -- Note cubeSum d (fun x => d2(f1 (¬x), f0 (¬x))) = cubeSum d (fun x => d2(f1 x, f0 x)) by cubeSum_antipode!
      have hflip := cubeSum_antipode d (fun x => S.d2 (f1 x) (f0 x))
      have hcross : cubeSum d (fun x => S.d2 (f0 x) (f1 x) + S.d2 (f1 x) (f0 x))
                  = cubeSum d (fun x => S.d2 (f0 x) (f1 x)) + cubeSum d (fun x => S.d2 (f1 x) (f0 x)) :=
        cubeSum_add d _ _
      unfold cubeDirichlet
      change cubeAntipodal S (d + 1) f ≤ cubeDirichlet S d f0 + cubeDirichlet S d f1 + cubeSum d (fun x => S.d2 (f0 x) (f1 x) + S.d2 (f1 x) (f0 x))
      unfold cubeAntipodal at ih0 ih1
      omega
