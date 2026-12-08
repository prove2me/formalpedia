-- Prove2me | solution 1 for DelegatedMenuCore.sumFin_lt_of_le_and_strict
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T08:00:17.532543+00:00
-- url     : https://prove2.me/submissions/b6a28260-4f19-4cb8-aa44-ce3ccd08524d

import Definitions.hex_21.hex_23.Def_DelegatedMenuCore_8D6VHG

open DelegatedMenuCore

theorem solution {n : Nat} (f g : Fin n → Int)
    (hle : ∀ i, f i ≤ g i) (k : Fin n) (hlt : f k < g k) :
    sumFin f < sumFin g := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    unfold sumFin
    by_cases hlast : k = Fin.last m
    · subst hlast
      have hpre : sumFin (fun i : Fin m => f i.castSucc) ≤ sumFin (fun i : Fin m => g i.castSucc) := by
        have hle_all : ∀ {r : Nat} (a b : Fin r → Int), (∀ i, a i ≤ b i) → sumFin a ≤ sumFin b := by
          intro r; induction r with
          | zero => intro a b _; unfold sumFin; omega
          | succ q ihq =>
            intro a b hab; unfold sumFin
            have h1 := ihq (fun i => a i.castSucc) (fun i => b i.castSucc) (fun i => hab i.castSucc)
            have h2 := hab (Fin.last q); omega
        exact hle_all _ _ (fun i => hle i.castSucc)
      omega
    · have hklt : k.val < m := by
        have := k.isLt
        have hne : k.val ≠ m := by intro hv; apply hlast; apply Fin.ext; exact hv
        omega
      let k' : Fin m := ⟨k.val, hklt⟩
      have hkcast : k'.castSucc = k := Fin.ext rfl
      have hstrict : f k'.castSucc < g k'.castSucc := by rw [hkcast]; exact hlt
      have hpre := ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => hle i.castSucc) k' hstrict
      have htail := hle (Fin.last m)
      omega
