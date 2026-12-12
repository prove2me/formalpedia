-- Prove2me | solution 1 for SetColoringErdosGyarfasSharp.unionCardFin_pair_overlap_le
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:00:07.767975+00:00
-- url     : https://prove2.me/submissions/977c322c-4922-48cf-8657-cd332b01c051

import Definitions.hex_5e.hex_c2.Def_SetColoringErdosGyarfasSharpComplete_9XZARR

open SetColoringErdosGyarfasSharp
theorem solution {n : Nat} (e1 e2 : Fin n → Bool) (v0 : Fin n)
    (he1 : countFin n e1 = 4) (he2 : countFin n e2 = 4)
    (hv1 : e1 v0 = true) (hv2 : e2 v0 = true) :
    unionCardFin [e1, e2] ≤ 7 := by
  have hmono : ∀ (m : Nat) (f g : Nat → Nat), (∀ i, i < m → f i ≤ g i) → sumNat m f ≤ sumNat m g := by
    intro m f g h
    induction m with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      simp only [sumNat]
      have := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
      have := h k (Nat.lt_succ_self k)
      omega
  have hor : ∀ (p q : Fin n → Bool), countFin n (fun v => p v || q v) ≤ countFin n p + countFin n q := by
    intro p q
    unfold countFin sumFin
    rw [← sumNat_add]
    apply hmono
    intro i hi
    simp only [hi, ↓reduceDIte]
    by_cases h1 : p ⟨i, hi⟩ = true <;> by_cases h2 : q ⟨i, hi⟩ = true <;> simp_all
  have hind : sumNat n (fun i => if i = v0.val then 1 else 0) = 1 := sumNat_indicator_eq n v0.val 1 v0.isLt
  have key : countFin n (fun v => e1 v || e2 v) + sumNat n (fun i => if i = v0.val then 1 else 0) ≤ countFin n e1 + countFin n e2 := by
    unfold countFin sumFin
    rw [← sumNat_add, ← sumNat_add]
    apply hmono
    intro i hi
    simp only [hi, ↓reduceDIte]
    by_cases hv : i = v0.val
    · have hf : (⟨i, hi⟩ : Fin n) = v0 := Fin.ext hv
      have p1 : e1 ⟨i, hi⟩ = true := hf ▸ hv1
      have p2 : e2 ⟨i, hi⟩ = true := hf ▸ hv2
      simp [p1, p2, hv, hv1, hv2]
    · simp only [hv, ↓reduceIte]
      by_cases h1 : e1 ⟨i, hi⟩ = true <;> by_cases h2 : e2 ⟨i, hi⟩ = true <;> simp_all
  rw [hind] at key
  have e : unionMemFin [e1, e2] = fun v => e1 v || e2 v := by funext v; simp [unionMemFin]
  unfold unionCardFin; rw [e]; omega
