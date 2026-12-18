-- Prove2me | solution 1 for Lu2026OA.cor_cyclic
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:39:22.153924+00:00
-- url     : https://prove2.me/submissions/fe25a454-441f-4035-93e8-53ca045d406c

import Theorems.hex_3a.hex_3a.Thm_Lu2026OA_thm_dm
import Theorems.hex_a1.hex_2d.Thm_Lu2026OA_lem_necessary_card
import Theorems.hex_a0.hex_5c.Thm_Lu2026OA_lem_necessary_inv

open Lu2026OA

private lemma slopes (v : ℕ) [NeZero v] (ho : Odd v) (ht : ¬ 3 ∣ v) : HasDMAdder (ZMod v) := by
  have h2 : IsUnit (2 : ZMod v) := by
    simpa using (ZMod.isUnit_iff_coprime 2 v).mpr (Nat.coprime_two_left.mpr ho)
  have h3 : IsUnit (3 : ZMod v) := by
    simpa using (ZMod.isUnit_iff_coprime 3 v).mpr (Nat.prime_three.coprime_iff_not_dvd.mpr ht)
  have h4 : IsUnit (4 : ZMod v) := by convert h2.mul h2 using 1; norm_num
  let a : Fin 4 → ZMod v := ![0,1,2,3]
  let b : Fin 4 → ZMod v := ![0,1,3,4]
  let D (i : Fin 4) (t : ZMod v) := a i * t
  have chk (c : Fin 4 → ZMod v) (hc : ∀ i j, i ≠ j → IsUnit (c i - c j)) :
      IsDiffMatrix 4 (fun i x => c i * x) := by
    intro i j hij
    simp_rw [← sub_mul]
    exact (Finite.injective_iff_bijective).mp (hc i j hij).mul_right_injective
  have eq : withAdder D id = fun i t => b i * t := by
    funext i t
    fin_cases i <;> norm_num [withAdder, D, a, b] <;> ring
  refine ⟨D,id,chk a ?_,Function.bijective_id,eq.symm ▸ chk b ?_⟩ <;>
    intro i j h <;> fin_cases i <;> fin_cases j <;>
    norm_num at h <;> norm_num [a,b,h2,h3,h4]

private lemma even_obstruction (v : ℕ) [NeZero v] (hv : 2 ≤ v) (h : ¬ Odd v) :
    ∃! z : ZMod v, addOrderOf z = 2 := by
  have ev : v = 2 * (v/2) := by rw [Nat.odd_iff] at h; omega
  let z : ZMod v := ↑(v/2)
  have hz : z.val = v/2 := ZMod.val_natCast_of_lt (by omega)
  have twice (a : ZMod v) : 2 • a = 0 ↔ (a.val + a.val) % v = 0 := by
    rw [two_smul, ← ZMod.val_eq_zero, ZMod.val_add]
  refine ⟨z,addOrderOf_eq_prime ((twice z).mpr (by rw [hz,←two_mul,←ev,Nat.mod_self]))
    (by intro e; have := (ZMod.val_eq_zero z).mpr e; omega),?_⟩
  intro a ha
  have hn : a.val ≠ 0 := by
    intro he
    rw [(ZMod.val_eq_zero a).mp he, addOrderOf_zero] at ha
    contradiction
  have hlt := ZMod.val_lt a
  have hm := (twice a).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [ha]))
  apply ZMod.val_injective v
  rw [hz]
  by_cases hs : a.val + a.val < v
  · rw [Nat.mod_eq_of_lt hs] at hm; omega
  · rw [Nat.mod_eq_sub_mod (by omega : a.val + a.val ≥ v), Nat.mod_eq_of_lt (by omega)] at hm
    omega

theorem solution (v : ℕ) (hv : 2 ≤ v) (h9 : ¬ 9 ∣ v) :
    HasDMAdder (ZMod v) ↔ Odd v ∧ 5 ≤ v := by
  let : NeZero v := ⟨by omega⟩
  constructor
  · rintro ⟨D,w,hD,_⟩
    have ho : Odd v := by
      by_contra h
      exact lem_necessary_inv (even_obstruction v hv h) ⟨D,hD⟩
    have hc := lem_necessary_card (by simpa using hv : 2 ≤ Fintype.card (ZMod v)) D hD
    rw [ZMod.card] at hc
    exact ⟨ho,by rw [Nat.odd_iff] at ho;omega⟩
  · rintro ⟨ho,h5⟩
    by_cases h3 : 3 ∣ v
    · obtain ⟨s,rfl⟩ := h3
      have hs := Nat.odd_iff.mp ho
      apply thm_dm s (by omega)
      rw [show 6 = 2*3 by rfl, Nat.coprime_mul_iff_right, Nat.coprime_comm, Nat.coprime_two_left,
        Nat.odd_iff, Nat.coprime_comm, Nat.prime_three.coprime_iff_not_dvd]
      omega
    exact slopes v ho h3