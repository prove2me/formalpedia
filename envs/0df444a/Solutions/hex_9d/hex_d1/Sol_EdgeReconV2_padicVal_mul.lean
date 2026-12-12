-- Prove2me | solution 1 for EdgeReconV2.padicVal_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:27:29.743526+00:00
-- url     : https://prove2.me/submissions/65014d21-2f7a-4f32-b370-36cbbdd596d5

import Definitions.hex_06.hex_59.Def_EdgeReconV2_96PV85
import Theorems.hex_6b.hex_71.Thm_EdgeReconV2_padicVal_dvd_self

open EdgeReconV2 EdgeReconV2.Perm

theorem solution {p : Nat} (hp : IsPrime p) (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    padicVal p hp.1 (a * b) = padicVal p hp.1 a + padicVal p hp.1 b := by
  have ⟨ha1, ha2⟩ := padicVal_dvd_self p hp.1 a ha
  have ⟨hb1, hb2⟩ := padicVal_dvd_self p hp.1 b hb
  have ⟨hab1, hab2⟩ := padicVal_dvd_self p hp.1 (a * b) (Nat.mul_pos ha hb)
  -- First, p^(va + vb) ∣ a * b
  have hge : padicVal p hp.1 a + padicVal p hp.1 b ≤ padicVal p hp.1 (a * b) := by
    rcases ha1 with ⟨qa, hqa⟩
    rcases hb1 with ⟨qb, hqb⟩
    have hdvd : p ^ (padicVal p hp.1 a + padicVal p hp.1 b) ∣ a * b := by
      refine ⟨qa * qb, ?_⟩
      rw [Nat.pow_add]
      calc a * b = (p ^ padicVal p hp.1 a * qa) * (p ^ padicVal p hp.1 b * qb) := by rw [← hqa, ← hqb]
        _ = p ^ padicVal p hp.1 a * (qa * (p ^ padicVal p hp.1 b * qb)) := Nat.mul_assoc _ _ _
        _ = p ^ padicVal p hp.1 a * (p ^ padicVal p hp.1 b * (qa * qb)) := by
            congr 1; rw [← Nat.mul_assoc, Nat.mul_comm qa (p ^ _), Nat.mul_assoc]
        _ = p ^ padicVal p hp.1 a * p ^ padicVal p hp.1 b * (qa * qb) := (Nat.mul_assoc _ _ _).symm
    by_cases h : padicVal p hp.1 a + padicVal p hp.1 b ≤ padicVal p hp.1 (a * b)
    · exact h
    · have hgt : padicVal p hp.1 (a * b) + 1 ≤ padicVal p hp.1 a + padicVal p hp.1 b := by omega
      have hpow_dvd : p ^ (padicVal p hp.1 (a * b) + 1) ∣ p ^ (padicVal p hp.1 a + padicVal p hp.1 b) :=
        ⟨p ^ (padicVal p hp.1 a + padicVal p hp.1 b - (padicVal p hp.1 (a * b) + 1)), by
          rw [← Nat.pow_add]; congr 1; omega⟩
      exact False.elim (hab2 (Nat.dvd_trans hpow_dvd hdvd))
  -- Second, ¬ (p^(va + vb + 1) ∣ a * b) by Euclid's lemma on qa * qb!
  have hle : padicVal p hp.1 (a * b) ≤ padicVal p hp.1 a + padicVal p hp.1 b := by
    by_cases h : padicVal p hp.1 (a * b) ≤ padicVal p hp.1 a + padicVal p hp.1 b
    · exact h
    · have hgt : padicVal p hp.1 a + padicVal p hp.1 b + 1 ≤ padicVal p hp.1 (a * b) := by omega
      have hpow_dvd : p ^ (padicVal p hp.1 a + padicVal p hp.1 b + 1) ∣ p ^ padicVal p hp.1 (a * b) :=
        ⟨p ^ (padicVal p hp.1 (a * b) - (padicVal p hp.1 a + padicVal p hp.1 b + 1)), by
          rw [← Nat.pow_add]; congr 1; omega⟩
      have hdvd_ab := Nat.dvd_trans hpow_dvd hab1
      rcases ha1 with ⟨qa, hqa⟩
      rcases hb1 with ⟨qb, hqb⟩
      rcases hdvd_ab with ⟨q, hq⟩
      have hp_pos : 0 < p ^ (padicVal p hp.1 a + padicVal p hp.1 b) := Nat.pow_pos (by have := hp.1; omega)
      have hq_eq : p ^ (padicVal p hp.1 a + padicVal p hp.1 b) * (qa * qb) =
                   p ^ (padicVal p hp.1 a + padicVal p hp.1 b) * (p * q) := by
        have hL : p ^ (padicVal p hp.1 a + padicVal p hp.1 b) * (qa * qb) = a * b := by
          rw [Nat.pow_add]
          calc p ^ padicVal p hp.1 a * p ^ padicVal p hp.1 b * (qa * qb)
              = p ^ padicVal p hp.1 a * (p ^ padicVal p hp.1 b * (qa * qb)) := Nat.mul_assoc _ _ _
            _ = p ^ padicVal p hp.1 a * (qa * (p ^ padicVal p hp.1 b * qb)) := by
                congr 1; rw [← Nat.mul_assoc, Nat.mul_comm (p ^ _) qa, Nat.mul_assoc]
            _ = (p ^ padicVal p hp.1 a * qa) * (p ^ padicVal p hp.1 b * qb) := (Nat.mul_assoc _ _ _).symm
            _ = a * b := by rw [← hqa, ← hqb]
        rw [hL, hq, Nat.pow_succ, Nat.mul_assoc]
      have hqaqb : p ∣ qa * qb := ⟨q, Nat.eq_of_mul_eq_mul_left hp_pos hq_eq⟩
      cases hp.2 qa qb hqaqb with
      | inl hpa =>
        rcases hpa with ⟨r, hr⟩
        exact False.elim (ha2 ⟨r, by
          calc a = p ^ padicVal p hp.1 a * qa := hqa
            _ = p ^ padicVal p hp.1 a * (p * r) := by rw [hr]
            _ = p ^ (padicVal p hp.1 a + 1) * r := by rw [Nat.pow_succ, Nat.mul_assoc]⟩)
      | inr hpb =>
        rcases hpb with ⟨r, hr⟩
        exact False.elim (hb2 ⟨r, by
          calc b = p ^ padicVal p hp.1 b * qb := hqb
            _ = p ^ padicVal p hp.1 b * (p * r) := by rw [hr]
            _ = p ^ (padicVal p hp.1 b + 1) * r := by rw [Nat.pow_succ, Nat.mul_assoc]⟩)
  exact Nat.le_antisymm hle hge
