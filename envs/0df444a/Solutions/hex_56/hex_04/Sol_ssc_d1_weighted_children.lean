-- Prove2me | solution 1 for ssc_d1_weighted_children
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:35.928617+00:00
-- url     : https://prove2.me/submissions/d3df92e9-811d-4b33-ae6a-41226d60b005

import Definitions.hex_c5.hex_25.Def_SscModes
import Theorems.hex_c9.hex_25.Thm_ssc_d1_mode_children


theorem solution {R : Type} [CommSemiring R] {r : ℕ} {b : Fin r → ℕ}
    {m : Fin r → Fin r → ℕ} (P : Ssc.D1.Rows (R := R) b m)
    (L : Ssc.D1.SourceForms (R := R) b m) (w : ∀ t s, Fin (m t s) → ℕ)
    (p : ℕ) (precision : (2:R)^p = 0) :
    Ssc.D1.groupsValue P (fun t s z v => (2:R)^(w t s z)*L t s z v) =
      (Finset.univ.filter (fun β : Ssc.D1.Tuple P => Ssc.D1.tupleWeight w β < p)).sum
        (fun β => (2:R)^(Ssc.D1.tupleWeight w β) * Finset.univ.prod (Ssc.D1.childValue P L β)) := by
  classical
  let scaled : Ssc.D1.SourceForms (R := R) b m := fun t s z v => (2:R)^(w t s z) * L t s z v
  have child (β : Ssc.D1.Tuple P) (s : Fin r) :
      Ssc.D1.childValue P scaled β s =
        (2:R)^(Ssc.D1.sourceWeight w β s) * Ssc.D1.childValue P L β s := by
    unfold Ssc.D1.childValue
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    have powers : Finset.univ.prod (fun t => Finset.univ.prod (fun z : Fin (m t s) =>
          (scaled t s z v) ^ ((β t).val ⟨s,z⟩))) =
        (2:R)^(Ssc.D1.sourceWeight w β s) * Finset.univ.prod (fun t =>
          Finset.univ.prod (fun z : Fin (m t s) => (L t s z v)^((β t).val ⟨s,z⟩))) := by
      dsimp only [scaled]
      simp_rw [mul_pow, ← pow_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      rfl
    rw [powers]
    ac_rfl
  have parent (β : Ssc.D1.Tuple P) : Finset.univ.prod (Ssc.D1.childValue P scaled β) =
      (2:R)^(Ssc.D1.tupleWeight w β) * Finset.univ.prod (Ssc.D1.childValue P L β) := by
    simp_rw [Finset.prod_congr rfl (fun s _ => child β s), Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
    rfl
  change Ssc.D1.groupsValue P scaled = _
  rw [ssc_d1_mode_children, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro β _
  rw [parent]
  split
  · rfl
  · rename_i heavy
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt heavy)
    rw [hj, pow_add, precision, zero_mul, zero_mul]
