-- Prove2me | solution 1 for MatchVec3.lemma_2_3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T10:41:04.04391+00:00
-- url     : https://prove2.me/submissions/475ebf45-b4dc-4818-8e74-78c9aa1ba036

import Mathlib
import Definitions.hex_2e.hex_7c.Def_MatchVec3_IsMVFamily
import Definitions.hex_f4.hex_7e.Def_MatchVec3_IsRestricted
import Definitions.hex_c1.hex_22.Def_MatchVec3_reduceList
import Definitions.hex_3c.hex_e4.Def_MatchVec3_ResidueStructure
import Definitions.hex_e2.hex_b6.Def_MatchVec3_OffDiagIn

set_option autoImplicit false

namespace MatchVec3

lemma witness {m n K : ℕ} (hm : m ≠ 0) (U V : Fin K → Fin n → ZMod m) (hfam : IsMVFamily U V)
    (hmin : ∀ d (hd : d ∣ m), d ≠ m → ¬ IsMVFamily (reduceList hd U) (reduceList hd V))
    (r : ℕ) (hr : r.Prime) (hrm : r ∣ m) :
    ∃ i j, i ≠ j ∧ (m / r) ∣ (U i ⬝ᵥ V j).val := by
  haveI : NeZero m := ⟨hm⟩
  have hd : m / r ∣ m := Nat.div_dvd_of_dvd hrm
  have hlt : m / r < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm) hr.one_lt
  have hmr := hmin (m / r) hd hlt.ne
  by_contra hcon
  apply hmr
  have hdot : ∀ i j, reduceList hd U i ⬝ᵥ reduceList hd V j =
      ZMod.castHom hd (ZMod (m / r)) (U i ⬝ᵥ V j) := fun i j =>
    (RingHom.map_dotProduct (ZMod.castHom hd (ZMod (m / r))) _ _).symm
  refine ⟨fun i => by rw [hdot, hfam.1, map_zero], fun i j hij => ?_⟩
  rw [hdot, ZMod.castHom_apply, ZMod.cast_eq_val, Ne, CharP.cast_eq_zero_iff (ZMod (m / r)) (m / r)]
  exact fun h => hcon ⟨i, j, hij, h⟩

/-- `m/p ∣ x` and `m/q ∣ x` for distinct primes `p, q ∣ m` give `m ∣ x`. -/
lemma dvd_of_two {m p q x : ℕ} (hm : m ≠ 0) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpm : p ∣ m) (hqm : q ∣ m) (h1 : m / p ∣ x) (h2 : m / q ∣ x) : m ∣ x := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  obtain ⟨t, ht⟩ := hcop.mul_dvd_of_dvd_of_dvd hpm hqm
  have ht0 : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h; simp at ht; exact absurd ht hm
    · exact h
  have e1 : m / p = q * t := by rw [ht, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
  have e2 : m / q = p * t := by
    rw [ht, mul_comm p q, mul_assoc, Nat.mul_div_cancel_left _ hq.pos]
  rw [e2] at h2
  obtain ⟨y, rfl⟩ := h2
  rw [e1] at h1
  have h3 : q ∣ p * y := by
    have : q * t ∣ t * (p * y) := by rw [show p * t * y = t * (p * y) by ring] at h1; exact h1
    rw [mul_comm q t] at this
    exact (Nat.mul_dvd_mul_iff_left ht0).mp this
  have h4 : q ∣ y := (Nat.Coprime.dvd_of_dvd_mul_left hcop.symm h3)
  obtain ⟨s, rfl⟩ := h4
  rw [ht]
  exact ⟨s, by ring⟩

lemma val_ne_zero_of_ne {m : ℕ} [NeZero m] (x : ZMod m) (hx : x ≠ 0) : ¬ m ∣ x.val := by
  intro h
  have hlt := ZMod.val_lt x
  have h0 : x.val = 0 := Nat.eq_zero_of_dvd_of_lt h hlt
  exact hx ((ZMod.val_eq_zero x).mp h0)

theorem lemma_2_3' {m n K : ℕ} (hm : m ≠ 0) (hK : 2 ≤ K) (U V : Fin K → Fin n → ZMod m)
    (hfam : IsMVFamily U V) (hres : IsRestricted 3 U V)
    (hmin : ∀ d (hd : d ∣ m), d ≠ m → ¬ IsMVFamily (reduceList hd U) (reduceList hd V)) :
    IsPrimePow m ∨
      ∃ (p q a b : ℕ) (α β : ZMod m), ResidueStructure m p q a b α β ∧ OffDiagIn U V α β := by
  classical
  haveI : NeZero m := ⟨hm⟩
  by_cases hpp : IsPrimePow m
  · exact Or.inl hpp
  right
  let i0 : Fin K := ⟨0, by omega⟩
  let i1 : Fin K := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hm1 : m ≠ 1 := by
    rintro rfl
    exact hfam.2 i0 i1 hi01 (Subsingleton.elim _ _)
  have hp0 := Nat.minFac_prime hm1
  have hp0m := Nat.minFac_dvd m
  obtain ⟨q0, hq0, hq0m, hq0ne⟩ : ∃ q0, q0.Prime ∧ q0 ∣ m ∧ q0 ≠ m.minFac := by
    by_contra hne
    apply hpp
    rw [isPrimePow_iff_unique_prime_dvd]
    refine ⟨m.minFac, ⟨hp0, hp0m⟩, fun r hr => ?_⟩
    by_contra hrne
    exact hne ⟨r, hr.1, hr.2, hrne⟩
  -- order the two primes
  obtain ⟨p, q, hp, hq, hpm, hqm, hpq⟩ : ∃ p q, p.Prime ∧ q.Prime ∧ p ∣ m ∧ q ∣ m ∧ p < q := by
    rcases lt_or_gt_of_ne hq0ne with h | h
    · exact ⟨q0, m.minFac, hq0, hp0, hq0m, hp0m, h⟩
    · exact ⟨m.minFac, q0, hp0, hq0, hp0m, hq0m, h⟩
  have hpq' : p ≠ q := hpq.ne
  obtain ⟨ip, jp, hijp, hwp⟩ := witness hm U V hfam hmin p hp hpm
  obtain ⟨iq, jq, hijq, hwq⟩ := witness hm U V hfam hmin q hq hqm
  set β := U ip ⬝ᵥ V jp with hβ
  set α := U iq ⬝ᵥ V jq with hα
  have hα0 : α ≠ 0 := hfam.2 _ _ hijq
  have hβ0 : β ≠ 0 := hfam.2 _ _ hijp
  have hαβ : α ≠ β := by
    intro h
    apply val_ne_zero_of_ne α hα0
    exact dvd_of_two hm hp hq hpq' hpm hqm (h ▸ hwp) hwq
  -- every off-diagonal value is α or β
  have hoff : OffDiagIn U V α β := by
    intro i j hij
    by_contra hcon
    rw [not_or] at hcon
    have hw0 : U i ⬝ᵥ V j ≠ 0 := hfam.2 _ _ hij
    have hsub : ({0, α, β, U i ⬝ᵥ V j} : Finset (ZMod m)) ⊆
        Finset.univ.image fun p : Fin K × Fin K => U p.1 ⬝ᵥ V p.2 := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rcases hz with rfl | rfl | rfl | rfl
      · exact ⟨(i0, i0), hfam.1 i0⟩
      · exact ⟨(iq, jq), rfl⟩
      · exact ⟨(ip, jp), rfl⟩
      · exact ⟨(i, j), rfl⟩
    have hcard : ({0, α, β, U i ⬝ᵥ V j} : Finset (ZMod m)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
      · exact fun h => hcon.2 h.symm
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hαβ, fun h => hcon.1 h.symm⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hα0.symm, hβ0.symm, hw0.symm⟩
    have := Finset.card_le_card hsub
    unfold IsRestricted at hres
    omega
  -- only p and q divide m
  have honly : ∀ r, r.Prime → r ∣ m → r = p ∨ r = q := by
    intro r hr hrm
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨ir, jr, hijr, hwr⟩ := witness hm U V hfam hmin r hr hrm
    rcases hoff ir jr hijr with h | h
    · rw [h] at hwr
      exact val_ne_zero_of_ne α hα0 (dvd_of_two hm hr hq hcon.2 hrm hqm hwr hwq)
    · rw [h] at hwr
      exact val_ne_zero_of_ne β hβ0 (dvd_of_two hm hr hp hcon.1 hrm hpm hwr hwp)
  set a := m.factorization p
  set b := m.factorization q
  have hmeq : m = p ^ a * q ^ b := by
    have h1 := Nat.prod_factorization_pow_eq_self hm
    have hsupp : m.factorization.support ⊆ {p, q} := by
      intro r hr
      rw [Nat.support_factorization, Nat.mem_primeFactors] at hr
      rcases honly r hr.1 hr.2.1 with h | h <;> simp [h]
    rw [Finsupp.prod_of_support_subset _ hsupp _ (fun i _ => pow_zero i),
      Finset.prod_pair hpq'] at h1
    exact h1.symm
  have ha : 1 ≤ a := (hp.dvd_iff_one_le_factorization hm).mp hpm
  have hb : 1 ≤ b := (hq.dvd_iff_one_le_factorization hm).mp hqm
  have hmq : m / q = p ^ a * q ^ (b - 1) := by
    rw [hmeq]
    apply Nat.div_eq_of_eq_mul_left hq.pos
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hb]
  have hmp : m / p = p ^ (a - 1) * q ^ b := by
    rw [hmeq]
    apply Nat.div_eq_of_eq_mul_left hp.pos
    rw [mul_right_comm, ← pow_succ, Nat.sub_add_cancel ha]
  have hcop : Nat.Coprime (p ^ a) (q ^ b) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hq).mpr hpq')
  refine ⟨p, q, a, b, α, β, ⟨hp, hq, hpq, ha, hb, hmeq, hmq ▸ hwq, ?_, hmp ▸ hwp, ?_⟩, hoff⟩
  · intro h
    apply val_ne_zero_of_ne α hα0
    have h' := hcop.mul_dvd_of_dvd_of_dvd ((Dvd.intro _ rfl).trans (hmq ▸ hwq)) h
    rw [← hmeq] at h'
    exact h'
  · intro h
    apply val_ne_zero_of_ne β hβ0
    have h' := hcop.mul_dvd_of_dvd_of_dvd h ((Dvd.intro_left _ rfl).trans (hmp ▸ hwp))
    rw [← hmeq] at h'
    exact h'

end MatchVec3

open MatchVec3 in
theorem solution {m n K : ℕ} (hm : m ≠ 0) (hK : 2 ≤ K) (U V : Fin K → Fin n → ZMod m)
    (hfam : IsMVFamily U V) (hres : IsRestricted 3 U V)
    (hmin : ∀ d (hd : d ∣ m), d ≠ m → ¬ IsMVFamily (reduceList hd U) (reduceList hd V)) :
    IsPrimePow m ∨
      ∃ (p q a b : ℕ) (α β : ZMod m), ResidueStructure m p q a b α β ∧ OffDiagIn U V α β :=
  lemma_2_3' hm hK U V hfam hres hmin

#print axioms solution
