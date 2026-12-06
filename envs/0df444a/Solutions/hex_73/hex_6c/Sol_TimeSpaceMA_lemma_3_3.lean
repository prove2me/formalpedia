-- Prove2me | solution 1 for TimeSpaceMA.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T04:48:08.814601+00:00
-- url     : https://prove2.me/submissions/111f7a15-48ca-4fdb-ab5f-068f1f680706

import Mathlib
import Definitions.hex_d5.hex_76.Def_TimeSpaceMA_lambdaForm

namespace TimeSpaceMA

namespace L33Proof

theorem mp_nonneg (y : ℤ) : 0 ≤ y * (y - 1) := by
  rcases le_or_gt y 0 with h | h
  · nlinarith
  · have : 1 ≤ y := h
    nlinarith

theorem mp_even (y : ℤ) : Even (y * (y - 1)) := by
  have := Int.even_mul_succ_self (y - 1)
  rw [sub_add_cancel, mul_comm] at this
  exact this

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem psi_nonneg (z : ι → ℤ) : 0 ≤ psiForm z := by
  unfold psiForm
  have := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => mp_nonneg (z j))
  positivity

theorem psi_even (z : ι → ℤ) : Even (psiForm z) := by
  unfold psiForm
  refine Even.add (Finset.even_sum _ (fun j _ => mp_even (z j))) ?_
  exact even_two_mul _

theorem sq_le_psi (z : ι → ℤ) : ∑ j, z j ^ 2 ≤ psiForm z + 1 := by
  unfold psiForm
  have e : ∑ j, z j ^ 2 = ∑ j, z j * (z j - 1) + ∑ j, z j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [e]
  have := mp_nonneg (∑ j, z j - 1)
  nlinarith [sq_nonneg (∑ j, z j - 1)]

theorem psi_single (j : ι) : psiForm (Pi.single j (1 : ℤ)) = 0 := by
  unfold psiForm
  have h1 : ∑ k, (Pi.single j (1 : ℤ) : ι → ℤ) k * ((Pi.single j (1 : ℤ) : ι → ℤ) k - 1) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    by_cases h : k = j
    · subst h; simp
    · simp [Pi.single_apply, h]
  rw [h1, Finset.sum_pi_single']
  simp

theorem psi_zero (z : ι → ℤ) (h : psiForm z = 0) : ∃ j, z = Pi.single j 1 := by
  unfold psiForm at h
  have hA := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => mp_nonneg (z j))
  have hB := sq_nonneg (∑ j, z j - 1)
  have hA0 : ∑ j, z j * (z j - 1) = 0 := by nlinarith
  have hs : ∑ j, z j = 1 := by nlinarith
  have h01 : ∀ j, z j = 0 ∨ z j = 1 := by
    intro j
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mp_nonneg (z k))).mp hA0 j
      (Finset.mem_univ _)
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hex : ∃ j, z j = 1 := by
    by_contra hn
    push Not at hn
    have : ∑ j, z j = 0 := Finset.sum_eq_zero (fun j _ => (h01 j).resolve_right (hn j))
    omega
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, funext fun k => ?_⟩
  by_cases hk : k = j
  · subst hk; simp [hj]
  · rw [Pi.single_apply, if_neg hk]
    rcases h01 k with h0 | h1
    · exact h0
    · exfalso
      have hsub : ({j, k} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.sum_le_sum_of_subset_of_nonneg (f := z) hsub
        (fun x _ _ => by rcases h01 x with h | h <;> rw [h] <;> norm_num)
      rw [Finset.sum_pair (Ne.symm hk), hj, h1] at this
      omega

theorem col_count {H : ℕ} (X : Fin H → Fin H → Bool) (b : Fin H) :
    ∑ p : Fin H × Bool, wrongClaim X p b = H := by
  rw [Fintype.sum_prod_type]
  have : ∀ a : Fin H, ∑ o : Bool, wrongClaim X (a, o) b = 1 := by
    intro a
    rw [Fintype.sum_bool]
    unfold wrongClaim
    cases X a b <;> simp
  rw [Finset.sum_congr rfl (fun a _ => this a)]
  simp

theorem cross {H : ℕ} (X : Fin H → Fin H → Bool) (r : Fin H × Bool → ℤ) (c : Fin H → ℤ) :
    -((H : ℤ) * (∑ p, r p ^ 2 + ∑ b, c b ^ 2)) ≤
      2 * ∑ p, ∑ b, r p * wrongClaim X p b * c b := by
  have hJ : ∀ p b, wrongClaim X p b = 0 ∨ wrongClaim X p b = 1 := by
    intro p b; unfold wrongClaim; split_ifs <;> simp
  have h1 : ∀ p b, -(wrongClaim X p b * (r p ^ 2 + c b ^ 2)) ≤
      2 * (r p * wrongClaim X p b * c b) := by
    intro p b
    rcases hJ p b with h | h <;> rw [h]
    · simp
    · nlinarith [sq_nonneg (r p + c b)]
  have h2 : ∑ p, ∑ b, wrongClaim X p b * (r p ^ 2 + c b ^ 2) ≤
      (H : ℤ) * (∑ p, r p ^ 2 + ∑ b, c b ^ 2) := by
    have e : ∑ p, ∑ b, wrongClaim X p b * (r p ^ 2 + c b ^ 2) =
        ∑ p, ∑ b, wrongClaim X p b * r p ^ 2 + ∑ b, ∑ p, wrongClaim X p b * c b ^ 2 := by
      rw [Finset.sum_comm (f := fun (b : Fin H) (p : Fin H × Bool) => wrongClaim X p b * c b ^ 2),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun b _ => by ring)
    have e2 : ∑ b, ∑ p, wrongClaim X p b * c b ^ 2 = (H : ℤ) * ∑ b, c b ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [← Finset.sum_mul, col_count]
    have e3 : ∑ p, ∑ b, wrongClaim X p b * r p ^ 2 ≤ (H : ℤ) * ∑ p, r p ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun p _ => ?_)
      calc ∑ b, wrongClaim X p b * r p ^ 2 ≤ ∑ _b : Fin H, r p ^ 2 :=
            Finset.sum_le_sum (fun b _ => by
              rcases hJ p b with h | h <;> rw [h] <;> nlinarith [sq_nonneg (r p)])
        _ = (H : ℤ) * r p ^ 2 := by simp
    rw [e, e2, mul_add]
    linarith
  have h3 : -(∑ p, ∑ b, wrongClaim X p b * (r p ^ 2 + c b ^ 2)) ≤
      2 * ∑ p, ∑ b, r p * wrongClaim X p b * c b := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum (fun p _ => ?_)
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum (fun b _ => h1 p b)
  linarith

theorem lemma_3_3 {H : ℕ} (X : Fin H → Fin H → Bool) (r : Fin H × Bool → ℤ) (c : Fin H → ℤ) :
    0 ≤ lambdaForm X r c ∧
      (lambdaForm X r c = 0 ↔
        ∃ (a : Fin H) (o : Bool) (b : Fin H),
          r = Pi.single (a, o) 1 ∧ c = Pi.single b 1 ∧ o = X a b) := by
  have hr := psi_nonneg r
  have hc := psi_nonneg c
  by_cases h0 : psiForm r = 0 ∧ psiForm c = 0
  · obtain ⟨⟨a, o⟩, rfl⟩ := psi_zero r h0.1
    obtain ⟨b, rfl⟩ := psi_zero c h0.2
    have hval : lambdaForm X (Pi.single (a, o) 1) (Pi.single b 1) = 2 * wrongClaim X (a, o) b := by
      unfold lambdaForm
      rw [psi_single, psi_single]
      simp [Pi.single_apply, Finset.sum_ite_eq', Finset.sum_ite_eq]
    rw [hval]
    unfold wrongClaim
    constructor
    · split_ifs <;> norm_num
    · constructor
      · intro h
        refine ⟨a, o, b, rfl, rfl, ?_⟩
        by_contra hne
        rw [if_pos hne] at h
        norm_num at h
      · rintro ⟨a', o', b', h1, h2, h3⟩
        have ha := congrFun h1 (a, o)
        have hb := congrFun h2 b
        simp only [Pi.single_eq_same] at ha hb
        rw [Pi.single_apply] at ha hb
        split_ifs at ha hb with hh hh'
        all_goals simp_all
  · -- some form is nonzero, hence at least two
    have hev := (psi_even r).add (psi_even c)
    have hsum : 2 ≤ psiForm r + psiForm c := by
      obtain ⟨k, hk⟩ := hev
      have : psiForm r + psiForm c ≠ 0 := by
        intro h; apply h0; constructor <;> linarith
      omega
    have hcr := cross X r c
    have hr2 := sq_le_psi r
    have hc2 := sq_le_psi c
    have hH : (0 : ℤ) ≤ H := Int.natCast_nonneg H
    have hpos : 2 ≤ lambdaForm X r c := by
      unfold lambdaForm
      nlinarith
    refine ⟨by linarith, ⟨fun h => by linarith, ?_⟩⟩
    rintro ⟨a, o, b, rfl, rfl, _⟩
    exact absurd ⟨psi_single _, psi_single _⟩ h0

end L33Proof

end TimeSpaceMA

open TimeSpaceMA in
theorem solution {H : ℕ} (X : Fin H → Fin H → Bool) (r : Fin H × Bool → ℤ) (c : Fin H → ℤ) :
    0 ≤ lambdaForm X r c ∧
      (lambdaForm X r c = 0 ↔
        ∃ (a : Fin H) (o : Bool) (b : Fin H),
          r = Pi.single (a, o) 1 ∧ c = Pi.single b 1 ∧ o = X a b) :=
  L33Proof.lemma_3_3 X r c

#print axioms solution
