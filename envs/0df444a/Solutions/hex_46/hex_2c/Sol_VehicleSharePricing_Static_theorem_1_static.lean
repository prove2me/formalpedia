-- Prove2me | solution 1 for VehicleSharePricing.Static.theorem_1_static
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T19:54:01.494575+00:00
-- url     : https://prove2.me/submissions/33524c54-987e-42b2-bd6b-9c8011583b31

import Definitions.hex_0a.hex_3c.Def_VehicleSharePricing_Static_Availability
import Definitions.hex_25.hex_eb.Def_VehicleSharePricing_Static_Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Theorems.hex_ea.hex_f3.Thm_VehicleSharePricing_Static_eq_5

namespace VehicleSharePricing.Static

/-- Theorem 1, p. 7, static half: for an optimal solution `q^s` of Problem (2) with `Δ ≥ K`
that induces a strongly connected network and has `R_s(q^s) > 0`, and any positive solution `r`
of (9), `R(q^s)/R_s(q^s) ≥ K / (K + N − 1 + Λ/μ)`. The first inequality of the paper,
`R(q^s)/R(q*) ≥ R(q^s)/R_s(q^s)` (Proposition 1), is not part of this statement. -/
theorem _root_.solution {L : Type*} [Fintype L] [DecidableEq L] [Nonempty L]
    (P : Instance L) (K : ℕ) (hK : 1 ≤ K) (Δ : ℝ) (hΔ : (K : ℝ) ≤ Δ)
    (qs : L → L → ℝ) (hopt : IsStaticOptimal P Δ qs) (hconn : InducesStronglyConnected P qs)
    (hRs : 0 < Rs P qs) (r : L → ℝ) (hr : IsTrafficSolution P qs r) :
    R P qs r K / Rs P qs ≥
      (K : ℝ) / ((K : ℝ) + (Fintype.card L : ℝ) - 1 + demandWorkload P) := by
  classical
  let q := qs
  let l : L := Classical.choice inferInstance
  have hq : IsQuantile P q := hopt.1.2.2
  have hbal : Balanced P q := hopt.1.1
  have zeroAvailAt (l : L) : availability P q r 0 l = 0 := by
    unfold availability pfBusyProb
    apply Finset.sum_eq_zero
    intro z hz
    obtain ⟨hm,hz⟩ := Finset.mem_filter.mp hz
    have hm' := (Finset.mem_filter.mp hm).1
    have ht := Fintype.mem_piFinset.mp hm' (Sum.inl l)
    have hlt : z (Sum.inl l) < 1 := Finset.mem_range.mp ht
    omega
  have zeroAvail := zeroAvailAt l
  have terms (a b : L) : 0 ≤ P.demand a b * q a b / P.rate a b := by
    by_cases hd : 0 < P.demand a b
    · exact div_nonneg (mul_nonneg hd.le (hq a b hd).1) (P.rate_pos a b hd).le
    · have h0 := le_antisymm (le_of_not_gt hd) (P.demand_nonneg a b)
      simp [h0]
  have hw : 0 ≤ workload P q := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => terms a b
  have hn : (1:ℝ) ≤ Fintype.card L := by
    exact_mod_cast Fintype.card_pos (α := L)
  have bound (j : ℕ) : 0 ≤ availability P q r j l ∧
      availability P q r j l ≤ 1 ∧
      availability P q r j l * ((Fintype.card L : ℝ) + (j:ℝ) - 1) ≤ j := by
    induction j with
    | zero => rw [zeroAvail]; simp
    | succ j ih =>
      have hc : (1:ℝ) ≤ (j+1:ℕ) := by exact_mod_cast Nat.succ_pos j
      have he := eq_5 P q hq hbal hconn r hr (j+1) (Nat.succ_pos j) l
      rw [Nat.add_sub_cancel] at he
      rw [he]
      have hW := mul_nonneg hw (sub_nonneg.mpr ih.2.1)
      have hd : 0 < ((j+1:ℕ):ℝ)+(Fintype.card L:ℝ)-1+
          workload P q*(1-availability P q r j l) := by linarith
      have hp := div_nonneg ((show (0:ℝ) ≤ 1 by norm_num).trans hc) hd.le
      refine ⟨hp,(div_le_iff₀ hd).mpr (by linarith),?_⟩
      calc
        _ ≤ (((j+1:ℕ):ℝ)/(((j+1:ℕ):ℝ)+(Fintype.card L:ℝ)-1+
              workload P q*(1-availability P q r j l))) *
              (((j+1:ℕ):ℝ)+(Fintype.card L:ℝ)-1+
              workload P q*(1-availability P q r j l)) :=
          mul_le_mul_of_nonneg_left (by linarith) hp
        _ = _ := div_mul_cancel₀ _ hd.ne'
  have same (j : ℕ) (loc : L) : availability P q r j loc = availability P q r j l := by
    induction j with
    | zero => rw [zeroAvailAt loc,zeroAvail]
    | succ j ih =>
      have e1 := eq_5 P q hq hbal hconn r hr (j+1) (Nat.succ_pos j) loc
      have e2 := eq_5 P q hq hbal hconn r hr (j+1) (Nat.succ_pos j) l
      rw [Nat.add_sub_cancel] at e1 e2
      rw [e1,e2,ih]
  have ha : R P q r K / Rs P q = availability P q r K l := by
    apply (div_eq_iff hRs.ne').mpr
    unfold R Rs
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [same K i]
    ring
  change _ ≤ R P q r K / Rs P q
  rw [ha,eq_5 P q hq hbal hconn r hr K hK l]
  have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hc : 0 ≤ workload P q * (1-availability P q r (K-1) l) :=
    mul_nonneg hw (sub_nonneg.mpr (bound (K-1)).2.1)
  apply div_le_div_of_nonneg_left (by linarith) (by linarith)
  have hW : workload P q ≤ demandWorkload P := by
    have first {a b : L} (h : Relation.TransGen (fun i j => 0 < P.demand i j * q i j) a b) :
        ∃ c, 0 < P.demand a c * q a c := by
      induction h with
      | single hab => exact ⟨_,hab⟩
      | tail _ _ ih => exact ih
    let a := l
    obtain ⟨b,hb⟩ := first (hconn a a)
    have hda : 0 < P.demand a b := by
      by_contra! h0
      rw [le_antisymm h0 (P.demand_nonneg a b),zero_mul] at hb
      exact (lt_irrefl _ hb)
    have ht : 0 < totalDemand P := by
      unfold totalDemand
      exact hda.trans_le ((Finset.single_le_sum (fun j _ => P.demand_nonneg a j) (Finset.mem_univ b)).trans
        (Finset.single_le_sum (fun c _ => Finset.sum_nonneg fun j _ => P.demand_nonneg c j) (Finset.mem_univ a)))
    unfold workload demandWorkload invMeanTravel
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a ha'
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro b hb'
    have hs : totalDemand P * (P.demand a b / (totalDemand P * P.rate a b)) =
        P.demand a b / P.rate a b := by
      rw [mul_comm (totalDemand P) (P.rate a b), div_mul_eq_div_div, mul_comm (totalDemand P), div_mul_cancel₀ _ ht.ne']
    rw [hs]
    by_cases hd : 0 < P.demand a b
    · apply div_le_div_of_nonneg_right _ (P.rate_pos a b hd).le
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hq a b hd).2 hd.le
    · have h0 := le_antisymm (le_of_not_gt hd) (P.demand_nonneg a b)
      simp [h0]
  have ha0 := (bound (K-1)).1
  have hsmall : workload P q * (1-availability P q r (K-1) l) ≤ workload P q := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (by linarith only [ha0] : 1-availability P q r (K-1) l ≤ 1) hw
  linarith only [hW,hsmall]


end VehicleSharePricing.Static
