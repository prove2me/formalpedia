-- Prove2me | solution 1 for VehicleSharePricing.Static.Bqs_strict_mono
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T19:43:37.022236+00:00
-- url     : https://prove2.me/submissions/d0b21ca5-9d27-422d-a9ca-1178a195e553

import Definitions.hex_1f.hex_f4.Def_VehicleSharePricing_Static_BoundSeq
import Definitions.hex_25.hex_eb.Def_VehicleSharePricing_Static_Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace VehicleSharePricing.Static

/-- Proof of Theorem 2, p. 10: `B^K_{i+1}(q^s) > B^K_i(q^s)` for all `i = 1, …, K − 1`. For a
quantile policy `q` that induces a strongly connected network, with `λ/μ` its workload, the
bound sequence with `ρ = λ/μ` is strictly increasing in `i` on `1 ≤ i ≤ K`. -/
theorem _root_.solution {L : Type*} [Fintype L] [Nonempty L]
    (P : Instance L) (q : L → L → ℝ) (hq : IsQuantile P q)
    (hconn : InducesStronglyConnected P q) (K i : ℕ) (hi : 1 ≤ i) (hiK : i + 1 ≤ K) :
    Bseq (Fintype.card L) (workload P q) K i <
      Bseq (Fintype.card L) (workload P q) K (i + 1) := by
  classical
  let N := Fintype.card L
  let W := workload P q
  have hn : (1:ℝ) ≤ N := by
    exact_mod_cast Fintype.card_pos (α := L)
  have terms (a b : L) : 0 ≤ P.demand a b * q a b / P.rate a b := by
    by_cases hd : 0 < P.demand a b
    · exact div_nonneg (mul_nonneg hd.le (hq a b hd).1) (P.rate_pos a b hd).le
    · have h0 := le_antisymm (le_of_not_gt hd) (P.demand_nonneg a b)
      simp [h0]
  have first {a b : L} (h : Relation.TransGen (fun i j => 0 < P.demand i j * q i j) a b) :
      ∃ c, 0 < P.demand a c * q a c := by
    induction h with
    | single hab => exact ⟨_,hab⟩
    | tail _ _ ih => exact ih
  let a : L := Classical.choice inferInstance
  obtain ⟨b,hb⟩ := first (hconn a a)
  have hda : 0 < P.demand a b := by
    by_contra! h0
    rw [le_antisymm h0 (P.demand_nonneg a b),zero_mul] at hb
    exact (lt_irrefl _ hb)
  have hcoef : 0 < P.demand a b * q a b / P.rate a b := div_pos hb (P.rate_pos a b hda)
  have hp : 0 < W := by
    change 0 < ∑ a, ∑ b, P.demand a b * q a b / P.rate a b
    exact hcoef.trans_le ((Finset.single_le_sum (fun j _ => terms a j) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (fun c _ => Finset.sum_nonneg fun j _ => terms c j) (Finset.mem_univ a)))
  have bs (j k : ℕ) : Bseq N W j (k+1) =
      (j:ℝ)/((N:ℝ)+j-1+W*(1-Bseq N W (j-1) k)) := rfl
  have leOne (k j : ℕ) : Bseq N W j k ≤ 1 := by
    induction k generalizing j with
    | zero => change (0:ℝ) ≤ 1; norm_num
    | succ k ih =>
      rw [bs]
      by_cases hj : j=0
      · simp [hj]
      · have hj' : (0:ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj
        have hW := mul_nonneg hp.le (sub_nonneg.mpr (ih (j-1)))
        exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  have strict (k j : ℕ) (hj : k+1 ≤ j) : Bseq N W j k < Bseq N W j (k+1) := by
    induction k generalizing j with
    | zero =>
      rw [bs]
      change (0:ℝ) < _
      have hj' : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
      have hh := mul_nonneg hp.le (sub_nonneg.mpr (leOne 0 (j-1)))
      exact div_pos hj' (by linarith)
    | succ k ih =>
      rw [bs,bs]
      have hj' : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
      have hd := mul_nonneg hp.le (sub_nonneg.mpr (leOne (k+1) (j-1)))
      have ht := mul_lt_mul_of_pos_left (sub_lt_sub_left (ih (j-1) (by omega)) 1) hp
      exact div_lt_div_of_pos_left hj' (by linarith) (by linarith)
  exact strict i K hiK


end VehicleSharePricing.Static
