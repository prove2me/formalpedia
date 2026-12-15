-- Prove2me | solution 1 for ConstrainedQueueing.MaxThroughput.drift_A6_A7
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:56:14.214588+00:00
-- url     : https://prove2.me/submissions/fc158a15-4f13-4c33-a78e-cc80b71148a5

import Mathlib
import Definitions.hex_35.hex_fe.Def_ConstrainedQueueing_MaxThroughput_MarkovChain
import Definitions.hex_04.hex_3a.Def_ConstrainedQueueing_MaxThroughput_Model

open scoped ENNReal
open ConstrainedQueueing.MaxThroughput

namespace CQDrift

theorem tsum_prod_pmf_aux : ∀ (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι],
    Fintype.card ι = n → ∀ (S : ι → Type*) (μ : ∀ i, PMF (S i)),
    ∑' s : (∀ i, S i), ∏ i, μ i (s i) = 1 := by
  intro n
  induction n with
  | zero =>
    intro ι _ _ h S μ
    haveI : IsEmpty ι := Fintype.card_eq_zero_iff.1 h
    simp
  | succ n ih =>
    intro ι _ _ h S μ
    have hpos : 0 < Fintype.card ι := by omega
    obtain ⟨a⟩ := Fintype.card_pos_iff.1 hpos
    rw [← (Equiv.piSplitAt a S).symm.tsum_eq, ENNReal.tsum_prod']
    have hc : Fintype.card {j // j ≠ a} = n := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
    have key : ∀ (y : S a) (z : ∀ j : {j // j ≠ a}, S j),
        ∏ i, μ i ((Equiv.piSplitAt a S).symm (y, z) i) = μ a y * ∏ j : {j // j ≠ a}, μ j (z j) := by
      intro y z
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ a]
      congr 1
      · simp [Equiv.piSplitAt_symm_apply]
      · refine Finset.prod_congr rfl fun j _ => ?_
        simp [Equiv.piSplitAt_symm_apply, j.2]
    simp only [key, ENNReal.tsum_mul_left]
    rw [ih {j // j ≠ a} hc (fun j => S j) (fun j => μ j)]
    simp

variable {L N J : ℕ}

theorem arr_sum (net : Network L N J) (α : ArrivalLaw net) :
    ∑' A : QIdx net → ℕ, arrivalProb α A = 1 :=
  tsum_prod_pmf_aux _ (QIdx net) rfl (fun _ => ℕ) α

theorem arr_marg (net : Network L N J) (α : ArrivalLaw net) (p : QIdx net) (u : ℕ → ℝ≥0∞) :
    ∑' A : QIdx net → ℕ, arrivalProb α A * u (A p) = ∑' k, α p k * u k := by
  rw [← (Equiv.piSplitAt p (fun _ => ℕ)).symm.tsum_eq, ENNReal.tsum_prod']
  have key : ∀ (y : ℕ) (z : ∀ j : {j // j ≠ p}, ℕ),
      arrivalProb α ((Equiv.piSplitAt p (fun _ => ℕ)).symm (y, z)) =
        α p y * ∏ j : {j // j ≠ p}, α j (z j) := by
    intro y z
    unfold arrivalProb
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ p]
    congr 1
    · simp [Equiv.piSplitAt_symm_apply]
    · refine Finset.prod_congr rfl fun j _ => ?_
      simp [Equiv.piSplitAt_symm_apply, j.2]
  have hv : ∀ (y : ℕ) (z : ∀ j : {j // j ≠ p}, ℕ),
      (Equiv.piSplitAt p (fun _ => ℕ)).symm (y, z) p = y := by
    intro y z; simp [Equiv.piSplitAt_symm_apply]
  simp only [key, hv]
  refine tsum_congr fun k => ?_
  have h1 := tsum_prod_pmf_aux _ {j // j ≠ p} rfl (fun _ => ℕ) (fun j => α j)
  calc ∑' z : (∀ j : {j // j ≠ p}, ℕ), α p k * (∏ j : {j // j ≠ p}, α j (z j)) * u k
      = α p k * u k * ∑' z : (∀ j : {j // j ≠ p}, ℕ), ∏ j : {j // j ≠ p}, α j (z j) := by
        rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun z => by ring
    _ = α p k * u k := by rw [h1, mul_one]

theorem serv_sum (net : Network L N J) (hm : ∀ i, 0 < net.m i ∧ net.m i ≤ 1) :
    ∑ M : Fin N → Bool, serviceProb net M = 1 := by
  unfold serviceProb
  rw [← Fintype.prod_sum (fun i (b : Bool) =>
    if b then ENNReal.ofReal (net.m i) else ENNReal.ofReal (1 - net.m i))]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Fintype.sum_bool]
  simp only [if_true, Bool.false_eq_true, if_false]
  rw [← ENNReal.ofReal_add (hm i).1.le (by linarith [(hm i).2])]
  simp

theorem serv_marg (net : Network L N J) (hm : ∀ i, 0 < net.m i ∧ net.m i ≤ 1) (i : Fin N) :
    ∑ M : Fin N → Bool, serviceProb net M * (if M i = true then 1 else 0) =
      ENNReal.ofReal (net.m i) := by
  classical
  unfold serviceProb
  have e : ∀ M : Fin N → Bool,
      (∏ k, if M k then ENNReal.ofReal (net.m k) else ENNReal.ofReal (1 - net.m k)) *
        (if M i = true then 1 else 0) =
      ∏ k, (if k = i then (if M k then ENNReal.ofReal (net.m k) else 0)
        else (if M k then ENNReal.ofReal (net.m k) else ENNReal.ofReal (1 - net.m k))) := by
    intro M
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, Fintype.prod_eq_mul_prod_subtype_ne _ i]
    simp only [if_true]
    have : (∏ j : {j // j ≠ i}, (if (j : Fin N) = i then (if M j then ENNReal.ofReal (net.m j) else 0)
        else (if M j then ENNReal.ofReal (net.m j) else ENNReal.ofReal (1 - net.m j)))) =
        ∏ j : {j // j ≠ i}, (if M j then ENNReal.ofReal (net.m j) else ENNReal.ofReal (1 - net.m j)) :=
      Finset.prod_congr rfl fun j _ => if_neg j.2
    rw [this]
    cases M i <;> simp [mul_comm]
  simp_rw [e]
  rw [← Fintype.prod_sum (fun k (b : Bool) => if k = i then (if b then ENNReal.ofReal (net.m k) else 0)
        else (if b then ENNReal.ofReal (net.m k) else ENNReal.ofReal (1 - net.m k)))]
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
  rw [Finset.prod_eq_one]
  · simp [Fintype.sum_bool]
  · intro j _
    rw [Fintype.sum_bool]
    simp only [if_neg j.2, if_true, Bool.false_eq_true, if_false]
    rw [← ENNReal.ofReal_add (hm j).1.le (by linarith [(hm j).2])]
    simp


noncomputable def Ex (net : Network L N J) (α : ArrivalLaw net)
    (F : (QIdx net → ℕ) → (Fin N → Bool) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' A : QIdx net → ℕ, ∑ M : Fin N → Bool, arrivalProb α A * serviceProb net M * F A M

theorem Ex_mono (net : Network L N J) (α : ArrivalLaw net) {F G : (QIdx net → ℕ) → (Fin N → Bool) → ℝ≥0∞}
    (h : ∀ A M, F A M ≤ G A M) : Ex net α F ≤ Ex net α G := by
  unfold Ex
  refine ENNReal.tsum_le_tsum fun A => Finset.sum_le_sum fun M _ => ?_
  gcongr
  exact h A M

theorem Ex_add (net : Network L N J) (α : ArrivalLaw net) (F G : (QIdx net → ℕ) → (Fin N → Bool) → ℝ≥0∞) :
    Ex net α (fun A M => F A M + G A M) = Ex net α F + Ex net α G := by
  unfold Ex
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun A => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun M _ => by ring

theorem Ex_mul (net : Network L N J) (α : ArrivalLaw net) (c : ℝ≥0∞) (F : (QIdx net → ℕ) → (Fin N → Bool) → ℝ≥0∞) :
    Ex net α (fun A M => c * F A M) = c * Ex net α F := by
  unfold Ex
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun A => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun M _ => by ring

theorem Ex_sum (net : Network L N J) (α : ArrivalLaw net) {ι : Type*} (s : Finset ι)
    (F : ι → (QIdx net → ℕ) → (Fin N → Bool) → ℝ≥0∞) :
    Ex net α (fun A M => ∑ k ∈ s, F k A M) = ∑ k ∈ s, Ex net α (F k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Ex]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [Ex_add, ih]

theorem Ex_A (net : Network L N J) (α : ArrivalLaw net) (hm : ∀ i, 0 < net.m i ∧ net.m i ≤ 1)
    (u : (QIdx net → ℕ) → ℝ≥0∞) :
    Ex net α (fun A _ => u A) = ∑' A, arrivalProb α A * u A := by
  unfold Ex
  refine tsum_congr fun A => ?_
  rw [show (∑ M : Fin N → Bool, arrivalProb α A * serviceProb net M * u A) =
    (∑ M : Fin N → Bool, serviceProb net M) * (arrivalProb α A * u A) by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun M _ => by ring]
  rw [serv_sum net hm, one_mul]

theorem Ex_M (net : Network L N J) (α : ArrivalLaw net)
    (v : (Fin N → Bool) → ℝ≥0∞) :
    Ex net α (fun _ M => v M) = ∑ M, serviceProb net M * v M := by
  unfold Ex
  rw [show (∑' A : QIdx net → ℕ, ∑ M : Fin N → Bool, arrivalProb α A * serviceProb net M * v M) =
    ∑' A : QIdx net → ℕ, arrivalProb α A * ∑ M : Fin N → Bool, serviceProb net M * v M by
      refine tsum_congr fun A => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun M _ => by ring]
  rw [ENNReal.tsum_mul_right, arr_sum, one_mul]

theorem Ex_const (net : Network L N J) (α : ArrivalLaw net) (hm : ∀ i, 0 < net.m i ∧ net.m i ≤ 1)
    (c : ℝ≥0∞) : Ex net α (fun _ _ => c) = c := by
  rw [Ex_A net α hm, ENNReal.tsum_mul_right, arr_sum, one_mul]

theorem trans_link (net : Network L N J) (g : (QIdx net → ℕ) → MultiAct N J) (α : ArrivalLaw net)
    (x : QIdx net → ℕ) (w : (QIdx net → ℕ) → ℝ≥0∞) :
    ∑' y, transProb net g α x y * w y = Ex net α (fun A M => w (nextState net g x A M)) := by
  classical
  unfold transProb Ex
  simp_rw [← ENNReal.tsum_mul_right, Finset.sum_mul]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun A => ?_
  conv_lhs => arg 1; ext a; rw [← tsum_fintype (L := .unconditional _)]
  rw [ENNReal.tsum_comm, ← tsum_fintype (L := .unconditional _)]
  refine tsum_congr fun M => ?_
  rw [tsum_eq_single (nextState net g x A M)]
  · simp
  · intro y hy
    rw [if_neg (Ne.symm hy)]; simp

theorem xval_q (net : Network L N J) (x : QIdx net → ℕ) (p : QIdx net) :
    xval net x p.1.1 p.1.2 = x p := by
  unfold xval
  rw [dif_pos p.2]
  rfl

theorem xval_V (net : Network L N J) (x : QIdx net → ℕ) {l : Fin L} {j : Fin J} (h : l ∈ net.V j) :
    xval net x l j = 0 := by
  unfold xval
  rw [dif_neg (not_not.mpr h)]

theorem sum_QIdx (net : Network L N J) (H : Fin L → Fin J → ℝ)
    (hH : ∀ l j, l ∈ net.V j → H l j = 0) :
    ∑ p : QIdx net, H p.1.1 p.1.2 = ∑ l, ∑ j, H l j := by
  classical
  rw [← Fintype.sum_prod_type' (f := H)]
  have e1 : ∑ pr : Fin L × Fin J, H pr.1 pr.2 =
      ∑ pr ∈ Finset.univ.filter (fun pr : Fin L × Fin J => pr.1 ∉ net.V pr.2), H pr.1 pr.2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun pr _ => ?_
    split_ifs with h
    · exact hH _ _ h
    · rfl
  rw [e1, Finset.sum_subtype (p := fun pr : Fin L × Fin J => pr.1 ∉ net.V pr.2)]
  · rfl
  · intro pr; simp

theorem D_eq (net : Network L N J) (x : QIdx net → ℕ) (i : Fin N) (j : Fin J) :
    D net x i j = ((xval net x (net.q i) j : ℝ) - (xval net x (net.h i) j : ℝ)) * net.m i := by
  unfold D
  split_ifs with h
  · rw [xval_V net x h]; simp
  · rfl

def oc (net : Network L N J) (g : (QIdx net → ℕ) → MultiAct N J) (x : QIdx net → ℕ)
    (p : QIdx net) (M : Fin N → Bool) : ℕ :=
  (Finset.univ.filter fun i => net.q i = p.1.1 ∧ g x i = some p.1.2 ∧ M i = true).card

def ic (net : Network L N J) (g : (QIdx net → ℕ) → MultiAct N J) (x : QIdx net → ℕ)
    (p : QIdx net) (M : Fin N → Bool) : ℕ :=
  (Finset.univ.filter fun i => net.h i = p.1.1 ∧ g x i = some p.1.2 ∧ M i = true).card

theorem next_eq (net : Network L N J) (g : (QIdx net → ℕ) → MultiAct N J) (x : QIdx net → ℕ)
    (A : QIdx net → ℕ) (M : Fin N → Bool) (p : QIdx net) :
    nextState net g x A M p = x p - oc net g x p M + ic net g x p M + A p := rfl

theorem pi0_active (net : Network L N J) (g : (QIdx net → ℕ) → MultiAct N J) (hg : IsPi0Rule net g)
    (x : QIdx net → ℕ) (i : Fin N) (j : Fin J) (h : g x i = some j) :
    (Finset.univ.filter fun i' => net.q i' = net.q i).card < xval net x (net.q i) j := by
  obtain ⟨jhat, -, chat, -, -, hgx⟩ := hg x
  rw [hgx i] at h
  split_ifs at h with hc
  · cases h; exact hc.2

theorem oc_le (net : Network L N J) (g : (QIdx net → ℕ) → MultiAct N J) (hg : IsPi0Rule net g)
    (x : QIdx net → ℕ) (p : QIdx net) (M : Fin N → Bool) : oc net g x p M ≤ x p := by
  unfold oc
  rcases Finset.eq_empty_or_nonempty
    (Finset.univ.filter fun i => net.q i = p.1.1 ∧ g x i = some p.1.2 ∧ M i = true) with he | ⟨i, hi⟩
  · rw [he]; simp
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have h1 := pi0_active net g hg x i p.1.2 hi.2.1
    rw [hi.1, xval_q] at h1
    refine le_trans (Finset.card_le_card ?_) h1.le
    intro i' hi'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
    exact hi'.1

theorem oc_le_N (net : Network L N J) (g : (QIdx net → ℕ) → MultiAct N J)
    (x : QIdx net → ℕ) (p : QIdx net) (M : Fin N → Bool) : oc net g x p M ≤ N := by
  unfold oc
  exact le_trans (Finset.card_le_univ _) (by simp)

theorem ic_le_N (net : Network L N J) (g : (QIdx net → ℕ) → MultiAct N J)
    (x : QIdx net → ℕ) (p : QIdx net) (M : Fin N → Bool) : ic net g x p M ≤ N := by
  unfold ic
  exact le_trans (Finset.card_le_univ _) (by simp)

theorem nat_ineq (x o i a n : ℕ) (ho : o ≤ x) (hoN : o ≤ n) (hiN : i ≤ n) :
    (x - o + i + a) ^ 2 + 2 * x * o ≤ x ^ 2 + 2 * x * i + 2 * x * a + 3 * n ^ 2 + 2 * a ^ 2 := by
  obtain ⟨r, rfl⟩ : ∃ r, x = r + o := ⟨x - o, by omega⟩
  rw [Nat.add_sub_cancel]
  have h1 : o * o ≤ n * n := Nat.mul_le_mul hoN hoN
  have h2 : i * i ≤ n * n := Nat.mul_le_mul hiN hiN
  have h3 : 2 * i * a ≤ i * i + a * a := by nlinarith [sq_nonneg ((i : ℤ) - a)]
  nlinarith

theorem card_eq_sum (net : Network L N J) (g : (QIdx net → ℕ) → MultiAct N J)
    (x : QIdx net → ℕ) (P : Fin N → Prop) [DecidablePred P] (j : Fin J) (M : Fin N → Bool) :
    ((Finset.univ.filter fun i => P i ∧ g x i = some j ∧ M i = true).card : ℝ≥0∞) =
      ∑ i ∈ Finset.univ.filter (fun i => P i ∧ g x i = some j), (if M i = true then 1 else 0) := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.filter_filter]
  congr 2
  ext i; simp [and_assoc]

theorem E_card (net : Network L N J) (hm : ∀ i, 0 < net.m i ∧ net.m i ≤ 1)
    (g : (QIdx net → ℕ) → MultiAct N J) (α : ArrivalLaw net)
    (x : QIdx net → ℕ) (P : Fin N → Prop) [DecidablePred P] (j : Fin J) :
    Ex net α (fun _ M => ((Finset.univ.filter fun i => P i ∧ g x i = some j ∧ M i = true).card : ℝ≥0∞))
      = ENNReal.ofReal (∑ i ∈ Finset.univ.filter (fun i => P i ∧ g x i = some j), net.m i) := by
  rw [Ex_M]
  simp_rw [card_eq_sum net g x P j, Finset.mul_sum]
  rw [Finset.sum_comm, ENNReal.ofReal_sum_of_nonneg (fun i _ => (hm i).1.le)]
  exact Finset.sum_congr rfl fun i _ => serv_marg net hm i

theorem E_mom (net : Network L N J) (hm : ∀ i, 0 < net.m i ∧ net.m i ≤ 1) (α : ArrivalLaw net)
    (p : QIdx net) (φ : ℕ → ℝ) (hφ : ∀ k, 0 ≤ φ k) (hs : Summable fun k => φ k * (α p k).toReal) :
    Ex net α (fun A _ => ENNReal.ofReal (φ (A p))) = ENNReal.ofReal (∑' k, φ k * (α p k).toReal) := by
  rw [Ex_A net α hm (fun A => ENNReal.ofReal (φ (A p))), arr_marg net α p (fun k => ENNReal.ofReal (φ k)),
    ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (hφ k) ENNReal.toReal_nonneg) hs]
  refine tsum_congr fun k => ?_
  rw [ENNReal.ofReal_mul (hφ k), ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), mul_comm]

theorem conv {E : ℝ≥0∞} {T R : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R)
    (h : E + ENNReal.ofReal T ≤ ENNReal.ofReal R) : E ≠ ⊤ ∧ E.toReal + T ≤ R := by
  have hE : E ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans le_self_add h)
  refine ⟨hE, ?_⟩
  rw [← ENNReal.ofReal_toReal hE, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hT] at h
  exact (ENNReal.ofReal_le_ofReal_iff hR).mp h

theorem first_summable {net : Network L N J} (α : ArrivalLaw net) (hα : Admissible α) (p : QIdx net) :
    Summable fun k : ℕ => (k : ℝ) * (α p k).toReal := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (Nat.cast_nonneg k) ENNReal.toReal_nonneg)
    (fun k => ?_) (hα p)
  refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; simp
  · have : (1 : ℝ) ≤ k := by exact_mod_cast h
    nlinarith

noncomputable def smom {net : Network L N J} (α : ArrivalLaw net) (p : QIdx net) : ℝ :=
  ∑' k : ℕ, (k : ℝ) ^ 2 * (α p k).toReal

theorem per_p (net : Network L N J) (hm : ∀ i, 0 < net.m i ∧ net.m i ≤ 1)
    (g : (QIdx net → ℕ) → MultiAct N J) (hg : IsPi0Rule net g)
    (α : ArrivalLaw net) (hα : Admissible α) (x : QIdx net → ℕ) (p : QIdx net) :
    Ex net α (fun A M => ((nextState net g x A M p : ℕ) : ℝ≥0∞) ^ 2) ≠ ⊤ ∧
    (Ex net α (fun A M => ((nextState net g x A M p : ℕ) : ℝ≥0∞) ^ 2)).toReal +
        2 * (x p : ℝ) * ∑ i ∈ Finset.univ.filter (fun i => net.q i = p.1.1 ∧ g x i = some p.1.2), net.m i
      ≤ (x p : ℝ) ^ 2 +
        2 * (x p : ℝ) * ∑ i ∈ Finset.univ.filter (fun i => net.h i = p.1.1 ∧ g x i = some p.1.2), net.m i
        + 2 * (x p : ℝ) * meanRate α p + 3 * (N : ℝ) ^ 2 + 2 * smom α p := by
  classical
  have hmono := Ex_mono net α (F := fun A M => ((nextState net g x A M p : ℕ) : ℝ≥0∞) ^ 2
      + 2 * (x p : ℝ≥0∞) * (oc net g x p M : ℝ≥0∞))
    (G := fun A M => (x p : ℝ≥0∞) ^ 2 + 2 * (x p : ℝ≥0∞) * (ic net g x p M : ℝ≥0∞)
      + 2 * (x p : ℝ≥0∞) * ((A p : ℕ) : ℝ≥0∞) + 3 * (N : ℝ≥0∞) ^ 2 + 2 * ((A p : ℕ) : ℝ≥0∞) ^ 2)
    (fun A M => by
      have := nat_ineq (x p) (oc net g x p M) (ic net g x p M) (A p) N (oc_le net g hg x p M)
        (oc_le_N net g x p M) (ic_le_N net g x p M)
      rw [next_eq]
      exact_mod_cast this)
  rw [Ex_add, Ex_mul, Ex_add, Ex_add, Ex_add, Ex_add, Ex_mul, Ex_mul, Ex_mul, Ex_mul, Ex_const net α hm,
    Ex_const net α hm] at hmono
  have hoc : Ex net α (fun _ M => (oc net g x p M : ℝ≥0∞)) = ENNReal.ofReal
      (∑ i ∈ Finset.univ.filter (fun i => net.q i = p.1.1 ∧ g x i = some p.1.2), net.m i) :=
    E_card net hm g α x (fun i => net.q i = p.1.1) p.1.2
  have hic : Ex net α (fun _ M => (ic net g x p M : ℝ≥0∞)) = ENNReal.ofReal
      (∑ i ∈ Finset.univ.filter (fun i => net.h i = p.1.1 ∧ g x i = some p.1.2), net.m i) :=
    E_card net hm g α x (fun i => net.h i = p.1.1) p.1.2
  have hA1 : Ex net α (fun A _ => ((A p : ℕ) : ℝ≥0∞)) = ENNReal.ofReal (meanRate α p) := by
    have := E_mom net hm α p (fun k => (k : ℝ)) (fun k => Nat.cast_nonneg k) (first_summable α hα p)
    simp only [ENNReal.ofReal_natCast] at this
    exact this
  have hA2 : Ex net α (fun A _ => ((A p : ℕ) : ℝ≥0∞) ^ 2) = ENNReal.ofReal (smom α p) := by
    have := E_mom net hm α p (fun k => (k : ℝ) ^ 2) (fun k => sq_nonneg _) (hα p)
    simp only [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast] at this
    exact this
  rw [hoc, hic, hA1, hA2] at hmono
  have hma : 0 ≤ meanRate α p :=
    tsum_nonneg fun k => mul_nonneg (Nat.cast_nonneg k) ENNReal.toReal_nonneg
  have hsm : 0 ≤ smom α p := tsum_nonneg fun k => mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
  have hso : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i => net.q i = p.1.1 ∧ g x i = some p.1.2), net.m i :=
    Finset.sum_nonneg fun i _ => (hm i).1.le
  have hsi : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i => net.h i = p.1.1 ∧ g x i = some p.1.2), net.m i :=
    Finset.sum_nonneg fun i _ => (hm i).1.le
  refine conv (by positivity) (by positivity) ?_
  convert hmono using 1
  · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    simp
  · simp (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul, ENNReal.ofReal_pow,
      ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]

theorem ident (net : Network L N J) (x : QIdx net → ℕ) (e : Fin N → Fin L) (F : Fin N → Fin J → ℝ) :
    ∑ p : QIdx net, (x p : ℝ) * ∑ i ∈ Finset.univ.filter (fun i => e i = p.1.1), F i p.1.2 =
      ∑ i, ∑ j, (xval net x (e i) j : ℝ) * F i j := by
  classical
  have h1 : ∀ p : QIdx net, (x p : ℝ) * ∑ i ∈ Finset.univ.filter (fun i => e i = p.1.1), F i p.1.2 =
      (fun l j => (xval net x l j : ℝ) * ∑ i ∈ Finset.univ.filter (fun i => e i = l), F i j) p.1.1 p.1.2 := by
    intro p; simp only [xval_q]
  rw [Finset.sum_congr rfl (fun p _ => h1 p)]
  refine (sum_QIdx net (fun l j => (xval net x l j : ℝ) *
    ∑ i ∈ Finset.univ.filter (fun i => e i = l), F i j) ?_).trans ?_
  · intro l j hl
    simp [xval_V net x hl]
  · simp_rw [Finset.mul_sum, Finset.sum_filter]
    have hh : ∀ i j, (xval net x (e i) j : ℝ) * F i j =
        ∑ l, if e i = l then (xval net x l j : ℝ) * F i j else 0 := by
      intro i j; rw [Finset.sum_ite_eq]; simp
    simp_rw [hh]
    calc _ = ∑ l : Fin L, ∑ i : Fin N, ∑ j : Fin J,
            (if e i = l then (xval net x l j : ℝ) * F i j else 0) :=
          Finset.sum_congr rfl fun l _ => Finset.sum_comm
      _ = ∑ i : Fin N, ∑ l : Fin L, ∑ j : Fin J,
            (if e i = l then (xval net x l j : ℝ) * F i j else 0) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem ident2 (net : Network L N J) (g : (QIdx net → ℕ) → MultiAct N J) (x : QIdx net → ℕ)
    (e : Fin N → Fin L) :
    ∑ p : QIdx net, (x p : ℝ) * ∑ i ∈ Finset.univ.filter (fun i => e i = p.1.1 ∧ g x i = some p.1.2), net.m i =
      ∑ i, ∑ j, (xval net x (e i) j : ℝ) * (if g x i = some j then net.m i else 0) := by
  classical
  rw [← ident net x e (fun i j => if g x i = some j then net.m i else 0)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_filter, Finset.filter_filter]

theorem drift_bound (net : Network L N J) (hm : ∀ i, 0 < net.m i ∧ net.m i ≤ 1)
    (g : (QIdx net → ℕ) → MultiAct N J) (hg : IsPi0Rule net g)
    (α : ArrivalLaw net) (hα : Admissible α) (x : QIdx net → ℕ) :
    Summable (fun y => (transProb net g α x y).toReal * ∑ p, ((y p : ℝ)) ^ 2) ∧
    (∑' y, (transProb net g α x y).toReal * ∑ p, ((y p : ℝ)) ^ 2) - ∑ p, ((x p : ℝ)) ^ 2 ≤
      2 * ∑ p, (x p : ℝ) * meanRate α p
        - 2 * ∑ i, ∑ j, (if g x i = some j then D net x i j else 0)
        + ∑ p : QIdx net, (3 * (N : ℝ) ^ 2 + 2 * smom α p) := by
  classical
  set w : (QIdx net → ℕ) → ℝ := fun y => ∑ p, ((y p : ℝ)) ^ 2 with hw
  have hw0 : ∀ y, 0 ≤ w y := fun y => Finset.sum_nonneg fun p _ => sq_nonneg _
  have hlink : ∑' y, transProb net g α x y * ENNReal.ofReal (w y) =
      ∑ p, Ex net α (fun A M => ((nextState net g x A M p : ℕ) : ℝ≥0∞) ^ 2) := by
    rw [trans_link, ← Ex_sum]
    congr 1; funext A M
    rw [hw, ENNReal.ofReal_sum_of_nonneg (fun p _ => sq_nonneg _)]
    simp [ENNReal.ofReal_pow]
  have hfin : ∀ p, Ex net α (fun A M => ((nextState net g x A M p : ℕ) : ℝ≥0∞) ^ 2) ≠ ⊤ :=
    fun p => (per_p net hm g hg α hα x p).1
  have htop : ∑' y, transProb net g α x y * ENNReal.ofReal (w y) ≠ ⊤ := by
    rw [hlink]; exact ENNReal.sum_ne_top.mpr fun p _ => hfin p
  have hterm : ∀ y, (transProb net g α x y).toReal * w y =
      (transProb net g α x y * ENNReal.ofReal (w y)).toReal := by
    intro y; rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw0 y)]
  have hsum : Summable (fun y => (transProb net g α x y).toReal * w y) := by
    simp_rw [hterm]; exact ENNReal.summable_toReal htop
  refine ⟨hsum, ?_⟩
  have hval : ∑' y, (transProb net g α x y).toReal * w y =
      ∑ p, (Ex net α (fun A M => ((nextState net g x A M p : ℕ) : ℝ≥0∞) ^ 2)).toReal := by
    simp_rw [hterm]
    rw [← ENNReal.tsum_toReal_eq (fun y => ENNReal.ne_top_of_tsum_ne_top htop y), hlink,
      ENNReal.toReal_sum (fun p _ => hfin p)]
  rw [hval]
  have hp := fun p => (per_p net hm g hg α hα x p).2
  have hsumle := Finset.sum_le_sum (s := Finset.univ) (fun p _ => hp p)
  have hq := ident2 net g x net.q
  have hh := ident2 net g x net.h
  have hact : ∑ i, ∑ j, (if g x i = some j then D net x i j else 0) =
      ∑ i, ∑ j, (xval net x (net.q i) j : ℝ) * (if g x i = some j then net.m i else 0)
      - ∑ i, ∑ j, (xval net x (net.h i) j : ℝ) * (if g x i = some j then net.m i else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [D_eq]; split_ifs <;> ring
  rw [hact, ← hq, ← hh]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsumle
  rw [Finset.sum_add_distrib]
  have e1 : ∑ p : QIdx net, 2 * (x p : ℝ) * meanRate α p = 2 * ∑ p, (x p : ℝ) * meanRate α p := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
  have e2 : ∀ e : Fin N → Fin L, ∑ p : QIdx net, 2 * (x p : ℝ) *
      ∑ i ∈ Finset.univ.filter (fun i => e i = p.1.1 ∧ g x i = some p.1.2), net.m i =
      2 * ∑ p : QIdx net, (x p : ℝ) *
      ∑ i ∈ Finset.univ.filter (fun i => e i = p.1.1 ∧ g x i = some p.1.2), net.m i := by
    intro e; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
  rw [e1, e2 net.h] at hsumle
  rw [e2 net.q] at hsumle
  linarith

theorem list_tele (q h : Fin N → Fin L) (F : Fin L → ℝ) :
    ∀ (ps : List (Fin N)) (a : Fin N), (a :: ps).IsChain (fun i i' => h i = q i') →
      ((a :: ps).map (fun i => F (q i) - F (h i))).sum = F (q a) - F (h ((a :: ps).getLast (by simp))) := by
  intro ps
  induction ps with
  | nil => intro a _; simp
  | cons b rest ih =>
    intro a hc
    rw [List.isChain_cons_cons] at hc
    have := ih b hc.2
    rw [List.map_cons, List.sum_cons, this, List.getLast_cons_cons, hc.1]
    ring

theorem list_exists (T : Fin N → ℝ) :
    ∀ (ps : List (Fin N)), ps ≠ [] → ∃ i ∈ ps, (ps.map T).sum ≤ ps.length * T i := by
  intro ps
  induction ps with
  | nil => intro h; exact absurd rfl h
  | cons a rest ih =>
    intro _
    rcases eq_or_ne rest [] with hr | hr
    · subst hr; exact ⟨a, by simp, by simp⟩
    · obtain ⟨t, ht, hle⟩ := ih hr
      rw [List.map_cons, List.sum_cons, List.length_cons]
      by_cases hat : T t ≤ T a
      · refine ⟨a, by simp, ?_⟩
        have : (rest.length : ℝ) * T t ≤ rest.length * T a :=
          mul_le_mul_of_nonneg_left hat (Nat.cast_nonneg _)
        push_cast; linarith
      · refine ⟨t, List.mem_cons_of_mem a ht, ?_⟩
        push_cast; push_neg at hat; linarith

theorem coS_nonneg (net : Network L N J) {c : Fin N → ℝ} (hc : c ∈ coS net) (i : Fin N) : 0 ≤ c i := by
  have hsub : coS net ⊆ {c : Fin N → ℝ | ∀ i, 0 ≤ c i} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨s, -, rfl⟩ i
      unfold actVec; split_ifs <;> norm_num
    · intro u hu v hv a b ha hb _ i
      simp only [Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hv ⊢
      exact add_nonneg (mul_nonneg ha (hu i)) (mul_nonneg hb (hv i))
  exact hsub hc i

theorem coS_le (net : Network L N J) (hC1 : C1 net) (Dp : Fin N → ℝ) (W : ℝ)
    (hW : ∀ s ∈ net.S, ∑ i ∈ s, Dp i ≤ W) (hDp : ∀ i, 0 ≤ Dp i)
    {c : Fin N → ℝ} (hc : c ∈ coS net) : ∑ i, c i * Dp i ≤ W := by
  have hsub : coS net ⊆ {c : Fin N → ℝ | ∑ i, c i * Dp i ≤ W} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩
      simp only [Set.mem_setOf_eq, actVec, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
      exact hW s hs
    · intro u hu v hv a b ha hb hab
      simp only [Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hv ⊢
      have e : ∑ i, (a * u i + b * v i) * Dp i = a * ∑ i, u i * Dp i + b * ∑ i, v i * Dp i := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e]
      have h1 := mul_le_mul_of_nonneg_left hu ha
      have h2 := mul_le_mul_of_nonneg_left hv hb
      have : a * W + b * W = W := by rw [← add_mul, hab, one_mul]
      linarith
  exact hsub hc

theorem cprime_delta (net : Network L N J) (hm : ∀ i, 0 < net.m i ∧ net.m i ≤ 1)
    {a : QIdx net → ℝ} (ha : a ∈ Cprime net) :
    ∃ f, IsAdmissibleFlow net a f ∧ ∃ c ∈ coS net, ∃ δ : ℝ, 0 < δ ∧
      ∀ i, (1 + δ) * (fhat f i / net.m i) ≤ c i := by
  obtain ⟨-, f, hf, c, hc, hci⟩ := ha
  refine ⟨f, hf, c, hc, ?_⟩
  have hfh : ∀ i, 0 ≤ fhat f i := fun i => Finset.sum_nonneg fun j _ => hf.1 i j
  set t : Fin N → ℝ := fun i => if 0 < fhat f i then c i / (fhat f i / net.m i) - 1 else 1 with ht
  have htpos : ∀ i, 0 < t i := by
    intro i
    simp only [ht]
    split_ifs with h
    · have h1 := (hci i).1 h
      have h2 : 0 < fhat f i / net.m i := div_pos h (hm i).1
      rw [sub_pos, one_lt_div h2]; exact h1
    · exact one_pos
  set S := ∑ i, 1 / t i with hS
  have hSnn : 0 ≤ S := Finset.sum_nonneg fun i _ => (one_div_pos.mpr (htpos i)).le
  refine ⟨1 / (1 + S), by positivity, fun i => ?_⟩
  have hδ : 1 / (1 + S) ≤ t i := by
    have h1 : 1 / t i ≤ 1 + S := by
      have : 1 / t i ≤ S := Finset.single_le_sum (f := fun i => 1 / t i)
        (fun j _ => (one_div_pos.mpr (htpos j)).le) (Finset.mem_univ i)
      linarith
    have := one_div_le_one_div_of_le (one_div_pos.mpr (htpos i)) h1
    rwa [one_div_one_div] at this
  by_cases h : 0 < fhat f i
  · have h2 : 0 < fhat f i / net.m i := div_pos h (hm i).1
    have hti : t i = c i / (fhat f i / net.m i) - 1 := by simp [ht, h]
    rw [hti] at hδ
    have : 1 + 1 / (1 + S) ≤ c i / (fhat f i / net.m i) := by linarith
    calc (1 + 1 / (1 + S)) * (fhat f i / net.m i) ≤ c i / (fhat f i / net.m i) * (fhat f i / net.m i) :=
          mul_le_mul_of_nonneg_right this h2.le
      _ = c i := div_mul_cancel₀ _ h2.ne'
  · have h0 : fhat f i = 0 := le_antisymm (not_lt.mp h) (hfh i)
    rw [h0, zero_div, mul_zero]
    exact coS_nonneg net hc i

theorem C_part (net : Network L N J) (hm : ∀ i, 0 < net.m i ∧ net.m i ≤ 1)
    (x : QIdx net → ℕ) (p : QIdx net) (a : Fin N) (ps : List (Fin N))
    (ha : net.q a = p.1.1) (hch : (a :: ps).IsChain (fun i i' => net.h i = net.q i'))
    (hl : net.h ((a :: ps).getLast (by simp)) ∈ net.V p.1.2) (W : ℝ)
    (hW : ∀ i j, D net x i j ≤ W) :
    ∃ i, (x p : ℝ) * net.m i ≤ ((ps.length + 1 : ℕ) : ℝ) * W := by
  have tele := list_tele net.q net.h (fun l => (xval net x l p.1.2 : ℝ)) ps a hch
  rw [ha, xval_q, xval_V net x hl] at tele
  obtain ⟨i, -, hle⟩ := list_exists (fun i => (xval net x (net.q i) p.1.2 : ℝ) -
    (xval net x (net.h i) p.1.2 : ℝ)) (a :: ps) (by simp)
  rw [tele, List.length_cons] at hle
  refine ⟨i, ?_⟩
  have hD := hW i p.1.2
  rw [D_eq] at hD
  simp only [Nat.cast_zero, sub_zero] at hle
  calc (x p : ℝ) * net.m i
      ≤ (((ps.length + 1 : ℕ) : ℝ) * ((xval net x (net.q i) p.1.2 : ℝ) -
          (xval net x (net.h i) p.1.2 : ℝ))) * net.m i :=
        mul_le_mul_of_nonneg_right hle (hm i).1.le
    _ = ((ps.length + 1 : ℕ) : ℝ) * (((xval net x (net.q i) p.1.2 : ℝ) -
          (xval net x (net.h i) p.1.2 : ℝ)) * net.m i) := by ring
    _ ≤ ((ps.length + 1 : ℕ) : ℝ) * W := mul_le_mul_of_nonneg_left hD (by positivity)

theorem A_part (net : Network L N J) (hC1 : C1 net) (hm : ∀ i, 0 < net.m i ∧ net.m i ≤ 1)
    {a : QIdx net → ℝ} {f : Fin N → Fin J → ℝ} (hf : IsAdmissibleFlow net a f)
    {c : Fin N → ℝ} (hc : c ∈ coS net) {δ : ℝ} (hδ : 0 < δ)
    (hcδ : ∀ i, (1 + δ) * (fhat f i / net.m i) ≤ c i)
    (x : QIdx net → ℕ) (jhat : Fin N → Fin J) (hD : ∀ i j, D net x i j ≤ D net x i (jhat i))
    (W : ℝ) (hW : ∀ s ∈ net.S, ∑ i ∈ s, D net x i (jhat i) ≤ W) :
    ∑ p, (x p : ℝ) * a p ≤ W / (1 + δ) := by
  classical
  have e1 : ∑ p, (x p : ℝ) * a p =
      ∑ i, ∑ j, f i j * ((xval net x (net.q i) j : ℝ) - (xval net x (net.h i) j : ℝ)) := by
    rw [Finset.sum_congr rfl (fun p _ => by rw [hf.2.1 p, mul_sub]), Finset.sum_sub_distrib,
      ident net x net.q f, ident net x net.h f, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  set Dp : Fin N → ℝ := fun i => max (D net x i (jhat i)) 0 with hDp
  have hDp0 : ∀ i, 0 ≤ Dp i := fun i => le_max_right _ _
  have e2 : ∀ i j, f i j * ((xval net x (net.q i) j : ℝ) - (xval net x (net.h i) j : ℝ)) ≤
      f i j * Dp i / net.m i := by
    intro i j
    have hmi := (hm i).1
    have : ((xval net x (net.q i) j : ℝ) - (xval net x (net.h i) j : ℝ)) = D net x i j / net.m i := by
      rw [D_eq, mul_div_assoc, div_self hmi.ne', mul_one]
    rw [this, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hf.1 i j)
    exact div_le_div_of_nonneg_right ((hD i j).trans (le_max_left _ _)) hmi.le
  have e3 : ∀ i, ∑ j, f i j * Dp i / net.m i = fhat f i / net.m i * Dp i := by
    intro i
    unfold fhat
    rw [Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e4 : ∀ i, fhat f i / net.m i * Dp i ≤ c i / (1 + δ) * Dp i := by
    intro i
    refine mul_le_mul_of_nonneg_right ?_ (hDp0 i)
    rw [le_div_iff₀ (by linarith)]
    linarith [hcδ i]
  have hS : ∀ s ∈ net.S, ∑ i ∈ s, Dp i ≤ W := by
    intro s hs
    have : ∑ i ∈ s, Dp i = ∑ i ∈ s.filter (fun i => 0 ≤ D net x i (jhat i)), D net x i (jhat i) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : 0 ≤ D net x i (jhat i)
      · rw [if_pos h, hDp]; exact max_eq_left h
      · rw [if_neg h, hDp]; exact max_eq_right (le_of_lt (not_le.mp h))
    rw [this]
    exact hW _ (hC1 s hs _ (Finset.filter_subset _ _))
  have hcW := coS_le net hC1 Dp W hS hDp0 hc
  calc ∑ p, (x p : ℝ) * a p ≤ ∑ i, ∑ j, f i j * Dp i / net.m i := by
        rw [e1]; exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => e2 i j
    _ = ∑ i, fhat f i / net.m i * Dp i := Finset.sum_congr rfl fun i _ => e3 i
    _ ≤ ∑ i, c i / (1 + δ) * Dp i := Finset.sum_le_sum fun i _ => e4 i
    _ = (∑ i, c i * Dp i) / (1 + δ) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ W / (1 + δ) := div_le_div_of_nonneg_right hcW (by linarith)

theorem B_part (net : Network L N J) (hm : ∀ i, 0 < net.m i ∧ net.m i ≤ 1)
    (g : (QIdx net → ℕ) → MultiAct N J) (x : QIdx net → ℕ) (jhat : Fin N → Fin J)
    (chat : Finset (Fin N))
    (hgx : ∀ i, g x i =
        if i ∈ chat ∧
            (Finset.univ.filter fun i' => net.q i' = net.q i).card < xval net x (net.q i) (jhat i)
        then some (jhat i) else none) :
    ∑ i ∈ chat, D net x i (jhat i) - (N : ℝ) * N ≤
      ∑ i, ∑ j, (if g x i = some j then D net x i j else 0) := by
  classical
  have e1 : ∀ i, ∑ j, (if g x i = some j then D net x i j else 0) =
      if i ∈ chat ∧
            (Finset.univ.filter fun i' => net.q i' = net.q i).card < xval net x (net.q i) (jhat i)
        then D net x i (jhat i) else 0 := by
    intro i
    by_cases h : i ∈ chat ∧
        (Finset.univ.filter fun i' => net.q i' = net.q i).card < xval net x (net.q i) (jhat i)
    · rw [if_pos h]
      simp only [hgx i, if_pos h, Option.some.injEq]
      rw [Finset.sum_ite_eq]; simp
    · rw [if_neg h]
      simp [hgx i, if_neg h]
  rw [Finset.sum_congr rfl (fun i _ => e1 i), ← Finset.sum_filter]
  have hsplit := Finset.sum_filter_add_sum_filter_not chat
    (fun i => (Finset.univ.filter fun i' => net.q i' = net.q i).card < xval net x (net.q i) (jhat i))
    (fun i => D net x i (jhat i))
  have hfeq : Finset.univ.filter (fun i => i ∈ chat ∧
      (Finset.univ.filter fun i' => net.q i' = net.q i).card < xval net x (net.q i) (jhat i)) =
      chat.filter (fun i =>
      (Finset.univ.filter fun i' => net.q i' = net.q i).card < xval net x (net.q i) (jhat i)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hfeq]
  have hbad : ∑ i ∈ chat.filter (fun i => ¬ (Finset.univ.filter fun i' => net.q i' = net.q i).card <
      xval net x (net.q i) (jhat i)), D net x i (jhat i) ≤ (N : ℝ) * N := by
    calc _ ≤ ∑ i ∈ chat.filter (fun i => ¬ (Finset.univ.filter fun i' => net.q i' = net.q i).card <
          xval net x (net.q i) (jhat i)), (N : ℝ) := by
          refine Finset.sum_le_sum fun i hi => ?_
          simp only [Finset.mem_filter, not_lt] at hi
          have h1 : (xval net x (net.q i) (jhat i) : ℝ) ≤ N := by
            have := hi.2.trans ((Finset.card_le_univ _).trans (le_of_eq (Fintype.card_fin N)))
            exact_mod_cast this
          rw [D_eq]
          have hm1 := hm i
          have h2 : (0 : ℝ) ≤ xval net x (net.h i) (jhat i) := Nat.cast_nonneg _
          have h3 : (0 : ℝ) ≤ xval net x (net.q i) (jhat i) := Nat.cast_nonneg _
          nlinarith
      _ ≤ ∑ i : Fin N, (N : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => Nat.cast_nonneg _)
      _ = (N : ℝ) * N := by simp
  linarith

end CQDrift

open CQDrift in
theorem solution {L N J : ℕ} (net : Network L N J) (hC1 : C1 net)
    (hempty : (∅ : Finset (Fin N)) ∈ net.S) (hsingle : ∀ i : Fin N, ({i} : Finset (Fin N)) ∈ net.S)
    (hm : ∀ i, 0 < net.m i ∧ net.m i ≤ 1) (hC2 : C2 net)
    (g : (QIdx net → ℕ) → MultiAct N J) (hg : IsPi0Rule net g)
    (α : ArrivalLaw net) (hα : Admissible α) (ha : meanRate α ∈ Cprime net)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧
      (∀ x : QIdx net → ℕ,
        Summable (fun y => (transProb net g α x y).toReal * ∑ p, ((y p : ℝ)) ^ 2)) ∧
      ∀ x : QIdx net → ℕ, b ≤ ∑ p, ((x p : ℝ)) ^ 2 →
        (∑' y, (transProb net g α x y).toReal * ∑ p, ((y p : ℝ)) ^ 2)
          - ∑ p, ((x p : ℝ)) ^ 2 < -ε := by
  classical
  obtain ⟨f, hf, c, hc, δ, hδ, hcδ⟩ := cprime_delta net hm ha
  have hC2' : ∀ p : QIdx net, ∃ a : Fin N, ∃ ps : List (Fin N), net.q a = p.1.1 ∧
      (a :: ps).IsChain (fun i i' => net.h i = net.q i') ∧
      net.h ((a :: ps).getLast (by simp)) ∈ net.V p.1.2 := by
    intro p
    obtain ⟨path, hne, h1, h2, h3⟩ := hC2 p.1.2 p.1.1 p.2
    cases path with
    | nil => exact absurd rfl hne
    | cons a ps => exact ⟨a, ps, h1, h2, h3⟩
  choose pa pps hpa1 hpa2 hpa3 using hC2'
  set Lsum : ℝ := ∑ p, (((pps p).length + 1 : ℕ) : ℝ) with hLsum
  have hL0 : 0 ≤ Lsum := Finset.sum_nonneg fun p _ => Nat.cast_nonneg _
  set μ : ℝ := 1 / (1 + ∑ i, 1 / net.m i) with hμdef
  have hS0 : 0 ≤ ∑ i, 1 / net.m i := Finset.sum_nonneg fun i _ => (one_div_pos.mpr (hm i).1).le
  have hμ : 0 < μ := by positivity
  have hμm : ∀ i, μ ≤ net.m i := by
    intro i
    have h1 : 1 / net.m i ≤ 1 + ∑ i, 1 / net.m i := by
      have : 1 / net.m i ≤ ∑ i, 1 / net.m i := Finset.single_le_sum (f := fun i => 1 / net.m i)
        (fun j _ => (one_div_pos.mpr (hm j).1).le) (Finset.mem_univ i)
      linarith
    have := one_div_le_one_div_of_le (one_div_pos.mpr (hm i).1) h1
    rwa [one_div_one_div] at this
  set K : ℝ := ∑ p : QIdx net, (3 * (N : ℝ) ^ 2 + 2 * smom α p) with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun p _ => by
    have : 0 ≤ smom α p := tsum_nonneg fun k => mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
    positivity
  set c1 : ℝ := 2 - 2 / (1 + δ) with hc1
  have hc1pos : 0 < c1 := by
    have : 2 / (1 + δ) < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
    linarith
  set B0 : ℝ := 2 * (N : ℝ) ^ 2 + K + ε with hB0
  have hB0 : 0 < B0 := by positivity
  set T0 : ℝ := B0 * (Lsum + 1) / (c1 * μ) + 1 with hT0
  have hT0pos : 0 < T0 := by positivity
  refine ⟨(Fintype.card (QIdx net) : ℝ) * T0 ^ 2 + 1,
    add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) one_pos,
    fun x => (drift_bound net hm g hg α hα x).1, fun x hx => ?_⟩
  obtain ⟨-, hdr⟩ := drift_bound net hm g hg α hα x
  obtain ⟨jhat, hD, chat, hchat, hmax, hgx⟩ := hg x
  set W := ∑ i ∈ chat, D net x i (jhat i) with hW
  have hW0 : 0 ≤ W := by have := hmax ∅ hempty; simpa using this
  have hA := A_part net hC1 hm hf hc hδ hcδ x jhat hD W hmax
  have hB := B_part net hm g x jhat chat hgx
  have hWD : ∀ i j, D net x i j ≤ W := by
    intro i j
    refine (hD i j).trans ?_
    have := hmax {i} (hsingle i)
    simpa using this
  -- a large queue
  obtain ⟨p, hp⟩ : ∃ p, T0 ^ 2 < ((x p : ℝ)) ^ 2 := by
    by_contra hcon
    push_neg at hcon
    have : ∑ p, ((x p : ℝ)) ^ 2 ≤ ∑ _p : QIdx net, T0 ^ 2 := Finset.sum_le_sum fun p _ => hcon p
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    linarith
  have hxp : T0 < (x p : ℝ) := lt_of_pow_lt_pow_left₀ 2 (Nat.cast_nonneg _) hp
  obtain ⟨i, hi⟩ := C_part net hm x p (pa p) (pps p) (hpa1 p) (hpa2 p) (hpa3 p) W hWD
  have hlen : (((pps p).length + 1 : ℕ) : ℝ) ≤ Lsum :=
    Finset.single_le_sum (f := fun p => (((pps p).length + 1 : ℕ) : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ p)
  have h1 : μ * (x p : ℝ) ≤ (Lsum + 1) * W := by
    calc μ * (x p : ℝ) ≤ net.m i * (x p : ℝ) := mul_le_mul_of_nonneg_right (hμm i) (Nat.cast_nonneg _)
      _ = (x p : ℝ) * net.m i := by ring
      _ ≤ (((pps p).length + 1 : ℕ) : ℝ) * W := hi
      _ ≤ (Lsum + 1) * W := mul_le_mul_of_nonneg_right (by linarith) hW0
  have h2 : μ * T0 = B0 * (Lsum + 1) / c1 + μ := by
    rw [hT0]; field_simp
  have h3 : B0 * (Lsum + 1) / c1 < (Lsum + 1) * W := by
    have := mul_lt_mul_of_pos_left hxp hμ
    linarith
  have h4 : B0 < c1 * W := by
    rw [div_lt_iff₀ hc1pos] at h3
    have : B0 * (Lsum + 1) < (c1 * W) * (Lsum + 1) := by linarith
    exact lt_of_mul_lt_mul_right this (by linarith)
  have h5 : 2 * W / (1 + δ) - 2 * W = -c1 * W := by rw [hc1]; ring
  have hA2 : 2 * ∑ p, (x p : ℝ) * meanRate α p ≤ 2 * W / (1 + δ) := by
    have := mul_le_mul_of_nonneg_left hA (by norm_num : (0 : ℝ) ≤ 2)
    rw [mul_div_assoc]; exact this
  linarith
