-- Prove2me | solution 1 for IntADSat.lemma_B_4
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:19:59.339416+00:00
-- url     : https://prove2.me/submissions/f31dabf6-c993-4d4c-91ee-34e113f4d402

import Mathlib
import Definitions.hex_4a.hex_9d.Def_QuasiPolyTrace_bin
import Definitions.hex_b6.hex_13.Def_IntADSat_expect
import Definitions.hex_22.hex_d1.Def_IntADSat_deg
import Definitions.hex_58.hex_60.Def_IntADSat_binomLE
import Definitions.hex_77.hex_70.Def_IntADSat_binomGE

set_option autoImplicit false

open IntADSat

namespace P2M_4842d33f

open Finset

/-! ### Sums over subsets of a finite set -/

lemma sum_powerset_filter_mul {α : Type*} [DecidableEq α] (P Q : α → Prop) [DecidablePred P]
    [DecidablePred Q] (s : Finset α) (hPQ : ∀ x ∈ s, ¬ (P x ∧ Q x)) (F G : Finset α → ℝ) :
    ∑ E ∈ s.powerset, F (E.filter P) * G (E.filter Q) =
      2 ^ (s.filter (fun x => ¬ P x ∧ ¬ Q x)).card *
        ((∑ X ∈ (s.filter P).powerset, F X) * (∑ Y ∈ (s.filter Q).powerset, G Y)) := by
  induction s using Finset.induction_on generalizing F G with
  | empty => simp
  | insert a s ha ih =>
    have hPQ' : ∀ x ∈ s, ¬ (P x ∧ Q x) := fun x hx => hPQ x (mem_insert_of_mem hx)
    rw [sum_powerset_insert ha]
    by_cases hPa : P a
    · have hQa : ¬ Q a := fun hQ => hPQ a (mem_insert_self a s) ⟨hPa, hQ⟩
      have e1 : ∀ E : Finset α, (insert a E).filter P = insert a (E.filter P) := fun E => by
        rw [filter_insert, if_pos hPa]
      have e2 : ∀ E : Finset α, (insert a E).filter Q = E.filter Q := fun E => by
        rw [filter_insert, if_neg hQa]
      have e3 : (insert a s).filter (fun x => ¬ P x ∧ ¬ Q x) =
          s.filter (fun x => ¬ P x ∧ ¬ Q x) := by
        rw [filter_insert, if_neg (fun h => h.1 hPa)]
      have ha' : a ∉ s.filter P := fun h => ha (mem_filter.1 h).1
      simp only [e1, e2, e3]
      rw [ih hPQ' F G, ih hPQ' (fun X => F (insert a X)) G, sum_powerset_insert ha']
      ring
    · by_cases hQa : Q a
      · have e1 : ∀ E : Finset α, (insert a E).filter P = E.filter P := fun E => by
          rw [filter_insert, if_neg hPa]
        have e2 : ∀ E : Finset α, (insert a E).filter Q = insert a (E.filter Q) := fun E => by
          rw [filter_insert, if_pos hQa]
        have e3 : (insert a s).filter (fun x => ¬ P x ∧ ¬ Q x) =
            s.filter (fun x => ¬ P x ∧ ¬ Q x) := by
          rw [filter_insert, if_neg (fun h => h.2 hQa)]
        have ha' : a ∉ s.filter Q := fun h => ha (mem_filter.1 h).1
        simp only [e1, e2, e3]
        rw [ih hPQ' F G, ih hPQ' F (fun X => G (insert a X)), sum_powerset_insert ha']
        ring
      · have e1 : ∀ E : Finset α, (insert a E).filter P = E.filter P := fun E => by
          rw [filter_insert, if_neg hPa]
        have e2 : ∀ E : Finset α, (insert a E).filter Q = E.filter Q := fun E => by
          rw [filter_insert, if_neg hQa]
        have e3 : (insert a s).filter (fun x => ¬ P x ∧ ¬ Q x) =
            insert a (s.filter (fun x => ¬ P x ∧ ¬ Q x)) := by
          rw [filter_insert, if_pos ⟨hPa, hQa⟩]
        have ha' : a ∉ s.filter (fun x => ¬ P x ∧ ¬ Q x) := fun h => ha (mem_filter.1 h).1
        simp only [e1, e2, e3]
        rw [ih hPQ' F G, card_insert_of_notMem ha', pow_succ]
        ring

lemma sum_powerset_filter {α : Type*} [DecidableEq α] (P : α → Prop) [DecidablePred P]
    (s : Finset α) (F : Finset α → ℝ) :
    ∑ E ∈ s.powerset, F (E.filter P) =
      2 ^ (s.filter (fun x => ¬ P x)).card * ∑ X ∈ (s.filter P).powerset, F X := by
  induction s using Finset.induction_on generalizing F with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_powerset_insert ha]
    by_cases hPa : P a
    · have e1 : ∀ E : Finset α, (insert a E).filter P = insert a (E.filter P) := fun E => by
        rw [filter_insert, if_pos hPa]
      have e3 : (insert a s).filter (fun x => ¬ P x) = s.filter (fun x => ¬ P x) := by
        rw [filter_insert, if_neg (not_not.2 hPa)]
      have ha' : a ∉ s.filter P := fun h => ha (mem_filter.1 h).1
      simp only [e1, e3]
      rw [ih F, ih (fun X => F (insert a X)), sum_powerset_insert ha']
      ring
    · have e1 : ∀ E : Finset α, (insert a E).filter P = E.filter P := fun E => by
        rw [filter_insert, if_neg hPa]
      have e3 : (insert a s).filter (fun x => ¬ P x) = insert a (s.filter (fun x => ¬ P x)) := by
        rw [filter_insert, if_pos hPa]
      have ha' : a ∉ s.filter (fun x => ¬ P x) := fun h => ha (mem_filter.1 h).1
      simp only [e1, e3]
      rw [ih F, card_insert_of_notMem ha', pow_succ]
      ring

lemma half_pow_mul_two_pow (a k : ℕ) (X : ℝ) :
    (1/2:ℝ) ^ (a + k) * (2 ^ k * X) = (1/2) ^ a * X := by
  have h : (1/2:ℝ) ^ k * 2 ^ k = 1 := by rw [← mul_pow]; norm_num
  calc (1/2:ℝ) ^ (a + k) * (2 ^ k * X) = (1/2) ^ a * X * ((1/2) ^ k * 2 ^ k) := by
        rw [pow_add]; ring
    _ = (1/2) ^ a * X := by rw [h, mul_one]

/-! ### Graphs as subsets of the edge set of the complete graph -/

open scoped Classical in
lemma sum_graphs_eq {n : ℕ} (F : Finset (Sym2 (Fin n)) → ℝ) :
    ∑ G : SimpleGraph (Fin n), F G.edgeFinset =
      ∑ E ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset.powerset, F E := by
  refine Finset.sum_nbij' (fun G : SimpleGraph (Fin n) => G.edgeFinset)
    (fun E : Finset (Sym2 (Fin n)) => SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n))))
    ?_ ?_ ?_ ?_ ?_
  · intro G _
    rw [mem_powerset]
    exact SimpleGraph.edgeFinset_mono le_top
  · intro E _
    exact mem_univ _
  · intro G _
    simp
  · intro E hE
    rw [mem_powerset] at hE
    ext e
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
      Finset.mem_coe, Sym2.mem_diagSet]
    constructor
    · exact fun h => h.1
    · intro h
      exact ⟨h, SimpleGraph.not_isDiag_of_mem_edgeFinset (hE h)⟩
  · intro G _
    rfl

open scoped Classical in
lemma deg_eq {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    deg G v = (G.edgeFinset.filter (fun e => v ∈ e)).card := by
  unfold deg
  rw [← SimpleGraph.incidenceFinset_eq_filter, SimpleGraph.card_incidenceFinset_eq_degree,
    ← SimpleGraph.card_neighborSet_eq_degree, Set.ncard_eq_toFinset_card', Set.toFinset_card]

open scoped Classical in
lemma card_top_filter {n : ℕ} (v : Fin n) :
    (((⊤ : SimpleGraph (Fin n)).edgeFinset).filter (fun e => v ∈ e)).card = n - 1 := by
  rw [← SimpleGraph.incidenceFinset_eq_filter, SimpleGraph.card_incidenceFinset_eq_degree]
  have := SimpleGraph.complete_graph_degree v
  simpa using this

open scoped Classical in
lemma card_pairs_eq (n : ℕ) :
    (LPCommunity.SBMRecovery.pairs n).card = ((⊤ : SimpleGraph (Fin n)).edgeFinset).card := by
  apply Finset.card_bij (fun p _ => s(p.1, p.2))
  · intro p hp
    simp only [LPCommunity.SBMRecovery.pairs, mem_filter, mem_univ, true_and] at hp
    simp [hp.ne]
  · intro p hp q hq h
    simp only [LPCommunity.SBMRecovery.pairs, mem_filter, mem_univ, true_and] at hp hq
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      rw [h1, h2] at hp
      exact lt_asymm hp hq
  · intro e he
    induction e using Sym2.ind with
    | h a b =>
      have hab : a ≠ b := by simpa using he
      rcases lt_or_gt_of_ne hab with h | h
      · exact ⟨(a, b), by simp [LPCommunity.SBMRecovery.pairs, h], rfl⟩
      · exact ⟨(b, a), by simp [LPCommunity.SBMRecovery.pairs, h], Sym2.eq_swap⟩

open scoped Classical in
lemma edgeWeight_half {n : ℕ} (G : SimpleGraph (Fin n)) :
    LPCommunity.SBMRecovery.edgeWeight G (fun _ _ => (1/2 : ℝ)) =
      (1/2) ^ (LPCommunity.SBMRecovery.pairs n).card := by
  unfold LPCommunity.SBMRecovery.edgeWeight
  have hc : LPCommunity.SBMRecovery.clamp01 (1/2) = 1/2 := by
    norm_num [LPCommunity.SBMRecovery.clamp01]
  rw [← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro p _
  simp only [hc]
  split_ifs <;> norm_num

open scoped Classical in
lemma expect_eq {n : ℕ} (X : SimpleGraph (Fin n) → ℝ) :
    expect n X = (1/2) ^ ((⊤ : SimpleGraph (Fin n)).edgeFinset).card * ∑ G, X G := by
  unfold IntADSat.expect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun G _ => ?_
  rw [edgeWeight_half, card_pairs_eq]

/-! ### Degree sums -/

open scoped Classical in
lemma sum_one_vertex {n : ℕ} (v : Fin n) (f : ℕ → ℝ) :
    ∑ G : SimpleGraph (Fin n), f (deg G v) =
      2 ^ (((⊤ : SimpleGraph (Fin n)).edgeFinset).filter (fun e => ¬ v ∈ e)).card *
        ∑ m ∈ range (n - 1 + 1), ((n-1).choose m : ℝ) * f m := by
  have h1 : ∑ G : SimpleGraph (Fin n), f (deg G v) =
      ∑ E ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset.powerset,
        f (E.filter (fun e => v ∈ e)).card := by
    rw [← sum_graphs_eq (fun E => f (E.filter (fun e => v ∈ e)).card)]
    simp only [deg_eq]
  rw [h1, sum_powerset_filter (fun e => v ∈ e) _ (fun X => f X.card),
    sum_powerset_apply_card f, card_top_filter]
  simp only [nsmul_eq_mul]

open scoped Classical in
lemma sum_two_vertex {n : ℕ} (v w : Fin n) (hvw : v ≠ w) (f g : ℕ → ℝ) :
    ∑ G : SimpleGraph (Fin n), f (deg G v) * g (deg G w) =
      2 ^ ((((⊤ : SimpleGraph (Fin n)).edgeFinset.erase s(v, w)).filter
          (fun e => ¬ v ∈ e ∧ ¬ w ∈ e)).card) *
        ((∑ m ∈ range (n - 2 + 1), ((n-2).choose m : ℝ) * f m) *
            (∑ m ∈ range (n - 2 + 1), ((n-2).choose m : ℝ) * g m) +
         (∑ m ∈ range (n - 2 + 1), ((n-2).choose m : ℝ) * f (m+1)) *
            (∑ m ∈ range (n - 2 + 1), ((n-2).choose m : ℝ) * g (m+1))) := by
  have he0 : s(v, w) ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset := by simp [hvw]
  have hdisj : ∀ x ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset.erase s(v, w),
      ¬ (v ∈ x ∧ w ∈ x) := by
    intro x hx hvx
    exact (mem_erase.1 hx).1 ((Sym2.mem_and_mem_iff hvw).1 hvx)
  have hcardP : (((⊤ : SimpleGraph (Fin n)).edgeFinset.erase s(v, w)).filter
      (fun e => v ∈ e)).card = n - 2 := by
    rw [filter_erase, card_erase_of_mem (mem_filter.2 ⟨he0, Sym2.mem_mk_left v w⟩),
      card_top_filter]
    omega
  have hcardQ : (((⊤ : SimpleGraph (Fin n)).edgeFinset.erase s(v, w)).filter
      (fun e => w ∈ e)).card = n - 2 := by
    rw [filter_erase, card_erase_of_mem (mem_filter.2 ⟨he0, Sym2.mem_mk_right v w⟩),
      card_top_filter]
    omega
  have h1 : ∑ G : SimpleGraph (Fin n), f (deg G v) * g (deg G w) =
      ∑ E ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset.powerset,
        f (E.filter (fun e => v ∈ e)).card * g (E.filter (fun e => w ∈ e)).card := by
    rw [← sum_graphs_eq (fun E =>
      f (E.filter (fun e => v ∈ e)).card * g (E.filter (fun e => w ∈ e)).card)]
    simp only [deg_eq]
  have h2 : ∑ E ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset.powerset,
        f (E.filter (fun e => v ∈ e)).card * g (E.filter (fun e => w ∈ e)).card =
      ∑ E ∈ ((⊤ : SimpleGraph (Fin n)).edgeFinset.erase s(v, w)).powerset,
        (f (E.filter (fun e => v ∈ e)).card * g (E.filter (fun e => w ∈ e)).card +
         f ((E.filter (fun e => v ∈ e)).card + 1) *
           g ((E.filter (fun e => w ∈ e)).card + 1)) := by
    conv_lhs => rw [← insert_erase he0]
    rw [sum_powerset_insert (notMem_erase _ _), ← sum_add_distrib]
    refine sum_congr rfl fun E hE => ?_
    have hE0 : s(v, w) ∉ E := fun h => notMem_erase _ _ (mem_powerset.1 hE h)
    rw [filter_insert, if_pos (Sym2.mem_mk_left v w), filter_insert,
      if_pos (Sym2.mem_mk_right v w),
      card_insert_of_notMem (fun h => hE0 (mem_filter.1 h).1),
      card_insert_of_notMem (fun h => hE0 (mem_filter.1 h).1)]
  rw [h1, h2, sum_add_distrib,
    sum_powerset_filter_mul (fun e => v ∈ e) (fun e => w ∈ e) _ hdisj
      (fun X => f X.card) (fun Y => g Y.card),
    sum_powerset_filter_mul (fun e => v ∈ e) (fun e => w ∈ e) _ hdisj
      (fun X => f (X.card + 1)) (fun Y => g (Y.card + 1)),
    sum_powerset_apply_card (fun m => f m), sum_powerset_apply_card (fun m => g m),
    sum_powerset_apply_card (fun m => f (m + 1)), sum_powerset_apply_card (fun m => g (m + 1)),
    hcardP, hcardQ]
  simp only [nsmul_eq_mul]
  ring

/-! ### Expectations -/

open scoped Classical in
lemma expect_one_vertex {n : ℕ} (v : Fin n) (f : ℕ → ℝ) :
    expect n (fun G => f (deg G v)) =
      (1/2) ^ (n - 1) * ∑ m ∈ range (n - 1 + 1), ((n-1).choose m : ℝ) * f m := by
  rw [expect_eq, sum_one_vertex]
  have hcard : (((⊤ : SimpleGraph (Fin n)).edgeFinset).filter (fun e => v ∈ e)).card +
      (((⊤ : SimpleGraph (Fin n)).edgeFinset).filter (fun e => ¬ v ∈ e)).card =
      ((⊤ : SimpleGraph (Fin n)).edgeFinset).card := card_filter_add_card_filter_not _
  rw [card_top_filter] at hcard
  rw [← hcard, half_pow_mul_two_pow]

open scoped Classical in
lemma expect_two_vertex {n : ℕ} (v w : Fin n) (hvw : v ≠ w) (f g : ℕ → ℝ) :
    expect n (fun G => f (deg G v) * g (deg G w)) =
      (1/2) * (((1/2)^(n-2) * ∑ m ∈ range (n - 2 + 1), ((n-2).choose m : ℝ) * f m) *
            ((1/2)^(n-2) * ∑ m ∈ range (n - 2 + 1), ((n-2).choose m : ℝ) * g m) +
         ((1/2)^(n-2) * ∑ m ∈ range (n - 2 + 1), ((n-2).choose m : ℝ) * f (m+1)) *
            ((1/2)^(n-2) * ∑ m ∈ range (n - 2 + 1), ((n-2).choose m : ℝ) * g (m+1))) := by
  rw [expect_eq, sum_two_vertex v w hvw]
  have he0 : s(v, w) ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset := by simp [hvw]
  have hdisj : ∀ x ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset.erase s(v, w),
      ¬ (v ∈ x ∧ w ∈ x) := by
    intro x hx hvx
    exact (mem_erase.1 hx).1 ((Sym2.mem_and_mem_iff hvw).1 hvx)
  have hcardP : (((⊤ : SimpleGraph (Fin n)).edgeFinset.erase s(v, w)).filter
      (fun e => v ∈ e)).card = n - 2 := by
    rw [filter_erase, card_erase_of_mem (mem_filter.2 ⟨he0, Sym2.mem_mk_left v w⟩),
      card_top_filter]
    omega
  have hcardQ : (((⊤ : SimpleGraph (Fin n)).edgeFinset.erase s(v, w)).filter
      (fun e => w ∈ e)).card = n - 2 := by
    rw [filter_erase, card_erase_of_mem (mem_filter.2 ⟨he0, Sym2.mem_mk_right v w⟩),
      card_top_filter]
    omega
  have hU : ((⊤ : SimpleGraph (Fin n)).edgeFinset.erase s(v, w)).card + 1 =
      ((⊤ : SimpleGraph (Fin n)).edgeFinset).card := card_erase_add_one he0
  have hA : (((⊤ : SimpleGraph (Fin n)).edgeFinset.erase s(v, w)).filter
        (fun e => v ∈ e)).card +
      (((⊤ : SimpleGraph (Fin n)).edgeFinset.erase s(v, w)).filter
        (fun e => ¬ v ∈ e)).card =
      ((⊤ : SimpleGraph (Fin n)).edgeFinset.erase s(v, w)).card :=
    card_filter_add_card_filter_not _
  have hB : ((((⊤ : SimpleGraph (Fin n)).edgeFinset.erase s(v, w)).filter
        (fun e => ¬ v ∈ e)).filter (fun e => w ∈ e)).card +
      ((((⊤ : SimpleGraph (Fin n)).edgeFinset.erase s(v, w)).filter
        (fun e => ¬ v ∈ e)).filter (fun e => ¬ w ∈ e)).card =
      (((⊤ : SimpleGraph (Fin n)).edgeFinset.erase s(v, w)).filter
        (fun e => ¬ v ∈ e)).card :=
    card_filter_add_card_filter_not _
  have hC : (((⊤ : SimpleGraph (Fin n)).edgeFinset.erase s(v, w)).filter
        (fun e => ¬ v ∈ e)).filter (fun e => w ∈ e) =
      ((⊤ : SimpleGraph (Fin n)).edgeFinset.erase s(v, w)).filter (fun e => w ∈ e) := by
    rw [filter_filter]
    apply filter_congr
    intro x hx
    exact ⟨fun h => h.2, fun h => ⟨fun hv => hdisj x hx ⟨hv, h⟩, h⟩⟩
  have hD : (((⊤ : SimpleGraph (Fin n)).edgeFinset.erase s(v, w)).filter
        (fun e => ¬ v ∈ e)).filter (fun e => ¬ w ∈ e) =
      ((⊤ : SimpleGraph (Fin n)).edgeFinset.erase s(v, w)).filter
        (fun e => ¬ v ∈ e ∧ ¬ w ∈ e) := by
    rw [filter_filter]
  rw [hC, hD, hcardQ] at hB
  rw [hcardP] at hA
  have hk : ((⊤ : SimpleGraph (Fin n)).edgeFinset).card =
      ((n - 2) + (n - 2) + 1) + (((⊤ : SimpleGraph (Fin n)).edgeFinset.erase s(v, w)).filter
          (fun e => ¬ v ∈ e ∧ ¬ w ∈ e)).card := by omega
  rw [hk, half_pow_mul_two_pow]
  ring

lemma expect_sum {n : ℕ} {ι : Type*} (s : Finset ι) (X : ι → SimpleGraph (Fin n) → ℝ) :
    expect n (fun G => ∑ i ∈ s, X i G) = ∑ i ∈ s, expect n (X i) := by
  unfold IntADSat.expect
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

/-! ### The variance bound -/

lemma final_ineq (n π s0 s1 : ℝ) (hn : 1 ≤ n) (hπ : 0 < π) (hπs : π = (s0 + s1) / 2) :
    (n * π + n * (n - 1) * ((1/2) * (s0 * s0 + s1 * s1)) - (n * π) ^ 2) / (n * π) ^ 2 ≤
      1 / (n * π) + (s0 - s1) ^ 2 / (4 * π ^ 2) := by
  have hn0 : 0 < n := by linarith
  have hnπ : 0 < n * π := mul_pos hn0 hπ
  have hπ0 : π ≠ 0 := hπ.ne'
  have hn0' : n ≠ 0 := hn0.ne'
  rw [div_le_iff₀ (pow_pos hnπ 2)]
  have key : (1 / (n * π) + (s0 - s1) ^ 2 / (4 * π ^ 2)) * (n * π) ^ 2 =
      n * π + n ^ 2 * (s0 - s1) ^ 2 / 4 := by
    field_simp
  rw [key]
  have h2 : (1/2) * (s0 * s0 + s1 * s1) = π ^ 2 + (s0 - s1) ^ 2 / 4 := by rw [hπs]; ring
  rw [h2]
  nlinarith [mul_nonneg hn0.le (sq_nonneg π), mul_nonneg hn0.le (sq_nonneg (s0 - s1))]

open scoped Classical in
lemma generic {n : ℕ} (hn : 2 ≤ n) (f : ℕ → ℝ) (hf : ∀ k, f k * f k = f k)
    (π s0 s1 : ℝ)
    (hπdef : π = (1/2) ^ (n - 1) * ∑ m ∈ range (n - 1 + 1), ((n-1).choose m : ℝ) * f m)
    (hs0 : s0 = (1/2) ^ (n - 2) * ∑ m ∈ range (n - 2 + 1), ((n-2).choose m : ℝ) * f m)
    (hs1 : s1 = (1/2) ^ (n - 2) * ∑ m ∈ range (n - 2 + 1), ((n-2).choose m : ℝ) * f (m + 1))
    (hπ : 0 < π) :
    (expect n (fun G => (∑ v, f (deg G v)) ^ 2) - expect n (fun G => ∑ v, f (deg G v)) ^ 2) /
      expect n (fun G => ∑ v, f (deg G v)) ^ 2 ≤
      1 / (n * π) + (s0 - s1) ^ 2 / (4 * π ^ 2) := by
  have hE1 : ∀ v : Fin n, expect n (fun G => f (deg G v)) = π := fun v => by
    rw [expect_one_vertex v f, hπdef]
  have hE2 : ∀ v w : Fin n, v ≠ w →
      expect n (fun G => f (deg G v) * f (deg G w)) = (1/2) * (s0 * s0 + s1 * s1) :=
    fun v w h => by rw [expect_two_vertex v w h f f, hs0, hs1]
  have hone : (1/2:ℝ) ^ (n - 2) * ∑ m ∈ range (n - 2 + 1), ((n-2).choose m : ℝ) = 1 := by
    rw [← Nat.cast_sum, Nat.sum_range_choose]
    push_cast
    rw [← mul_pow]
    norm_num
  have hπs : π = (s0 + s1) / 2 := by
    have hvw : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have h := expect_two_vertex _ _ hvw f (fun _ => 1)
    simp only [mul_one] at h
    rw [hone, hE1, ← hs0, ← hs1] at h
    rw [h]
    ring
  have hEZ : expect n (fun G => ∑ v, f (deg G v)) = n * π := by
    rw [expect_sum]
    simp [hE1]
  have hEZ2 : expect n (fun G => (∑ v, f (deg G v)) ^ 2) =
      n * π + n * (n - 1) * ((1/2) * (s0 * s0 + s1 * s1)) := by
    have hsq : (fun G : SimpleGraph (Fin n) => (∑ v, f (deg G v)) ^ 2) =
        fun G => ∑ v, ∑ w, f (deg G v) * f (deg G w) := by
      ext G
      rw [sq, Finset.sum_mul_sum]
    rw [hsq, expect_sum]
    simp_rw [expect_sum]
    have hrow : ∀ v : Fin n, ∑ w, expect n (fun G => f (deg G v) * f (deg G w)) =
        π + (n - 1) * ((1/2) * (s0 * s0 + s1 * s1)) := by
      intro v
      rw [← Finset.add_sum_erase _ _ (mem_univ v)]
      have hdiag : expect n (fun G => f (deg G v) * f (deg G v)) = π := by
        simp_rw [hf]
        exact hE1 v
      rw [hdiag, Finset.sum_congr rfl (fun w (hw : w ∈ (univ : Finset (Fin n)).erase v) =>
          hE2 v w (Ne.symm (ne_of_mem_erase hw))),
        sum_const, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ n)]
      push_cast
      ring
    rw [Finset.sum_congr rfl (fun v (_ : v ∈ (univ : Finset (Fin n))) => hrow v), sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hEZ, hEZ2]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  exact final_ineq n π s0 s1 hn' hπ hπs

/-! ### Binomial bookkeeping -/

lemma bin_eq_sum (N : ℕ) (t : ℤ) :
    QuasiPolyTrace.bin N t (1/2) =
      (1/2) ^ N * ∑ m ∈ range (N + 1), (N.choose m : ℝ) * (if (m : ℤ) = t then 1 else 0) := by
  unfold QuasiPolyTrace.bin
  by_cases ht : 0 ≤ t ∧ t ≤ N
  · rw [if_pos ht]
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, t = k := ⟨t.toNat, (Int.toNat_of_nonneg ht.1).symm⟩
    have hk : k ≤ N := by exact_mod_cast ht.2
    rw [Finset.sum_eq_single k]
    · rw [if_pos rfl, mul_one, Int.toNat_natCast]
      have h12 : (1 - 1/2 : ℝ) = 1/2 := by norm_num
      have hp : (1/2:ℝ) ^ k * (1/2) ^ (N - k) = (1/2) ^ N := by
        rw [← pow_add, Nat.add_sub_cancel' hk]
      rw [h12]
      linear_combination (N.choose k : ℝ) * hp
    · intro b _ hb
      rw [if_neg (show ¬ ((b : ℤ) = (k : ℤ)) by exact_mod_cast hb), mul_zero]
    · intro hk'
      exact absurd (mem_range.2 (by omega)) hk'
  · rw [if_neg ht]
    symm
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro m hm
    rw [if_neg, mul_zero]
    rintro rfl
    exact ht ⟨by positivity, by exact_mod_cast (Nat.lt_succ_iff.1 (mem_range.1 hm))⟩

lemma binom_tail_eq (N : ℕ) (c : ℕ → Prop) [DecidablePred c] :
    ∑ i ∈ range (N + 1), (if c i then QuasiPolyTrace.bin N i (1 / 2) else 0) =
      (1/2) ^ N * ∑ m ∈ range (N + 1), (N.choose m : ℝ) * (if c m then (1:ℝ) else 0) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : m ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hm)
  unfold QuasiPolyTrace.bin
  have hc : (0:ℤ) ≤ (m:ℤ) ∧ (m:ℤ) ≤ (N : ℤ) := ⟨by positivity, by exact_mod_cast hm'⟩
  rw [if_pos hc, Int.toNat_natCast]
  have h12 : (1 - 1/2 : ℝ) = 1/2 := by norm_num
  have hp : (1/2:ℝ) ^ m * (1/2) ^ (N - m) = (1/2) ^ N := by
    rw [← pow_add, Nat.add_sub_cancel' hm']
  split_ifs with h
  · rw [h12]
    linear_combination (N.choose m : ℝ) * hp
  · ring

end P2M_4842d33f

open P2M_4842d33f in
theorem solution (n : ℕ) (hn : 2 ≤ n) (u : ℤ) :
    (0 < binomLE (n - 1) u →
      (expect n (fun G => ((Finset.univ.filter fun v => (deg G v : ℤ) ≤ u).card : ℝ) ^ 2) -
          expect n (fun G => ((Finset.univ.filter fun v => (deg G v : ℤ) ≤ u).card : ℝ)) ^ 2) /
        expect n (fun G => ((Finset.univ.filter fun v => (deg G v : ℤ) ≤ u).card : ℝ)) ^ 2 ≤
      1 / (n * binomLE (n - 1) u) + QuasiPolyTrace.bin (n - 2) u (1 / 2) ^ 2 / (4 * binomLE (n - 1) u ^ 2)) ∧
    (0 < binomGE (n - 1) u →
      (expect n (fun G => ((Finset.univ.filter fun v => u ≤ (deg G v : ℤ)).card : ℝ) ^ 2) -
          expect n (fun G => ((Finset.univ.filter fun v => u ≤ (deg G v : ℤ)).card : ℝ)) ^ 2) /
        expect n (fun G => ((Finset.univ.filter fun v => u ≤ (deg G v : ℤ)).card : ℝ)) ^ 2 ≤
      1 / (n * binomGE (n - 1) u) + QuasiPolyTrace.bin (n - 2) (u - 1) (1 / 2) ^ 2 / (4 * binomGE (n - 1) u ^ 2)) := by
  constructor
  · intro hπ
    obtain ⟨f, hfdef⟩ : ∃ f : ℕ → ℝ, f = fun k : ℕ => if (k : ℤ) ≤ u then (1:ℝ) else 0 :=
      ⟨_, rfl⟩
    have hZ : expect n (fun G : SimpleGraph (Fin n) =>
        ((Finset.univ.filter fun v => (deg G v : ℤ) ≤ u).card : ℝ)) =
        expect n (fun G => ∑ v, f (deg G v)) := by
      congr 1
      ext G
      rw [Finset.natCast_card_filter, hfdef]
    have hZ2 : expect n (fun G : SimpleGraph (Fin n) =>
        ((Finset.univ.filter fun v => (deg G v : ℤ) ≤ u).card : ℝ) ^ 2) =
        expect n (fun G => (∑ v, f (deg G v)) ^ 2) := by
      congr 1
      ext G
      rw [Finset.natCast_card_filter, hfdef]
    have hπeq : binomLE (n - 1) u =
        (1/2) ^ (n - 1) * ∑ m ∈ Finset.range (n - 1 + 1), ((n-1).choose m : ℝ) * f m := by
      unfold binomLE
      rw [binom_tail_eq (n - 1) (fun i => (i : ℤ) ≤ u), hfdef]
    have hb : QuasiPolyTrace.bin (n - 2) u (1 / 2) =
        (1/2) ^ (n - 2) * ∑ m ∈ Finset.range (n - 2 + 1), ((n-2).choose m : ℝ) * f m -
        (1/2) ^ (n - 2) * ∑ m ∈ Finset.range (n - 2 + 1), ((n-2).choose m : ℝ) * f (m + 1) := by
      rw [bin_eq_sum, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← mul_sub]
      congr 1
      simp only [hfdef]
      push_cast
      split_ifs <;> first | omega | norm_num
    rw [hZ, hZ2, hb]
    rw [hπeq] at hπ ⊢
    exact generic hn f (fun k => by simp only [hfdef]; split_ifs <;> norm_num) _ _ _
      rfl rfl rfl hπ
  · intro hπ
    obtain ⟨f, hfdef⟩ : ∃ f : ℕ → ℝ, f = fun k : ℕ => if u ≤ (k : ℤ) then (1:ℝ) else 0 :=
      ⟨_, rfl⟩
    have hZ : expect n (fun G : SimpleGraph (Fin n) =>
        ((Finset.univ.filter fun v => u ≤ (deg G v : ℤ)).card : ℝ)) =
        expect n (fun G => ∑ v, f (deg G v)) := by
      congr 1
      ext G
      rw [Finset.natCast_card_filter, hfdef]
    have hZ2 : expect n (fun G : SimpleGraph (Fin n) =>
        ((Finset.univ.filter fun v => u ≤ (deg G v : ℤ)).card : ℝ) ^ 2) =
        expect n (fun G => (∑ v, f (deg G v)) ^ 2) := by
      congr 1
      ext G
      rw [Finset.natCast_card_filter, hfdef]
    have hπeq : binomGE (n - 1) u =
        (1/2) ^ (n - 1) * ∑ m ∈ Finset.range (n - 1 + 1), ((n-1).choose m : ℝ) * f m := by
      unfold binomGE
      rw [binom_tail_eq (n - 1) (fun i => u ≤ (i : ℤ)), hfdef]
    have hb : QuasiPolyTrace.bin (n - 2) (u - 1) (1 / 2) ^ 2 =
        ((1/2) ^ (n - 2) * ∑ m ∈ Finset.range (n - 2 + 1), ((n-2).choose m : ℝ) * f m -
        (1/2) ^ (n - 2) * ∑ m ∈ Finset.range (n - 2 + 1), ((n-2).choose m : ℝ) * f (m + 1)) ^ 2 := by
      have h : (1/2) ^ (n - 2) * ∑ m ∈ Finset.range (n - 2 + 1), ((n-2).choose m : ℝ) * f m -
          (1/2) ^ (n - 2) * ∑ m ∈ Finset.range (n - 2 + 1), ((n-2).choose m : ℝ) * f (m + 1) =
          - QuasiPolyTrace.bin (n - 2) (u - 1) (1 / 2) := by
        rw [bin_eq_sum, ← mul_sub, ← Finset.sum_sub_distrib, ← mul_neg,
          ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← mul_sub, ← mul_neg]
        congr 1
        simp only [hfdef]
        push_cast
        split_ifs <;> first | omega | norm_num
      rw [h, neg_sq]
    rw [hZ, hZ2, hb]
    rw [hπeq] at hπ ⊢
    exact generic hn f (fun k => by simp only [hfdef]; split_ifs <;> norm_num) _ _ _
      rfl rfl rfl hπ
