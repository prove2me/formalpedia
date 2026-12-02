-- Prove2me | solution 1 for AuctionMatroidInt.lemma_2_4_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:17:58.196095+00:00
-- url     : https://prove2.me/submissions/3afa1f1a-1016-4d9c-a714-a1bda17bcd8d

import Mathlib
import Definitions.hex_55.hex_5d.Def_CombOpt_MatroidPolytope_IsMatroid
import Definitions.hex_ba.hex_dc.Def_AuctionMatroidInt_QueryTree

section
set_option autoImplicit false

namespace AuctionMatroidInt.Dev.Basic

open CombOpt.MatroidPolytope

variable {α : Type*} [DecidableEq α]

/-- Any independent subset of `A` extends to a basis of `A`. -/
lemma exists_basis_extend [Fintype α] (I : Finset α → Prop) (A J : Finset α) (hJ : I J)
    (hJA : J ⊆ A) : ∃ B, IsBasisOf I A B ∧ J ⊆ B := by
  classical
  let C : Finset (Finset α) := A.powerset.filter (fun J' => J ⊆ J' ∧ I J')
  have hne : C.Nonempty := ⟨J, by simp [C, hJA, hJ]⟩
  obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image C Finset.card hne
  simp only [C, Finset.mem_filter, Finset.mem_powerset] at hB
  refine ⟨B, ⟨hB.1, hB.2.2, ?_⟩, hB.2.1⟩
  intro J' hBJ' hJ'A hJ'
  have : J' ∈ C := by
    simp only [C, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hJ'A, hB.2.1.trans hBJ', hJ'⟩
  have := hmax J' this
  exact (Finset.eq_of_subset_of_card_le hBJ' this).symm

/-- In a matroid, if `S` is independent and `insert v S` is not, with `v ∉ S`, a basis of
`insert v S` has the size of `S`. -/
lemma card_basis_insert [Fintype α] (I : Finset α → Prop) (hI : CombOpt.MatroidPolytope.IsMatroid I)
    (S : Finset α) (v : α) (hv : v ∉ S) (hS : I S) (hU : ¬ I (insert v S)) (B : Finset α)
    (hB : IsBasisOf I (insert v S) B) : B.card = S.card := by
  have hSb : IsBasisOf I (insert v S) S := by
    refine ⟨Finset.subset_insert _ _, hS, ?_⟩
    intro J' hSJ hJA hJ
    by_contra hne
    apply hU
    have : J' = insert v S := by
      apply Finset.Subset.antisymm hJA
      intro x hx
      by_cases hxS : x ∈ S
      · exact hSJ hxS
      · have hxv : x = v := by
          rcases Finset.mem_insert.mp hx with h | h
          · exact h
          · exact absurd h hxS
        subst hxv
        by_contra hxJ
        apply hne
        apply Finset.Subset.antisymm _ hSJ
        intro y hy
        rcases Finset.mem_insert.mp (hJA hy) with h | h
        · exact absurd (h ▸ hy) hxJ
        · exact h
    exact this ▸ hJ
  exact hI.2 _ _ _ hB hSb

/-- Key fact for the binary search: if `S` is independent, `v ∉ S`, `K ⊆ S` and
`insert v S \ K` is independent, then some `u ∈ K` has `insert v S - u` independent
(provided `K` is nonempty). -/
lemma exists_erase_indep [Fintype α] (I : Finset α → Prop)
    (hI : CombOpt.MatroidPolytope.IsMatroid I) (S K : Finset α) (v : α) (hv : v ∉ S)
    (hS : I S) (hK : K ⊆ S) (hKne : K.Nonempty) (hA : I (insert v S \ K)) :
    ∃ u ∈ K, I ((insert v S).erase u) := by
  by_cases hU : I (insert v S)
  · obtain ⟨u, hu⟩ := hKne
    exact ⟨u, hu, hI.1.2 _ _ (Finset.erase_subset _ _) hU⟩
  · obtain ⟨B, hB, hAB⟩ := exists_basis_extend I (insert v S) _ hA Finset.sdiff_subset
    have hcard := card_basis_insert I hI S v hv hS hU B hB
    have hBne : B ≠ insert v S := fun h => hU (h ▸ hB.2.1)
    obtain ⟨x, hxU, hxB⟩ : ∃ x ∈ insert v S, x ∉ B := by
      by_contra hcon
      push_neg at hcon
      exact hBne (Finset.Subset.antisymm hB.1 hcon)
    have hBsub : B ⊆ (insert v S).erase x := by
      intro y hy
      exact Finset.mem_erase.mpr ⟨fun h => hxB (h ▸ hy), hB.1 hy⟩
    have hcard2 : ((insert v S).erase x).card = S.card := by
      rw [Finset.card_erase_of_mem hxU, Finset.card_insert_of_notMem hv]; simp
    have hBeq : B = (insert v S).erase x :=
      Finset.eq_of_subset_of_card_le hBsub (by rw [hcard2, hcard])
    refine ⟨x, ?_, hBeq ▸ hB.2.1⟩
    have hxA : x ∉ insert v S \ K := fun h => hxB (hAB h)
    by_contra hxK
    exact hxA (Finset.mem_sdiff.mpr ⟨hxU, hxK⟩)

end AuctionMatroidInt.Dev.Basic
end

section
set_option autoImplicit false

namespace AuctionMatroidInt.Dev.Search

open AuctionMatroidInt AuctionMatroidInt.Dev.Basic

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Binary search over a list: the first `u` in the list with `S + v - u` independent. -/
def bs (S : Finset α) (v : α) (L : List α) : QueryTree Unit α (Option α) :=
  if h : L.length ≤ 1 then
    (match L with
      | [] => QueryTree.ret none
      | u :: _ => QueryTree.query () ((insert v S).erase u)
          (fun b => QueryTree.ret (if b then some u else none)))
  else
    QueryTree.query () (insert v S \ (L.take (L.length / 2)).toFinset)
      (fun b => if b then bs S v (L.take (L.length / 2)) else bs S v (L.drop (L.length / 2)))
termination_by L.length
decreasing_by all_goals simp; omega

lemma bs_eq_of_le (S : Finset α) (v : α) (L : List α) (h : L.length ≤ 1) :
    bs S v L = (match L with
      | [] => QueryTree.ret none
      | u :: _ => QueryTree.query () ((insert v S).erase u)
          (fun b => QueryTree.ret (if b then some u else none))) := by
  rw [bs]; simp [h]

lemma bs_eq_of_gt (S : Finset α) (v : α) (L : List α) (h : ¬ L.length ≤ 1) :
    bs S v L = QueryTree.query () (insert v S \ (L.take (L.length / 2)).toFinset)
      (fun b => if b then bs S v (L.take (L.length / 2)) else bs S v (L.drop (L.length / 2))) := by
  rw [bs]; simp [h]

section spec

variable (I : Finset α → Prop) (S : Finset α) (v : α)

/-- number of queries bound -/
lemma bs_queries (hv : v ∉ S) (L : List α) (hL : L ≠ []) :
    (bs S v L).queries (indepOracle fun _ : Unit => I) ≤ Nat.clog 2 L.length + 1 := by
  induction' hn : L.length using Nat.strong_induction_on with n ih generalizing L
  by_cases h : L.length ≤ 1
  · rw [bs_eq_of_le S v L h]
    match L, hL with
    | u :: _, _ => simp [QueryTree.queries]
  · rw [bs_eq_of_gt S v L h]
    have hn2 : 2 ≤ n := by omega
    have hc := Nat.clog_of_two_le (b := 2) (by norm_num) hn2
    have hlt : (L.take (L.length / 2)).length = n / 2 := by
      rw [List.length_take]; omega
    have hld : (L.drop (L.length / 2)).length = (n + 2 - 1) / 2 := by
      rw [List.length_drop]; omega
    have h1 := ih (n / 2) (by omega) (L.take (L.length / 2))
      (by intro hnil; rw [hnil] at hlt; simp at hlt; omega) hlt
    have h2 := ih ((n + 2 - 1) / 2) (by omega) (L.drop (L.length / 2))
      (by intro hnil; rw [hnil] at hld; simp at hld; omega) hld
    have h3 : Nat.clog 2 (n / 2) ≤ Nat.clog 2 ((n + 2 - 1) / 2) :=
      Nat.clog_mono_right 2 (by omega)
    simp only [QueryTree.queries]
    split_ifs <;> omega

lemma bs_spec (hI : CombOpt.MatroidPolytope.IsMatroid I) (hS : I S) (hv : v ∉ S) (w : α → ℝ) :
    ∀ (n : ℕ) (L : List α), L.length = n → (∀ x ∈ L, x ∈ S) →
      L.Pairwise (fun a b => w a ≤ w b) →
      (∀ u, (bs S v L).run (indepOracle fun _ : Unit => I) = some u →
        u ∈ L ∧ I ((insert v S).erase u) ∧ ∀ u' ∈ L, I ((insert v S).erase u') → w u ≤ w u') ∧
      ((bs S v L).run (indepOracle fun _ : Unit => I) = none →
        ∀ u ∈ L, ¬ I ((insert v S).erase u)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro L hn hLS hsort
  by_cases h : L.length ≤ 1
  · rw [bs_eq_of_le S v L h]
    match L, h with
    | [], _ => simp [QueryTree.run]
    | [u], _ =>
      by_cases hu : I ((insert v S).erase u)
      · simp [QueryTree.run, indepOracle, hu]
      · simp [QueryTree.run, indepOracle, hu]
  · rw [bs_eq_of_gt S v L h]
    have hn2 : 2 ≤ n := by omega
    set k := L.length / 2 with hk
    have hLeq : L = L.take k ++ L.drop k := (List.take_append_drop k L).symm
    have hlt : (L.take k).length = n / 2 := by rw [List.length_take]; omega
    have hld : (L.drop k).length = n - n / 2 := by rw [List.length_drop]; omega
    have hsp : (L.take k ++ L.drop k).Pairwise (fun a b => w a ≤ w b) := by
      rw [← hLeq]; exact hsort
    obtain ⟨hs1, hs2, hcross⟩ := List.pairwise_append.mp hsp
    have hS1 : ∀ x ∈ L.take k, x ∈ S := fun x hx => hLS x (List.mem_of_mem_take hx)
    have hS2 : ∀ x ∈ L.drop k, x ∈ S := fun x hx => hLS x (List.mem_of_mem_drop hx)
    have hne1 : (L.take k).toFinset.Nonempty := by
      have : L.take k ≠ [] := by intro hnil; rw [hnil] at hlt; simp at hlt; omega
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ this
      exact ⟨a, List.mem_toFinset.mpr ha⟩
    have ih1 := ih (n / 2) (by omega) (L.take k) hlt hS1 hs1
    have ih2 := ih (n - n / 2) (by omega) (L.drop k) hld hS2 hs2
    have hsub1 : (L.take k).toFinset ⊆ S := fun x hx => hS1 x (List.mem_toFinset.mp hx)
    have hmem : ∀ x ∈ L, x ∈ L.take k ∨ x ∈ L.drop k := by
      intro x hx; rw [hLeq] at hx; exact List.mem_append.mp hx
    by_cases hq : I (insert v S \ (L.take k).toFinset)
    · -- true branch
      have hval : ∃ u ∈ (L.take k).toFinset, I ((insert v S).erase u) :=
        exists_erase_indep I hI S _ v hv hS hsub1 hne1 hq
      simp only [QueryTree.run, indepOracle, hq, decide_true, if_true]
      refine ⟨?_, ?_⟩
      · intro u hu
        obtain ⟨hu1, hu2, hu3⟩ := ih1.1 u hu
        refine ⟨List.mem_of_mem_take hu1, hu2, ?_⟩
        intro u' hu' hI'
        rcases hmem u' hu' with h' | h'
        · exact hu3 u' h' hI'
        · exact hcross u hu1 u' h'
      · intro hnone
        obtain ⟨u, hu, hIu⟩ := hval
        exact absurd hIu (ih1.2 hnone u (List.mem_toFinset.mp hu))
    · simp only [QueryTree.run, indepOracle, hq, decide_false, Bool.false_eq_true, if_false]
      have hno : ∀ u ∈ L.take k, ¬ I ((insert v S).erase u) := by
        intro u hu hIu
        apply hq
        refine hI.1.2 _ _ ?_ hIu
        intro x hx
        rw [Finset.mem_sdiff] at hx
        rw [Finset.mem_erase]
        refine ⟨?_, hx.1⟩
        rintro rfl
        exact hx.2 (List.mem_toFinset.mpr hu)
      refine ⟨?_, ?_⟩
      · intro u hu
        obtain ⟨hu1, hu2, hu3⟩ := ih2.1 u hu
        refine ⟨List.mem_of_mem_drop hu1, hu2, ?_⟩
        intro u' hu' hI'
        rcases hmem u' hu' with h' | h'
        · exact absurd hI' (hno u' h')
        · exact hu3 u' h' hI'
      · intro hnone u hu
        rcases hmem u hu with h' | h'
        · exact hno u h'
        · exact ih2.2 hnone u h'

end spec

lemma real_bound (m : ℕ) (hm : 1 ≤ m) :
    ((Nat.clog 2 m : ℝ) + 1) ≤ (3 / Real.log 2) * Real.log ((m : ℝ) + 2) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL2 : Real.log 2 ≤ Real.log ((m : ℝ) + 2) :=
    Real.log_le_log (by norm_num) (by have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
                                      linarith)
  rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
  rcases Nat.eq_zero_or_pos (Nat.clog 2 m) with h0 | hpos
  · rw [h0]; push_cast; nlinarith
  · have hlt : 2 ^ (Nat.clog 2 m - 1) < m := Nat.pow_lt_of_lt_clog (by omega)
    have hlt' : ((2 : ℝ) ^ (Nat.clog 2 m - 1)) < (m : ℝ) := by exact_mod_cast hlt
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have h1 : Real.log ((2 : ℝ) ^ (Nat.clog 2 m - 1)) < Real.log m :=
      Real.log_lt_log (by positivity) hlt'
    rw [Real.log_pow] at h1
    have h2 : Real.log (m : ℝ) ≤ Real.log ((m : ℝ) + 2) := Real.log_le_log hm0 (by linarith)
    have h3 : ((Nat.clog 2 m - 1 : ℕ) : ℝ) = (Nat.clog 2 m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [h3] at h1
    nlinarith

end AuctionMatroidInt.Dev.Search

namespace AuctionMatroidInt

open AuctionMatroidInt.Dev.Search AuctionMatroidInt.Dev.Basic in
theorem chk_lemma_2_4_1 :
    ∃ C : ℝ, ∀ {α : Type} [Fintype α] [DecidableEq α] (w : α → ℝ) (S T : Finset α) (v : α),
      T ⊆ S → v ∉ S →
      ∃ A : QueryTree Unit α (Option α), ∀ I : Finset α → Prop,
        CombOpt.MatroidPolytope.IsMatroid I → I S →
        (∀ u, A.run (indepOracle fun _ => I) = some u →
          u ∈ T ∧ I ((insert v S).erase u) ∧
            ∀ u' ∈ T, I ((insert v S).erase u') → w u ≤ w u') ∧
        (A.run (indepOracle fun _ => I) = none → ∀ u ∈ T, ¬ I ((insert v S).erase u)) ∧
        (A.queries (indepOracle fun _ => I) : ℝ) ≤ C * Real.log (T.card + 2) := by
  refine ⟨3 / Real.log 2, ?_⟩
  intro α _ _ w S T v hTS hv
  let r : α → α → Prop := fun a b => w a ≤ w b
  haveI : Std.Total r := ⟨fun a b => le_total _ _⟩
  haveI : IsTrans α r := ⟨fun a b c h1 h2 => le_trans h1 h2⟩
  let L : List α := List.insertionSort r T.toList
  have hperm : L.Perm T.toList := List.perm_insertionSort r T.toList
  have hmem : ∀ x, x ∈ L ↔ x ∈ T := fun x => by
    rw [hperm.mem_iff, Finset.mem_toList]
  have hlen : L.length = T.card := by rw [hperm.length_eq, Finset.length_toList]
  have hsort : L.Pairwise r := List.pairwise_insertionSort r _
  refine ⟨bs S v L, ?_⟩
  intro I hI hS
  have hspec := bs_spec I S v hI hS hv w L.length L rfl
    (fun x hx => hTS ((hmem x).mp hx)) hsort
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨h1, h2, h3⟩ := hspec.1 u hu
    exact ⟨(hmem u).mp h1, h2, fun u' hu' hI' => h3 u' ((hmem u').mpr hu') hI'⟩
  · intro hnone u hu
    exact hspec.2 hnone u ((hmem u).mpr hu)
  · by_cases hT : T = ∅
    · subst hT
      have : L = [] := by
        apply List.eq_nil_of_length_eq_zero; rw [hlen]; simp
      rw [show bs S v L = QueryTree.ret none by rw [this]; rw [bs_eq_of_le _ _ _ (by simp)]]
      simp only [QueryTree.queries, Nat.cast_zero]
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have : 0 ≤ Real.log (((∅ : Finset α).card : ℝ) + 2) :=
        Real.log_nonneg (by simp)
      positivity
    · have hLne : L ≠ [] := by
        intro h; apply hT
        ext x; simp [← hmem, h]
      have hq := bs_queries I S v hv L hLne
      have hm : 1 ≤ T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT)
      have hb := real_bound T.card hm
      rw [hlen] at hq
      calc ((bs S v L).queries (indepOracle fun _ : Unit => I) : ℝ)
          ≤ ((Nat.clog 2 T.card + 1 : ℕ) : ℝ) := by exact_mod_cast hq
        _ ≤ _ := by push_cast; exact hb

end AuctionMatroidInt
end

theorem solution : type_of% @AuctionMatroidInt.chk_lemma_2_4_1 := @AuctionMatroidInt.chk_lemma_2_4_1
