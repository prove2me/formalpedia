-- Prove2me | solution 1 for JakulinBratko.entropy_eq_sum_interactions
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:24:13.300915+00:00
-- url     : https://prove2.me/submissions/c6d3ce0f-7794-4c2e-b40f-d1a2bf1c23aa

import Definitions.hex_a0.hex_cc.Def_JakulinBratko_IsLaw
import Definitions.hex_29.hex_f2.Def_JakulinBratko_I

set_option autoImplicit false
set_option maxHeartbeats 8000000

noncomputable section

namespace JakulinBratko

open Finset BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
  [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

/-- `H(∅) = 0`: the empty set of attributes has a single assignment of total mass one. -/
lemma H_empty (P : (∀ i, α i) → ℝ) (hP : IsLaw P) : H P ∅ = 0 := by
  have h1 : ∀ s : (∀ i : (∅ : Finset ι), α i),
      (∑ a with (∅ : Finset ι).restrict a = s, P a) = 1 := by
    intro s
    have hfil : Finset.univ.filter (fun a : (∀ i, α i) => (∅ : Finset ι).restrict a = s)
        = Finset.univ := by
      refine Finset.filter_true_of_mem (fun a _ => ?_)
      funext i
      exact ((Finset.eq_empty_iff_forall_notMem.mp rfl) (i : ι) i.2).elim
    simpa [hfil] using hP.2
  simp [H, marg, h1, Real.logb_one]

/-- The alternating sum `Σ_{V ⊆ W} (-1)^|V| = 0` for nonempty `W`, and `= 1` for `W = ∅`. -/
lemma sum_neg_one_pow_card (W : Finset ι) :
    (∑ V ∈ W.powerset, (-1 : ℝ) ^ V.card) = if W = ∅ then 1 else 0 := by
  classical
  refine Finset.induction_on W ?base ?step
  · simp
  · intro a s ha ih
    rw [powerset_insert, sum_union]
    · rw [if_neg (Finset.ne_empty_of_mem (Finset.mem_insert_self a s))]
      have hinj : Set.InjOn (fun V : Finset ι => insert a V) (s.powerset : Set (Finset ι)) := by
        intro V hV W hW h
        have h' := congrArg (fun t : Finset ι => t.erase a) h
        rw [Finset.erase_insert (Finset.notMem_of_mem_powerset_of_notMem hV ha),
          Finset.erase_insert (Finset.notMem_of_mem_powerset_of_notMem hW ha)] at h'
        exact h'
      rw [Finset.sum_image hinj]
      have h1 : (∑ V ∈ s.powerset, (-1 : ℝ) ^ V.card)
          = -∑ V ∈ s.powerset, (-1 : ℝ) ^ (insert a V).card := by
        rw [← Finset.sum_neg_distrib (fun V : Finset ι => (-1 : ℝ) ^ (insert a V).card)]
        refine Finset.sum_congr rfl (fun V hV => ?_)
        rw [card_insert_of_notMem (Finset.notMem_of_mem_powerset_of_notMem hV ha), pow_succ]
        ring
      rw [h1]
      ring
    · apply Finset.disjoint_left.mpr
      intro t ht1 ht2
      rcases Finset.mem_image.mp ht2 with ⟨u, hu, rfl⟩
      exact ha (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self a u))

/-- For `U ⊆ S`, the alternating sum over the supersets `T` of `U` inside `S` is `1` iff
`U = S` and `0` otherwise. -/
lemma inner_neg_one_sum (S U : Finset ι) (hUS : U ⊆ S) :
    (∑ T ∈ S.powerset.filter (fun T => U ⊆ T), (-1 : ℝ) ^ (T.card - U.card)) = if U = S then 1 else 0 := by
  classical
  refine (Finset.sum_bij (s := S.powerset.filter (fun T => U ⊆ T)) (t := (S \ U).powerset)
    (i := fun T hT => T \ U)
    (g := fun V => (-1 : ℝ) ^ V.card) ?hi ?hinj ?hsurj ?h).trans ?hmain
  · intro T hT
    rw [Finset.mem_powerset]
    exact Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)
      (Finset.Subset.rfl : U ⊆ U)
  · intro T₁ hT₁ T₂ hT₂ h
    rw [← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hT₁).2, h,
      Finset.union_sdiff_of_subset (Finset.mem_filter.mp hT₂).2]
  · intro V hV
    refine ⟨U ∪ V, ?hinUV, ?hUV⟩
    · rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.union_subset hUS
          ((Finset.mem_powerset.mp hV).trans (Finset.sdiff_subset : S \ U ⊆ S)),
        Finset.subset_union_left⟩
    · exact Finset.union_sdiff_cancel_left
        (Disjoint.mono le_rfl (Finset.mem_powerset.mp hV) Finset.disjoint_sdiff)
  · intro T hT
    have hcard : (T \ U).card = T.card - U.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.mem_filter.mp hT).2]
    rw [hcard]
  · rw [sum_neg_one_pow_card]
    by_cases hU : U = S
    · subst hU
      simp
    · have hne : S \ U ≠ ∅ := by
        intro h
        exact hU (Finset.Subset.antisymm hUS (Finset.sdiff_eq_empty_iff_subset.mp h))
      simp [hU, hne]

/-- Möbius inversion on the subset lattice: `H(S) = -Σ_{∅ ≠ T ⊆ S} I(T)`. -/
lemma inversion (P : (∀ i, α i) → ℝ) (hP : IsLaw P) (S : Finset ι) :
    H P S = -∑ T ∈ S.powerset.filter (fun T => T.Nonempty), I P T := by
  classical
  have htotal : (∑ T ∈ S.powerset, I P T) = -H P S := by
    unfold I
    rw [Finset.sum_neg_distrib
      (fun T : Finset ι => ∑ U ∈ T.powerset, (-1 : ℝ) ^ (T.card - U.card) * H P U)]
    congr 1
    calc
      (∑ T ∈ S.powerset, ∑ U ∈ T.powerset, (-1 : ℝ) ^ (T.card - U.card) * H P U)
      = ∑ T ∈ S.powerset, ∑ U ∈ S.powerset,
          (if U ⊆ T then (-1 : ℝ) ^ (T.card - U.card) * H P U else 0) := by
          refine Finset.sum_congr rfl (fun T hT => ?_)
          calc
            (∑ U ∈ T.powerset, (-1 : ℝ) ^ (T.card - U.card) * H P U)
            = ∑ U ∈ S.powerset.filter (fun U => U ⊆ T), (-1 : ℝ) ^ (T.card - U.card) * H P U := by
                congr 1
                ext U
                rw [Finset.mem_filter]
                exact ⟨fun h => ⟨Finset.mem_powerset.mpr
                  ((Finset.mem_powerset.mp h).trans (Finset.mem_powerset.mp hT)), Finset.mem_powerset.mp h⟩,
                  fun h => Finset.mem_powerset.mpr h.2⟩
            _ = ∑ U ∈ S.powerset,
                (if U ⊆ T then (-1 : ℝ) ^ (T.card - U.card) * H P U else 0) := by
                rw [Finset.sum_filter (fun U => U ⊆ T) (fun U => (-1 : ℝ) ^ (T.card - U.card) * H P U)]
      _ = ∑ U ∈ S.powerset, ∑ T ∈ S.powerset,
          (if U ⊆ T then (-1 : ℝ) ^ (T.card - U.card) * H P U else 0) := by
          rw [Finset.sum_comm]
      _ = ∑ U ∈ S.powerset, H P U * (if U = S then 1 else 0) := by
          refine Finset.sum_congr rfl (fun U hU => ?_)
          calc
            (∑ T ∈ S.powerset,
                (if U ⊆ T then (-1 : ℝ) ^ (T.card - U.card) * H P U else 0))
            = ∑ T ∈ S.powerset.filter (fun T => U ⊆ T), (-1 : ℝ) ^ (T.card - U.card) * H P U := by
                rw [Finset.sum_filter (fun T => U ⊆ T) (fun T => (-1 : ℝ) ^ (T.card - U.card) * H P U)]
            _ = (∑ T ∈ S.powerset.filter (fun T => U ⊆ T), (-1 : ℝ) ^ (T.card - U.card)) * H P U := by
                rw [← Finset.sum_mul]
            _ = (if U = S then 1 else 0) * H P U := by
                rw [inner_neg_one_sum S U (Finset.mem_powerset.mp hU)]
            _ = H P U * (if U = S then 1 else 0) := by ring
      _ = H P S * (if S = S then 1 else 0) := by
          refine Finset.sum_eq_single (s := S.powerset)
            (f := fun U => H P U * (if U = S then 1 else 0)) S ?h0 ?h1
          · intro b hb hbne
            rw [if_neg hbne, mul_zero]
          · intro hnotmem
            exact (hnotmem (Finset.mem_powerset_self S)).elim
      _ = H P S := by
          rw [if_pos rfl, mul_one]
  have hIempty : I P ∅ = -H P ∅ := by simp [I]
  have hsplit : (∑ T ∈ S.powerset, I P T) =
      I P ∅ + ∑ T ∈ S.powerset.filter (fun T => T.Nonempty), I P T := by
    have hfl : S.powerset.filter (fun T : Finset ι => ¬T.Nonempty) = {∅} := by
      ext T
      rw [Finset.mem_filter, Finset.mem_singleton, Finset.mem_powerset, Finset.not_nonempty_iff_eq_empty]
      exact ⟨fun h => h.2, fun h => by simpa [h]⟩
    calc
      (∑ T ∈ S.powerset, I P T)
      = (∑ T ∈ S.powerset.filter (fun T : Finset ι => T.Nonempty), I P T)
          + ∑ T ∈ S.powerset.filter (fun T : Finset ι => ¬T.Nonempty), I P T := by
          rw [Finset.sum_filter_add_sum_filter_not (s := S.powerset)
            (p := fun T : Finset ι => T.Nonempty) (f := I P)]
      _ = ∑ T ∈ S.powerset.filter (fun T : Finset ι => T.Nonempty), I P T + I P ∅ := by
          rw [hfl]
          simp
      _ = I P ∅ + ∑ T ∈ S.powerset.filter (fun T : Finset ι => T.Nonempty), I P T := by ring
  have hmain : (∑ T ∈ S.powerset.filter (fun T => T.Nonempty), I P T) = -H P S := by
    rw [← htotal, hsplit, hIempty, H_empty P hP]
    ring
  exact by linarith [hmain]


end JakulinBratko

open JakulinBratko


theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (P : (∀ i, α i) → ℝ) (hP : IsLaw P)
    (S : Finset ι) :
    H P S = -∑ T ∈ S.powerset with T ≠ ∅, I P T := by
  simpa only [Finset.nonempty_iff_ne_empty] using (JakulinBratko.inversion P hP S)



#print axioms solution
