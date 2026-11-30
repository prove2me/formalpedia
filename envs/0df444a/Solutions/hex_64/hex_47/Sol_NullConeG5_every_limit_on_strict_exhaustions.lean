-- Prove2me | solution 1 for NullConeG5.every_limit_on_strict_exhaustions
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T02:17:33.91699+00:00
-- url     : https://prove2.me/submissions/fcad1009-3820-4b8e-a72b-c071766080b8

import Definitions.hex_3e.hex_b3.Def_NullConeWeightedSwap
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Sequences
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic
import Theorems.hex_96.hex_95.Thm_NullCone_WeightedSwap_signed_amplitude_eq_overlap

open Finset Filter NullCone.WeightedSwap
open scoped Topology

-- BEGIN SOLUTION HELPERS
private theorem integer_approximants {c : ℝ} (hc : Irrational c) (x : ℝ) :
    ∃ u v : ℕ → ℤ, Tendsto (fun n => (u n : ℝ) + (v n : ℝ) * c) atTop (𝓝 x) := by
  let G : AddSubgroup ℝ := {
    carrier := {y | ∃ i j : ℤ, y = (i : ℝ) + (j : ℝ) * c}
    zero_mem' := ⟨0, 0, by simp⟩
    add_mem' := by
      rintro _ _ ⟨i,j,rfl⟩ ⟨k,l,rfl⟩
      exact ⟨i+k,j+l,by push_cast; ring⟩
    neg_mem' := by
      rintro _ ⟨i,j,rfl⟩
      exact ⟨-i,-j,by push_cast; ring⟩ }
  have hg : AddSubgroup.closure ({c, 1} : Set ℝ) ≤ G := by
    apply (AddSubgroup.closure_le G).mpr
    apply Set.pair_subset_iff.mpr
    exact ⟨⟨0,1,by simp⟩,⟨1,0,by simp⟩⟩
  have hd : Dense (AddSubgroup.closure ({c,1} : Set ℝ) : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr (by simpa using hc)
  obtain ⟨s,hs,ht⟩ := mem_closure_iff_seq_limit.mp ((hd.mono hg) x)
  choose u v huv using (show ∀ n, ∃ i j : ℤ, s n = (i : ℝ) + (j : ℝ)*c from hs)
  refine ⟨u,v,?_⟩
  rw [← funext huv]
  exact ht

private theorem real_coordinate (a b : ℕ) (u : ℤ) (h : (b : ℤ) = (a : ℤ) - u) :
    (u : ℝ) = (a : ℝ) - (b : ℝ) := by
  exact_mod_cast (show u = (a : ℤ) - (b : ℤ) by omega)

private theorem realize_pairs {c : ℝ} (hc : 0 < c) (u v : ℕ → ℤ) :
    ∃ U V : ℕ → Finset ℕ, StrictMono (fun n => (U n).disjSum (V n)) ∧
        Tendsto (fun n => (U n).disjSum (V n)) atTop atTop ∧
        ∀ n, signedAmplitude 1 c (-1) (U n) (V n) =
          (referenceResponse 1 c (-1) / 2) * ((u n : ℝ) + (v n : ℝ)*c) := by
  let a : ℕ → ℕ := Nat.rec (max (u 0).toNat (v 0).toNat)
    (fun n a => max (a + ((a:ℤ)-u n).toNat + ((a:ℤ)-v n).toNat + 1)
      (max (u (n+1)).toNat (v (n+1)).toNat))
  let b (n : ℕ) := (Int.ofNat (a n) - u n).toNat
  let d (n : ℕ) := (Int.ofNat (a n) - v n).toNat
  have bound (n : ℕ) : (u n).toNat ≤ a n ∧ (v n).toNat ≤ a n := by
    cases n with
    | zero => exact ⟨le_max_left _ _,le_max_right _ _⟩
    | succ n =>
        exact ⟨(le_max_left _ _).trans (le_max_right _ _),
          (le_max_right _ _).trans (le_max_right _ _)⟩
  have next (n : ℕ) : a n + b n + d n + 1 ≤ a (n+1) := le_max_left _ _
  have grows (n : ℕ) : n ≤ a n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => have h := next n; omega
  let U (n : ℕ) := range (a n + b n)
  let V (n : ℕ) := range (a n) ∪ Ico (a n + b n) (a n + b n + d n)
  refine ⟨U,V,?_,?_,?_⟩
  · apply strictMono_nat_of_lt_succ
    intro n
    have h := next n
    apply disjSum_ssubset_disjSum_of_ssubset_of_subset
    · exact strictMono_range (show a n + b n < a (n+1) + b (n+1) by omega)
    · intro i hi
      simp only [V, mem_union, mem_range, mem_Ico] at hi ⊢
      exact Or.inl (by rcases hi with hi | ⟨_,hi⟩ <;> omega)
  · apply tendsto_atTop.2
    intro s
    induction s using Finset.induction_on with
    | empty => exact Eventually.of_forall fun _ => empty_subset _
    | insert i s _ ih =>
      have hi : ∀ᶠ n : ℕ in atTop, i ∈ (U n).disjSum (V n) := by
        cases i with
        | inl k =>
          filter_upwards [eventually_ge_atTop (k+1)] with n hn
          have h := grows n
          simpa only [inl_mem_disjSum, U, mem_range] using (show k < a n + b n by omega)
        | inr k =>
          filter_upwards [eventually_ge_atTop (k+1)] with n hn
          have h := grows n
          exact inr_mem_disjSum.mpr (mem_union_left _ (mem_range.mpr (show k < a n by omega)))
      filter_upwards [hi,ih] with n hin hsn
      exact insert_subset_iff.mpr ⟨hin,hsn⟩
  · intro n
    have inter : U n ∩ V n = range (a n) := by
      ext i
      simp only [U,V,mem_inter,mem_union,mem_range,mem_Ico]
      omega
    have disjoint : Disjoint (range (a n)) (Ico (a n + b n) (a n + b n + d n)) := by
      apply disjoint_left.mpr
      intro i hi hj
      simp only [mem_range,mem_Ico] at hi hj
      omega
    have cv : (V n).card = a n + d n := by
      simp [V,card_union_of_disjoint disjoint,Nat.card_Ico]
    have ha := bound n
    have bu : ((b n : ℕ) : ℤ) = (Int.ofNat (a n)) - u n := by dsimp [b]; omega
    have dv : ((d n : ℕ) : ℤ) = (Int.ofNat (a n)) - v n := by dsimp [d]; omega
    have ur := real_coordinate (a n) (b n) (u n) bu
    have vr := real_coordinate (a n) (d n) (v n) dv
    rw [(signed_amplitude_eq_overlap 1 c (-1) (U n) (V n) (by norm_num) hc).2, inter, cv, ur, vr]
    simp only [U,card_range,Nat.cast_add]
    ring

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis (ℕ ⊕ ℕ) ℂ H) (c : ℝ) (hc : 0 < c) (hc1 : c < 1) (hirr : Irrational c) :
    let route := fun (l : Filter ℝ) => ∃ U V : ℕ → Finset ℕ,
      StrictMono (fun n => (U n).disjSum (V n)) ∧
      (∀ x : H, Tendsto (fun n => ∑ i ∈ (U n).disjSum (V n), b.repr x i • b i) atTop (𝓝 x)) ∧
      Tendsto (fun n => signedAmplitude 1 c (-1) (U n) (V n)) atTop l
    (∀ L : ℝ, route (𝓝 L)) ∧ route atTop ∧ route atBot := by
  dsimp only
  let k : ℝ := referenceResponse 1 c (-1) / 2
  have hk : 0 < k := by
    have h := (signed_amplitude_eq_overlap 1 c (-1) (range 1) (range 1) (by norm_num) hc).1
    dsimp [k]
    rw [h]
    norm_num
    positivity
  have liftRoute (u v : ℕ → ℤ) (l : Filter ℝ)
      (ht : Tendsto (fun n => k*((u n : ℝ) + (v n : ℝ)*c)) atTop l) :
      ∃ U V : ℕ → Finset ℕ, StrictMono (fun n => (U n).disjSum (V n)) ∧
        (∀ x : H, Tendsto (fun n => ∑ i ∈ (U n).disjSum (V n), b.repr x i • b i) atTop (𝓝 x)) ∧
        Tendsto (fun n => signedAmplitude 1 c (-1) (U n) (V n)) atTop l := by
    obtain ⟨U,V,hm,he,hs⟩ := realize_pairs hc u v
    refine ⟨U,V,hm,fun x => (b.hasSum_repr x).comp he,?_⟩
    simpa only [hs,k] using ht
  refine ⟨?_,?_,?_⟩
  · intro L
    obtain ⟨u,v,ht⟩ := integer_approximants hirr (L/k)
    apply liftRoute u v
    simpa only [show k*(L/k) = L by field_simp] using ht.const_mul k
  · apply liftRoute (fun n => (n : ℤ)) (fun _ => 0)
    simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hk
  · apply liftRoute (fun n => -(n : ℤ)) (fun _ => 0)
    simpa [neg_mul,mul_neg] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg (neg_lt_zero.mpr hk)
