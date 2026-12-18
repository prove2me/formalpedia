-- Prove2me | solution 1 for KIIDEdgeMatch.w_recurrence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:33:49.699739+00:00
-- url     : https://prove2.me/submissions/ea2f7f87-15c2-4f47-be68-316b31573fbe

import Mathlib
import Definitions.hex_85.hex_83.Def_KIIDEdgeMatch_Analysis_Notation

namespace KIIDEdgeMatch
open Classical
/-! ### Expectations over arrival lists -/
namespace ExpL
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E)

theorem cardE_pos (G : TypeGraph V E) : 0 < Fintype.card E := by
  have := G.nonempty; exact Fintype.card_pos

theorem expectList_zero (X : List E → ℝ) : G.expectList 0 X = X [] := by
  simp [TypeGraph.expectList, expect]

theorem expectList_succ (k : ℕ) (X : List E → ℝ) :
    G.expectList (k + 1) X =
      (1 / (Fintype.card E : ℝ)) * ∑ e : E, G.expectList k (fun K => X (e :: K)) := by
  unfold TypeGraph.expectList expect
  rw [← (Fin.consEquiv fun _ => E).sum_comp, Fintype.sum_prod_type]
  have : (Fintype.card E : ℝ) ≠ 0 := by exact_mod_cast (cardE_pos G).ne'
  simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
  rw [pow_succ]
  have key : ∀ a : ℝ, a / ((Fintype.card E : ℝ) ^ k * Fintype.card E) =
      1 / (Fintype.card E : ℝ) * (a / (Fintype.card E : ℝ) ^ k) := by
    intro a; field_simp
  rw [← Finset.sum_div]
  exact key _

theorem expectList_const (k : ℕ) (c : ℝ) : G.expectList k (fun _ => c) = c := by
  unfold TypeGraph.expectList expect
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  have : (Fintype.card E : ℝ) ≠ 0 := by exact_mod_cast (cardE_pos G).ne'
  push_cast
  field_simp

theorem expectList_add (k : ℕ) (X Y : List E → ℝ) :
    G.expectList k (fun K => X K + Y K) = G.expectList k X + G.expectList k Y := by
  unfold TypeGraph.expectList expect; rw [Finset.sum_add_distrib, add_div]

theorem expectList_sub (k : ℕ) (X Y : List E → ℝ) :
    G.expectList k (fun K => X K - Y K) = G.expectList k X - G.expectList k Y := by
  unfold TypeGraph.expectList expect; rw [Finset.sum_sub_distrib, sub_div]

theorem expectList_mul_const (k : ℕ) (c : ℝ) (X : List E → ℝ) :
    G.expectList k (fun K => c * X K) = c * G.expectList k X := by
  unfold TypeGraph.expectList expect; rw [← Finset.mul_sum, mul_div_assoc]

theorem expectList_sum {ι : Type*} (s : Finset ι) (k : ℕ) (X : ι → List E → ℝ) :
    G.expectList k (fun K => ∑ i ∈ s, X i K) = ∑ i ∈ s, G.expectList k (X i) := by
  unfold TypeGraph.expectList expect
  rw [Finset.sum_comm, Finset.sum_div]

theorem expectList_mono (k : ℕ) (X Y : List E → ℝ) (h : ∀ K, K.length = k → X K ≤ Y K) :
    G.expectList k X ≤ G.expectList k Y := by
  unfold TypeGraph.expectList expect
  apply div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h _ (List.length_ofFn)) (by positivity)

theorem expectList_congr (k : ℕ) (X Y : List E → ℝ) (h : ∀ K, K.length = k → X K = Y K) :
    G.expectList k X = G.expectList k Y :=
  le_antisymm (expectList_mono G k X Y fun K hK => (h K hK).le)
    (expectList_mono G k Y X fun K hK => (h K hK).ge)

theorem expectList_nonneg (k : ℕ) (X : List E → ℝ) (h : ∀ K, K.length = k → 0 ≤ X K) :
    0 ≤ G.expectList k X := by
  have := expectList_mono G k (fun _ => 0) X h
  rwa [expectList_const] at this

theorem expectList_append (r : ℕ) : ∀ (s : ℕ) (F : List E → ℝ),
    G.expectList (r + s) F = G.expectList r (fun K1 => G.expectList s (fun K2 => F (K1 ++ K2))) := by
  induction r with
  | zero => intro s F; simp [expectList_zero]
  | succ r ih =>
    intro s F
    rw [show r + 1 + s = (r + s) + 1 by omega, expectList_succ, expectList_succ]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [ih]
    rfl

theorem expectList_comm (r s : ℕ) (H : List E → List E → ℝ) :
    G.expectList r (fun K1 => G.expectList s (fun K2 => H K1 K2)) =
      G.expectList s (fun K2 => G.expectList r (fun K1 => H K1 K2)) := by
  unfold TypeGraph.expectList expect
  simp only [Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [div_div, div_div, mul_comm ((Fintype.card E : ℝ) ^ s)]

/-- probability that none of the arrivals lies in `T` -/
theorem expectList_avoid (k : ℕ) (T : Finset E) :
    G.expectList k (fun K => if ∀ f ∈ T, f ∉ K then (1 : ℝ) else 0) =
      (((Fintype.card E - T.card : ℕ) : ℝ) / Fintype.card E) ^ k := by
  unfold TypeGraph.expectList expect
  have hiff : ∀ ω : Fin k → E, (∀ f ∈ T, f ∉ List.ofFn ω) ↔ ∀ i, ω i ∉ T := by
    intro ω
    simp only [List.mem_ofFn]
    constructor
    · intro h i hi; exact h _ hi ⟨i, rfl⟩
    · rintro h f hf ⟨i, rfl⟩; exact h i hf
  simp_rw [hiff]
  rw [Finset.sum_boole, div_pow]
  congr 1
  rw [← Fintype.card_subtype]
  rw [Fintype.card_congr (Equiv.subtypePiEquivPi (p := fun _ (e : E) => e ∉ T))]
  rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  congr 1
  rw [Fintype.card_subtype, Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
end ExpL
namespace Decomp
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E)

theorem runFrom_append (allowed : ℕ → E → Prop) (X : Set V) :
    ∀ (K1 K2 : List E) (k : ℕ) (S : Finset E),
      G.runFrom allowed X k (K1 ++ K2) S = G.runFrom allowed X (k + K1.length) K2 (G.runFrom allowed X k K1 S) := by
  intro K1
  induction K1 with
  | nil => intro K2 k S; simp [TypeGraph.runFrom]
  | cons e K1 ih =>
    intro K2 k S
    simp only [List.cons_append, TypeGraph.runFrom, List.length_cons]
    rw [ih]
    congr 1; omega

theorem runFrom_congr (allowed allowed' : ℕ → E → Prop) (X : Set V) :
    ∀ (K : List E) (k : ℕ) (S : Finset E), (∀ j < K.length, ∀ e, allowed (k + j) e ↔ allowed' (k + j) e) →
      G.runFrom allowed X k K S = G.runFrom allowed' X k K S := by
  intro K
  induction K with
  | nil => intro k S _; rfl
  | cons e K ih =>
    intro k S h
    simp only [TypeGraph.runFrom]
    have h0 : allowed k e ↔ allowed' k e := by simpa using h 0 (by simp) e
    have hS : (if allowed k e ∧ G.FreeFor X S e then insert e S else S) =
        (if allowed' k e ∧ G.FreeFor X S e then insert e S else S) := by
      by_cases hf : G.FreeFor X S e
      · by_cases ha : allowed k e
        · rw [if_pos ⟨ha, hf⟩, if_pos ⟨h0.mp ha, hf⟩]
        · rw [if_neg (fun h' => ha h'.1), if_neg (fun h' => ha (h0.mpr h'.1))]
      · rw [if_neg (fun h' => hf h'.2), if_neg (fun h' => hf h'.2)]
    rw [hS]
    apply ih
    intro j hj e'
    have := h (j + 1) (by simp; omega) e'
    rwa [show k + (j + 1) = k + 1 + j by omega] at this

theorem runFrom_true_k (X : Set V) :
    ∀ (K : List E) (k k' : ℕ) (S : Finset E),
      G.runFrom (fun _ _ => True) X k K S = G.runFrom (fun _ _ => True) X k' K S := by
  intro K
  induction K with
  | nil => intro k k' S; rfl
  | cons e K ih => intro k k' S; simp only [TypeGraph.runFrom]; exact ih _ _ _

theorem verts_union (S T : Finset E) (v : V) : v ∈ G.verts (S ∪ T) ↔ v ∈ G.verts S ∨ v ∈ G.verts T := by
  simp only [TypeGraph.verts, Set.mem_ofPred_eq, Finset.mem_union]
  constructor
  · rintro ⟨f, hf | hf, hv⟩
    · exact Or.inl ⟨f, hf, hv⟩
    · exact Or.inr ⟨f, hf, hv⟩
  · rintro (⟨f, hf, hv⟩ | ⟨f, hf, hv⟩)
    · exact ⟨f, Or.inl hf, hv⟩
    · exact ⟨f, Or.inr hf, hv⟩

theorem greedy_union (S : Finset E) :
    ∀ (K : List E) (k : ℕ) (T : Finset E), Disjoint S T →
      G.runFrom (fun _ _ => True) ∅ k K (S ∪ T) = S ∪ G.runFrom (fun _ _ => True) (G.verts S) k K T ∧
      Disjoint S (G.runFrom (fun _ _ => True) (G.verts S) k K T) := by
  intro K
  induction K with
  | nil => intro k T h; exact ⟨rfl, h⟩
  | cons e K ih =>
    intro k T hST
    simp only [TypeGraph.runFrom, true_and]
    have hfree : G.FreeFor ∅ (S ∪ T) e ↔ G.FreeFor (G.verts S) T e := by
      simp only [TypeGraph.FreeFor, Set.mem_empty_iff_false, not_false_eq_true, true_and, verts_union]
      constructor
      · intro h v hv; have := h v hv; tauto
      · intro h v hv; have := h v hv; tauto
    by_cases hf : G.FreeFor (G.verts S) T e
    · rw [if_pos (hfree.mpr hf), if_pos hf]
      have heS : e ∉ S := by
        intro he
        obtain ⟨v, hv⟩ : ∃ v, v ∈ G.ends e := by
          induction G.ends e using Sym2.ind with
          | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
        exact (hf v hv).1 ⟨e, he, hv⟩
      have hd : Disjoint S (insert e T) := Finset.disjoint_insert_right.mpr ⟨heS, hST⟩
      rw [← (ih (k + 1) (insert e T) hd).1]
      refine ⟨?_, (ih (k + 1) (insert e T) hd).2⟩
      congr 1
      ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto
    · rw [if_neg (fun h => hf (hfree.mp h)), if_neg hf]
      exact ih (k + 1) T hST

theorem expect_M1 (M : Finset E) (hM : EdmondsMatching65.Polyhedron.IsMatching G.toGraph M) (r : ℕ) :
    G.expectList r (fun K1 => ((M.filter fun e => e ∈ K1).card : ℝ)) =
      M.card * (1 - (1 - 1 / (Fintype.card E : ℝ)) ^ r) := by
  have hm : (0 : ℝ) < Fintype.card E := by exact_mod_cast ExpL.cardE_pos G
  have h1 : ∀ K1 : List E, ((M.filter fun e => e ∈ K1).card : ℝ) =
      ∑ e ∈ M, (1 - if ∀ f ∈ ({e} : Finset E), f ∉ K1 then (1 : ℝ) else 0) := by
    intro K1
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : e ∈ K1 <;> simp [h]
  simp_rw [h1]
  rw [ExpL.expectList_sum]
  have h2 : ∀ e ∈ M, G.expectList r (fun K1 => 1 - if ∀ f ∈ ({e} : Finset E), f ∉ K1 then (1 : ℝ) else 0)
      = 1 - (1 - 1 / (Fintype.card E : ℝ)) ^ r := by
    intro e _
    rw [ExpL.expectList_sub, ExpL.expectList_const, ExpL.expectList_avoid, Finset.card_singleton]
    congr 2
    rw [Nat.cast_sub (ExpL.cardE_pos G), sub_div, div_self hm.ne']
    simp
  rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]

end Decomp
namespace WRec
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E)

theorem greedy_snoc (K : List E) (e : E) :
    G.greedySet ∅ (K ++ [e]) =
      if e ∈ G.freeEdges K then insert e (G.greedySet ∅ K) else G.greedySet ∅ K := by
  unfold TypeGraph.greedySet
  rw [Decomp.runFrom_append]
  simp only [TypeGraph.runFrom, true_and]
  have : G.FreeFor ∅ (G.runFrom (fun _ _ => True) ∅ 1 K ∅) e ↔ e ∈ G.freeEdges K := by
    unfold TypeGraph.freeEdges
    rw [Finset.mem_filter]
    simp [TypeGraph.FreeFor, TypeGraph.greedySet]
  by_cases h : e ∈ G.freeEdges K
  · rw [if_pos (this.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (this.mp h')), if_neg h]

theorem free_not_mem (K : List E) (e : E) (h : e ∈ G.freeEdges K) : e ∉ G.greedySet ∅ K := by
  intro he
  obtain ⟨v, hv⟩ : ∃ v, v ∈ G.ends e := by
    induction G.ends e using Sym2.ind with
    | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
  simp only [TypeGraph.freeEdges, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h v hv ⟨e, he, hv⟩

theorem part (M : Finset E) (e : E) : e ∈ G.Ehat M \ M ↔ e ∉ G.Ebar M ∪ M := by
  simp only [Finset.mem_sdiff, Finset.mem_union, TypeGraph.Ebar, Finset.mem_univ, true_and]
  tauto

theorem w_snoc (M : Finset E) (ρ : ℝ) (K : List E) (e : E) :
    G.w M ρ (K ++ [e]) = G.w M ρ K +
      (if e ∈ G.freeEdges K then (if e ∈ G.Ehat M \ M then 1 else Real.exp ρ) else 0) := by
  unfold TypeGraph.w TypeGraph.gHat TypeGraph.gBar
  rw [greedy_snoc]
  by_cases hf : e ∈ G.freeEdges K
  · rw [if_pos hf, if_pos hf]
    have hn := free_not_mem G K e hf
    by_cases hA : e ∈ G.Ehat M \ M
    · have hB : e ∉ G.Ebar M ∪ M := (part G M e).mp hA
      rw [if_pos hA, Finset.insert_inter_of_mem hA, Finset.insert_inter_of_notMem hB,
        Finset.card_insert_of_notMem (fun h => hn (Finset.mem_inter.mp h).1)]
      push_cast; ring
    · have hB : e ∈ G.Ebar M ∪ M := by by_contra h; exact hA ((part G M e).mpr h)
      rw [if_neg hA, Finset.insert_inter_of_notMem hA, Finset.insert_inter_of_mem hB,
        Finset.card_insert_of_notMem (fun h => hn (Finset.mem_inter.mp h).1)]
      push_cast; ring
  · rw [if_neg hf, if_neg hf]; ring

theorem expectList_one (X : List E → ℝ) :
    G.expectList 1 X = (1 / (Fintype.card E : ℝ)) * ∑ e : E, X [e] := by
  rw [ExpL.expectList_succ]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [ExpL.expectList_zero]

theorem w_recurrence (M : Finset E) (ρ : ℝ) (k : ℕ) :
    G.expectList (k + 1) (G.w M ρ) = G.expectList k (G.w M ρ) + G.expectList k (G.Delta M ρ) / G.m := by
  rw [ExpL.expectList_append G k 1]
  have hm : (0 : ℝ) < Fintype.card E := by exact_mod_cast ExpL.cardE_pos G
  have h1 : ∀ K : List E, G.expectList 1 (fun K2 => G.w M ρ (K ++ K2)) =
      G.w M ρ K + G.Delta M ρ K / G.m := by
    intro K
    rw [expectList_one]
    simp_rw [w_snoc]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    unfold TypeGraph.Delta TypeGraph.freeHat TypeGraph.freeBar TypeGraph.m
    have h2 : (∑ e : E, (if e ∈ G.freeEdges K then (if e ∈ G.Ehat M \ M then (1 : ℝ) else Real.exp ρ) else 0)) =
        ((G.freeEdges K ∩ (G.Ehat M \ M)).card : ℝ) + Real.exp ρ * ((G.freeEdges K ∩ (G.Ebar M ∪ M)).card : ℝ) := by
      have h3 : ∀ e : E, (if e ∈ G.freeEdges K then (if e ∈ G.Ehat M \ M then (1 : ℝ) else Real.exp ρ) else 0) =
          (if e ∈ G.freeEdges K ∩ (G.Ehat M \ M) then 1 else 0) +
            Real.exp ρ * (if e ∈ G.freeEdges K ∩ (G.Ebar M ∪ M) then 1 else 0) := by
        intro e
        have hp := part G M e
        by_cases hf : e ∈ G.freeEdges K
        · by_cases hA : e ∈ G.Ehat M \ M
          · have hB : e ∉ G.Ebar M ∪ M := hp.mp hA
            rw [if_pos hf, if_pos hA, if_pos (Finset.mem_inter.mpr ⟨hf, hA⟩),
              if_neg (fun h => hB (Finset.mem_inter.mp h).2)]
            ring
          · have hB : e ∈ G.Ebar M ∪ M := by by_contra h; exact hA (hp.mpr h)
            rw [if_pos hf, if_neg hA, if_neg (fun h => hA (Finset.mem_inter.mp h).2),
              if_pos (Finset.mem_inter.mpr ⟨hf, hB⟩)]
            ring
        · rw [if_neg hf, if_neg (fun h => hf (Finset.mem_inter.mp h).1),
            if_neg (fun h => hf (Finset.mem_inter.mp h).1)]
          ring
      rw [Finset.sum_congr rfl fun e _ => h3 e, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_boole, Finset.sum_boole]
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [h2]
    field_simp
  rw [ExpL.expectList_congr G k _ _ fun K _ => h1 K, ExpL.expectList_add]
  congr 1
  have : (fun K => G.Delta M ρ K / G.m) = (fun K => (1 / (G.m : ℝ)) * G.Delta M ρ K) := by
    funext K; ring
  rw [this, ExpL.expectList_mul_const]; ring

end WRec
end KIIDEdgeMatch

open KIIDEdgeMatch Classical in
theorem solution {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E) (M : Finset E)
    (ρ : ℝ) (k : ℕ) :
    G.expectList (k + 1) (G.w M ρ) = G.expectList k (G.w M ρ) + G.expectList k (G.Delta M ρ) / G.m :=
  WRec.w_recurrence G M ρ k
