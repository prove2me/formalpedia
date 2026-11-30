-- Prove2me | solution 1 for InflMaxAdapt.marginal_le_static_div
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:22:02.366297+00:00
-- url     : https://prove2.me/submissions/19a0917e-f931-41b6-b919-32fc99028509

import Mathlib
import Definitions.hex_84.hex_8b.Def_InflMaxAdapt_edgeStatic
import Definitions.hex_87.hex_83.Def_InflMaxAdapt_ConnSet

open MeasureTheory

namespace IMAMarg

open InflMaxAdapt

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V : Type} [Fintype V] [DecidableEq V]

theorem edgeWeight_nonneg (q : Sym2 V → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (E : Finset (Sym2 V)) :
    0 ≤ edgeWeight q E := by
  unfold edgeWeight
  exact mul_nonneg (Finset.prod_nonneg fun e _ => (hq e).1)
    (Finset.prod_nonneg fun e _ => by linarith [(hq e).2])

theorem mem_edgeCascade (E : Finset (Sym2 V)) (A : Finset V) (w : V) :
    w ∈ edgeCascade E A ↔ ConnSet E w A := by
  unfold edgeCascade; simp

theorem edgeCascade_mono (E : Finset (Sym2 V)) {A B : Finset V} (h : A ⊆ B) :
    edgeCascade E A ⊆ edgeCascade E B := by
  intro w hw
  rw [mem_edgeCascade] at hw ⊢
  obtain ⟨s, hs, hc⟩ := hw
  exact ⟨s, h hs, hc⟩

theorem card_sub_eq (E : Finset (Sym2 V)) {A B : Finset V} (h : A ⊆ B) :
    ((edgeCascade E B).card : ℝ) - (edgeCascade E A).card =
      ((edgeCascade E B \ edgeCascade E A).card : ℝ) := by
  have := Finset.card_sdiff_add_card_eq_card (edgeCascade_mono E h)
  rw [← this]; push_cast; ring

/-- Submodularity of the cascade size, pointwise in the live edge set. -/
theorem pointwise_submod (E : Finset (Sym2 V)) (S : Finset V) (v s : V) :
    ((edgeCascade E (insert v S)).card : ℝ) - (edgeCascade E S).card ≤
      ((edgeCascade E (insert v (S.erase s))).card : ℝ) - (edgeCascade E (S.erase s)).card := by
  rw [card_sub_eq E (Finset.subset_insert v S),
    card_sub_eq E (Finset.subset_insert v (S.erase s))]
  exact_mod_cast Finset.card_le_card (fun w hw => by
    rw [Finset.mem_sdiff, mem_edgeCascade, mem_edgeCascade] at hw ⊢
    obtain ⟨⟨t, ht, hc⟩, hn⟩ := hw
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · refine ⟨⟨t, Finset.mem_insert_self _ _, hc⟩, fun ⟨r, hr, hc'⟩ => hn ⟨r, ?_, hc'⟩⟩
      exact Finset.mem_of_mem_erase hr
    · exact absurd ⟨t, ht', hc⟩ hn)

/-- The vertices covered only by `s` are disjoint for distinct `s`. -/
theorem pointwise_sum_le (E : Finset (Sym2 V)) (S : Finset V) :
    ∑ s ∈ S, (((edgeCascade E S).card : ℝ) - (edgeCascade E (S.erase s)).card) ≤
      (edgeCascade E S).card := by
  have h1 : ∀ s ∈ S, ((edgeCascade E S).card : ℝ) - (edgeCascade E (S.erase s)).card =
      ((edgeCascade E S \ edgeCascade E (S.erase s)).card : ℝ) :=
    fun s _ => card_sub_eq E (Finset.erase_subset s S)
  rw [Finset.sum_congr rfl h1]
  have hdisj : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      Disjoint (edgeCascade E S \ edgeCascade E (S.erase x))
        (edgeCascade E S \ edgeCascade E (S.erase y)) := by
    intro x hx y hy hxy
    rw [Finset.disjoint_left]
    intro w hwx hwy
    rw [Finset.mem_sdiff, mem_edgeCascade, mem_edgeCascade] at hwx hwy
    obtain ⟨⟨t, ht, hc⟩, hnx⟩ := hwx
    obtain ⟨-, hny⟩ := hwy
    have htx : t = x := by
      by_contra hne; exact hnx ⟨t, Finset.mem_erase.mpr ⟨hne, ht⟩, hc⟩
    have hty : t = y := by
      by_contra hne; exact hny ⟨t, Finset.mem_erase.mpr ⟨hne, ht⟩, hc⟩
    exact hxy (htx.symm.trans hty)
  have := Finset.card_biUnion hdisj
  have hsub : S.biUnion (fun s => edgeCascade E S \ edgeCascade E (S.erase s)) ⊆
      edgeCascade E S := Finset.biUnion_subset.mpr fun s _ => Finset.sdiff_subset
  have h2 := Finset.card_le_card hsub
  rw [this] at h2
  exact_mod_cast h2

theorem expInf_sub (q : Sym2 V → ℝ) (A B : Finset V) :
    edgeExpInfluence q A - edgeExpInfluence q B =
      ∑ E : Finset (Sym2 V), edgeWeight q E *
        (((edgeCascade E A).card : ℝ) - (edgeCascade E B).card) := by
  unfold edgeExpInfluence
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun E _ => by ring

end IMAMarg

open IMAMarg InflMaxAdapt in
theorem solution {V : Type} [Fintype V] [DecidableEq V] (q : Sym2 V → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    (k : ℕ) (hk : 1 ≤ k) (S : Finset V) (hS : S.card = k) (hopt : edgeExpInfluence q S = edgeStatic q k)
    (v : V) (hv : v ∉ S) :
    edgeExpInfluence q (insert v S) - edgeExpInfluence q S ≤ edgeExpInfluence q S / k := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  rw [le_div_iff₀ hkpos]
  -- optimality of `S` against the swapped sets
  have hswap : ∀ s ∈ S, edgeExpInfluence q (insert v (S.erase s)) ≤ edgeExpInfluence q S := by
    intro s hs
    rw [hopt]
    unfold edgeStatic
    refine Finset.le_sup' (edgeExpInfluence q) ?_
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hvn : v ∉ S.erase s := fun h => hv (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem hvn, Finset.card_erase_of_mem hs]
    omega
  calc (edgeExpInfluence q (insert v S) - edgeExpInfluence q S) * k
      = ∑ s ∈ S, (edgeExpInfluence q (insert v S) - edgeExpInfluence q S) := by
        rw [Finset.sum_const, hS, nsmul_eq_mul]; ring
    _ ≤ ∑ s ∈ S, (edgeExpInfluence q (insert v (S.erase s)) -
          edgeExpInfluence q (S.erase s)) := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [expInf_sub, expInf_sub]
        exact Finset.sum_le_sum fun E _ =>
          mul_le_mul_of_nonneg_left (pointwise_submod E S v s) (edgeWeight_nonneg q hq E)
    _ ≤ ∑ s ∈ S, (edgeExpInfluence q S - edgeExpInfluence q (S.erase s)) :=
        Finset.sum_le_sum fun s hs => by linarith [hswap s hs]
    _ = ∑ E : Finset (Sym2 V), edgeWeight q E *
          ∑ s ∈ S, (((edgeCascade E S).card : ℝ) - (edgeCascade E (S.erase s)).card) := by
        simp only [expInf_sub, Finset.mul_sum]
        exact Finset.sum_comm
    _ ≤ ∑ E : Finset (Sym2 V), edgeWeight q E * (edgeCascade E S).card :=
        Finset.sum_le_sum fun E _ =>
          mul_le_mul_of_nonneg_left (pointwise_sum_le E S) (edgeWeight_nonneg q hq E)
    _ = edgeExpInfluence q S := rfl
