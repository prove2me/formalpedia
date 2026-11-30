-- Prove2me | solution 1 for MetricTSPSublinear.claim_9_2_prim_order
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:56:06.355969+00:00
-- url     : https://prove2.me/submissions/e3db8085-bad1-4429-81fb-3c0dcea24884

import Mathlib
import Definitions.hex_62.hex_cd.Def_MetricTSPSublinear_rootedKruskal

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPPrimSol
open Finset MetricTSPSublinear

section KPrim
variable {n : ℕ} {d : Fin n → Fin n → ℝ}

lemma K_primStep_new {X : Finset (Fin n)} {p : Fin n × Fin n} (h : RootedKruskal.primStep d X = some p) :
    p.2 ∉ X := by
  unfold RootedKruskal.primStep at h
  split_ifs at h with hne
  obtain rfl := Option.some.inj h
  have hs := (Classical.choose_spec
    (Finset.exists_min_image (X ×ˢ Xᶜ) (fun p => RootedKruskal.key d s(p.1, p.2)) hne)).1
  rw [Finset.mem_product, Finset.mem_compl] at hs
  exact hs.2

lemma K_primStep_some {X : Finset (Fin n)} (h : (X ×ˢ Xᶜ).Nonempty) :
    ∃ p, RootedKruskal.primStep d X = some p := by
  unfold RootedKruskal.primStep; simp [h]

lemma K_vset_append (v : Fin n) (L : List (Fin n × Fin n)) (p : Fin n × Fin n) :
    RootedKruskal.vset v (L ++ [p]) = insert p.2 (RootedKruskal.vset v L) := by
  ext x; simp [RootedKruskal.vset]; tauto

lemma K_vset_mono (R : Finset (Fin n)) (v : Fin n) (k : ℕ) :
    RootedKruskal.vset v (RootedKruskal.primPairs d R v k) ⊆ RootedKruskal.vset v (RootedKruskal.primPairs d R v (k + 1)) := by
  rw [RootedKruskal.primPairs]
  split_ifs
  · rcases RootedKruskal.primStep d (RootedKruskal.vset v (RootedKruskal.primPairs d R v k)) with _ | p
    · exact subset_rfl
    · simp only; rw [K_vset_append]; exact subset_insert _ _
  · exact subset_rfl

lemma K_pp_len (R : Finset (Fin n)) (v : Fin n) : ∀ k, (RootedKruskal.primPairs d R v k).length ≤ k
  | 0 => by simp [RootedKruskal.primPairs]
  | k + 1 => by
    have ih := K_pp_len R v k
    rw [RootedKruskal.primPairs]
    split_ifs
    · rcases RootedKruskal.primStep d (RootedKruskal.vset v (RootedKruskal.primPairs d R v k)) with _ | p
      · simp only; omega
      · simp only [List.length_append, List.length_singleton]; omega
    · omega

lemma K_pp_stop (R : Finset (Fin n)) (v : Fin n) (k : ℕ)
    (h : ¬ Disjoint (RootedKruskal.vset v (RootedKruskal.primPairs d R v k)) R) : ∀ j, RootedKruskal.primPairs d R v (k + j) = RootedKruskal.primPairs d R v k
  | 0 => rfl
  | j + 1 => by
    have ih := K_pp_stop R v k h j
    rw [← add_assoc, RootedKruskal.primPairs, ih, if_neg h]

lemma K_pp_eq_empty (R : Finset (Fin n)) (v : Fin n) : ∀ k,
    Disjoint (RootedKruskal.vset v (RootedKruskal.primPairs d R v k)) R → RootedKruskal.primPairs d R v k = RootedKruskal.primPairs d ∅ v k
  | 0 => fun _ => by simp [RootedKruskal.primPairs]
  | k + 1 => fun h => by
    have hk : Disjoint (RootedKruskal.vset v (RootedKruskal.primPairs d R v k)) R :=
      Finset.disjoint_of_subset_left (K_vset_mono R v k) h
    have ih := K_pp_eq_empty R v k hk
    rw [RootedKruskal.primPairs, RootedKruskal.primPairs, if_pos hk, ih,
      if_pos (Finset.disjoint_empty_right _)]

lemma K_pp_card (R : Finset (Fin n)) (hR : R.Nonempty) (v : Fin n) : ∀ k,
    Disjoint (RootedKruskal.vset v (RootedKruskal.primPairs d R v k)) R → (RootedKruskal.vset v (RootedKruskal.primPairs d R v k)).card = k + 1
  | 0 => fun _ => by simp [RootedKruskal.primPairs, RootedKruskal.vset]
  | k + 1 => fun h => by
    have hk : Disjoint (RootedKruskal.vset v (RootedKruskal.primPairs d R v k)) R :=
      Finset.disjoint_of_subset_left (K_vset_mono R v k) h
    have ih := K_pp_card R hR v k hk
    set X := RootedKruskal.vset v (RootedKruskal.primPairs d R v k) with hX
    have hvX : v ∈ X := by simp [hX, RootedKruskal.vset]
    obtain ⟨r, hr⟩ := hR
    have hrX : r ∉ X := fun hx => Finset.disjoint_left.1 hk hx hr
    obtain ⟨p, hp⟩ := K_primStep_some (d := d) (X := X) ⟨(v, r), by simp [hvX, hrX]⟩
    have hp2 := K_primStep_new hp
    have heq : RootedKruskal.primPairs d R v (k + 1) = RootedKruskal.primPairs d R v k ++ [p] := by
      rw [RootedKruskal.primPairs, if_pos hk, ← hX, hp]
    rw [heq, K_vset_append, ← hX, card_insert_of_notMem hp2, ih]

/-- **Long Prim paths.** If Prim from `v` (stopping at `R`) runs for more than `m` rounds, then the first
`m + 1` vertices of the unconstrained Prim order (`R = ∅`) avoid `R`. -/
lemma K_prim_long (R : Finset (Fin n)) (hR : R.Nonempty) (v : Fin n) (m : ℕ)
    (h : m < (RootedKruskal.primPath d R v).length) :
    Disjoint (RootedKruskal.vset v (RootedKruskal.primPairs d ∅ v m)) R ∧ (RootedKruskal.vset v (RootedKruskal.primPairs d ∅ v m)).card = m + 1 := by
  have hlen : (RootedKruskal.primPath d R v).length = (RootedKruskal.primPairs d R v n).length := by
    simp [RootedKruskal.primPath]
  rw [hlen] at h
  have hmn : m < n := lt_of_lt_of_le h (K_pp_len R v n)
  by_cases hd : Disjoint (RootedKruskal.vset v (RootedKruskal.primPairs d R v m)) R
  · have he := K_pp_eq_empty R v m hd
    rw [← he]
    exact ⟨hd, K_pp_card R hR v m hd⟩
  · exfalso
    have := K_pp_stop R v m hd (n - m)
    rw [Nat.add_sub_cancel' hmn.le] at this
    rw [this] at h
    exact absurd (K_pp_len (d := d) R v m) (by omega)

end KPrim

end MTSPPrimSol

open MetricTSPSublinear in
theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) (R : Finset (Fin n)) (hR : R.Nonempty) (v : Fin n) (m : ℕ)
    (h : m < (RootedKruskal.primPath d R v).length) :
    Disjoint (RootedKruskal.vset v (RootedKruskal.primPairs d ∅ v m)) R ∧
      (RootedKruskal.vset v (RootedKruskal.primPairs d ∅ v m)).card = m + 1 :=
  MTSPPrimSol.K_prim_long R hR v m h
