-- Prove2me | solution 1 for DirectedTreeCovers.Strong.claim_4_1_1
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:41:38.784258+00:00
-- url     : https://prove2.me/submissions/9baa82f5-8955-4165-8439-c0114e77c655

import Mathlib
import Definitions.hex_df.hex_d3.Def_DirectedTreeCovers_Strong_Clusters

open DirectedTreeCovers.Strong
open scoped Classical

section
variable {V E : Type} (G : EulerSparsify.DiGraph V E)

private lemma liftWalk {X Y : Finset V} (hXY : X ⊆ Y) {F : Finset E}
    {u v : V} {p : List E} (hp : WalkIn G X F u v p) : WalkIn G Y F u v p := by
  induction p generalizing u with
  | nil =>
    simp only [WalkIn] at hp ⊢
    exact ⟨hp.1, hXY hp.2⟩
  | cons e p ih =>
    rw [WalkIn] at hp ⊢
    exact ⟨hXY hp.1, hp.2.1, hp.2.2.1, ih hp.2.2.2⟩

variable [Fintype E]

private lemma roundtrip_antitone {X Y : Finset V} (hXY : X ⊆ Y) (w v : V) :
    inducedRoundtrip G Y w v ≤ inducedRoundtrip G X w v := by
  have hdist (a b : V) : inducedDist G Y a b ≤ inducedDist G X a b := by
    unfold inducedDist subdist
    exact le_iInf₂ fun p hp => iInf₂_le p (liftWalk G hXY hp)
  exact add_le_add (hdist w v) (hdist v w)

private lemma step_cases (R : V → ENNReal) (w : V) (X : Finset V) :
    (pruneStep G R w X = X ∧ ∀ v ∈ X, inducedRoundtrip G X w v < R v) ∨
    (∃ v ∈ X, R v ≤ inducedRoundtrip G X w v ∧ pruneStep G R w X = X.erase v) := by
  cases h : (X.filter fun v => R v ≤ inducedRoundtrip G X w v).toList with
  | nil =>
    left
    refine ⟨by simp [pruneStep, h], ?_⟩
    intro v hv
    apply lt_of_not_ge
    intro hbad
    have hm : v ∈ (X.filter fun x => R x ≤ inducedRoundtrip G X w x).toList :=
      Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hv, hbad⟩)
    simp [h] at hm
  | cons v vs =>
    right
    have hm : v ∈ (X.filter fun x => R x ≤ inducedRoundtrip G X w x).toList := by
      rw [h]
      exact List.mem_cons_self
    obtain ⟨hv, hbad⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hm)
    exact ⟨v, hv, hbad, by simp [pruneStep, h]⟩

private lemma stable_after (R : V → ENNReal) (w : V) (n : ℕ) (X : Finset V)
    (hsize : X.card ≤ n) :
    ∀ v ∈ (pruneStep G R w)^[n] X,
      inducedRoundtrip G ((pruneStep G R w)^[n] X) w v < R v := by
  induction n generalizing X with
  | zero =>
    have hX : X = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hsize)
    simp [hX]
  | succ n ih =>
    rcases step_cases G R w X with ⟨hfix, hgood⟩ | ⟨v, hv, _, hdel⟩
    · rw [Function.iterate_fixed hfix]
      exact hgood
    · rw [Function.iterate_succ_apply, hdel]
      apply ih
      exact Nat.succ_le_succ_iff.mp ((Finset.card_erase_add_one hv).le.trans hsize)

variable [Fintype V]

private lemma stable_survives (S : V → ENNReal) (w : V) (X : Finset V)
    (hX : ∀ v ∈ X, inducedRoundtrip G X w v < S v) (n : ℕ) :
    X ⊆ (pruneStep G S w)^[n] (preliminaryCluster G S w) := by
  induction n with
  | zero =>
    intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v,
      lt_of_le_of_lt (roundtrip_antitone G (Finset.subset_univ X) w v) (hX v hv)⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rcases step_cases G S w ((pruneStep G S w)^[n] (preliminaryCluster G S w)) with
      ⟨hfix, _⟩ | ⟨v, _, hbad, hdel⟩
    · rwa [hfix]
    · rw [hdel]
      intro u hu
      refine Finset.mem_erase.mpr ⟨?_, ih hu⟩
      rintro rfl
      exact (not_lt_of_ge hbad) (lt_of_le_of_lt (roundtrip_antitone G ih w u) (hX u hu))

end

theorem solution {V E : Type} [Fintype V] [Fintype E]
    (G : EulerSparsify.DiGraph V E) (hG : Nonnegative G)
    (R S : V → ENNReal) (hRS : ∀ v, R v ≤ S v) (w : V) :
    strictCluster G R w ⊆ strictCluster G S w := by
  have hR := stable_after G R w (Fintype.card V) (preliminaryCluster G R w)
    (Finset.card_le_univ _)
  exact stable_survives G S w (strictCluster G R w)
    (fun v hv => lt_of_lt_of_le (hR v hv) (hRS v)) (Fintype.card V)
