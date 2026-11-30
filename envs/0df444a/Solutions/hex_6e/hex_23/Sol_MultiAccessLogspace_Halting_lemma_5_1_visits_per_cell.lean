-- Prove2me | solution 1 for MultiAccessLogspace.Halting.lemma_5_1_visits_per_cell
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:44:19.13506+00:00
-- url     : https://prove2.me/submissions/eae04fa7-d05f-45ca-92ae-b52d1c35269e

import Mathlib

theorem solution {I : Type} [Fintype I] (step : I × ℕ → I × ℕ) (c₀ : I × ℕ) (H : Set (I × ℕ))
    (T : ℕ) (hT : step^[T] c₀ ∈ H) (hfirst : ∀ t < T, step^[t] c₀ ∉ H) (m : ℕ) :
    ((Finset.range T).filter (fun t => (step^[t] c₀).2 = m)).card ≤ Fintype.card I := by
  classical
  -- the run is injective before halting
  have hinj : ∀ a b, a < b → b < T → step^[a] c₀ ≠ step^[b] c₀ := by
    intro a b hab hbT heq
    set p := b - a with hp
    have hper : ∀ q r, step^[a + q * p + r] c₀ = step^[a + r] c₀ := by
      intro q
      induction q with
      | zero => intro r; simp
      | succ q ih =>
        intro r
        have e1 : a + (q + 1) * p + r = (q * p + r) + b := by
          have e2 : a + p = b := by omega
          rw [← e2]; ring
        rw [e1, Function.iterate_add_apply, ← heq, ← Function.iterate_add_apply,
          show q * p + r + a = a + q * p + r by ring, ih]
    have hp0 : 0 < p := by omega
    have hT' : T = a + ((T - a) / p) * p + (T - a) % p := by
      have := Nat.div_add_mod (T - a) p
      rw [mul_comm] at this; omega
    have hr : (T - a) % p < p := Nat.mod_lt _ hp0
    have := hper ((T - a) / p) ((T - a) % p)
    rw [← hT'] at this
    exact hfirst (a + (T - a) % p) (by omega) (this ▸ hT)
  -- the internal part is injective on times with head m
  have hinj2 : Set.InjOn (fun t => (step^[t] c₀).1)
      ((Finset.range T).filter (fun t => (step^[t] c₀).2 = m) : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha hb
    by_contra hne
    have heq : step^[a] c₀ = step^[b] c₀ := Prod.ext hab (ha.2.trans hb.2.symm)
    rcases lt_or_gt_of_ne hne with h | h
    · exact hinj a b h hb.1 heq
    · exact hinj b a h ha.1 heq.symm
  calc _ = (((Finset.range T).filter (fun t => (step^[t] c₀).2 = m)).image
            (fun t => (step^[t] c₀).1)).card := (Finset.card_image_of_injOn hinj2).symm
    _ ≤ Fintype.card I := Finset.card_le_univ _
