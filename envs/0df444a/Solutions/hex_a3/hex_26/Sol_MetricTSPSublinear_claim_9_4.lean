-- Prove2me | solution 1 for MetricTSPSublinear.claim_9_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:52:05.301594+00:00
-- url     : https://prove2.me/submissions/a165fa31-d575-4b5e-8058-df4d7f54cf23

import Definitions.hex_99.hex_35.Def_MTSPR_MATH3

open scoped Classical

theorem solution {n : ℕ} (par : Fin n → Fin n) (rank : Fin n → ℕ) (R S : Finset (Fin n))
    (hR : ∀ r ∈ R, par r = r) (hrank : ∀ v, v ∉ R → rank (par v) < rank v) :
    (∀ v, v ∈ MTSPFR.Fsplit par R S ↔ v ∈ R ∨ ∃ x ∈ S, x ∈ MTSPFR.sub par v) ∧
    (∀ u, u ∉ MTSPFR.Fsplit par R S →
      MTSPFR.Anc par u (MTSPFR.top par (MTSPFR.Fsplit par R S) u) ∧
      MTSPFR.top par (MTSPFR.Fsplit par R S) u ∉ MTSPFR.Fsplit par R S ∧
      par (MTSPFR.top par (MTSPFR.Fsplit par R S) u) ∈ MTSPFR.Fsplit par R S ∧
      (∀ x, MTSPFR.Anc par u x → x ∉ MTSPFR.Fsplit par R S → par x ∈ MTSPFR.Fsplit par R S →
        x = MTSPFR.top par (MTSPFR.Fsplit par R S) u) ∧
      MTSPFR.frag par (MTSPFR.Fsplit par R S) u =
        MTSPFR.sub par (MTSPFR.top par (MTSPFR.Fsplit par R S) u)) := by
  refine ⟨fun v => ?_, fun u hu => ?_⟩
  · simp only [MTSPFR.Fsplit, MTSPFR.sub, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  · obtain ⟨h1, h2, h3⟩ := MTSPFR.top_spec par rank R hR hrank S u hu
    exact ⟨h1, h2, h3, fun x hx hxF hpx => MTSPFR.top_unique par rank R hR hrank S hu hx hxF hpx,
      MTSPFR.frag_eq_sub_top par rank R hR hrank S u hu⟩
