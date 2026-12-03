-- Prove2me | solution 1 for QECDecodingHardness.AllThree.isolated_defects_nonnegative_excess
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:24:54.33634+00:00
-- url     : https://prove2.me/submissions/ea26faa8-24f2-4bf1-8344-1b42f6f0fb60

import Definitions.hex_9c.hex_10.Def_QECDecodingHardness_AllThree_gadgets

open QECDecodingHardness.AllThree

/-- A nonzero check syndrome requires an incident nonzero physical error. -/
private lemma incident_supported_error (S : CheckSystem) (e : Error S)
    (hallowed : Allowed S e) (c : Fin S.checks) (hc : syndrome S e c = 1) :
    ∃ q : Fin S.locations, q ∈ errorSupport e ∧ Incident S q c := by
  classical
  have hsum : (∑ q, (S.fromX c q * (e q).1 + S.fromZ c q * (e q).2)) ≠ 0 := by
    change syndrome S e c ≠ 0
    rw [hc]
    exact one_ne_zero
  obtain ⟨q, _, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  refine ⟨q, ?_, ?_⟩
  · apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ q, ?_⟩
    intro hzero
    exact hq (by simp [hzero])
  · by_cases hz : S.fromZ c q = 0
    · left
      rcases hallowed with hx | hx
      · refine ⟨hx, ?_⟩
        intro hzero
        exact hq (by simp [hzero, hz])
      · exact False.elim (hq (by simp [hz, hx q]))
    · exact Or.inr hz

/-- Distinct isolated defects require distinct error locations in their neighborhood. -/
private lemma isolated_defects_card_le_localWeight (S : CheckSystem)
    (D : DefectPresentation S) (g : Gadget D) (hisolated : IsolatedDefects D g)
    (e : Error S) (he : Covers D g.defects e) :
    g.defects.card ≤ localWeight D g e := by
  classical
  have hwitness : ∀ p : g.defects, ∃ c ∈ D.block p,
      ∃ q : Fin S.locations, q ∈ errorSupport e ∧ Incident S q c := by
    intro p
    obtain ⟨c, hc⟩ := D.nonempty p
    obtain ⟨q, hq, hinc⟩ := incident_supported_error S e he.1 c (he.2 p p.property c hc)
    exact ⟨c, hc, q, hq, hinc⟩
  choose c hc q hq hinc using hwitness
  have hneighbor (p : g.defects) : q p ∈ gadgetNeighborhood D g.defects := by
    apply Finset.mem_biUnion.mpr
    refine ⟨p, p.property, ?_⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, c p, hc p, ?_⟩
    let w : (tannerGraph S).Walk (Sum.inr (c p)) (Sum.inl (q p)) :=
      .cons (show (tannerGraph S).Adj (Sum.inr (c p)) (Sum.inl (q p)) from hinc p) .nil
    refine ⟨w, ?_⟩
    change 1 ≤ if D.combinedY p then 3 else 1
    split <;> omega
  let f : {p // p ∈ g.defects} →
      {r // r ∈ errorSupport e ∩ gadgetNeighborhood D g.defects} :=
    fun p => ⟨q p, Finset.mem_inter.mpr ⟨hq p, hneighbor p⟩⟩
  have hf : Function.Injective f := by
    intro p r hpr
    have hqr : q p = q r := congrArg Subtype.val hpr
    apply Subtype.ext
    by_contra hne
    have hrinc : Incident S (q p) (c r) := by rw [hqr]; exact hinc r
    let w : (tannerGraph S).Walk (Sum.inr (c p)) (Sum.inr (c r)) :=
      .cons (show (tannerGraph S).Adj (Sum.inr (c p)) (Sum.inl (q p)) from hinc p)
        (.cons (show (tannerGraph S).Adj (Sum.inl (q p)) (Sum.inr (c r)) from hrinc) .nil)
    have hlength := hisolated p p.property r r.property hne (c p) (hc p) (c r) (hc r) w
    change 4 ≤ 2 at hlength
    omega
  exact Finset.card_le_card_of_injective hf

theorem solution (S : CheckSystem) (D : DefectPresentation S) (g : Gadget D)
    (hisolated : IsolatedDefects D g) : 0 ≤ errorExcess D g := by
  classical
  have hminimum : ∃ e : Error S,
      Covers D g.defects e ∧ localWeight D g e = minimumLocalWeight D g := by
    exact Nat.find_spec (p := fun n : ℕ =>
      ∃ e : Error S, Covers D g.defects e ∧ localWeight D g e = n) (by
        obtain ⟨e, he⟩ := g.coverExists
        exact ⟨localWeight D g e, e, he, rfl⟩)
  obtain ⟨e, he, hweight⟩ := hminimum
  have hcard : g.defects.card ≤ minimumLocalWeight D g := by
    rw [← hweight]
    exact isolated_defects_card_le_localWeight S D g hisolated e he
  unfold errorExcess
  exact sub_nonneg.mpr (by exact_mod_cast hcard)

