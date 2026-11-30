-- Prove2me | solution 1 for ContiguousCake597.Approximate.threshold_gadgets
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:04:46.103253+00:00
-- url     : https://prove2.me/submissions/ba35df70-caeb-4360-9057-6d9094a43929

import Definitions.hex_7c.hex_6f.Def_HZTractability_IsThresholdSol

namespace ContiguousCake597.Approximate.HG
open HZTractability

lemma insum_one (G : ThrGraph) (z : Fin G.n → ℝ) (u v : Fin G.n)
    (h : ∀ t, G.adj t v = true ↔ t = u) :
    ∑ t ∈ Finset.univ.filter (fun t => G.adj t v = true), z t = z u := by
  have : Finset.univ.filter (fun t => G.adj t v = true) = {u} := by
    ext t; simp [h]
  rw [this, Finset.sum_singleton]

lemma insum_two (G : ThrGraph) (z : Fin G.n → ℝ) (u u' v : Fin G.n) (hne : u ≠ u')
    (h : ∀ t, G.adj t v = true ↔ (t = u ∨ t = u')) :
    ∑ t ∈ Finset.univ.filter (fun t => G.adj t v = true), z t = z u + z u' := by
  have : Finset.univ.filter (fun t => G.adj t v = true) = {u, u'} := by
    ext t; simp [h]
  rw [this, Finset.sum_pair hne]

/-- NOT gadget (DFHM, Thm 4.23): a single edge `u → v`. -/
theorem not_gadget (κ : ℝ) (hκ : κ < 1/4) (G : ThrGraph) (z : Fin G.n → ℝ)
    (hz : IsThresholdSol κ G z) (u v : Fin G.n) (h : ∀ t, G.adj t v = true ↔ t = u) :
    (z u ≤ κ → 1 - κ ≤ z v) ∧ (1 - κ ≤ z u → z v ≤ κ) := by
  have hs := insum_one G z u v h
  refine ⟨fun hu => (hz.2 v).2 (by rw [hs]; linarith), fun hu => (hz.2 v).1 (by rw [hs]; linarith)⟩

/-- NOR gadget (DFHM, Thm 4.23): edges `u → w`, `u' → w`. -/
theorem nor_gadget (κ : ℝ) (hκ : κ < 1/6) (G : ThrGraph) (z : Fin G.n → ℝ)
    (hz : IsThresholdSol κ G z) (u u' w : Fin G.n) (hne : u ≠ u')
    (h : ∀ t, G.adj t w = true ↔ (t = u ∨ t = u')) :
    (z u ≤ κ → z u' ≤ κ → 1 - κ ≤ z w) ∧ (1 - κ ≤ z u ∨ 1 - κ ≤ z u' → z w ≤ κ) := by
  have hs := insum_two G z u u' w hne h
  have h0u := (hz.1 u).1; have h0u' := (hz.1 u').1
  refine ⟨fun hu hu' => (hz.2 w).2 (by rw [hs]; linarith), fun hh => (hz.2 w).1 ?_⟩
  rw [hs]; rcases hh with hh | hh <;> linarith

/-- PURIFY gadget (DFHM, Thm 4.23, Figure 2): auxiliary nodes `a, b, d, c` with edges
`u → a → b → d → w` (so `b` and `w` copy `u`), `u → c`, `b → c` (a NOR), and `c → v`. -/
theorem purify_gadget (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ : κ < 1/6) (G : ThrGraph) (z : Fin G.n → ℝ)
    (hz : IsThresholdSol κ G z) (u a b d c v w : Fin G.n) (hub : u ≠ b)
    (ha : ∀ t, G.adj t a = true ↔ t = u) (hb : ∀ t, G.adj t b = true ↔ t = a)
    (hd : ∀ t, G.adj t d = true ↔ t = b) (hw : ∀ t, G.adj t w = true ↔ t = d)
    (hc : ∀ t, G.adj t c = true ↔ (t = u ∨ t = b))
    (hv : ∀ t, G.adj t v = true ↔ t = c) :
    (z u ≤ κ → z v ≤ κ ∧ z w ≤ κ) ∧ (1 - κ ≤ z u → 1 - κ ≤ z v ∧ 1 - κ ≤ z w) ∧
      ((z v ≤ κ ∨ 1 - κ ≤ z v) ∨ (z w ≤ κ ∨ 1 - κ ≤ z w)) := by
  have Na := not_gadget κ (by linarith) G z hz u a ha
  have Nb := not_gadget κ (by linarith) G z hz a b hb
  have Nd := not_gadget κ (by linarith) G z hz b d hd
  have Nw := not_gadget κ (by linarith) G z hz d w hw
  have Nv := not_gadget κ (by linarith) G z hz c v hv
  have Rc := nor_gadget κ hκ G z hz u b c hub hc
  have hs := insum_two G z u b c hub hc
  have hsa := insum_one G z u a ha
  have hsb := insum_one G z a b hb
  have hsd := insum_one G z b d hd
  have hsw := insum_one G z d w hw
  refine ⟨fun hu => ?_, fun hu => ?_, ?_⟩
  · have h1 := Na.1 hu; have h2 := Nb.2 h1; have h3 := Nw.2 (Nd.1 h2)
    have h4 := Rc.1 hu h2; exact ⟨Nv.2 h4, h3⟩
  · have h1 := Na.2 hu; have h2 := Nb.1 h1; have h3 := Nw.1 (Nd.2 h2)
    have h4 := Rc.2 (Or.inl hu); exact ⟨Nv.1 h4, h3⟩
  · by_cases hwp : z w ≤ κ ∨ 1 - κ ≤ z w
    · exact Or.inr hwp
    left
    rw [not_or, not_le, not_le] at hwp
    have hd1 : 1/2 - κ ≤ z d := by
      by_contra hcon; rw [not_le] at hcon
      have := (hz.2 w).2 (by rw [hsw]; exact hcon); linarith
    have hd2 : z d ≤ 1/2 + κ := by
      by_contra hcon; rw [not_le] at hcon
      have := (hz.2 w).1 (by rw [hsw]; exact hcon); linarith
    have hb1 : 1/2 - κ ≤ z b := by
      by_contra hcon; rw [not_le] at hcon
      have := (hz.2 d).2 (by rw [hsd]; exact hcon); linarith
    have hb2 : z b ≤ 1/2 + κ := by
      by_contra hcon; rw [not_le] at hcon
      have := (hz.2 d).1 (by rw [hsd]; exact hcon); linarith
    have ha1 : 1/2 - κ ≤ z a := by
      by_contra hcon; rw [not_le] at hcon
      have := (hz.2 b).2 (by rw [hsb]; exact hcon); linarith
    have ha2 : z a ≤ 1/2 + κ := by
      by_contra hcon; rw [not_le] at hcon
      have := (hz.2 b).1 (by rw [hsb]; exact hcon); linarith
    have hu1 : 1/2 - κ ≤ z u := by
      by_contra hcon; rw [not_le] at hcon
      have := (hz.2 a).2 (by rw [hsa]; exact hcon); linarith
    have hc : z c ≤ κ := (hz.2 c).1 (by rw [hs]; linarith)
    exact Or.inr (Nv.1 hc)

end ContiguousCake597.Approximate.HG

open ContiguousCake597.Approximate.HG in
theorem solution (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ : κ < 1/6) (G : HZTractability.ThrGraph)
    (z : Fin G.n → ℝ) (hz : HZTractability.IsThresholdSol κ G z) :
    (∀ u v : Fin G.n, (∀ t, G.adj t v = true ↔ t = u) →
      (z u ≤ κ → 1 - κ ≤ z v) ∧ (1 - κ ≤ z u → z v ≤ κ)) ∧
    (∀ u u' w : Fin G.n, u ≠ u' → (∀ t, G.adj t w = true ↔ (t = u ∨ t = u')) →
      (z u ≤ κ → z u' ≤ κ → 1 - κ ≤ z w) ∧ (1 - κ ≤ z u ∨ 1 - κ ≤ z u' → z w ≤ κ)) ∧
    (∀ u a b d c v w : Fin G.n, u ≠ b →
      (∀ t, G.adj t a = true ↔ t = u) → (∀ t, G.adj t b = true ↔ t = a) →
      (∀ t, G.adj t d = true ↔ t = b) → (∀ t, G.adj t w = true ↔ t = d) →
      (∀ t, G.adj t c = true ↔ (t = u ∨ t = b)) → (∀ t, G.adj t v = true ↔ t = c) →
      (z u ≤ κ → z v ≤ κ ∧ z w ≤ κ) ∧ (1 - κ ≤ z u → 1 - κ ≤ z v ∧ 1 - κ ≤ z w) ∧
        ((z v ≤ κ ∨ 1 - κ ≤ z v) ∨ (z w ≤ κ ∨ 1 - κ ≤ z w))) :=
  ⟨fun u v h => not_gadget κ (by linarith) G z hz u v h,
   fun u u' w hne h => nor_gadget κ hκ G z hz u u' w hne h,
   fun u a b d c v w hub ha hb hd hw hc hv => purify_gadget κ hκ0 hκ G z hz u a b d c v w hub ha hb hd hw hc hv⟩
