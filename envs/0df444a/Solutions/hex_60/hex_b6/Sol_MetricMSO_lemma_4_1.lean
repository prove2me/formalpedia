-- Prove2me | solution 1 for MetricMSO.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-28T09:23:29.306457+00:00
-- url     : https://prove2.me/submissions/88809762-f077-4cac-9be3-761ec760cf76

import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Definitions.hex_a6.hex_9b.Def_MetricMSO_EqGC
import Definitions.hex_3c.hex_99.Def_MetricMSO_arcBeta

/-! Helpers for the integer-potential characterization of equal-length
arcs in Chakraborty–Ordyniak–Siebertz, arXiv:2610.41974, Lemma 4.1. -/
namespace MetricMSO
namespace ArcPotential

open SimpleGraph
open scoped BigOperators

private theorem eq_of_mem_of_map_nodup {α β : Type} {f : α → β} {l : List α}
    (h : (l.map f).Nodup) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : f a = f b) :
    a = b := (List.nodup_map_iff_inj_on h.of_map).mp h a ha b hb hab

private theorem cycleUniqueStart {V : Type} {G : SimpleGraph V}
    {v : V} {c : G.Walk v v} (hc : c.IsCycle)
    {a b : G.Dart} (ha : a ∈ c.darts) (hb : b ∈ c.darts) (h : a.fst = b.fst) :
    a = b := by
  apply eq_of_mem_of_map_nodup (f := fun d => d.fst) _ ha hb h
  rw [c.map_fst_darts]
  exact c.tail_support_perm_dropLast_support.nodup_iff.mp hc.support_nodup

private theorem cycleUniqueEnd {V : Type} {G : SimpleGraph V}
    {v : V} {c : G.Walk v v} (hc : c.IsCycle)
    {a b : G.Dart} (ha : a ∈ c.darts) (hb : b ∈ c.darts) (h : a.snd = b.snd) :
    a = b := by
  apply eq_of_mem_of_map_nodup (f := fun d => d.snd) _ ha hb h
  exact c.map_snd_darts ▸ hc.support_nodup

private theorem allDartsSameOrientation {V : Type} {G : SimpleGraph V}
    {v a b : V} {c : G.Walk v v} (hc : c.IsCycle) (p : G.Walk a b)
    (hp : p.IsPath)
    (hm : ∀ d ∈ p.darts, d ∈ c.darts ∨ d.symm ∈ c.darts) :
    (∀ d ∈ p.darts, d ∈ c.darts) ∨ (∀ d ∈ p.darts, d.symm ∈ c.darts) := by
  induction p with
  | nil => exact Or.inl (by simp)
  | @cons a b z h q ih =>
    have htail := hp.of_cons
    rw [Walk.darts_cons] at hm ⊢
    let d : G.Dart := ⟨⟨a, b⟩, h⟩
    have hd := hm d (List.mem_cons_self)
    have hor := ih htail (fun w hw => hm w (List.mem_cons_of_mem _ hw))
    rcases hd with hd | hd <;> rcases hor with hq | hq
    · exact Or.inl (fun w hw => (List.mem_cons.mp hw).elim (fun he => he ▸ hd) (hq w))
    · left
      cases q with
      | nil =>
        simpa only [Walk.darts_nil, List.not_mem_nil, or_false, List.mem_cons]
          using (fun (w : G.Dart) (hw : w = d) => hw ▸ hd)
      | @cons b e z hb q =>
        exfalso
        let w : G.Dart := ⟨⟨b, e⟩, hb⟩
        have hw : w.symm ∈ c.darts := hq w (by simp [w])
        have he : a = e := congrArg (fun k : G.Dart => k.fst)
          (cycleUniqueEnd hc hd hw rfl)
        exact (hp.support_nodup.notMem (by simp [he])).elim
    · right
      cases q with
      | nil =>
        simpa only [Walk.darts_nil, List.not_mem_nil, or_false, List.mem_cons]
          using (fun (w : G.Dart) (hw : w = d) => hw ▸ hd)
      | @cons b e z hb q =>
        exfalso
        let w : G.Dart := ⟨⟨b, e⟩, hb⟩
        have hw : w ∈ c.darts := hq w (by simp [w])
        have he : a = e := congrArg (fun k : G.Dart => k.snd)
          (cycleUniqueStart hc hd hw rfl)
        exact (hp.support_nodup.notMem (by simp [he])).elim
    · exact Or.inr (fun w hw => (List.mem_cons.mp hw).elim (fun he => he ▸ hd) (hq w))

section
variable {V : Type} {G : SimpleGraph V} {v a b : V}
  {c : G.Walk v v} {p : G.Walk a b}

private theorem mem_or_symm_mem_of_edge_mem (d : G.Dart)
    (hd : d.edge ∈ c.edges) : d ∈ c.darts ∨ d.symm ∈ c.darts := by
  obtain ⟨d', hd', he⟩ := List.mem_map.mp hd
  rcases (dart_edge_eq_iff d' d).mp he with h | h
  · exact Or.inl (h ▸ hd')
  · exact Or.inr (h ▸ hd')

private theorem not_symm_mem_of_mem (p : G.Walk a b) (hp : p.IsTrail)
    {d : G.Dart} (hd : d ∈ p.darts) : d.symm ∉ p.darts := by
  intro hs
  exact d.symm_ne (eq_of_mem_of_map_nodup hp.edges_nodup hs hd (by simp))

private theorem arcDartMemOrReverse [DecidableEq V] {C : Finset V} (hp : IsArc C p)
    (hchord : ∀ u ∈ C, ∀ w ∈ C, G.Adj u w → s(u, w) ∈ c.edges) :
    ∀ d ∈ p.darts, d ∈ c.darts ∨ d.symm ∈ c.darts := by
  intro d hd
  exact mem_or_symm_mem_of_edge_mem d (hchord d.fst (hp.2 _
    (p.dart_fst_mem_support_of_mem_darts hd)) d.snd
    (hp.2 _ (p.dart_snd_mem_support_of_mem_darts hd)) d.adj)

private theorem mem_prod_iff (p : G.Walk a b) (d : G.Dart) :
    d.toProd ∈ p.darts.map (·.toProd) ↔ d ∈ p.darts := by
  simp [Dart.toProd_injective.eq_iff]

open Classical in
private theorem arcEps_dart (p : G.Walk a b) (d : G.Dart) :
    arcEps p d.fst d.snd =
      if d ∈ p.darts then 1 else if d.symm ∈ p.darts then -1 else 0 := by
  classical
  have h1 : (d.fst, d.snd) ∈ p.darts.map (·.toProd) ↔ d ∈ p.darts := by
    simpa using mem_prod_iff p d
  have h2 : (d.snd, d.fst) ∈ p.darts.map (·.toProd) ↔ d.symm ∈ p.darts := by
    simpa [Dart.symm, Prod.swap] using mem_prod_iff p d.symm
  simp [arcEps, h1, h2]

private theorem arcEps_antisymm (p : G.Walk a b) (hp : p.IsTrail) (d : G.Dart) :
    arcEps p d.symm.fst d.symm.snd = -arcEps p d.fst d.snd := by
  classical
  rw [arcEps_dart, arcEps_dart, Dart.symm_symm]
  by_cases hd : d ∈ p.darts
  · simp [hd, not_symm_mem_of_mem p hp hd]
  · by_cases hs : d.symm ∈ p.darts <;> simp [hd, hs]

private noncomputable def dartCount (p : G.Walk a b) (d : G.Dart) : ℤ :=
  open Classical in if d ∈ p.darts then 1 else 0

private theorem dartCount_cases (p : G.Walk a b) (d : G.Dart) :
    dartCount p d = 0 ∨ dartCount p d = 1 := by
  classical
  simp only [dartCount]
  split <;> simp

private theorem arcEps_forward (hc : c.IsCycle)
    (hf : ∀ d ∈ p.darts, d ∈ c.darts) {d : G.Dart} (hd : d ∈ c.darts) :
    arcEps p d.fst d.snd = dartCount p d := by
  have hn : d.symm ∉ p.darts := fun hm => not_symm_mem_of_mem c hc.isTrail hd (hf _ hm)
  classical
  simp [arcEps_dart, dartCount, hn]

private theorem arcEps_backward (hc : c.IsCycle)
    (hf : ∀ d ∈ p.darts, d.symm ∈ c.darts) {d : G.Dart} (hd : d ∈ c.darts) :
    arcEps p d.fst d.snd = -dartCount p.reverse d := by
  have hn : d ∉ p.darts := fun hm => not_symm_mem_of_mem c hc.isTrail hd (hf _ hm)
  classical
  by_cases hs : d.symm ∈ p.darts <;>
    simp [arcEps_dart, dartCount, hn, hs]

private theorem dartCount_sum [DecidableEq V] (hp : p.IsPath) (hf : ∀ d ∈ p.darts, d ∈ c.darts) :
    (open Classical in ∑ d ∈ c.darts.toFinset, dartCount p d) = (p.length : ℤ) := by
  classical
  have heq : c.darts.toFinset.filter (· ∈ p.darts) = p.darts.toFinset := by
    ext d
    simp only [Finset.mem_filter, List.mem_toFinset]
    exact ⟨And.right, fun h => ⟨hf _ h, h⟩⟩
  calc
    _ = ∑ d ∈ c.darts.toFinset, (if d ∈ p.darts then (1 : ℤ) else 0) := by
      apply Finset.sum_congr rfl
      intro d _
      by_cases h : d ∈ p.darts <;> simp [dartCount, h]
    _ = ∑ _ ∈ c.darts.toFinset.filter (· ∈ p.darts), (1 : ℤ) :=
      (Finset.sum_filter _ _).symm
    _ = _ := by
      simp [heq, List.toFinset_card_of_nodup (Walk.darts_nodup_of_support_nodup hp.support_nodup)]

end

section
variable {V : Type} {G : SimpleGraph V} {v : V} (c : G.Walk v v)

private theorem cycleVert_inj (hc : c.IsCycle)
    {i j : ℕ} (hi : i < c.length) (hj : j < c.length)
    (he : c.getVert i = c.getVert j) :
    i = j := by
  have hlen : c.support.dropLast.length = c.length := by
    simp [Walk.length_support]
  have hi' : i < c.support.dropLast.length := hlen ▸ hi
  have hj' : j < c.support.dropLast.length := hlen ▸ hj
  apply (hc.nodup_dropLast_support.getElem_inj_iff (hi := hi') (hj := hj')).mp
  simpa only [List.getElem_dropLast, ← Walk.getVert_eq_support_getElem c hi.le,
    ← Walk.getVert_eq_support_getElem c hj.le] using he

private theorem cycleDarts_nodup (hc : c.IsCycle) : c.darts.Nodup :=
  hc.isTrail.edges_nodup.of_map _

private theorem prefix_add {α : Type} (l : List α) (F : α → ℤ) (i : ℕ)
    (hi : i < l.length) :
    ((l.take (i + 1)).map F).sum = ((l.take i).map F).sum + F l[i] := by
  rw [List.take_succ_eq_append_getElem hi]
  simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero]

private theorem cycleGradient (hc : c.IsCycle) (F : G.Dart → ℤ)
    (hsum : (c.darts.map F).sum = 0) :
    ∃ q : V → ℤ, ∀ d ∈ c.darts, q d.snd - q d.fst = F d := by
  classical
  let hasIndex (x : V) := ∃ i : Fin c.length, c.getVert i = x
  let q : V → ℤ := fun x =>
    if h : hasIndex x then ((c.darts.take (Classical.choose h).val).map F).sum else 0
  have q_on (i : ℕ) (hi : i < c.length) :
      q (c.getVert i) = ((c.darts.take i).map F).sum := by
    have h : hasIndex (c.getVert i) := ⟨⟨i, hi⟩, rfl⟩
    have he : (Classical.choose h).val = i :=
      cycleVert_inj c hc (Classical.choose h).isLt hi (Classical.choose_spec h)
    simp only [q, dif_pos h, he]
  have q_end :
      q (c.getVert c.length) = ((c.darts.take c.length).map F).sum := by
    rw [Walk.getVert_length, List.take_of_length_le (by simp [Walk.length_darts]), hsum]
    simpa [Walk.getVert_zero] using q_on 0 (by
      have h := hc.not_nil
      exact Walk.not_nil_iff_lt_length.mp h)
  refine ⟨q, fun d hd => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
  have hi' : i < c.length := by simpa [Walk.length_darts] using hi
  have h1 := q_on i hi'
  have h2 : q (c.getVert (i + 1)) = ((c.darts.take (i + 1)).map F).sum := by
    by_cases h : i + 1 < c.length
    · exact q_on (i + 1) h
    · have he : i + 1 = c.length := by omega
      simpa [he] using q_end
  have hf : c.darts[i].fst = c.getVert i := by rw [Walk.darts_getElem_eq_getVert]
  have hz : c.darts[i].snd = c.getVert (i + 1) := by rw [Walk.darts_getElem_eq_getVert]
  rw [hf, hz, h2, h1, prefix_add c.darts F i hi]
  omega

private theorem walkGradientSum {a b : V} (p : G.Walk a b) (q : V → ℤ) :
    (p.darts.map fun d => q d.snd - q d.fst).sum = q b - q a := by
  induction p with
  | nil => simp
  | cons h p ih =>
    simp only [Walk.darts_cons, List.map_cons, List.sum_cons, ih]
    omega

end

section
variable {V : Type} {G : SimpleGraph V} {v a b : V}
  {c : G.Walk v v} {p : G.Walk a b}

private theorem orientedCount [DecidableEq V] {C : Finset V} (hc : c.IsCycle) (hp : IsArc C p)
    (he : ∀ u ∈ C, ∀ w ∈ C, G.Adj u w → s(u, w) ∈ c.edges) :
    ∃ e : Bool, ∃ f : G.Dart → ℤ,
      (∀ d, f d = 0 ∨ f d = 1) ∧
      (open Classical in (∑ d ∈ c.darts.toFinset, f d) = ↑p.length) ∧
      (∀ d ∈ c.darts, arcEps p d.fst d.snd = if e then f d else -f d) := by
  classical
  obtain h | h := allDartsSameOrientation hc p hp.1 (arcDartMemOrReverse hp he)
  · refine ⟨true, dartCount p, dartCount_cases p, dartCount_sum hp.1 h, ?_⟩
    exact fun d hd => arcEps_forward hc h hd
  · have hrev : ∀ d ∈ p.reverse.darts, d ∈ c.darts := by
      intro d hd
      simpa using h d.symm (Walk.mem_darts_reverse.mp hd)
    refine ⟨false, dartCount p.reverse, dartCount_cases p.reverse, ?_, ?_⟩
    · simpa using dartCount_sum hp.1.reverse hrev
    · exact fun d hd => arcEps_backward hc h hd

open Classical in
private theorem sum_eps [DecidableEq V]
    (e : Bool) (f : G.Dart → ℤ)
    (hs : (∑ d ∈ c.darts.toFinset, f d) = ↑p.length)
    (hf : ∀ d ∈ c.darts, arcEps p d.fst d.snd = if e then f d else -f d) :
    (∑ d ∈ c.darts.toFinset, arcEps p d.fst d.snd) = if e then ↑p.length else -(p.length : ℤ) := by
  calc
    _ = ∑ d ∈ c.darts.toFinset, (if e then f d else -f d) :=
      Finset.sum_congr rfl (fun d hd => hf d (List.mem_toFinset.mp hd))
    _ = _ := by cases e <;> simp [Finset.sum_neg_distrib, hs]

private theorem arcBeta_antisymm {u w : V} (q : G.Walk u w)
    (hp : p.IsPath) (hq : q.IsPath) (eta : Bool) (d : G.Dart) :
    arcBeta eta p q d.symm.fst d.symm.snd = -arcBeta eta p q d.fst d.snd := by
  unfold arcBeta
  rw [arcEps_antisymm p hp.isTrail, arcEps_antisymm q hq.isTrail]
  cases eta <;> simp <;> omega

end

end ArcPotential
end MetricMSO

open SimpleGraph MetricMSO MetricMSO.ArcPotential
open scoped BigOperators

/-- Formalization of Chakraborty–Ordyniak–Siebertz, arXiv:2610.41974, Lemma 4.1. -/
theorem solution {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (C : Finset V)
    (hC : IsCycleSet G C) {s t u v : V} (P : G.Walk s t) (Q : G.Walk u v)
    (hP : IsArc C P) (hQ : IsArc C Q) :
    (P.length = Q.length ↔ ∃ (η : Bool) (q : V → ℤ), ∀ r ∈ C, ∀ z ∈ C, G.Adj r z →
      q z - q r = arcBeta η P Q r z) ∧
    (P.length = Q.length → ∃ (η : Bool) (q : V → ℤ), (∀ r ∈ C, ∀ z ∈ C, G.Adj r z →
      q z - q r = arcBeta η P Q r z) ∧ ∀ r ∈ C, ∀ z ∈ C, G.Adj r z → |q z - q r| ≤ 1) := by
  classical
  obtain ⟨base, c, hc, hsupport, hchord⟩ := hC
  obtain ⟨ep, fp, hfp, hsumP, hpSgn⟩ := orientedCount hc hP hchord
  obtain ⟨eq, fq, hfq, hsumQ, hqSgn⟩ := orientedCount hc hQ hchord
  have sumA := sum_eps ep fp hsumP hpSgn
  have sumB := sum_eps eq fq hsumQ hqSgn
  have allSum (eta : Bool) : (∑ d ∈ c.darts.toFinset, arcBeta eta P Q d.fst d.snd) =
      if eta then (if ep then (P.length : ℤ) else -(P.length : ℤ)) -
        (if eq then (Q.length : ℤ) else -(Q.length : ℤ))
      else (if ep then (P.length : ℤ) else -(P.length : ℤ)) +
        (if eq then (Q.length : ℤ) else -(Q.length : ℤ)) := by
    cases eta <;> simp [arcBeta, Finset.sum_sub_distrib, Finset.sum_add_distrib, sumA, sumB]
  have forward (hequal : P.length = Q.length) :
      ∃ (η : Bool) (q : V → ℤ), (∀ r ∈ C, ∀ z ∈ C, G.Adj r z →
        q z - q r = arcBeta η P Q r z) ∧ ∀ r ∈ C, ∀ z ∈ C, G.Adj r z → |q z - q r| ≤ 1 := by
    let eta : Bool := ep == eq
    have sumzero : (∑ d ∈ c.darts.toFinset, arcBeta eta P Q d.fst d.snd) = 0 := by
      rw [allSum]
      cases ep <;> cases eq <;> simp [eta, hequal]
    have unitBound (d : G.Dart) (hd : d ∈ c.darts) : |arcBeta eta P Q d.fst d.snd| ≤ 1 := by
      obtain p0 | p1 := hfp d <;> obtain q0 | q1 := hfq d <;>
        cases ep <;> cases eq <;>
        simp [eta, arcBeta, hpSgn d hd, hqSgn d hd, *]
    obtain ⟨q, hq⟩ := cycleGradient c hc (fun d => arcBeta eta P Q d.fst d.snd)
      (by rw [← List.sum_toFinset (fun d => arcBeta eta P Q d.fst d.snd) (cycleDarts_nodup c hc)]; exact sumzero)
    have extend (r : V) (hr : r ∈ C) (z : V) (hz : z ∈ C) (h : G.Adj r z) :
        q z - q r = arcBeta eta P Q r z ∧ |q z - q r| ≤ 1 := by
      let d : G.Dart := ⟨⟨r, z⟩, h⟩
      obtain hd | hd := mem_or_symm_mem_of_edge_mem d (hchord r hr z hz h)
      · exact ⟨hq d hd, (hq d hd).symm ▸ unitBound d hd⟩
      · have hgrad : q r - q z = -arcBeta eta P Q r z := by
          have hh := hq d.symm hd
          rw [arcBeta_antisymm Q hP.1 hQ.1 eta d] at hh
          exact hh
        have hb : |arcBeta eta P Q r z| ≤ 1 := by
          have hh := unitBound d.symm hd
          rw [arcBeta_antisymm Q hP.1 hQ.1 eta d, abs_neg] at hh
          exact hh
        have hpos : q z - q r = arcBeta eta P Q r z := by omega
        exact ⟨hpos, hpos.symm ▸ hb⟩
    exact ⟨eta, q, fun r hr z hz h => (extend r hr z hz h).1,
      fun r hr z hz h => (extend r hr z hz h).2⟩
  refine ⟨⟨?_, ?_⟩, forward⟩
  · intro hl
    obtain ⟨eta, q, hq, _⟩ := forward hl
    exact ⟨eta, q, hq⟩
  · rintro ⟨eta, q, hq⟩
    have hs : (∑ d ∈ c.darts.toFinset, arcBeta eta P Q d.fst d.snd) = 0 := by
      calc
        _ = ∑ d ∈ c.darts.toFinset, (q d.snd - q d.fst) := by
          apply Finset.sum_congr rfl
          intro d hd
          have hdc : d ∈ c.darts := List.mem_toFinset.mp hd
          have hf : d.fst ∈ C := hsupport ▸ List.mem_toFinset.mpr (c.dart_fst_mem_support_of_mem_darts hdc)
          have hss : d.snd ∈ C := hsupport ▸ List.mem_toFinset.mpr (c.dart_snd_mem_support_of_mem_darts hdc)
          exact (hq _ hf _ hss d.adj).symm
        _ = 0 := by
          rw [List.sum_toFinset _ (cycleDarts_nodup c hc), walkGradientSum]
          simp
    rw [allSum] at hs
    cases ep <;> cases eq <;> cases eta <;> simp only [Bool.false_eq_true, if_false, if_true] at hs <;> omega

