-- Prove2me | solution 1 for ARTreeCover.theorem_13
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:11:59.123932+00:00
-- url     : https://prove2.me/submissions/01bbebf5-dbd6-4218-8680-5d1d6fdacbac

import Mathlib
import Definitions.hex_fa.hex_64.Def_ARTreeCover_WGraph
import Definitions.hex_e0.hex_2c.Def_ARTreeCover_logL
import Definitions.hex_64.hex_16.Def_ARTreeCover_IsPairwiseCover

open scoped ENNReal
open ARTreeCover

section Routes
variable {V : Type} (G : WGraph V)

private def Route (U : Set V) (a b : V) (r : ℝ≥0∞) : Prop :=
  ∃ p : G.graph.Walk a b, (∀ x ∈ p.support, x ∈ U) ∧ G.walkWeight p ≤ r

private theorem route_min [Fintype V] {U : Set V} {a b : V} {r : ℝ≥0∞}
    (h : G.distIn U a b ≤ r) (hr : r ≠ ∞) : Route G U a b r := by
  classical
  let P := Finset.univ.filter fun p : G.graph.Path a b => ∀ x ∈ p.val.support, x ∈ U
  have mem : ∀ p : G.graph.Walk a b, (∀ x ∈ p.support, x ∈ U) → p.toPath ∈ P := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => hp x (p.support_toPath_subset_support hx)⟩
  have hn : P.Nonempty := by
    by_contra he
    have htop : ∞ ≤ G.distIn U a b := le_iInf fun p => le_iInf fun hp => (he ⟨_, mem p hp⟩).elim
    exact hr (top_unique (htop.trans h))
  obtain ⟨p, hp, hmin⟩ := P.exists_min_image (fun p => G.walkWeight p.val) hn
  refine ⟨p.val, (Finset.mem_filter.mp hp).2, le_trans ?_ h⟩
  refine le_iInf fun q => le_iInf fun hq => (hmin _ (mem q hq)).trans ?_
  exact (q.edges_bypass_sublist_edges.map (fun e => ENNReal.ofReal (G.w e))).sum_le_sum
    (fun _ _ => bot_le)

private theorem route_le {U : Set V} {a b : V} {r : ℝ≥0∞}
    (h : Route G U a b r) : G.distIn U a b ≤ r := by
  obtain ⟨p, hp, hw⟩ := h
  exact iInf_le_of_le p (iInf_le_of_le hp hw)

private theorem route_add {U : Set V} {a b c : V} {r s : ℝ≥0∞}
    (h : Route G U a b r) (h' : Route G U b c s) : Route G U a c (r + s) := by
  obtain ⟨p, hp, hw⟩ := h
  obtain ⟨q, hq, hw'⟩ := h'
  refine ⟨p.append q, fun x hx => (p.mem_support_append_iff q |>.mp hx).elim (hp x) (hq x), ?_⟩
  simpa only [WGraph.walkWeight, SimpleGraph.Walk.edges_append, List.map_append, List.sum_append]
    using add_le_add hw hw'

private theorem route_rev {U : Set V} {a b : V} {r : ℝ≥0∞}
    (h : Route G U a b r) : Route G U b a r := by
  obtain ⟨p, hp, hw⟩ := h
  refine ⟨p.reverse, ?_, ?_⟩
  · simpa using hp
  · simpa [WGraph.walkWeight] using hw

private theorem graph_self (x : V) : G.dist x x = 0 := by
  exact le_antisymm (iInf_le_of_le SimpleGraph.Walk.nil (by simp [WGraph.walkWeight])) (bot_le)

end Routes

private theorem complete_parts {V : Type} [DecidableEq V] [Fintype V] (P : Set (Finset V))
    (hne : ∀ B ∈ P, B.Nonempty)
    (huniq : ∀ A ∈ P, ∀ B ∈ P, ∀ x ∈ A, x ∈ B → A = B) :
    ∃ Q : Finpartition (Finset.univ : Finset V), (∀ B ∈ P, B ∈ Q.parts) ∧
      ∀ B ∈ Q.parts, B ∈ P ∨ ∃ x, B = {x} := by
  classical
  let Q := Finset.univ.filter fun B : Finset V => B ∈ P ∨ ∃ x, B = {x} ∧ ∀ A ∈ P, x ∉ A
  have mem : ∀ B, B ∈ Q ↔ B ∈ P ∨ ∃ x, B = {x} ∧ ∀ A ∈ P, x ∉ A := by simp [Q]
  have hn : ∅ ∉ Q := by
    intro h
    rcases (mem _).mp h with he | ⟨x, he, _⟩
    · exact (hne _ he).ne_empty rfl
    · simp at he
  have hex : ∀ x ∈ (Finset.univ : Finset V), ∃! B, B ∈ Q ∧ x ∈ B := by
    intro x _
    by_cases h : ∃ A ∈ P, x ∈ A
    · obtain ⟨A, ha, hx⟩ := h
      refine ⟨A, ⟨(mem _).mpr (Or.inl ha), hx⟩, ?_⟩
      rintro B ⟨hb, hx'⟩
      rcases (mem _).mp hb with hb' | ⟨y, rfl, hy⟩
      · exact huniq B hb' A ha _ hx' hx
      obtain rfl := Finset.mem_singleton.mp hx'
      exact (hy A ha hx).elim
    · push Not at h
      refine ⟨{x}, ⟨(mem _).mpr (Or.inr ⟨x, rfl, h⟩), by simp⟩, ?_⟩
      rintro B ⟨hb, hx⟩
      rcases (mem _).mp hb with hb' | ⟨y, rfl, _⟩
      · exact (h B hb' hx).elim
      rw [Finset.mem_singleton.mp hx]
  refine ⟨Finpartition.ofExistsUnique Q (fun _ _ => Finset.subset_univ _) hex hn,
    fun B hb => (mem B).mpr (Or.inl hb), ?_⟩
  intro B hb
  exact ((mem B).mp hb).imp_right fun ⟨x, he, _⟩ => ⟨x, he⟩

private theorem singleton_radius {V : Type} (G : WGraph V) (x : V) (r : ℝ) :
    RadiusLE G true {x} r := by
  refine ⟨x, by simp, ?_⟩
  intro y hy
  obtain rfl := Finset.mem_singleton.mp hy
  exact route_le G ⟨SimpleGraph.Walk.nil, by simp, by simp [WGraph.walkWeight]⟩

section Footprints
variable {V : Type} (G : WGraph V)

private theorem route_sub {A B : Set V} (h : A ⊆ B) {x y : V} {r s : ℝ≥0∞} (hle : r ≤ s)
    (hx : Route G A x y r) : Route G B x y s := by
  obtain ⟨p, hp, hw⟩ := hx
  exact ⟨p, fun z hz => h (hp z hz), hw.trans hle⟩

private theorem footprint [Fintype V] [DecidableEq V] (x y : V) {Δ : ℝ}
    (h : G.dist x y ≤ ENNReal.ofReal Δ) :
    ∃ A : Finset V, x ∈ A ∧ y ∈ A ∧ ∀ a ∈ A, ∀ b ∈ A,
      Route G (↑A) a b (ENNReal.ofReal Δ) := by
  have hall : G.distIn Set.univ x y ≤ ENNReal.ofReal Δ := by
    simpa [WGraph.distIn, WGraph.dist] using h
  obtain ⟨p, _, hw⟩ := route_min G hall ENNReal.ofReal_ne_top
  refine ⟨p.support.toFinset, List.mem_toFinset.mpr p.start_mem_support,
    List.mem_toFinset.mpr p.end_mem_support, ?_⟩
  intro a ha b hb
  have aux : ∀ {u v : V} (w : G.graph.Walk u v), w.support ⊆ p.support →
      G.walkWeight w ≤ G.walkWeight p → ∀ z ∈ w.support,
      Route G (↑p.support.toFinset) u z (ENNReal.ofReal Δ) := by
    intro u v w hs hp z hz
    refine ⟨w.takeUntil z hz, fun t ht => List.mem_toFinset.mpr (hs (w.support_takeUntil_subset_support hz ht)), ?_⟩
    have he := congrArg G.walkWeight (w.take_spec hz)
    simp only [WGraph.walkWeight, SimpleGraph.Walk.edges_append, List.map_append, List.sum_append] at he
    exact ((le_add_right le_rfl).trans_eq he).trans (hp.trans hw)
  have ha' := List.mem_toFinset.mp ha
  have hb' := List.mem_toFinset.mp hb
  have he := congrArg G.walkWeight (p.take_spec ha')
  simp only [WGraph.walkWeight, SimpleGraph.Walk.edges_append, List.map_append, List.sum_append] at he
  have hm : b ∈ ((p.takeUntil a ha').append (p.dropUntil a ha')).support := by
    rw [p.take_spec ha']
    exact hb'
  rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hm with hl | hr
  · apply aux (p.takeUntil a ha').reverse _ _ b (by simpa using hl)
    · intro t ht
      exact p.support_takeUntil_subset_support ha' (by simpa using ht)
    · simpa [WGraph.walkWeight] using (le_add_right le_rfl).trans_eq he
  · apply aux (p.dropUntil a ha') _ _ b hr
    · exact p.support_dropUntil_subset_support ha'
    · exact (le_add_left le_rfl).trans_eq he

end Footprints

section Weighted
variable {V ι : Type} [Fintype V] [DecidableEq V] [DecidableEq ι]

private noncomputable def incident (J : Finset ι) (A : ι → Finset V) (B : Finset V) : Finset ι := by
  classical
  exact J.filter fun i => ∃ x ∈ A i, x ∈ B

omit [Fintype V] [DecidableEq ι] in
private theorem mem_inc {J : Finset ι} {A : ι → Finset V} {B : Finset V} {i : ι} :
    i ∈ incident J A B ↔ i ∈ J ∧ ∃ x ∈ A i, x ∈ B := by
  classical
  simp [incident]

omit [Fintype V] [DecidableEq ι] in
private theorem incident_mono {J : Finset ι} {A : ι → Finset V} {B D : Finset V}
    (h : B ⊆ D) : incident J A B ⊆ incident J A D := by
  intro i hi
  obtain ⟨hj, x, hx, hb⟩ := mem_inc.mp hi
  exact mem_inc.mpr ⟨hj, x, hx, h hb⟩

omit [DecidableEq ι] in
private theorem seed (J : Finset ι) (A : ι → Finset V) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ha : ∀ i, (A i).Nonempty) (U : Finset V) (hU : U.Nonempty) (hj : ∀ i ∈ J, A i ⊆ U) :
    ∃ x ∈ U, ∑ i ∈ J, w i ≤ (Fintype.card V : ℝ) * ∑ i ∈ incident J A {x}, w i := by
  classical
  obtain ⟨x, hx, hm⟩ := U.exists_max_image (fun x => ∑ i ∈ incident J A {x}, w i) hU
  refine ⟨x, hx, ?_⟩
  calc
    ∑ i ∈ J, w i ≤ ∑ i ∈ J, ∑ y ∈ U, if y ∈ A i then w i else 0 := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨y, hy⟩ := ha i
      have h := Finset.single_le_sum (f := fun z => if z ∈ A i then w i else 0)
        (fun z _ => by split; exact hw i; exact le_rfl) (hj i hi hy)
      simpa only [if_pos hy] using h
    _ = ∑ y ∈ U, ∑ i ∈ incident J A {y}, w i := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      have h : incident J A {y} = J.filter fun i => y ∈ A i := by
        ext i; simp [mem_inc]
      rw [h, Finset.sum_filter]
    _ ≤ ∑ _y ∈ U, ∑ i ∈ incident J A {x}, w i := Finset.sum_le_sum hm
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _))
        (Finset.sum_nonneg fun _ _ => hw _)

private theorem one_cluster (G : WGraph V) (Δ : ℝ) (hΔ : 0 < Δ) (k : ℕ) (hk : 0 < k)
    (q : ℝ) (hq : 0 < q) (hqk : q ^ k = Fintype.card V)
    (J : Finset ι) (A : ι → Finset V) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ha : ∀ i, (A i).Nonempty)
    (hpath : ∀ i, ∀ a ∈ A i, ∀ b ∈ A i, Route G (↑(A i)) a b (ENNReal.ofReal Δ))
    (U : Finset V) (hU : U.Nonempty) (hj : ∀ i ∈ J, A i ⊆ U) :
    ∃ D ⊆ U, D.Nonempty ∧ RadiusLE G true D (k * Δ) ∧
      ∃ K ⊆ incident J A D, (∀ i ∈ K, A i ⊆ D) ∧
        ∑ i ∈ incident J A D, w i ≤ q * ∑ i ∈ K, w i := by
  classical
  obtain ⟨c, hc, hseed⟩ := seed J A w hw ha U hU hj
  let mass := fun B => ∑ i ∈ incident J A B, w i
  by_contra hn
  have aux : ∀ j : ℕ, j ≤ k → ∃ B ⊆ U, c ∈ B ∧
      (∀ a ∈ B, Route G (↑B) c a (ENNReal.ofReal (j * Δ))) ∧
      q ^ j * mass {c} ≤ mass B ∧ (0 < j → q ^ j * mass {c} < mass B) := by
    intro j hjk
    induction j with
    | zero =>
      refine ⟨{c}, Finset.singleton_subset_iff.mpr hc, by simp, ?_, by simp, by simp⟩
      intro a ha
      obtain rfl := Finset.mem_singleton.mp ha
      exact ⟨.nil, by simp, by simp [WGraph.walkWeight]⟩
    | succ j ih =>
      obtain ⟨B, hb, hcB, hr, hmass, _⟩ := ih (by omega)
      let K := incident J A B
      let D := B ∪ K.biUnion A
      have hBD : B ⊆ D := Finset.subset_union_left
      have hA : ∀ i ∈ K, A i ⊆ D := fun i hi _ hx =>
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, hx⟩)
      have hD : D ⊆ U := by
        intro z hz
        rcases Finset.mem_union.mp hz with h | h
        · exact hb h
        obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp h
        exact hj i (mem_inc.mp hi).1 hx
      have hd : ∀ z ∈ D, Route G (↑D) c z (ENNReal.ofReal ((j + 1 : ℕ) * Δ)) := by
        intro z hz
        rw [Nat.cast_succ, add_mul, one_mul, ENNReal.ofReal_add (by positivity) hΔ.le]
        rcases Finset.mem_union.mp hz with h | h
        · exact route_sub G (Finset.coe_subset.mpr hBD) (le_add_right le_rfl) (hr z h)
        obtain ⟨i, hi, hzi⟩ := Finset.mem_biUnion.mp h
        obtain ⟨_, y, hyi, hy⟩ := mem_inc.mp hi
        exact route_add G (route_sub G (Finset.coe_subset.mpr hBD) le_rfl (hr y hy))
          (route_sub G (Finset.coe_subset.mpr (hA i hi)) le_rfl (hpath i y hyi z hzi))
      have hlt : q * mass B < mass D := by
        by_contra! hsmall
        have hrad : RadiusLE G true D (k * Δ) := by
          refine ⟨c, hBD hcB, fun z hz => (route_le G (hd z hz)).trans ?_⟩
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk) hΔ.le)
        exact hn ⟨D, hD, ⟨c, hBD hcB⟩, hrad, K, incident_mono hBD, hA, hsmall⟩
      have hnext : q ^ (j + 1) * mass {c} < mass D := by
        rw [pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left hmass hq.le).trans_lt hlt
      exact ⟨D, hD, hBD hcB, hd, hnext.le, fun _ => hnext⟩
  obtain ⟨B, _, _, _, _, hlt⟩ := aux k le_rfl
  rw [← hqk] at hseed
  have hle : mass B ≤ ∑ i ∈ J, w i :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun _ hi => (mem_inc.mp hi).1) (fun _ _ _ => hw _)
  exact (hlt hk).not_ge (hle.trans hseed)

private theorem many_clusters (G : WGraph V) (Δ : ℝ) (hΔ : 0 < Δ) (k : ℕ) (hk : 0 < k)
    (q : ℝ) (hq : 0 < q) (hqk : q ^ k = Fintype.card V)
    (A : ι → Finset V) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ha : ∀ i, (A i).Nonempty)
    (hpath : ∀ i, ∀ a ∈ A i, ∀ b ∈ A i, Route G (↑(A i)) a b (ENNReal.ofReal Δ))
    (U : Finset V) (J : Finset ι) (hj : ∀ i ∈ J, A i ⊆ U) :
    ∃ (P : Set (Finset V)) (K : Finset ι), K ⊆ J ∧ (∑ i ∈ J, w i) ≤ q * ∑ i ∈ K, w i ∧
      (∀ i ∈ K, ∃ B ∈ P, A i ⊆ B) ∧
      (∀ B ∈ P, B ⊆ U ∧ RadiusLE G true B (k * Δ)) ∧
      (∀ B ∈ P, ∀ C ∈ P, ∀ x ∈ B, x ∈ C → B = C) := by
  classical
  induction U using Finset.strongInductionOn generalizing J with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hU
    · have he : J = ∅ := Finset.eq_empty_of_forall_notMem fun i hi =>
        (ha i).ne_empty (Finset.subset_empty.mp (hj i hi))
      exact ⟨∅, ∅, by simp [he]⟩
    obtain ⟨D, hd, hn, hr, K, hkD, haD, hwD⟩ := one_cluster G Δ hΔ k hk q hq hqk J A w hw ha hpath U hU hj
    let L := incident J A D
    have hL : L ⊆ J := fun _ hi => (mem_inc.mp hi).1
    have hnext : ∀ i ∈ J \ L, A i ⊆ U \ D := by
      intro i hi x hx
      obtain ⟨hi, hn⟩ := Finset.mem_sdiff.mp hi
      exact Finset.mem_sdiff.mpr ⟨hj i hi hx, fun h => hn (mem_inc.mpr ⟨hi, x, hx, h⟩)⟩
    obtain ⟨P, T, ht, hmass, hcov, hgood, hsep⟩ := ih (U \ D) (Finset.sdiff_ssubset hd hn) _ hnext
    have dis : Disjoint K T := Finset.disjoint_left.mpr fun _ hi hi' =>
      (Finset.mem_sdiff.mp (ht hi')).2 (hkD hi)
    refine ⟨insert D P, K ∪ T, Finset.union_subset (hkD.trans hL) (ht.trans Finset.sdiff_subset), ?_, ?_, ?_, ?_⟩
    · rw [Finset.sum_union dis, mul_add, ← Finset.sum_sdiff (f := w) hL, add_comm]
      exact add_le_add hwD hmass
    · intro i hi
      rcases Finset.mem_union.mp hi with hi | hi
      · exact ⟨D, Set.mem_insert _ _, haD i hi⟩
      obtain ⟨B, hb, hh⟩ := hcov i hi
      exact ⟨B, Set.mem_insert_of_mem _ hb, hh⟩
    · intro B hb
      rcases Set.mem_insert_iff.mp hb with he | hm
      · exact he.symm ▸ And.intro hd hr
      exact ⟨(hgood _ hm).1.trans Finset.sdiff_subset, (hgood _ hm).2⟩
    · intro B hb C hc x hx hy
      rcases Set.mem_insert_iff.mp hb with hb' | hb' <;>
        rcases Set.mem_insert_iff.mp hc with hc' | hc'
      · exact hb'.trans hc'.symm
      · exact ((Finset.mem_sdiff.mp ((hgood _ hc').1 hy)).2 (hb' ▸ hx)).elim
      · exact ((Finset.mem_sdiff.mp ((hgood _ hb').1 hx)).2 (hc' ▸ hy)).elim
      · exact hsep _ hb' _ hc' _ hx hy

end Weighted

section Sampling
variable {ι Ω : Type} [Fintype ι] (E : ι → Set Ω)

private noncomputable def credit (i : ι) (x : Ω) : ℝ := by
  classical
  exact if x ∈ E i then 1 else 0

private theorem empirical (valid : Ω → Prop) (p : ℝ)
    (step : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → ∃ x, valid x ∧
      (∑ i, w i) * p ≤ ∑ i, w i * credit E i x)
    (t : ℕ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ f : Fin t → Ω, (∀ j, valid (f j)) ∧ ∀ i,
      w i * Real.exp (-(∑ j, credit E i (f j))) ≤
        (∑ i, w i) * Real.exp (-(p / 2) * t) := by
  classical
  induction t generalizing w with
  | zero =>
    refine ⟨Fin.elim0, fun j => j.elim0, ?_⟩
    intro i
    simpa using (Finset.single_le_sum (f := w) (fun i _ => hw i) (Finset.mem_univ i))
  | succ t ih =>
    obtain ⟨x, hx, hgain⟩ := step w hw
    let w' := fun i => w i * Real.exp (-credit E i x)
    have hw' : ∀ i, 0 ≤ w' i := fun i => mul_nonneg (hw i) (Real.exp_pos _).le
    have hsum : (∑ i, w' i) ≤ (∑ i, w i) * Real.exp (-(p / 2)) := by
      have hhalf : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.exp_one_gt_d9])
      calc
        (∑ i, w' i) ≤ ∑ i, (w i - w i * credit E i x / 2) := by
          apply Finset.sum_le_sum
          intro i _
          by_cases hi : x ∈ E i
          · simp only [w', credit, if_pos hi, mul_one]
            linarith only [mul_le_mul_of_nonneg_left hhalf (hw i)]
          · simp [w', credit, hi]
        _ ≤ (∑ i, w i) * (-(p / 2) + 1) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_div]
          linarith only [hgain]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Finset.sum_nonneg fun i _ => hw i)
    obtain ⟨f, hf, hd⟩ := ih w' hw'
    refine ⟨Fin.cons x f, ?_, ?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => simpa using hx
      | succ j => simpa using hf j
    intro i
    rw [Fin.sum_univ_succ, neg_add, Real.exp_add, ← mul_assoc, Nat.cast_succ, mul_add, mul_one,
      add_comm (-(p / 2) * _), Real.exp_add, ← mul_assoc]
    simp only [Fin.cons_zero, Fin.cons_succ]
    exact (hd i).trans (mul_le_mul_of_nonneg_right hsum (Real.exp_pos _).le)

end Sampling

private theorem exp_bound {n s : ℕ} {p : ℝ} (hp : 0 < p) (hs : 3 * logL n / p ≤ s) :
    (n : ℝ) ^ 2 * Real.exp (-p * s) < 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · norm_num
  have hn : 0 < (n : ℝ) := by positivity
  have hl : 1 ≤ logL n := le_max_left _ _
  have hlog : Real.log n ≤ logL n := by
    have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hb : Real.log n / Real.log 2 ≤ logL n := le_max_right _ _
    have hm : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    exact ((div_le_iff₀ h₂).mp hb).trans (mul_le_of_le_one_right (by linarith) hm)
  rw [← Real.exp_log (pow_pos hn 2), ← Real.exp_add, Real.exp_lt_one_iff, Real.log_pow]
  push_cast
  linarith [(div_le_iff₀ hp).mp hs]

theorem solution :
    ∃ C : ℝ, 0 < C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : WGraph V) (Δ : ℝ) (k : ℕ), 0 < Δ → 0 < k →
        ∃ s : ℕ, (s : ℝ) ≤ C * (Fintype.card V : ℝ) ^ ((1 : ℝ) / k) * logL (Fintype.card V) ∧
          ∃ Pi : Fin s → Finpartition (Finset.univ : Finset V),
            IsPairwiseCover G true Δ k Pi := by
  classical
  refine ⟨7, by norm_num, ?_⟩
  intro V _ _ G Δ k hΔ hk
  cases isEmpty_or_nonempty V with
  | inl he =>
    refine ⟨0, ?_, Fin.elim0, fun i => i.elim0, fun u => isEmptyElim u⟩
    rw [Nat.cast_zero]
    have hl : 1 ≤ logL (Fintype.card V) := le_max_left _ _
    exact mul_nonneg (by positivity) (by linarith)
  | inr hn =>
    let n := (Fintype.card V : ℝ)
    have hn' : 0 < n := by unfold n; positivity
    let q := n ^ ((1 : ℝ) / k)
    have hq : 0 < q := Real.rpow_pos_of_pos hn' _
    have hqk : q ^ k = Fintype.card V := by
      unfold q
      rw [one_div, Real.rpow_inv_natCast_pow hn'.le hk.ne']
    let ι := {e : V × V // G.dist e.1 e.2 ≤ ENNReal.ofReal Δ}
    let _ : Nonempty ι := by
      obtain ⟨x⟩ := hn
      exact ⟨⟨(x, x), by simp [graph_self]⟩⟩
    let Ω := Finpartition (Finset.univ : Finset V)
    let E : ι → Set Ω := fun i => {P | ∃ C ∈ P.parts, i.val.1 ∈ C ∧ i.val.2 ∈ C}
    let valid : Ω → Prop := fun P => ∀ C ∈ P.parts, RadiusLE G true C (k * Δ)
    have hstep : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → ∃ P, valid P ∧
        (∑ i, w i) * q⁻¹ ≤ ∑ i, w i * credit E i P := by
      intro w hw
      choose A hx hy hroute using fun i : ι => footprint G i.val.1 i.val.2 i.property
      obtain ⟨P, K, -, hmass, hcov, hgood, hsep⟩ := many_clusters G Δ hΔ k hk q hq hqk A w hw
        (fun i => ⟨_, hx i⟩) hroute Finset.univ Finset.univ (fun _ _ => Finset.subset_univ _)
      obtain ⟨Q, hQ, hparts⟩ := complete_parts P (by
        intro B hb
        obtain ⟨c, hc, _⟩ := (hgood B hb).2
        exact ⟨c, hc⟩) hsep
      refine ⟨Q, ?_, ?_⟩
      · intro C hc
        rcases hparts C hc with hh | ⟨x, rfl⟩
        · exact (hgood C hh).2
        · exact singleton_radius G x _
      · rw [← div_eq_mul_inv]
        refine le_trans ((div_le_iff₀ hq).mpr (by rw [mul_comm]; exact hmass)) ?_
        calc
          ∑ i ∈ K, w i = ∑ i ∈ K, w i * credit E i Q := by
            apply Finset.sum_congr rfl
            intro i hi
            obtain ⟨B, hb, hs⟩ := hcov i hi
            have hm : Q ∈ E i := ⟨B, hQ _ hb, hs (hx i), hs (hy i)⟩
            simp [credit, hm]
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
            intro i _ _
            exact mul_nonneg (hw i) (by unfold credit; split <;> norm_num))
    let s := ⌈6 * q * logL n⌉₊
    have hlog : 1 ≤ logL n := le_max_left _ _
    have hq1 : 1 ≤ q := Real.one_le_rpow (by unfold n; exact_mod_cast Fintype.card_pos (α := V)) (by positivity)
    have hqty : 1 ≤ q * logL n := one_le_mul_of_one_le_of_one_le hq1 hlog
    have hs : (s : ℝ) ≤ 7 * q * logL n := by
      refine (Nat.ceil_lt_add_one (show 0 ≤ 6 * q * logL n by linarith)).le.trans ?_
      linarith
    have ht : 3 * logL n / (q⁻¹ / 2) ≤ s := by
      refine le_trans ?_ (Nat.le_ceil (6 * q * logL n))
      apply le_of_eq
      field_simp <;> ring
    obtain ⟨f, hf, hhit⟩ := empirical E valid q⁻¹ hstep s (fun _ => 1) (fun _ => zero_le_one)
    refine ⟨s, hs, f, hf, ?_⟩
    intro u v huv
    let i : ι := ⟨(u,v), huv⟩
    suffices h : ∃ j, f j ∈ E i by exact h
    by_contra! h
    have he := hhit i
    simp [credit, h, ← neg_mul] at he
    have hc : (Fintype.card ι : ℝ) ≤ n ^ 2 := by
      have h := Fintype.card_le_of_injective (fun a : ι => a.val) Subtype.val_injective
      rw [Fintype.card_prod] at h
      unfold n
      rw [sq]
      exact_mod_cast h
    exact (exp_bound (n := Fintype.card V) (by positivity : 0 < q⁻¹ / 2) ht).not_ge
      (he.trans (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le))
