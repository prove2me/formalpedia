-- Prove2me | solution 1 for InflMaxAdapt.eq_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:18:25.63218+00:00
-- url     : https://prove2.me/submissions/1b1c1a94-1f5d-445d-bb5c-7570f64e8875

import Mathlib
import Definitions.hex_7a.hex_e8.Def_InflMaxAdapt_Policy_IsMeasurable
import Definitions.hex_78.hex_36.Def_InflMaxAdapt_activProb
import Definitions.hex_f6.hex_88.Def_InflMaxAdapt_seedProb
import Definitions.hex_9f.hex_a8.Def_InflMaxAdapt_excess
import Definitions.hex_15.hex_4e.Def_InflMaxAdapt_hitProb
import Definitions.hex_da.hex_1b.Def_InflMaxAdapt_FinBern

open MeasureTheory

namespace IMAEq1

open InflMaxAdapt

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] [DecidableEq V]

theorem edgeWeight_nonneg (q : Sym2 V → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (E : Finset (Sym2 V)) :
    0 ≤ edgeWeight q E := by
  unfold edgeWeight
  exact mul_nonneg (Finset.prod_nonneg fun e _ => (hq e).1)
    (Finset.prod_nonneg fun e _ => by linarith [(hq e).2])

theorem sum_edgeWeight (q : Sym2 V → ℝ) : ∑ E : Finset (Sym2 V), edgeWeight q E = 1 := by
  have h := Finset.prod_add q (fun e => 1 - q e) (Finset.univ : Finset (Sym2 V))
  simp only [add_sub_cancel, Finset.prod_const_one, Finset.powerset_univ] at h
  unfold edgeWeight
  exact h.symm

theorem edgeProb_nonneg (q : Sym2 V → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    (ev : Finset (Sym2 V) → Prop) : 0 ≤ edgeProb q ev := by
  unfold edgeProb
  exact Finset.sum_nonneg fun E _ => by split_ifs <;> simp [edgeWeight_nonneg q hq]

theorem edgeProb_le_one (q : Sym2 V → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    (ev : Finset (Sym2 V) → Prop) : edgeProb q ev ≤ 1 := by
  classical
  unfold edgeProb
  calc (∑ E : Finset (Sym2 V), if ev E then edgeWeight q E else 0)
      ≤ ∑ E : Finset (Sym2 V), edgeWeight q E := by
        refine Finset.sum_le_sum fun E _ => ?_
        split_ifs <;> simp [edgeWeight_nonneg q hq]
    _ = 1 := sum_edgeWeight q

/-! ### Measurability of policy runs -/

theorem run_measurableSet {k : ℕ} {Ω : Type} [MeasurableSpace Ω] (π : Policy V k Ω)
    (hπ : π.IsMeasurable) (C : V → Finset V) :
    ∀ (n : ℕ) (i : Fin k), i.val = n → ∀ v, MeasurableSet {ω | π.run ω C i = v} := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i hi v
    have hset : {ω | π.run ω C i = v} =
        ⋃ h : (Fin i.val → Finset V), ({ω | π.rule i ω h = v} ∩
          ⋂ j : Fin i.val, ⋃ w ∈ (Finset.univ.filter fun w => C w = h j),
            {ω | π.run ω C ⟨j.val, lt_trans j.isLt i.isLt⟩ = w}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
        Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
      constructor
      · intro h
        refine ⟨fun j => C (π.run ω C ⟨j.val, lt_trans j.isLt i.isLt⟩), ?_, ?_⟩
        · rw [Policy.run_eq] at h; exact h
        · intro j; exact ⟨_, rfl, rfl⟩
      · rintro ⟨h, h1, h2⟩
        rw [Policy.run_eq]
        have : (fun j : Fin i.val => C (π.run ω C ⟨j.val, lt_trans j.isLt i.isLt⟩)) = h := by
          funext j
          obtain ⟨w, hw1, hw2⟩ := h2 j
          rw [hw2]; exact hw1
        rw [this]; exact h1
    rw [hset]
    refine MeasurableSet.iUnion fun h => (hπ i h v).inter ?_
    refine MeasurableSet.iInter fun j => ?_
    refine Finset.measurableSet_biUnion _ fun w _ => ?_
    exact ih j.val (by omega) _ rfl w

theorem seeds_measurable {k : ℕ} {Ω : Type} [MeasurableSpace Ω] (π : Policy V k Ω)
    (hπ : π.IsMeasurable) (C : V → Finset V) (g : Finset V → ℝ) :
    Measurable (fun ω => g (π.seeds ω C)) := by
  let _ : MeasurableSpace (Finset V) := ⊤
  have hm : Measurable (fun ω => π.seeds ω C) := by
    apply measurable_to_countable'
    intro s
    have : (fun ω => π.seeds ω C) ⁻¹' {s} =
        ⋃ f ∈ (Finset.univ.filter fun f : Fin k → V => Finset.univ.image f = s),
          ⋂ i : Fin k, {ω | π.run ω C i = f i} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_iInter,
        Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
      constructor
      · intro h; exact ⟨π.run ω C, h, fun i => rfl⟩
      · rintro ⟨f, hf, h⟩
        have : π.run ω C = f := funext h
        unfold Policy.seeds; rw [this]; exact hf
    rw [this]
    refine Finset.measurableSet_biUnion _ fun f _ => MeasurableSet.iInter fun i => ?_
    exact run_measurableSet π hπ C i.val i rfl (f i)
  exact (measurable_from_top (f := g)).comp hm

theorem integrable_edgeProb_seeds {k : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (q : Sym2 V → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (π : Policy V k Ω)
    (hπ : π.IsMeasurable) (P : Finset (Sym2 V) → Finset V → Prop) :
    Integrable (fun ω => edgeProb q (fun E => P E (π.seeds ω (fun w => edgeCascade E {w})))) μ := by
  classical
  have hmeas : Measurable
      (fun ω => edgeProb q (fun E => P E (π.seeds ω (fun w => edgeCascade E {w})))) := by
    unfold edgeProb
    refine Finset.measurable_sum _ fun E _ => ?_
    exact seeds_measurable π hπ (fun w => edgeCascade E {w})
      (fun s => if P E s then edgeWeight q E else 0)
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [edgeProb_nonneg q hq (fun E => P E (π.seeds ω (fun w => edgeCascade E {w})))]
  · exact edgeProb_le_one q hq _

/-! ### Glue identities in the edge representation -/

theorem edgeProb_eq_sum (q : Sym2 V → ℝ) (ev : Finset (Sym2 V) → Prop) [DecidablePred ev] :
    edgeProb q ev = ∑ E, if ev E then edgeWeight q E else 0 := by
  unfold edgeProb
  congr
  funext E
  congr


theorem runs_measurable {k : ℕ} {Ω : Type} [MeasurableSpace Ω] (π : Policy V k Ω)
    (hπ : π.IsMeasurable) (C : V → Finset V) (H : (Fin k → V) → ℝ) :
    Measurable (fun ω => H (π.run ω C)) := by
  let _ : MeasurableSpace (Fin k → V) := ⊤
  have hm : Measurable (fun ω => π.run ω C) := by
    apply measurable_to_countable'
    intro f
    have : (fun ω => π.run ω C) ⁻¹' {f} = ⋂ i : Fin k, {ω | π.run ω C i = f i} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun h i => by rw [h], fun h => funext h⟩
    rw [this]
    exact MeasurableSet.iInter fun i => run_measurableSet π hπ C i.val i rfl (f i)
  exact (measurable_from_top (f := H)).comp hm

theorem integrable_edgeProb_runs {k : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (q : Sym2 V → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (π : Policy V k Ω)
    (hπ : π.IsMeasurable) (P : Finset (Sym2 V) → (Fin k → V) → Prop) :
    Integrable (fun ω => edgeProb q (fun E => P E (π.run ω (fun w => edgeCascade E {w})))) μ := by
  classical
  have hmeas : Measurable
      (fun ω => edgeProb q (fun E => P E (π.run ω (fun w => edgeCascade E {w})))) := by
    unfold edgeProb
    refine Finset.measurable_sum _ fun E _ => ?_
    exact runs_measurable π hπ (fun w => edgeCascade E {w})
      (fun R => if P E R then edgeWeight q E else 0)
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [edgeProb_nonneg q hq (fun E => P E (π.run ω (fun w => edgeCascade E {w})))]
  · exact edgeProb_le_one q hq _

/-- Exactly one vertex is "the first seed connected to `u`" when `u` is hit. -/
theorem sum_first_hit {k : ℕ} (R : Fin k → V) (c : V → Prop) (w : ℝ) :
    (∑ v, @ite _ (∃ i, R i = v ∧ c v ∧ ∀ j < i, ¬ c (R j)) (Classical.propDecidable _) w 0) =
      @ite _ (∃ s ∈ Finset.univ.image R, c s) (Classical.propDecidable _) w 0 := by
  classical
  by_cases h : ∃ s ∈ Finset.univ.image R, c s
  · have hne : (Finset.univ.filter fun i => c (R i)).Nonempty := by
      obtain ⟨s, hs, hc⟩ := h
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
      exact ⟨i, by simp [hc]⟩
    set i0 := (Finset.univ.filter fun i => c (R i)).min' hne with hi0
    have hc0 : c (R i0) := by
      have := Finset.min'_mem _ hne
      rw [← hi0] at this
      simpa using this
    have hmin : ∀ j, c (R j) → i0 ≤ j := fun j hj =>
      Finset.min'_le _ _ (by simp [hj])
    have key : ∀ v, (∃ i, R i = v ∧ c v ∧ ∀ j < i, ¬ c (R j)) ↔ v = R i0 := by
      intro v
      constructor
      · rintro ⟨i, rfl, hc, hj⟩
        rcases (hmin i hc).lt_or_eq with h2 | h2
        · exact absurd hc0 (hj _ h2)
        · rw [h2]
      · rintro rfl
        exact ⟨i0, rfl, hc0, fun j hj hcj => absurd (hmin j hcj) (not_le.2 hj)⟩
    rw [if_pos h, Finset.sum_eq_single (R i0)]
    · rw [if_pos ((key _).2 rfl)]
    · intro b _ hb; rw [if_neg (fun hh => hb ((key b).1 hh))]
    · intro hh; exact absurd (Finset.mem_univ _) hh
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun v _ => if_neg ?_
    rintro ⟨i, rfl, hc, -⟩
    exact h ⟨R i, Finset.mem_image_of_mem _ (Finset.mem_univ _), hc⟩

/-- The first occurrences of a value in a sequence. -/
theorem sum_first_occ {k : ℕ} (R : Fin k → V) (v : V) :
    (∑ i, @ite _ (R i = v ∧ ∀ j < i, R j ≠ v) (Classical.propDecidable _) (1 : ℝ) 0) =
      @ite _ (v ∈ Finset.univ.image R) (Classical.propDecidable _) 1 0 := by
  classical
  by_cases h : v ∈ Finset.univ.image R
  · have hne : (Finset.univ.filter fun i => R i = v).Nonempty := by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
      exact ⟨i, by simp [hi]⟩
    set i0 := (Finset.univ.filter fun i => R i = v).min' hne with hi0
    have hc0 : R i0 = v := by
      have := Finset.min'_mem _ hne
      rw [← hi0] at this
      simpa using this
    have hmin : ∀ j, R j = v → i0 ≤ j := fun j hj =>
      Finset.min'_le _ _ (by simp [hj])
    rw [if_pos h, Finset.sum_eq_single i0]
    · rw [if_pos ⟨hc0, fun j hj hcj => absurd (hmin j hcj) (not_le.2 hj)⟩]
    · intro b _ hb
      rw [if_neg]
      rintro ⟨h1, h2⟩
      rcases (hmin b h1).lt_or_eq with h3 | h3
      · exact h2 _ h3 hc0
      · exact hb h3.symm
    · intro hh; exact absurd (Finset.mem_univ _) hh
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun i _ => if_neg ?_
    rintro ⟨h1, -⟩
    exact h (Finset.mem_image.2 ⟨i, Finset.mem_univ _, h1⟩)

/-! ### Graph facts -/

theorem conn_symm {E : Finset (Sym2 V)} {x y : V} (h : Conn E x y) : Conn E y x :=
  SimpleGraph.Reachable.symm h

theorem conn_trans {E : Finset (Sym2 V)} {x y z : V} (h : Conn E x y) (h' : Conn E y z) :
    Conn E x z :=
  SimpleGraph.Reachable.trans h h'

theorem conn_mono {E E' : Finset (Sym2 V)} (hEE : E ⊆ E') {x y : V} (h : Conn E x y) :
    Conn E' x y :=
  SimpleGraph.Reachable.mono (SimpleGraph.fromEdgeSet_mono (Finset.coe_subset.2 hEE)) h

theorem mem_edgeCascade_singleton (E : Finset (Sym2 V)) (x y : V) :
    y ∈ edgeCascade E {x} ↔ Conn E y x := by
  unfold edgeCascade ConnSet
  simp

theorem reach_transfer {G G' : SimpleGraph V} (P : V → Prop) {x y : V} (hx : P x)
    (hstep : ∀ a b, P a → G.Adj a b → G'.Adj a b ∧ P b) (h : G.Reachable x y) :
    G'.Reachable x y ∧ P y := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact ⟨SimpleGraph.Reachable.refl _, hx⟩
  | tail _ hab ih =>
    obtain ⟨h1, h2⟩ := ih
    obtain ⟨h3, h4⟩ := hstep _ _ h2 hab
    exact ⟨h1.trans h3.reachable, h4⟩

theorem conn_iff_of_agree {E E' : Finset (Sym2 V)} (W : Finset V) {x : V}
    (hK : ∀ y, Conn E x y → y ∈ W)
    (hag : ∀ e : Sym2 V, (∃ y ∈ e, y ∈ W) → (e ∈ E ↔ e ∈ E')) (y : V) :
    Conn E' x y ↔ Conn E x y := by
  constructor
  · intro h
    refine (reach_transfer (G := SimpleGraph.fromEdgeSet (E' : Set (Sym2 V)))
      (G' := SimpleGraph.fromEdgeSet (E : Set (Sym2 V))) (fun z => Conn E x z)
      (SimpleGraph.Reachable.refl x) ?_ h).2
    intro a b ha hab
    rw [SimpleGraph.fromEdgeSet_adj] at hab
    have hmem : s(a, b) ∈ E := (hag _ ⟨a, Sym2.mem_mk_left a b, hK a ha⟩).2 (by exact_mod_cast hab.1)
    have hadj : (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).Adj a b := by
      rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨by exact_mod_cast hmem, hab.2⟩
    exact ⟨hadj, conn_trans ha hadj.reachable⟩
  · intro h
    refine (reach_transfer (G := SimpleGraph.fromEdgeSet (E : Set (Sym2 V)))
      (G' := SimpleGraph.fromEdgeSet (E' : Set (Sym2 V))) (fun z => Conn E x z)
      (SimpleGraph.Reachable.refl x) ?_ h).1
    intro a b ha hab
    rw [SimpleGraph.fromEdgeSet_adj] at hab
    have hmem : s(a, b) ∈ E' := (hag _ ⟨a, Sym2.mem_mk_left a b, hK a ha⟩).1 (by exact_mod_cast hab.1)
    have hadj : (SimpleGraph.fromEdgeSet (E' : Set (Sym2 V))).Adj a b := by
      rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨by exact_mod_cast hmem, hab.2⟩
    have hadj' : (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).Adj a b := by
      rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨by exact_mod_cast hab.1, hab.2⟩
    exact ⟨hadj, conn_trans ha hadj'.reachable⟩

/-! ### Runs agree when the observed cascades agree -/

theorem run_agree {k : ℕ} {Ω : Type} (π : Policy V k Ω) (ω : Ω) (C C' : V → Finset V)
    (i : Fin k) (h : ∀ j < i, C' (π.run ω C j) = C (π.run ω C j)) :
    ∀ j ≤ i, π.run ω C' j = π.run ω C j := by
  suffices H : ∀ n, ∀ j : Fin k, j.val = n → j ≤ i → π.run ω C' j = π.run ω C j from
    fun j hj => H j.val j rfl hj
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j hj hji
    rw [Policy.run_eq, Policy.run_eq π ω C]
    congr 1
    funext l
    have hlj : (⟨l.val, lt_trans l.isLt j.isLt⟩ : Fin k) < j := by
      rw [Fin.lt_def]; exact l.isLt
    have hli : (⟨l.val, lt_trans l.isLt j.isLt⟩ : Fin k) < i := lt_of_lt_of_le hlj hji
    rw [ih l.val (by rw [← hj]; exact l.isLt) _ rfl hli.le, h _ hli]

/-! ### The exploration stopping set -/

section Stop

variable {k : ℕ} {Ω : Type} (π : Policy V k Ω) (ω : Ω)

/-- The seed sequence for the live edge set `E`. -/
noncomputable def R (E : Finset (Sym2 V)) : Fin k → V := π.run ω (fun w => edgeCascade E {w})

open Classical in
/-- The set `W_i` activated by the seeds before step `i`. -/
noncomputable def Wset (i : Fin k) (E : Finset (Sym2 V)) : Finset V :=
  Finset.univ.filter fun y => ∃ j : Fin k, j < i ∧ Conn E y (R π ω E j)

open Classical in
/-- The edges meeting `W_i`: everything the policy has observed before step `i`. -/
noncomputable def Tset (i : Fin k) (E : Finset (Sym2 V)) : Finset (Sym2 V) :=
  Finset.univ.filter fun e => ∃ y ∈ e, y ∈ Wset π ω i E

theorem mem_Wset (i : Fin k) (E : Finset (Sym2 V)) (y : V) :
    y ∈ Wset π ω i E ↔ ∃ j : Fin k, j < i ∧ Conn E y (R π ω E j) := by
  unfold Wset; simp

theorem mem_Tset (i : Fin k) (E : Finset (Sym2 V)) (e : Sym2 V) :
    e ∈ Tset π ω i E ↔ ∃ y ∈ e, y ∈ Wset π ω i E := by
  unfold Tset; simp

theorem Wset_closed (i : Fin k) (E : Finset (Sym2 V)) {y z : V} (hy : y ∈ Wset π ω i E)
    (hyz : Conn E y z) : z ∈ Wset π ω i E := by
  rw [mem_Wset] at hy ⊢
  obtain ⟨j, hj, h⟩ := hy
  exact ⟨j, hj, conn_trans (conn_symm hyz) h⟩

theorem stop_agree (i : Fin k) (E E' : Finset (Sym2 V))
    (hEE : E ∩ Tset π ω i E = E' ∩ Tset π ω i E) :
    (∀ j ≤ i, R π ω E' j = R π ω E j) ∧ (∀ y, y ∈ Wset π ω i E' ↔ y ∈ Wset π ω i E) := by
  have hag : ∀ e : Sym2 V, (∃ y ∈ e, y ∈ Wset π ω i E) → (e ∈ E ↔ e ∈ E') := by
    intro e he
    have heT : e ∈ Tset π ω i E := (mem_Tset π ω i E e).2 he
    constructor
    · intro h
      have : e ∈ E ∩ Tset π ω i E := Finset.mem_inter.2 ⟨h, heT⟩
      rw [hEE] at this; exact (Finset.mem_inter.1 this).1
    · intro h
      have : e ∈ E' ∩ Tset π ω i E := Finset.mem_inter.2 ⟨h, heT⟩
      rw [← hEE] at this; exact (Finset.mem_inter.1 this).1
  have hconn : ∀ j < i, ∀ y, Conn E' (R π ω E j) y ↔ Conn E (R π ω E j) y := by
    intro j hj
    apply conn_iff_of_agree (Wset π ω i E) _ hag
    intro y hy
    rw [mem_Wset]
    exact ⟨j, hj, conn_symm hy⟩
  have hcas : ∀ j < i, edgeCascade E' {R π ω E j} = edgeCascade E {R π ω E j} := by
    intro j hj; ext y
    rw [mem_edgeCascade_singleton, mem_edgeCascade_singleton]
    constructor
    · intro h; exact conn_symm ((hconn j hj y).1 (conn_symm h))
    · intro h; exact conn_symm ((hconn j hj y).2 (conn_symm h))
  have hrun : ∀ j ≤ i, R π ω E' j = R π ω E j :=
    run_agree π ω (fun w => edgeCascade E {w}) (fun w => edgeCascade E' {w}) i hcas
  refine ⟨hrun, fun y => ?_⟩
  rw [mem_Wset, mem_Wset]
  constructor
  · rintro ⟨j, hj, h⟩
    rw [hrun j hj.le] at h
    exact ⟨j, hj, conn_symm ((hconn j hj y).1 (conn_symm h))⟩
  · rintro ⟨j, hj, h⟩
    refine ⟨j, hj, ?_⟩
    rw [hrun j hj.le]
    exact conn_symm ((hconn j hj y).2 (conn_symm h))

theorem Tset_eq (i : Fin k) (E E' : Finset (Sym2 V))
    (hEE : E ∩ Tset π ω i E = E' ∩ Tset π ω i E) : Tset π ω i E' = Tset π ω i E := by
  ext e
  rw [mem_Tset, mem_Tset]
  simp only [(stop_agree π ω i E E' hEE).2]

theorem Tset_stopping (i : Fin k) : FinBern.IsStopping (Tset π ω i) :=
  fun A A' h => Tset_eq π ω i A A' h

/-- `v` is probed for the first time at step `i`, and `u` is not yet active. -/
def Fev (i : Fin k) (v u : V) (E : Finset (Sym2 V)) : Prop :=
  R π ω E i = v ∧ (∀ j < i, R π ω E j ≠ v) ∧ u ∉ Wset π ω i E

theorem Fev_congr (i : Fin k) (v u : V) (E E' : Finset (Sym2 V))
    (hEE : E ∩ Tset π ω i E = E' ∩ Tset π ω i E) : Fev π ω i v u E' ↔ Fev π ω i v u E := by
  obtain ⟨hrun, hW⟩ := stop_agree π ω i E E' hEE
  unfold Fev
  rw [hrun i le_rfl, hW u]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, fun j hj => by rw [← hrun j hj.le]; exact h2 j hj, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, fun j hj => by rw [hrun j hj.le]; exact h2 j hj, h3⟩

theorem conn_avoid (i : Fin k) (E : Finset (Sym2 V)) {u v : V} (hu : u ∉ Wset π ω i E) :
    Conn E u v ↔ Conn (E \ Tset π ω i E) u v := by
  constructor
  · intro h
    refine (reach_transfer (G := SimpleGraph.fromEdgeSet (E : Set (Sym2 V)))
      (G' := SimpleGraph.fromEdgeSet ((E \ Tset π ω i E : Finset (Sym2 V)) : Set (Sym2 V)))
      (fun z => z ∉ Wset π ω i E) hu ?_ h).1
    intro a b ha hab
    rw [SimpleGraph.fromEdgeSet_adj] at hab
    have hb : b ∉ Wset π ω i E := fun hb =>
      ha (Wset_closed π ω i E hb (by
        have hadj : (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).Adj b a := by
          rw [SimpleGraph.fromEdgeSet_adj]
          exact ⟨by rw [Sym2.eq_swap]; exact hab.1, hab.2.symm⟩
        exact hadj.reachable))
    have hnT : s(a, b) ∉ Tset π ω i E := by
      rw [mem_Tset]
      rintro ⟨y, hy, hyW⟩
      rcases Sym2.mem_iff.1 hy with rfl | rfl
      · exact ha hyW
      · exact hb hyW
    refine ⟨?_, hb⟩
    rw [SimpleGraph.fromEdgeSet_adj]
    refine ⟨?_, hab.2⟩
    rw [Finset.coe_sdiff]
    exact ⟨hab.1, by exact_mod_cast hnT⟩
  · exact conn_mono Finset.sdiff_subset

end Stop

/-! ### Probability bookkeeping -/

theorem edgeProb_eq_pw (q : Sym2 V → ℝ) (ev : Finset (Sym2 V) → Prop) :
    edgeProb q ev = ∑ E, FinBern.pw q E *
      @ite _ (ev E) (Classical.propDecidable _) (1 : ℝ) 0 := by
  unfold edgeProb
  refine Finset.sum_congr rfl fun E _ => ?_
  by_cases h : ev E
  · rw [if_pos h, if_pos h, mul_one]; rfl
  · rw [if_neg h, if_neg h, mul_zero]

theorem edgeProb_split (q : Sym2 V → ℝ) (ev P : Finset (Sym2 V) → Prop) :
    edgeProb q ev = edgeProb q (fun E => ev E ∧ P E) + edgeProb q (fun E => ev E ∧ ¬ P E) := by
  unfold edgeProb
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun E _ => ?_
  by_cases h1 : ev E <;> by_cases h2 : P E <;> simp [h1, h2]

theorem edgeProb_congr (q : Sym2 V → ℝ) {ev ev' : Finset (Sym2 V) → Prop}
    (h : ∀ E, ev E ↔ ev' E) : edgeProb q ev = edgeProb q ev' := by
  have : ev = ev' := funext fun E => propext (h E)
  rw [this]

section Core

variable {k : ℕ} {Ω : Type} (π : Policy V k Ω) (ω : Ω)

/-- The Markov step: given that `v` is first probed at step `i` while `u` is inactive, the
probability that `u ↔ v` is at most `P(u ↔ v)`. -/
theorem core (q : Sym2 V → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (i : Fin k) (u v : V) :
    (∑ E, FinBern.pw q E *
      @ite _ (Fev π ω i v u E ∧ Conn E u v) (Classical.propDecidable _) (1 : ℝ) 0) ≤
      (∑ E, FinBern.pw q E * @ite _ (Fev π ω i v u E) (Classical.propDecidable _) (1 : ℝ) 0) *
        edgeProb q (fun E => Conn E u v) := by
  classical
  let F : Finset (Sym2 V) → Finset (Sym2 V) → ℝ := fun A X =>
    (if Fev π ω i v u A then (1 : ℝ) else 0) *
      (if Conn (X \ Tset π ω i A) u v then (1 : ℝ) else 0)
  have step1 : ∀ E, @ite _ (Fev π ω i v u E ∧ Conn E u v) (Classical.propDecidable _) (1 : ℝ) 0
      = F E E := by
    intro E
    simp only [F]
    by_cases hF : Fev π ω i v u E
    · have hc := conn_avoid π ω i E (v := v) hF.2.2
      by_cases hC : Conn E u v
      · rw [if_pos ⟨hF, hC⟩, if_pos hF, if_pos (hc.1 hC), mul_one]
      · rw [if_neg (fun h => hC h.2), if_pos hF, if_neg (fun h => hC (hc.2 h)), mul_zero]
    · rw [if_neg (fun h => hF h.1), if_neg hF, zero_mul]
  have h1 : ∀ A A' X, A ∩ Tset π ω i A = A' ∩ Tset π ω i A → F A' X = F A X := by
    intro A A' X h
    simp only [F]
    rw [Tset_eq π ω i A A' h]
    have := Fev_congr π ω i v u A A' h
    by_cases hA : Fev π ω i v u A
    · rw [if_pos (this.2 hA), if_pos hA]
    · rw [if_neg (fun h' => hA (this.1 h')), if_neg hA]
  have h2 : ∀ A X X', X \ Tset π ω i A = X' \ Tset π ω i A → F A X = F A X' := by
    intro A X X' h
    simp only [F]
    rw [h]
  have hres := FinBern.resample (r := q) (Tset_stopping π ω i) F h1 h2
  have hP : ∑ B, FinBern.pw q B * (if Conn B u v then (1 : ℝ) else 0) =
      edgeProb q (fun E => Conn E u v) := by
    rw [edgeProb_eq_pw]
  calc (∑ E, FinBern.pw q E *
        @ite _ (Fev π ω i v u E ∧ Conn E u v) (Classical.propDecidable _) (1 : ℝ) 0)
      = ∑ A, FinBern.pw q A * F A A := by
        refine Finset.sum_congr rfl fun E _ => ?_; rw [step1]
    _ = ∑ A, FinBern.pw q A * ∑ B, FinBern.pw q B * F A B := hres
    _ ≤ ∑ A, FinBern.pw q A * ((if Fev π ω i v u A then (1 : ℝ) else 0) *
          edgeProb q (fun E => Conn E u v)) := by
        refine Finset.sum_le_sum fun A _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (FinBern.pw_nonneg hq A)
        simp only [F]
        by_cases hA : Fev π ω i v u A
        · simp only [if_pos hA, one_mul]
          rw [← hP]
          refine Finset.sum_le_sum fun B _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (FinBern.pw_nonneg hq B)
          by_cases hB : Conn (B \ Tset π ω i A) u v
          · rw [if_pos hB, if_pos (conn_mono Finset.sdiff_subset hB)]
          · rw [if_neg hB]; split_ifs <;> norm_num
        · simp only [if_neg hA, zero_mul, mul_zero, Finset.sum_const_zero, le_refl]
    _ = (∑ E, FinBern.pw q E * @ite _ (Fev π ω i v u E) (Classical.propDecidable _) (1 : ℝ) 0) *
          edgeProb q (fun E => Conn E u v) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [mul_assoc]

theorem act_le (q : Sym2 V → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (u v : V) :
    edgeProb q (fun E => Activates E ω π v u) ≤
      edgeProb q (fun E => v ∈ π.seeds ω (fun w => edgeCascade E {w})) *
        edgeProb q (fun E => Conn E u v) := by
  classical
  have hPnn : 0 ≤ edgeProb q (fun E => Conn E u v) := edgeProb_nonneg q hq _
  rw [edgeProb_eq_pw, edgeProb_eq_pw q (fun E => v ∈ π.seeds ω (fun w => edgeCascade E {w}))]
  calc (∑ E, FinBern.pw q E *
        @ite _ (Activates E ω π v u) (Classical.propDecidable _) (1 : ℝ) 0)
      ≤ ∑ E, FinBern.pw q E * ∑ i, @ite _ (Fev π ω i v u E ∧ Conn E u v)
          (Classical.propDecidable _) (1 : ℝ) 0 := by
        refine Finset.sum_le_sum fun E _ => mul_le_mul_of_nonneg_left ?_ (FinBern.pw_nonneg hq E)
        by_cases hA : Activates E ω π v u
        · rw [if_pos hA]
          obtain ⟨i, hi1, hi2, hi3⟩ := hA
          have hF : Fev π ω i v u E ∧ Conn E u v := by
            refine ⟨⟨hi1, fun j hj h => hi3 j hj (by
              show Conn E u (R π ω E j); rw [h]; exact hi2), ?_⟩, hi2⟩
            rw [mem_Wset]
            rintro ⟨j, hj, h⟩
            exact hi3 j hj h
          calc (1 : ℝ) = @ite _ (Fev π ω i v u E ∧ Conn E u v)
                (Classical.propDecidable _) (1 : ℝ) 0 := (if_pos hF).symm
            _ ≤ _ := Finset.single_le_sum (f := fun i => @ite _ (Fev π ω i v u E ∧ Conn E u v)
                (Classical.propDecidable _) (1 : ℝ) 0)
                (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
        · rw [if_neg hA]
          exact Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
    _ = ∑ i, ∑ E, FinBern.pw q E * @ite _ (Fev π ω i v u E ∧ Conn E u v)
          (Classical.propDecidable _) (1 : ℝ) 0 := by
        simp only [Finset.mul_sum]
        exact Finset.sum_comm
    _ ≤ ∑ i, (∑ E, FinBern.pw q E * @ite _ (Fev π ω i v u E) (Classical.propDecidable _) (1 : ℝ) 0) *
          edgeProb q (fun E => Conn E u v) :=
        Finset.sum_le_sum fun i _ => core π ω q hq i u v
    _ ≤ ∑ i, (∑ E, FinBern.pw q E * @ite _ (R π ω E i = v ∧ ∀ j < i, R π ω E j ≠ v)
          (Classical.propDecidable _) (1 : ℝ) 0) * edgeProb q (fun E => Conn E u v) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ hPnn
        refine Finset.sum_le_sum fun E _ => mul_le_mul_of_nonneg_left ?_ (FinBern.pw_nonneg hq E)
        by_cases hF : Fev π ω i v u E
        · rw [if_pos hF, if_pos ⟨hF.1, hF.2.1⟩]
        · rw [if_neg hF]; split_ifs <;> norm_num
    _ = (∑ E, FinBern.pw q E * @ite _ (v ∈ π.seeds ω (fun w => edgeCascade E {w}))
          (Classical.propDecidable _) (1 : ℝ) 0) * edgeProb q (fun E => Conn E u v) := by
        rw [← Finset.sum_mul]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun E _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        exact sum_first_occ (R π ω E) v

end Core

theorem part1 (q : Sym2 V → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {k : ℕ}
    (π : Policy V k Ω) (hπ : π.IsMeasurable) (u v : V) :
    activProb q μ π v u ≤ seedProb q μ π v * edgeProb q (fun E => Conn E u v) := by
  unfold activProb seedProb
  rw [← integral_mul_const]
  apply integral_mono_of_nonneg
  · exact Filter.Eventually.of_forall fun ω => by simpa using edgeProb_nonneg q hq _
  · exact (integrable_edgeProb_seeds μ q hq π hπ (fun E s => v ∈ s)).mul_const _
  · exact Filter.Eventually.of_forall fun ω => act_le π ω q hq u v

theorem sumAct (q : Sym2 V → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {k : ℕ}
    (π : Policy V k Ω) (hπ : π.IsMeasurable) (u : V) :
    ∑ v, activProb q μ π v u = hitProb q μ π u := by
  unfold activProb hitProb
  rw [← integral_finsetSum]
  · congr 1
    funext ω
    unfold edgeProb
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun E _ => ?_
    exact sum_first_hit (π.run ω (fun w => edgeCascade E {w})) (fun x => Conn E u x)
      (edgeWeight q E)
  · intro v _
    exact integrable_edgeProb_runs μ q hq π hπ
      (fun E R => ∃ i, R i = v ∧ Conn E u v ∧ ∀ j < i, ¬ Conn E u (R j))

theorem eq1 (q : Sym2 V → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {k : ℕ}
    (π : Policy V k Ω) (hπ : π.IsMeasurable) (u : V) (S : Finset V) (v : V) :
    activProb q μ π v u ≤ seedProb q μ π v * edgeProb q (fun E => Conn E u v) ∧
    excess q μ π u S v ≤ seedProb q μ π v *
      max (edgeProb q (fun E => Conn E u v ∧ ConnSet E v S) -
        edgeProb q (fun E => Conn E u v ∧ ¬ ConnSet E u S)) 0 := by
  have h1 := part1 q hq μ π hπ u v
  refine ⟨h1, ?_⟩
  have hx : 0 ≤ seedProb q μ π v := by
    unfold seedProb
    exact integral_nonneg fun ω => edgeProb_nonneg q hq _
  have hsplit := edgeProb_split q (fun E => Conn E u v) (fun E => ConnSet E v S)
  have hcong : edgeProb q (fun E => Conn E u v ∧ ¬ ConnSet E v S) =
      edgeProb q (fun E => Conn E u v ∧ ¬ ConnSet E u S) := by
    apply edgeProb_congr
    intro E
    constructor
    · rintro ⟨huv, hv⟩
      refine ⟨huv, fun ⟨s, hs, hus⟩ => hv ⟨s, hs, conn_trans (conn_symm huv) hus⟩⟩
    · rintro ⟨huv, hu⟩
      refine ⟨huv, fun ⟨s, hs, hvs⟩ => hu ⟨s, hs, conn_trans huv hvs⟩⟩
  rw [hcong] at hsplit
  unfold excess
  apply max_le
  · have : seedProb q μ π v * (edgeProb q (fun E => Conn E u v ∧ ConnSet E v S) -
        edgeProb q (fun E => Conn E u v ∧ ¬ ConnSet E u S)) ≤ seedProb q μ π v *
        max (edgeProb q (fun E => Conn E u v ∧ ConnSet E v S) -
          edgeProb q (fun E => Conn E u v ∧ ¬ ConnSet E u S)) 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) hx
    nlinarith [h1, hsplit]
  · exact mul_nonneg hx (le_max_right _ _)

end IMAEq1

open InflMaxAdapt in
theorem solution {V : Type} [Fintype V] [DecidableEq V] (q : Sym2 V → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {k : ℕ}
    (π : Policy V k Ω) (hπ : π.IsMeasurable) (u : V) (S : Finset V) (v : V) :
    activProb q μ π v u ≤ seedProb q μ π v * edgeProb q (fun E => Conn E u v) ∧
    excess q μ π u S v ≤ seedProb q μ π v *
      max (edgeProb q (fun E => Conn E u v ∧ ConnSet E v S) -
        edgeProb q (fun E => Conn E u v ∧ ¬ ConnSet E u S)) 0 :=
  IMAEq1.eq1 q hq μ π hπ u S v
