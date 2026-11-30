-- Prove2me | solution 1 for InflMaxAdapt.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:43:52.111992+00:00
-- url     : https://prove2.me/submissions/e9d9f62e-57f3-4e7d-8a6d-c00635b0bfde

import Mathlib
import Definitions.hex_e8.hex_c0.Def_InflMaxAdapt_Static
import Definitions.hex_80.hex_13.Def_InflMaxAdapt_Adaptive
import Definitions.hex_ff.hex_42.Def_InflMaxAdapt_IsUndirected
import Theorems.hex_b4.hex_fb.Thm_InflMaxAdapt_footnote_3
import Theorems.hex_05.hex_22.Thm_InflMaxAdapt_adaptive_le_mul_static_one
import Theorems.hex_70.hex_b9.Thm_InflMaxAdapt_marginal_le_static_div
import Theorems.hex_1b.hex_15.Thm_InflMaxAdapt_lemma_4

open MeasureTheory

namespace IMAThm1

open InflMaxAdapt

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

open Classical in
theorem card_edgeCascade (E : Finset (Sym2 V)) (S : Finset V) :
    ((edgeCascade E S).card : ℝ) = ∑ u, if ConnSet E u S then (1 : ℝ) else 0 := by
  classical
  unfold edgeCascade
  rw [Finset.card_filter]
  push_cast
  rfl

theorem edgeValue_eq {k : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (q : Sym2 V → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (π : Policy V k Ω)
    (hπ : π.IsMeasurable) : edgeValue q μ π = ∑ u, hitProb q μ π u := by
  classical
  unfold edgeValue hitProb
  rw [← integral_finsetSum _ (fun u _ => integrable_edgeProb_seeds μ q hq π hπ
    (fun E s => ConnSet E u s))]
  congr 1
  funext ω
  simp only [edgeProb_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [card_edgeCascade, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> simp

theorem sum_seedProb_le {k : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (q : Sym2 V → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (π : Policy V k Ω)
    (hπ : π.IsMeasurable) : ∑ v, seedProb q μ π v ≤ k := by
  classical
  unfold seedProb
  rw [← integral_finsetSum _ (fun v _ => integrable_edgeProb_seeds μ q hq π hπ
    (fun E s => v ∈ s))]
  have hb : ∀ ω, (∑ v, edgeProb q (fun E => v ∈ π.seeds ω (fun w => edgeCascade E {w}))) ≤ k := by
    intro ω
    simp only [edgeProb_eq_sum]
    rw [Finset.sum_comm]
    calc (∑ E : Finset (Sym2 V), ∑ v, if v ∈ π.seeds ω (fun w => edgeCascade E {w})
            then edgeWeight q E else 0)
        = ∑ E : Finset (Sym2 V), edgeWeight q E *
            ((π.seeds ω (fun w => edgeCascade E {w})).card : ℝ) := by
          refine Finset.sum_congr rfl fun E _ => ?_
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ E : Finset (Sym2 V), edgeWeight q E * k := by
          refine Finset.sum_le_sum fun E _ => mul_le_mul_of_nonneg_left ?_
            (edgeWeight_nonneg q hq E)
          have : (π.seeds ω (fun w => edgeCascade E {w})).card ≤ k := by
            unfold Policy.seeds
            exact (Finset.card_image_le).trans (by simp)
          exact_mod_cast this
      _ = k := by rw [← Finset.sum_mul, sum_edgeWeight, one_mul]
  calc ∫ ω, ∑ v, edgeProb q (fun E => v ∈ π.seeds ω (fun w => edgeCascade E {w})) ∂μ
      ≤ ∫ _ω, (k : ℝ) ∂μ := by
        refine integral_mono ?_ (integrable_const _) hb
        exact integrable_finsetSum _ (fun v _ => integrable_edgeProb_seeds μ q hq π hπ
          (fun E s => v ∈ s))
    _ = k := by simp

theorem connSet_insert (E : Finset (Sym2 V)) (u v : V) (S : Finset V) :
    ConnSet E u (insert v S) ↔ Conn E u v ∨ ConnSet E u S := by
  unfold ConnSet
  simp [Finset.mem_insert]

theorem sum_marginal (q : Sym2 V → ℝ) (S : Finset V) (v : V) :
    ∑ u, edgeProb q (fun E => Conn E u v ∧ ¬ ConnSet E u S) =
      edgeExpInfluence q (insert v S) - edgeExpInfluence q S := by
  classical
  unfold edgeExpInfluence
  simp only [edgeProb_eq_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [card_edgeCascade, card_edgeCascade, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [connSet_insert]
  by_cases h1 : Conn E u v <;> by_cases h2 : ConnSet E u S <;> simp [h1, h2]

theorem sum_kappa (q : Sym2 V → ℝ) (S : Finset V) :
    ∑ u, kappa q S u = edgeExpInfluence q S := by
  classical
  unfold kappa edgeExpInfluence
  simp only [edgeProb_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [card_edgeCascade, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> simp

theorem edgeExpInfluence_nonneg (q : Sym2 V → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (S : Finset V) :
    0 ≤ edgeExpInfluence q S := by
  unfold edgeExpInfluence
  exact Finset.sum_nonneg fun E _ => mul_nonneg (edgeWeight_nonneg q hq E) (by positivity)

/-- The bound for `k ≥ 4` in the edge representation. -/
theorem edge_bound (q : Sym2 V → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (k : ℕ) (hk : 4 ≤ k) :
    edgeAdaptive q k ≤ 5 * Real.sqrt k * edgeStatic q k := by
  classical
  -- an optimal static set
  obtain ⟨S, hSmem, hSopt⟩ := Finset.exists_mem_eq_sup'
    (⟨∅, by simp⟩ : (Finset.univ.filter fun S : Finset V => S.card ≤ k).Nonempty)
    (edgeExpInfluence q)
  have hScard : S.card ≤ k := (Finset.mem_filter.1 hSmem).2
  have hstat : edgeStatic q k = edgeExpInfluence q S := hSopt
  set f := edgeExpInfluence q S with hf
  have hf0 : 0 ≤ f := edgeExpInfluence_nonneg q hq S
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hsqrt2 : (2 : ℝ) ≤ Real.sqrt k := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hk)
  -- marginal bound
  have hmarg : ∀ v, edgeExpInfluence q (insert v S) - f ≤ f / k := by
    intro v
    by_cases hv : v ∈ S
    · rw [Finset.insert_eq_of_mem hv, sub_self]; positivity
    · by_cases hc : S.card = k
      · exact marginal_le_static_div q hq k (by omega) S hc hstat.symm v hv
      · have hle : edgeExpInfluence q (insert v S) ≤ edgeStatic q k := by
          unfold edgeStatic
          refine Finset.le_sup' (edgeExpInfluence q) ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [Finset.card_insert_of_notMem hv]; omega
        rw [hstat] at hle
        have : edgeExpInfluence q (insert v S) - f ≤ 0 := by linarith
        exact this.trans (by positivity)
  have hpol : ∀ r ∈ {r : ℝ | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (π : Policy V k Ω), π.IsMeasurable ∧ r = edgeValue q μ π},
      r ≤ 5 * Real.sqrt k * edgeStatic q k := by
    rintro r ⟨Ω, _, μ, _, π, hπ, rfl⟩
    rw [edgeValue_eq μ q hq π hπ, hstat]
    set x := fun v => seedProb q μ π v with hx
    have hx0 : ∀ v, 0 ≤ x v := fun v => integral_nonneg fun ω => edgeProb_nonneg q hq _
    have hxs : ∑ v, x v ≤ k := sum_seedProb_le μ q hq π hπ
    have h4 : ∀ u, hitProb q μ π u ≤
        2 * ∑ v, x v * edgeProb q (fun E => Conn E u v ∧ ¬ ConnSet E u S) +
          4 * Real.sqrt (∑ v, x v) * kappa q S u := fun u => lemma_4 q hq μ π hπ u S
    have hsum := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => h4 u
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_kappa] at hsum
    rw [Finset.sum_comm] at hsum
    simp_rw [← Finset.mul_sum, sum_marginal] at hsum
    have hA : ∑ v, x v * (edgeExpInfluence q (insert v S) - f) ≤ f := by
      calc ∑ v, x v * (edgeExpInfluence q (insert v S) - f)
          ≤ ∑ v, x v * (f / k) :=
            Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hmarg v) (hx0 v)
        _ = (∑ v, x v) * (f / k) := by rw [Finset.sum_mul]
        _ ≤ k * (f / k) := mul_le_mul_of_nonneg_right hxs (by positivity)
        _ = f := by field_simp
    have hB : Real.sqrt (∑ v, x v) ≤ Real.sqrt k := Real.sqrt_le_sqrt hxs
    calc ∑ u, hitProb q μ π u
        ≤ 2 * ∑ v, x v * (edgeExpInfluence q (insert v S) - f) +
            4 * Real.sqrt (∑ v, x v) * f := hsum
      _ ≤ 2 * f + 4 * Real.sqrt k * f := by
          have := mul_le_mul_of_nonneg_right hB hf0
          nlinarith
      _ ≤ 5 * Real.sqrt k * f := by nlinarith
  unfold edgeAdaptive
  refine Real.sSup_le hpol ?_
  rw [hstat]; positivity

theorem static_nonneg (p : V → V → ℝ) (hp : ∀ u v, 0 ≤ p u v ∧ p u v ≤ 1) (k : ℕ) :
    0 ≤ Static p k := by
  classical
  unfold Static
  refine le_trans ?_ (Finset.le_sup' (expInfluence p) (b := ∅) (by simp))
  unfold expInfluence
  refine Finset.sum_nonneg fun A _ => mul_nonneg ?_ (by positivity)
  unfold arcWeight
  exact mul_nonneg (Finset.prod_nonneg fun a _ => (hp a.1 a.2).1)
    (Finset.prod_nonneg fun a _ => by linarith [(hp a.1 a.2).2])

theorem static_mono (p : V → V → ℝ) {j k : ℕ} (hjk : j ≤ k) : Static p j ≤ Static p k := by
  unfold Static
  refine Finset.sup'_le _ _ fun S hS => Finset.le_sup' (expInfluence p) ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
  omega

end IMAThm1

open IMAThm1 InflMaxAdapt in
theorem solution {V : Type} [Fintype V] [DecidableEq V] (p : V → V → ℝ)
    (hp : ∀ u v, 0 ≤ p u v ∧ p u v ≤ 1) (hsym : IsUndirected p) (k : ℕ) :
    Adaptive p k ≤ 5 * Real.sqrt k * Static p k := by
  by_cases hk : 4 ≤ k
  · obtain ⟨hS, hA⟩ := footnote_3 p hp hsym k
    have hq : ∀ e, 0 ≤ symmToEdge p hsym e ∧ symmToEdge p hsym e ≤ 1 := by
      intro e
      induction e using Sym2.ind with
      | _ a b => exact hp a b
    rw [hS, hA]
    exact edge_bound _ hq k hk
  · have h1 := adaptive_le_mul_static_one p hp k
    have hs0 := static_nonneg p hp 1
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0
      simpa using h1
    · have hmono := static_mono p (show 1 ≤ k by omega)
      have hksq : (k : ℝ) ≤ 5 * Real.sqrt k := by
        have hs := Real.sq_sqrt (show (0 : ℝ) ≤ k by positivity)
        have hsle : Real.sqrt k ≤ 5 := by
          rw [show (5 : ℝ) = Real.sqrt 25 by
            rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : k ≤ 25))
        nlinarith [Real.sqrt_nonneg (k : ℝ)]
      calc Adaptive p k ≤ k * Static p 1 := h1
        _ ≤ k * Static p k := mul_le_mul_of_nonneg_left hmono (by positivity)
        _ ≤ 5 * Real.sqrt k * Static p k :=
            mul_le_mul_of_nonneg_right hksq (le_trans hs0 hmono)
