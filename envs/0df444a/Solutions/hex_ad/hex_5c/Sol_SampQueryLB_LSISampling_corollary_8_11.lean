-- Prove2me | solution 1 for SampQueryLB.LSISampling.corollary_8_11
-- status  : ACCEPTED   (prove)
-- author  : @Huanjian Zhou
-- created : 2026-11-30T12:49:20.783813+00:00
-- url     : https://prove2.me/submissions/1b15e634-bd0f-4144-80fd-4209425bdfae

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery
import Definitions.hex_06.hex_46.Def_SampQueryLB_WarmSLC_Model
import Definitions.hex_1a.hex_c0.Def_SampQueryLB_LSISampling_Inequalities
import Definitions.hex_e9.hex_c2.Def_SampQueryLB_LSISampling_HiddenCap
import Theorems.hex_62.hex_14.Thm_SampQueryLB_LSISampling_basic_properties
import Theorems.hex_d9.hex_2a.Thm_SampQueryLB_LSISampling_lemma_8_5
import Theorems.hex_1b.hex_ed.Thm_SampQueryLB_LSISampling_corollary_8_10

/-!
# Corollary 8.11 — expected number of queries

If `TV(ρ_u, π_u) ≤ 1/10` for every unit vector `u`, then `sup_u E[N_u] ≥ 1 / (50 p_d(t))`.

The proof is a reduction to Corollary 8.10 (cap separation for algorithms with at most `q`
queries), Lemma 8.5 (law and density bound of the latitude) and the basic properties (85)
(smoothness of `V_u`).

* `trunc A q` is the algorithm `A` cut off after `q` rounds; it makes at most `q` queries and has
  the output of `A` unless `A` has not stopped after `q` rounds (`late`).
* Markov's inequality bounds the probability of `late` by `E[N_u] / q`.
* With `T = sup_u E[N_u] < ∞` and `q = max(1, ⌈10 T⌉)`, for every `u` on the sphere
  `π_u(T_u) - ρ'_u(T_u) ≤ 1/10 + 1/10`, so Corollary 8.10 gives `(1.002 q + 1) p_d(t) > 0.35`.
* `p_d(t) ≤ 2 e^{5/d} e^{-t²/2} ≤ 1/16` by Lemma 8.5 and a Gaussian tail bound, and the
  conclusion follows from `q ≤ 10 T + 1`.
-/

open MeasureTheory ProbabilityTheory OAI.LogConcaveSampling SampQueryLB.WarmSLC
open scoped ENNReal ContDiff RealInnerProductSpace Topology

namespace SampQueryLB.LSISampling.ExpectedQueries

open SampQueryLB.LSISampling

variable {d : ℕ}

/-! ## The run of an algorithm on a fixed potential -/

theorem history_succ (A : WarmAlgorithm d) (V : Point d → ℝ) (x : Point d) (w : ℝ) (t : ℕ) :
    A.history V x w (t + 1) = fun i : Fin (t + 1) =>
      if h : (i : ℕ) < t then A.history V x w t ⟨i, h⟩
      else (A.query t ((x, w), A.history V x w t),
        firstOrderReply V (A.query t ((x, w), A.history V x w t))) := rfl

/-- The output of a run that stops for the first time after `n` rounds. -/
theorem output_eq_of_firstStop (A : WarmAlgorithm d) {V : Point d → ℝ} {p : Point d × ℝ} {n : ℕ}
    (h1 : A.Stops V p.1 p.2 n) (h2 : ∀ k < n, ¬A.Stops V p.1 p.2 k) :
    A.output V p.1 p.2 = A.out n (p, A.history V p.1 p.2 n) := by
  classical
  have hex : ∃ t, A.Stops V p.1 p.2 t := ⟨n, h1⟩
  have hfind : Nat.find hex = n := (Nat.find_eq_iff hex).mpr ⟨h1, h2⟩
  unfold WarmAlgorithm.output
  rw [dif_pos hex, hfind]

theorem output_eq_zero (A : WarmAlgorithm d) {V : Point d → ℝ} {p : Point d × ℝ}
    (h : ¬∃ t, A.Stops V p.1 p.2 t) : A.output V p.1 p.2 = 0 := by
  classical
  unfold WarmAlgorithm.output
  rw [dif_neg h]

/-- The oracle of a measurable potential is Borel. -/
theorem measurable_firstOrderReply {V : Point d → ℝ} (hV : Measurable V) :
    Measurable (firstOrderReply V) := by
  unfold firstOrderReply
  refine hV.prodMk ?_
  have h : gradient V = fun x => (InnerProductSpace.toDual ℝ (Point d)).symm (fderiv ℝ V x) := rfl
  rw [h]
  exact (InnerProductSpace.toDual ℝ (Point d)).symm.continuous.measurable.comp (measurable_fderiv ℝ V)

theorem measurable_history (A : WarmAlgorithm d) {V : Point d → ℝ}
    (hR : Measurable (firstOrderReply V)) (k : ℕ) :
    Measurable (fun p : Point d × ℝ => A.history V p.1 p.2 k) := by
  induction k with
  | zero => exact measurable_pi_iff.mpr fun i => i.elim0
  | succ k ih =>
    have hq : Measurable (fun p : Point d × ℝ => A.query k (p, A.history V p.1 p.2 k)) :=
      (A.query_measurable k).comp (measurable_id.prodMk ih)
    refine measurable_pi_iff.mpr fun i => ?_
    by_cases hi : (i : ℕ) < k
    · have e : (fun p : Point d × ℝ => A.history V p.1 p.2 (k + 1) i) =
          fun p => A.history V p.1 p.2 k ⟨i, hi⟩ := by
        funext p
        rw [history_succ]
        exact dif_pos hi
      rw [e]
      exact (measurable_pi_apply _).comp ih
    · have e : (fun p : Point d × ℝ => A.history V p.1 p.2 (k + 1) i) =
          fun p => (A.query k (p, A.history V p.1 p.2 k),
            firstOrderReply V (A.query k (p, A.history V p.1 p.2 k))) := by
        funext p
        rw [history_succ]
        exact dif_neg hi
      rw [e]
      exact hq.prodMk (hR.comp hq)

theorem measurableSet_stops (A : WarmAlgorithm d) {V : Point d → ℝ}
    (hR : Measurable (firstOrderReply V)) (k : ℕ) :
    MeasurableSet {p : Point d × ℝ | A.Stops V p.1 p.2 k} :=
  (measurable_id.prodMk (measurable_history A hR k)) (A.stop_measurable k)

/-- The randomness for which the run stops for the first time after `n` rounds. -/
def firstStop (A : WarmAlgorithm d) (V : Point d → ℝ) (n : ℕ) : Set (Point d × ℝ) :=
  {p | A.Stops V p.1 p.2 n ∧ ∀ k < n, ¬A.Stops V p.1 p.2 k}

theorem measurableSet_firstStop (A : WarmAlgorithm d) {V : Point d → ℝ}
    (hR : Measurable (firstOrderReply V)) (n : ℕ) : MeasurableSet (firstStop A V n) := by
  have e : firstStop A V n = {p : Point d × ℝ | A.Stops V p.1 p.2 n} ∩
      ⋂ k ∈ Finset.range n, {p : Point d × ℝ | A.Stops V p.1 p.2 k}ᶜ := by
    ext p
    simp [firstStop]
  rw [e]
  exact (measurableSet_stops A hR n).inter
    (Finset.measurableSet_biInter _ fun k _ => (measurableSet_stops A hR k).compl)

/-- The output is a measurable function of the initial sample and the seed. -/
theorem measurable_output (A : WarmAlgorithm d) {V : Point d → ℝ}
    (hR : Measurable (firstOrderReply V)) :
    Measurable (fun p : Point d × ℝ => A.output V p.1 p.2) := by
  intro S hS
  have hout : ∀ n, Measurable (fun p : Point d × ℝ => A.out n (p, A.history V p.1 p.2 n)) :=
    fun n => (A.out_measurable n).comp (measurable_id.prodMk (measurable_history A hR n))
  have e : (fun p : Point d × ℝ => A.output V p.1 p.2) ⁻¹' S =
      (⋃ n : ℕ, firstStop A V n ∩
          (fun p : Point d × ℝ => A.out n (p, A.history V p.1 p.2 n)) ⁻¹' S) ∪
        ((⋂ n : ℕ, {p : Point d × ℝ | A.Stops V p.1 p.2 n}ᶜ) ∩
          {_p : Point d × ℝ | (0 : Point d) ∈ S}) := by
    ext p
    constructor
    · intro hp
      have hp' : A.output V p.1 p.2 ∈ S := hp
      by_cases hex : ∃ n, A.Stops V p.1 p.2 n
      · left
        classical
        have h1 := Nat.find_spec hex
        have h2 : ∀ k < Nat.find hex, ¬A.Stops V p.1 p.2 k := fun k hk => Nat.find_min hex hk
        rw [output_eq_of_firstStop A h1 h2] at hp'
        exact Set.mem_iUnion.mpr ⟨Nat.find hex, ⟨h1, h2⟩, hp'⟩
      · right
        rw [output_eq_zero A hex] at hp'
        exact ⟨Set.mem_iInter.mpr fun n hn => hex ⟨n, hn⟩, hp'⟩
    · rintro (hp | ⟨hp1, hp2⟩)
      · obtain ⟨n, ⟨h1, h2⟩, h3⟩ := Set.mem_iUnion.mp hp
        show A.output V p.1 p.2 ∈ S
        rw [output_eq_of_firstStop A h1 h2]
        exact h3
      · show A.output V p.1 p.2 ∈ S
        have hne : ¬∃ n, A.Stops V p.1 p.2 n := fun ⟨n, hn⟩ => Set.mem_iInter.mp hp1 n hn
        rw [output_eq_zero A hne]
        exact hp2
  rw [e]
  exact (MeasurableSet.iUnion fun n => (measurableSet_firstStop A hR n).inter (hout n hS)).union
    ((MeasurableSet.iInter fun n => (measurableSet_stops A hR n).compl).inter
      (MeasurableSet.const _))

theorem seedLaw_isProbabilityMeasure : IsProbabilityMeasure seedLaw := by
  constructor
  unfold seedLaw
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  simp

/-! ## Truncation after `q` rounds -/

/-- The algorithm `A` cut off after `q` rounds: it runs as `A`, stops after `q` rounds at the
latest, and outputs `0` when it is cut off before `A` has stopped. -/
noncomputable def trunc (A : WarmAlgorithm d) (q : ℕ) : WarmAlgorithm d where
  query := A.query
  stop := fun t => A.stop t ∪ {_z | q ≤ t}
  out := fun t => (A.stop t).indicator (A.out t)
  query_measurable := A.query_measurable
  stop_measurable := fun t => (A.stop_measurable t).union (MeasurableSet.const _)
  out_measurable := fun t => (A.out_measurable t).indicator (A.stop_measurable t)

theorem trunc_history (A : WarmAlgorithm d) (q : ℕ) (V : Point d → ℝ) (x : Point d) (w : ℝ)
    (t : ℕ) : (trunc A q).history V x w t = A.history V x w t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [history_succ (trunc A q), history_succ A, ih]
    rfl

theorem trunc_stops (A : WarmAlgorithm d) (q : ℕ) (V : Point d → ℝ) (x : Point d) (w : ℝ)
    (t : ℕ) : (trunc A q).Stops V x w t ↔ A.Stops V x w t ∨ q ≤ t := by
  unfold WarmAlgorithm.Stops
  rw [trunc_history]
  rfl

/-- The truncated algorithm makes at most `q` queries. -/
theorem trunc_numQueries_le (A : WarmAlgorithm d) (q : ℕ) (V : Point d → ℝ) (x : Point d)
    (w : ℝ) : (trunc A q).numQueries V x w ≤ (q : ℕ∞) := by
  classical
  have hq : (trunc A q).Stops V x w q := (trunc_stops A q V x w q).mpr (Or.inr le_rfl)
  have hex : ∃ t, (trunc A q).Stops V x w t := ⟨q, hq⟩
  unfold WarmAlgorithm.numQueries
  rw [dif_pos hex]
  exact_mod_cast Nat.find_min' hex hq

/-- If `A` stops within `q` rounds, the truncated algorithm has the same output. -/
theorem trunc_output_eq (A : WarmAlgorithm d) {q : ℕ} {V : Point d → ℝ} {p : Point d × ℝ}
    {n : ℕ} (hn : n ≤ q) (h1 : A.Stops V p.1 p.2 n) (h2 : ∀ k < n, ¬A.Stops V p.1 p.2 k) :
    (trunc A q).output V p.1 p.2 = A.output V p.1 p.2 := by
  have h1' : (trunc A q).Stops V p.1 p.2 n := (trunc_stops A q V p.1 p.2 n).mpr (Or.inl h1)
  have h2' : ∀ k < n, ¬(trunc A q).Stops V p.1 p.2 k := by
    intro k hk hs
    rcases (trunc_stops A q V p.1 p.2 k).mp hs with h | h
    · exact h2 k hk h
    · omega
  rw [output_eq_of_firstStop (trunc A q) h1' h2', output_eq_of_firstStop A h1 h2, trunc_history]
  exact Set.indicator_of_mem h1 _

/-- The randomness for which `A` has not stopped after `q` rounds. -/
def late (A : WarmAlgorithm d) (V : Point d → ℝ) (q : ℕ) : Set (Point d × ℝ) :=
  {p | ∀ k ≤ q, ¬A.Stops V p.1 p.2 k}

theorem measurableSet_late (A : WarmAlgorithm d) {V : Point d → ℝ}
    (hR : Measurable (firstOrderReply V)) (q : ℕ) : MeasurableSet (late A V q) := by
  have e : late A V q =
      ⋂ k ∈ Finset.range (q + 1), {p : Point d × ℝ | A.Stops V p.1 p.2 k}ᶜ := by
    ext p
    simp [late]
  rw [e]
  exact Finset.measurableSet_biInter _ fun k _ => (measurableSet_stops A hR k).compl

theorem trunc_output_eq_of_notMem (A : WarmAlgorithm d) {q : ℕ} {V : Point d → ℝ}
    {p : Point d × ℝ} (hp : p ∉ late A V q) :
    (trunc A q).output V p.1 p.2 = A.output V p.1 p.2 := by
  classical
  have hex : ∃ k, A.Stops V p.1 p.2 k := by
    by_contra h
    exact hp fun k _ hk => h ⟨k, hk⟩
  have hle : Nat.find hex ≤ q := by
    by_contra h
    exact hp fun k hk hs => h (le_trans (Nat.find_min' hex hs) hk)
  exact trunc_output_eq A hle (Nat.find_spec hex) fun k hk => Nat.find_min hex hk

/-- On the event that `A` has not stopped after `q` rounds, it makes at least `q` queries. -/
theorem le_numQueries_of_mem_late (A : WarmAlgorithm d) {q : ℕ} {V : Point d → ℝ}
    {p : Point d × ℝ} (hp : p ∈ late A V q) : (q : ℕ∞) ≤ A.numQueries V p.1 p.2 := by
  classical
  by_cases hex : ∃ t, A.Stops V p.1 p.2 t
  · have hlt : q < Nat.find hex := by
      by_contra h
      exact hp _ (not_lt.mp h) (Nat.find_spec hex)
    unfold WarmAlgorithm.numQueries
    rw [dif_pos hex]
    exact_mod_cast hlt.le
  · unfold WarmAlgorithm.numQueries
    rw [dif_neg hex]
    exact le_top

/-- Markov's inequality for the number of queries. -/
theorem mul_late_le (A : WarmAlgorithm d) {V : Point d → ℝ} (hR : Measurable (firstOrderReply V))
    (ν₀ : Measure (Point d)) (q : ℕ) :
    (q : ℝ≥0∞) * (ν₀.prod seedLaw) (late A V q) ≤ expectedQueries A V ν₀ := by
  unfold expectedQueries
  rw [← lintegral_indicator_const (measurableSet_late A hR q)]
  refine lintegral_mono fun p => ?_
  by_cases hp : p ∈ late A V q
  · rw [Set.indicator_of_mem hp]
    have h := ENat.toENNReal_le.mpr (le_numQueries_of_mem_late A hp)
    rwa [ENat.toENNReal_coe] at h
  · rw [Set.indicator_of_notMem hp]
    exact zero_le

/-- The output laws of `A` and of its truncation differ by at most the probability that `A` has
not stopped after `q` rounds. -/
theorem outputLaw_sub_le (A : WarmAlgorithm d) (q : ℕ) {V : Point d → ℝ} (hV : Measurable V)
    (ν₀ : Measure (Point d)) [IsProbabilityMeasure ν₀] {S : Set (Point d)}
    (hS : MeasurableSet S) :
    (outputLaw A V ν₀).real S - (outputLaw (trunc A q) V ν₀).real S ≤
      (ν₀.prod seedLaw).real (late A V q) := by
  have := seedLaw_isProbabilityMeasure
  have hR := measurable_firstOrderReply hV
  have h1 : (outputLaw A V ν₀).real S =
      (ν₀.prod seedLaw).real ((fun p : Point d × ℝ => A.output V p.1 p.2) ⁻¹' S) := by
    unfold outputLaw
    rw [measureReal_def, Measure.map_apply (measurable_output A hR) hS, measureReal_def]
  have h2 : (outputLaw (trunc A q) V ν₀).real S =
      (ν₀.prod seedLaw).real ((fun p : Point d × ℝ => (trunc A q).output V p.1 p.2) ⁻¹' S) := by
    unfold outputLaw
    rw [measureReal_def, Measure.map_apply (measurable_output (trunc A q) hR) hS, measureReal_def]
  have hsub : (fun p : Point d × ℝ => A.output V p.1 p.2) ⁻¹' S ⊆
      (fun p : Point d × ℝ => (trunc A q).output V p.1 p.2) ⁻¹' S ∪ late A V q := by
    intro p hp
    by_cases hl : p ∈ late A V q
    · exact Or.inr hl
    · left
      show (trunc A q).output V p.1 p.2 ∈ S
      rw [trunc_output_eq_of_notMem A hl]
      exact hp
  have h3 : (ν₀.prod seedLaw).real ((fun p : Point d × ℝ => A.output V p.1 p.2) ⁻¹' S) ≤
      (ν₀.prod seedLaw).real ((fun p : Point d × ℝ => (trunc A q).output V p.1 p.2) ⁻¹' S) +
        (ν₀.prod seedLaw).real (late A V q) :=
    le_trans (measureReal_mono hsub) (measureReal_union_le _ _)
  rw [h1, h2]
  linarith

/-! ## The tail of the latitude -/

theorem lat_eq (d : ℕ) (u x : Point d) : lat d u x = Real.sqrt d * (⟪u, x⟫ / ‖x‖) := by
  unfold lat
  split_ifs with h
  · simp [h]
  · rw [mul_div_assoc]

theorem measurable_lat (d : ℕ) (u : Point d) : Measurable (lat d u) := by
  have h : lat d u = fun x => Real.sqrt d * (⟪u, x⟫ / ‖x‖) := funext fun x => lat_eq d u x
  rw [h]
  exact measurable_const.mul ((measurable_const.inner measurable_id).div measurable_norm)

theorem measurableSet_capSet (d : ℕ) (t : ℝ) (u : Point d) : MeasurableSet (capSet d t u) :=
  measurableSet_le measurable_const (continuous_abs.measurable.comp (measurable_lat d u))

theorem phi_nonneg (s : ℝ) : 0 ≤ phi s :=
  div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)

theorem phi_eq : phi = fun s : ℝ => Real.exp (-(1 / 2) * s ^ 2) / Real.sqrt (2 * Real.pi) := by
  funext s
  unfold phi
  congr 2
  ring

theorem integrable_phi : Integrable phi := by
  rw [phi_eq]
  exact (integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).div_const _

theorem integral_phi : ∫ s, phi s = 1 := by
  have h2 : (0 : ℝ) < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [phi_eq, integral_div, integral_gaussian, show Real.pi / (1 / 2) = 2 * Real.pi by ring]
  exact div_self h2.ne'

/-- Completing the square: an exponential tilt of the Gaussian density is a translate of it. -/
theorem tilt_phi (a s : ℝ) : Real.exp (a * s - a ^ 2 / 2) * phi s = phi (s - a) := by
  unfold phi
  rw [← mul_div_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Chernoff's bound in pointwise form: outside `(-t, t)` the Gaussian density lies below
`e^{-t²/2}` times the sum of its translates by `±t`. -/
theorem phi_tail_le {t : ℝ} (ht : 0 ≤ t) {v : ℝ} (hv : t ≤ |v|) :
    phi v ≤ Real.exp (-t ^ 2 / 2) * (phi (v - t) + phi (v + t)) := by
  have e1 : Real.exp (-t ^ 2 / 2) * phi (v - t) = Real.exp (t * (v - t)) * phi v := by
    rw [← tilt_phi t v, ← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have e2 : Real.exp (-t ^ 2 / 2) * phi (v + t) = Real.exp (t * (-v - t)) * phi v := by
    have h := tilt_phi (-t) v
    rw [sub_neg_eq_add] at h
    rw [← h, ← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hp := phi_nonneg v
  have h1 : 0 ≤ Real.exp (t * (v - t)) * phi v := mul_nonneg (Real.exp_pos _).le hp
  have h2 : 0 ≤ Real.exp (t * (-v - t)) * phi v := mul_nonneg (Real.exp_pos _).le hp
  rw [mul_add, e1, e2]
  rcases le_abs.mp hv with h | h
  · have h3 : 1 ≤ Real.exp (t * (v - t)) := Real.one_le_exp (mul_nonneg ht (by linarith))
    have h4 : phi v ≤ Real.exp (t * (v - t)) * phi v := le_mul_of_one_le_left hp h3
    linarith
  · have h3 : 1 ≤ Real.exp (t * (-v - t)) := Real.one_le_exp (mul_nonneg ht (by linarith))
    have h4 : phi v ≤ Real.exp (t * (-v - t)) * phi v := le_mul_of_one_le_left hp h3
    linarith

/-- The tail of the latitude under `γ_0`, from its law and the bound `q_d ≤ e^{5/d} φ` of
Lemma 8.5: `p_d(t) ≤ 2 e^{5/d} e^{-t²/2}`. -/
theorem capTail_le {t : ℝ} (ht : 0 ≤ t) {u : Point d}
    (hmap : (gamma0 d).map (lat d u) =
      volume.withDensity (fun s => ENNReal.ofReal (latDensity d s)))
    (hdens : ∀ s, latDensity d s ≤ Real.exp (5 / d) * phi s) :
    capTail d u t ≤ 2 * Real.exp (5 / d) * Real.exp (-t ^ 2 / 2) := by
  have hS : MeasurableSet {s : ℝ | t ≤ |s|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have h1 : Integrable (fun s : ℝ => phi (s - t)) := integrable_phi.comp_sub_right t
  have h2 : Integrable (fun s : ℝ => phi (s + t)) := integrable_phi.comp_add_right t
  have hI : Integrable (fun s : ℝ =>
      Real.exp (5 / d) * (Real.exp (-t ^ 2 / 2) * (phi (s - t) + phi (s + t)))) :=
    ((h1.add h2).const_mul _).const_mul _
  have hval : ∫ s : ℝ, Real.exp (5 / d) * (Real.exp (-t ^ 2 / 2) * (phi (s - t) + phi (s + t))) =
      2 * Real.exp (5 / d) * Real.exp (-t ^ 2 / 2) := by
    rw [integral_const_mul, integral_const_mul, integral_add h1 h2,
      integral_sub_right_eq_self phi t, integral_add_right_eq_self phi t, integral_phi]
    ring
  have hle : (gamma0 d) {x | t ≤ |lat d u x|} ≤
      ENNReal.ofReal (2 * Real.exp (5 / d) * Real.exp (-t ^ 2 / 2)) := by
    have e : (gamma0 d) {x | t ≤ |lat d u x|} = (gamma0 d).map (lat d u) {s : ℝ | t ≤ |s|} := by
      rw [Measure.map_apply (measurable_lat d u) hS]
      rfl
    rw [e, hmap, withDensity_apply _ hS, ← hval, ofReal_integral_eq_lintegral_ofReal hI
      (ae_of_all _ fun s => mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le
        (add_nonneg (phi_nonneg _) (phi_nonneg _)))), ← lintegral_indicator hS]
    refine lintegral_mono fun s => ?_
    by_cases hs : s ∈ {s : ℝ | t ≤ |s|}
    · rw [Set.indicator_of_mem hs]
      exact ENNReal.ofReal_le_ofReal (le_trans (hdens s)
        (mul_le_mul_of_nonneg_left (phi_tail_le ht hs) (Real.exp_pos _).le))
    · rw [Set.indicator_of_notMem hs]
      exact zero_le
  unfold capTail
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle

theorem capTail_le_sixteenth {t : ℝ} (ht : 4 ≤ t) (hd : 5 ≤ d) {u : Point d}
    (hmap : (gamma0 d).map (lat d u) =
      volume.withDensity (fun s => ENNReal.ofReal (latDensity d s)))
    (hdens : ∀ s, latDensity d s ≤ Real.exp (5 / d) * phi s) : capTail d u t ≤ 1 / 16 := by
  have h := capTail_le (by linarith) hmap hdens
  have hd' : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have h5 : (5 : ℝ) / d ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hd'
  have ht2 : (16 : ℝ) ≤ t ^ 2 := by nlinarith
  have hexp : Real.exp (5 / d) * Real.exp (-t ^ 2 / 2) ≤ Real.exp (-7) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have h7 : Real.exp (-7) ≤ 1 / 128 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have h128 : (128 : ℝ) ≤ Real.exp 7 := by
      calc (128 : ℝ) = 2 ^ 7 := by norm_num
        _ ≤ Real.exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) h2 7
        _ = Real.exp 7 := by
          rw [← Real.exp_nat_mul]
          norm_num
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h128
  linarith

/-! ## The uniform law on the sphere -/

theorem sphereUnif_isProbabilityMeasure (hd : 1 ≤ d) : IsProbabilityMeasure (sphereUnif d) := by
  have hnt : Nontrivial (Point d) := by
    refine ⟨⟨EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ), 0, fun h => ?_⟩⟩
    have h1 : ‖EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)‖ = 1 := by simp
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  unfold sphereUnif
  exact cond_isProbabilityMeasure (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _))

/-! ## The expected number of queries -/

/-- The choice of the number of rounds: `q = max(1, ⌈10 T⌉)`. -/
theorem exists_rounds {T : ℝ} (hT : 0 ≤ T) :
    ∃ q : ℕ, (1 : ℝ) ≤ q ∧ 10 * T ≤ q ∧ (q : ℝ) ≤ 10 * T + 1 := by
  refine ⟨max 1 ⌈10 * T⌉₊, ?_, ?_, ?_⟩
  · exact_mod_cast le_max_left 1 ⌈10 * T⌉₊
  · exact le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 ⌈10 * T⌉₊)
  · rcases le_total ⌈10 * T⌉₊ 1 with h | h
    · rw [max_eq_left h]
      push_cast
      linarith
    · rw [max_eq_right h]
      exact (Nat.ceil_lt_add_one (by positivity)).le

/-- Corollary 8.11 for one pair `(t, d)`: `M` is any bound for the expected numbers of queries,
`p` stands for `p_d(t)`, and `h810` is the conclusion of Corollary 8.10 for the truncations. -/
theorem main_step {ϱ χ : ℝ → ℝ} {t : ℝ} (hd : 1 ≤ d) (A : WarmAlgorithm d)
    (ν₀ : Measure (Point d)) [IsProbabilityMeasure ν₀]
    (hVm : ∀ u : Point d, ‖u‖ = 1 → Measurable (capV ϱ χ d t u))
    (hTV : ∀ u : Point d, ‖u‖ = 1 →
      TVAtMost (outputLaw A (capV ϱ χ d t u) ν₀) (capPi ϱ χ d t u) (1 / 10))
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 16)
    (h810 : ∀ q : ℕ, 0.55 - (1.002 * q + 1) * p <
      ∫ u, ((capPi ϱ χ d t (u : Point d)).real (capSet d t (u : Point d)) -
        (outputLaw (trunc A q) (capV ϱ χ d t (u : Point d)) ν₀).real (capSet d t (u : Point d)))
        ∂sphereUnif d)
    {M : ℝ≥0∞} (hM : ∀ u : Point d, ‖u‖ = 1 → expectedQueries A (capV ϱ χ d t u) ν₀ ≤ M) :
    ENNReal.ofReal (1 / (50 * p)) ≤ M := by
  have := seedLaw_isProbabilityMeasure
  have := sphereUnif_isProbabilityMeasure hd
  by_cases hMtop : M = ⊤
  · rw [hMtop]
    exact le_top
  have hT0 : 0 ≤ M.toReal := ENNReal.toReal_nonneg
  obtain ⟨q, hq1, hq10, hqle⟩ := exists_rounds hT0
  have hq0 : (0 : ℝ) < q := by linarith
  -- Markov's inequality: `A` has not stopped after `q` rounds with probability at most `1/10`
  have hlate : ∀ u : Point d, ‖u‖ = 1 →
      (ν₀.prod seedLaw).real (late A (capV ϱ χ d t u) q) ≤ 1 / 10 := by
    intro u hu
    have h1 : (q : ℝ≥0∞) * (ν₀.prod seedLaw) (late A (capV ϱ χ d t u) q) ≤ M :=
      le_trans (mul_late_le A (measurable_firstOrderReply (hVm u hu)) ν₀ q) (hM u hu)
    have h2 := ENNReal.toReal_mono hMtop h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h2
    rw [measureReal_def]
    have h3 : (q : ℝ) * ((ν₀.prod seedLaw) (late A (capV ϱ χ d t u) q)).toReal ≤
        (q : ℝ) * (1 / 10) := by linarith
    exact le_of_mul_le_mul_left h3 hq0
  -- the integrand of Corollary 8.10 for the truncated algorithm is at most `1/5`
  have hpt : ∀ u : Metric.sphere (0 : Point d) 1,
      (capPi ϱ χ d t (u : Point d)).real (capSet d t (u : Point d)) -
        (outputLaw (trunc A q) (capV ϱ χ d t (u : Point d)) ν₀).real (capSet d t (u : Point d)) ≤
        1 / 5 := by
    intro u
    have hu : ‖(u : Point d)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hS := measurableSet_capSet d t (u : Point d)
    have h1 := (abs_le.mp (hTV _ hu _ hS)).1
    have h2 := outputLaw_sub_le A q (hVm _ hu) ν₀ hS
    have h3 := hlate _ hu
    linarith
  have hint : ∫ u, ((capPi ϱ χ d t (u : Point d)).real (capSet d t (u : Point d)) -
      (outputLaw (trunc A q) (capV ϱ χ d t (u : Point d)) ν₀).real (capSet d t (u : Point d)))
      ∂sphereUnif d ≤ 1 / 5 := by
    by_cases hf : Integrable (fun u : Metric.sphere (0 : Point d) 1 =>
        (capPi ϱ χ d t (u : Point d)).real (capSet d t (u : Point d)) -
          (outputLaw (trunc A q) (capV ϱ χ d t (u : Point d)) ν₀).real (capSet d t (u : Point d)))
        (sphereUnif d)
    · calc ∫ u, ((capPi ϱ χ d t (u : Point d)).real (capSet d t (u : Point d)) -
            (outputLaw (trunc A q) (capV ϱ χ d t (u : Point d)) ν₀).real
              (capSet d t (u : Point d))) ∂sphereUnif d
          ≤ ∫ _u : Metric.sphere (0 : Point d) 1, (1 / 5 : ℝ) ∂sphereUnif d :=
            integral_mono hf (integrable_const _) hpt
        _ = 1 / 5 := by rw [integral_const, probReal_univ, one_smul]
    · rw [integral_undef hf]
      norm_num
  have h := h810 q
  have hpq : 0.35 < (1.002 * q + 1) * p := by linarith
  have hppos : 0 < p := by
    rcases hp0.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at hpq
      norm_num at hpq
    · exact h0
  have hqp : (q : ℝ) * p ≤ (10 * M.toReal + 1) * p := mul_le_mul_of_nonneg_right hqle hp0
  have hTp : 1 ≤ M.toReal * (50 * p) := by nlinarith
  have hfin : 1 / (50 * p) ≤ M.toReal := by
    rw [div_le_iff₀ (by positivity)]
    exact hTp
  calc ENNReal.ofReal (1 / (50 * p)) ≤ ENNReal.ofReal M.toReal := ENNReal.ofReal_le_ofReal hfin
    _ = M := ENNReal.ofReal_toReal hMtop

end SampQueryLB.LSISampling.ExpectedQueries

open SampQueryLB.LSISampling SampQueryLB.LSISampling.ExpectedQueries

theorem solution (ϱ χ : ℝ → ℝ) (hϱ : IsMollifier ϱ) (hχ : IsRadialCutoff χ) :
    ∃ D : ℝ, 0 < D ∧ ∀ t : ℝ, 4 ≤ t → ∀ d : ℕ, D * t ^ 4 ≤ (d : ℝ) →
      ∀ (A : WarmAlgorithm d) (ν₀ : Measure (Point d)), IsProbabilityMeasure ν₀ →
        (∀ u : Point d, ‖u‖ = 1 →
          FiniteQueriesAS A (capV ϱ χ d t u) ν₀ ∧
          TVAtMost (outputLaw A (capV ϱ χ d t u) ν₀) (capPi ϱ χ d t u) (1 / 10)) →
        ∀ u₀ : Point d, ‖u₀‖ = 1 →
          ENNReal.ofReal (1 / (50 * capTail d u₀ t)) ≤
            ⨆ u : Metric.sphere (0 : Point d) 1,
              expectedQueries A (capV ϱ χ d t (u : Point d)) ν₀ := by
  obtain ⟨Db, -, hb⟩ := basic_properties ϱ χ hϱ hχ
  obtain ⟨D5, -, cm, -, cp, -, h5⟩ := lemma_8_5
  obtain ⟨D10, -, h10⟩ := corollary_8_10 ϱ χ hϱ hχ
  refine ⟨max (max Db D5) (max D10 1), lt_max_of_lt_right (lt_max_of_lt_right one_pos),
    fun t ht d hd A ν₀ hν₀ hA u₀ hu₀ => ?_⟩
  have ht4 : (256 : ℝ) ≤ t ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) ht 4
    norm_num at h
    exact h
  have ht0 : (0 : ℝ) ≤ t ^ 4 := by positivity
  have hdb : Db * t ^ 4 ≤ (d : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right
      (le_trans (le_max_left Db D5) (le_max_left _ _)) ht0) hd
  have hd5 : D5 * t ^ 4 ≤ (d : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right
      (le_trans (le_max_right Db D5) (le_max_left _ _)) ht0) hd
  have hd10 : D10 * t ^ 4 ≤ (d : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right
      (le_trans (le_max_left D10 1) (le_max_right _ _)) ht0) hd
  have hd256 : (256 : ℝ) ≤ d := by
    have h := mul_le_mul_of_nonneg_right
      (le_trans (le_max_right D10 1) (le_max_right (max Db D5) _)) ht0
    linarith
  have hdnat : 5 ≤ d := by
    have h : (5 : ℝ) ≤ d := by linarith
    exact_mod_cast h
  obtain ⟨hmap, hdens, -, -, -⟩ := h5 t ht d hd5 u₀ hu₀
  exact main_step (by omega) A ν₀ (fun u hu => (hb t ht d hdb u hu).1.continuous.measurable)
    (fun u hu => (hA u hu).2) measureReal_nonneg (capTail_le_sixteenth ht hdnat hmap hdens)
    (fun q => (h10 t ht d hd10 (trunc A q) ν₀ hν₀ q
      (fun u _ => ae_of_all _ fun p => trunc_numQueries_le A q _ p.1 p.2) u₀ hu₀).1)
    (fun u hu => le_iSup (fun u : Metric.sphere (0 : Point d) 1 =>
      expectedQueries A (capV ϱ χ d t (u : Point d)) ν₀) ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩)
