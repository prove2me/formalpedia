-- Prove2me | solution 1 for SampQueryLB.LSISampling.proposition_8_8
-- status  : ACCEPTED   (prove)
-- author  : @Huanjian Zhou
-- created : 2026-11-30T08:33:20.10065+00:00
-- url     : https://prove2.me/submissions/a9805818-88cf-4a60-b761-4f5366678c59

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery
import Definitions.hex_06.hex_46.Def_SampQueryLB_WarmSLC_Model
import Definitions.hex_1a.hex_c0.Def_SampQueryLB_LSISampling_Inequalities
import Definitions.hex_ed.hex_7b.Def_SampQueryLB_WarmSLC_Experiments
import Definitions.hex_e9.hex_c2.Def_SampQueryLB_LSISampling_HiddenCap
import Theorems.hex_62.hex_14.Thm_SampQueryLB_LSISampling_basic_properties
import Theorems.hex_d9.hex_2a.Thm_SampQueryLB_LSISampling_lemma_8_5

/-!
# Proposition 8.8 — the output fails the cap test

Zhou, Suzuki, *Towards the Query Complexity of Sampling under Strong Log-Concavity and
Log-Sobolev Inequalities*, arXiv:2611.05813, §8.3, Proposition 8.8.

Let `μ = ν₀ ⊗ Unif[0,1]` be the law of the algorithm's randomness `p = (x_init, ω)`, `σ` the
uniform law on the sphere, `B(x) = (3/4)‖x‖²`, `T_u = {|s_u| ≥ t}` and `w = η/t`.

* **Reference run.** The run on `B` does not involve `u`. Its `i`-th query `Y_i(p)`, the output
  `O_n(p)` it would give when stopping after `n` rounds, and the event `F_n` that it stops for
  the first time after `n` rounds are Borel in `p`.
* **Coupling.** By (85) the oracles of `V_u` and `B` agree outside the perturbation region
  `{√d/2 < ‖y‖ < 6√d/5, |s_u(y)| > t - w}`. If no `Y_i(p)`, `i < q`, lies in it, the two
  histories agree for `q` rounds; if moreover the run on `V_u` makes at most `q` queries, it
  stops when the reference run does, at some `n ≤ q`, and its output is `O_n(p)`.
* **Duality.** By polar coordinates the direction of a `γ_0`-point is uniform on the sphere, and
  `s_u(y) = s_{y/‖y‖}(x)` when `u = x/‖x‖`. Hence `σ{u : |s_u(y)| ≥ a} ≤ p_d(a)` for every `y`
  and `a > 0`, where Lemma 8.5 shows that `p_d(a)` does not depend on the direction.
* **Union bound.** Tonelli's theorem on `S^{d-1} × (ℝ^d × ℝ)` gives
  `∫ ρ_u(T_u) σ(du) ≤ q p_d(t - w) + p_d(t)`, and `p_d(t - w) ≤ 1.002 p_d(t)` by Lemma 8.5.

The constant is `D = max(D_b, D₅)`, the constants of (85) and of Lemma 8.5.
-/

open MeasureTheory ProbabilityTheory OAI.LogConcaveSampling SampQueryLB.WarmSLC
open scoped ENNReal ContDiff RealInnerProductSpace Topology

namespace SampQueryLB.LSISampling.CapTest

open SampQueryLB.LSISampling

/-! ## The reference run -/

variable {d : ℕ}

/-- The query of round `i` in the run on `B`, as a function of the initial sample and the seed. -/
noncomputable def refQuery (A : WarmAlgorithm d) (B : Point d → ℝ) (i : ℕ) (p : Point d × ℝ) : Point d :=
  A.query i (p, A.history B p.1 p.2 i)

/-- The output the run on `B` would produce if it stopped after `n` rounds. -/
noncomputable def refOut (A : WarmAlgorithm d) (B : Point d → ℝ) (n : ℕ) (p : Point d × ℝ) : Point d :=
  A.out n (p, A.history B p.1 p.2 n)

/-- The run on `B` stops for the first time after `n` rounds. -/
def firstStop (A : WarmAlgorithm d) (B : Point d → ℝ) (n : ℕ) : Set (Point d × ℝ) :=
  {p | A.Stops B p.1 p.2 n ∧ ∀ k < n, ¬A.Stops B p.1 p.2 k}

theorem history_succ (A : WarmAlgorithm d) (V : Point d → ℝ) (x : Point d) (w : ℝ) (t : ℕ) :
    A.history V x w (t + 1) = fun i : Fin (t + 1) =>
      if h : (i : ℕ) < t then A.history V x w t ⟨i, h⟩
      else (A.query t ((x, w), A.history V x w t),
        firstOrderReply V (A.query t ((x, w), A.history V x w t))) := rfl

/-- Two potentials whose oracles agree at the first `k` queries of the run on `B` produce the same
history of `k` rounds. -/
theorem history_congr (A : WarmAlgorithm d) {V B : Point d → ℝ} {x : Point d} {w : ℝ} (k : ℕ)
    (h : ∀ i < k, firstOrderReply V (A.query i ((x, w), A.history B x w i)) =
      firstOrderReply B (A.query i ((x, w), A.history B x w i))) :
    A.history V x w k = A.history B x w k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ih' := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    rw [history_succ, history_succ, ih', h k (Nat.lt_succ_self k)]

theorem stops_congr (A : WarmAlgorithm d) {V B : Point d → ℝ} {x : Point d} {w : ℝ} {k : ℕ}
    (h : A.history V x w k = A.history B x w k) : A.Stops V x w k ↔ A.Stops B x w k := by
  unfold WarmAlgorithm.Stops
  rw [h]

/-- If the oracles of `V` and `B` agree at the first `q` queries of the run on `B` and the run on
`V` makes at most `q` queries, then the run on `B` stops for the first time after some `n ≤ q`
rounds, and the output on `V` is the output of the run on `B` at that round. -/
theorem output_eq_refOut (A : WarmAlgorithm d) {V B : Point d → ℝ} {p : Point d × ℝ} {q : ℕ}
    (hrep : ∀ i < q, firstOrderReply V (refQuery A B i p) = firstOrderReply B (refQuery A B i p))
    (hN : A.numQueries V p.1 p.2 ≤ (q : ℕ∞)) :
    ∃ n ≤ q, p ∈ firstStop A B n ∧ A.output V p.1 p.2 = refOut A B n p := by
  classical
  have hh : ∀ k ≤ q, A.history V p.1 p.2 k = A.history B p.1 p.2 k := fun k hk =>
    history_congr A k fun i hi => hrep i (lt_of_lt_of_le hi hk)
  by_cases hex : ∃ t, A.Stops V p.1 p.2 t
  · have hN' : ((Nat.find hex : ℕ) : ℕ∞) ≤ q := by
      have h1 := hN
      unfold WarmAlgorithm.numQueries at h1
      rwa [dif_pos hex] at h1
    have hn : Nat.find hex ≤ q := by exact_mod_cast hN'
    refine ⟨Nat.find hex, hn, ⟨?_, ?_⟩, ?_⟩
    · exact (stops_congr A (hh _ hn)).mp (Nat.find_spec hex)
    · intro k hk hstop
      exact Nat.find_min hex hk ((stops_congr A (hh k (le_trans hk.le hn))).mpr hstop)
    · unfold WarmAlgorithm.output refOut
      rw [dif_pos hex, hh _ hn]
  · exfalso
    unfold WarmAlgorithm.numQueries at hN
    rw [dif_neg hex] at hN
    exact (ENat.natCast_ne_top q) (top_le_iff.mp hN)

theorem firstStop_unique (A : WarmAlgorithm d) (B : Point d → ℝ) {p : Point d × ℝ} {n m : ℕ}
    (hn : p ∈ firstStop A B n) (hm : p ∈ firstStop A B m) : n = m := by
  rcases lt_trichotomy n m with h | h | h
  · exact absurd hn.1 (hm.2 n h)
  · exact h
  · exact absurd hm.1 (hn.2 m h)

/-! ## Measurability of the reference run -/

theorem measurable_history (A : WarmAlgorithm d) {B : Point d → ℝ}
    (hB : Measurable (firstOrderReply B)) (k : ℕ) :
    Measurable (fun p : Point d × ℝ => A.history B p.1 p.2 k) := by
  induction k with
  | zero => exact measurable_pi_iff.mpr fun i => i.elim0
  | succ k ih =>
    have hq : Measurable (fun p : Point d × ℝ => A.query k (p, A.history B p.1 p.2 k)) :=
      (A.query_measurable k).comp (measurable_id.prodMk ih)
    refine measurable_pi_iff.mpr fun i => ?_
    by_cases hi : (i : ℕ) < k
    · have e : (fun p : Point d × ℝ => A.history B p.1 p.2 (k + 1) i) =
          fun p => A.history B p.1 p.2 k ⟨i, hi⟩ := by
        funext p
        rw [history_succ]
        exact dif_pos hi
      rw [e]
      exact (measurable_pi_apply _).comp ih
    · have e : (fun p : Point d × ℝ => A.history B p.1 p.2 (k + 1) i) =
          fun p => (A.query k (p, A.history B p.1 p.2 k),
            firstOrderReply B (A.query k (p, A.history B p.1 p.2 k))) := by
        funext p
        rw [history_succ]
        exact dif_neg hi
      rw [e]
      exact hq.prodMk (hB.comp hq)

theorem measurable_refQuery (A : WarmAlgorithm d) {B : Point d → ℝ}
    (hB : Measurable (firstOrderReply B)) (i : ℕ) : Measurable (refQuery A B i) :=
  (A.query_measurable i).comp (measurable_id.prodMk (measurable_history A hB i))

theorem measurable_refOut (A : WarmAlgorithm d) {B : Point d → ℝ}
    (hB : Measurable (firstOrderReply B)) (n : ℕ) : Measurable (refOut A B n) :=
  (A.out_measurable n).comp (measurable_id.prodMk (measurable_history A hB n))

theorem measurableSet_stops (A : WarmAlgorithm d) {B : Point d → ℝ}
    (hB : Measurable (firstOrderReply B)) (k : ℕ) :
    MeasurableSet {p : Point d × ℝ | A.Stops B p.1 p.2 k} :=
  (measurable_id.prodMk (measurable_history A hB k)) (A.stop_measurable k)

theorem measurableSet_firstStop (A : WarmAlgorithm d) {B : Point d → ℝ}
    (hB : Measurable (firstOrderReply B)) (n : ℕ) : MeasurableSet (firstStop A B n) := by
  have e : firstStop A B n = {p : Point d × ℝ | A.Stops B p.1 p.2 n} ∩
      ⋂ k ∈ Finset.range n, {p : Point d × ℝ | A.Stops B p.1 p.2 k}ᶜ := by
    ext p
    simp [firstStop]
  rw [e]
  exact (measurableSet_stops A hB n).inter
    (Finset.measurableSet_biInter _ fun k _ => (measurableSet_stops A hB k).compl)

/-- The first-order oracle of any function is Borel measurable in the query. -/
theorem measurable_firstOrderReply {B : Point d → ℝ} (hB : Measurable B) :
    Measurable (firstOrderReply B) := by
  unfold firstOrderReply
  refine hB.prodMk ?_
  have h : gradient B = fun x => (InnerProductSpace.toDual ℝ (Point d)).symm (fderiv ℝ B x) := rfl
  rw [h]
  exact (InnerProductSpace.toDual ℝ (Point d)).symm.continuous.measurable.comp (measurable_fderiv ℝ B)

/-! ## The latitude and the base measure `γ_0` -/

theorem lat_eq (d : ℕ) (u x : Point d) : lat d u x = Real.sqrt d * (⟪u, x⟫ / ‖x‖) := by
  unfold lat
  split_ifs with h
  · simp [h]
  · rw [mul_div_assoc]

theorem measurable_lat_comp {α : Type*} [MeasurableSpace α] {f g : α → Point d}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun a => lat d (f a) (g a)) := by
  have h : (fun a => lat d (f a) (g a)) = fun a => Real.sqrt d * (⟪f a, g a⟫ / ‖g a‖) :=
    funext fun a => lat_eq d _ _
  rw [h]
  exact measurable_const.mul ((hf.inner hg).div hg.norm)

theorem measurable_lat (d : ℕ) (u : Point d) : Measurable (lat d u) :=
  measurable_lat_comp measurable_const measurable_id

theorem integral_exp_neg_baseB_pos (d : ℕ) : 0 < ∫ x : Point d, Real.exp (-baseB d x) := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Point d) (b := 3 / 4)
    (by norm_num)
  have heq : (fun x : Point d => Real.exp (-baseB d x)) =
      fun v : Point d => Real.exp (-(3 / 4 : ℝ) * ‖v‖ ^ 2) := by
    funext x
    unfold baseB
    rw [neg_mul]
  rw [heq, h]
  positivity

theorem integrable_exp_neg_baseB (d : ℕ) :
    Integrable (fun x : Point d => Real.exp (-baseB d x)) :=
  Integrable.of_integral_ne_zero (integral_exp_neg_baseB_pos d).ne'

theorem partition_baseB (d : ℕ) :
    partition (baseB d) = ENNReal.ofReal (∫ x : Point d, Real.exp (-baseB d x)) := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_baseB d)
    (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
  rfl

theorem gamma0_isProbabilityMeasure (d : ℕ) : IsProbabilityMeasure (gamma0 d) := by
  have h0 : partition (baseB d) ≠ 0 := by
    rw [partition_baseB]
    exact (ENNReal.ofReal_pos.mpr (integral_exp_neg_baseB_pos d)).ne'
  have htop : partition (baseB d) ≠ ⊤ := by
    rw [partition_baseB]
    exact ENNReal.ofReal_ne_top
  constructor
  unfold gamma0 gibbs
  rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel h0 htop

/-! ## Polar decomposition of `γ_0` -/

/-- The cone over a set of directions: the nonzero points whose direction lies in `S`. -/
def cone (d : ℕ) (S : Set (Metric.sphere (0 : Point d) 1)) : Set (Point d) :=
  Subtype.val '' ((fun z : ({0}ᶜ : Set (Point d)) =>
    (homeomorphUnitSphereProd (Point d) z).1) ⁻¹' S)

/-- The radial integral `∫_0^∞ r^{d-1} e^{-3r²/4} dr`. -/
noncomputable def radInt (d : ℕ) : ℝ≥0∞ :=
  ∫⁻ r : Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(3 / 4 * (r : ℝ) ^ 2)))
    ∂(Measure.volumeIoiPow (Module.finrank ℝ (Point d) - 1))

theorem cone_univ (d : ℕ) : cone d Set.univ = ({0}ᶜ : Set (Point d)) := by
  unfold cone
  rw [Set.preimage_univ, Set.image_univ, Subtype.range_coe]

theorem withDensity_cone {S : Set (Metric.sphere (0 : Point d) 1)} (hS : MeasurableSet S) :
    (volume.withDensity (gibbsDensity (baseB d))) (cone d S) =
      (volume : Measure (Point d)).toSphere S * radInt d := by
  have h0 : MeasurableSet ({0}ᶜ : Set (Point d)) := (measurableSet_singleton 0).compl
  have hT : MeasurableSet ((fun z : ({0}ᶜ : Set (Point d)) =>
      (homeomorphUnitSphereProd (Point d) z).1) ⁻¹' S) :=
    (measurable_fst.comp (homeomorphUnitSphereProd (Point d)).measurable) hS
  unfold cone
  rw [withDensity_apply _ (h0.subtype_image hT), ← setLIntegral_subtype h0,
    ← lintegral_indicator hT]
  have hpt : ∀ z : ({0}ᶜ : Set (Point d)),
      ((fun z : ({0}ᶜ : Set (Point d)) => (homeomorphUnitSphereProd (Point d) z).1) ⁻¹' S).indicator
          (fun z : ({0}ᶜ : Set (Point d)) => gibbsDensity (baseB d) (z : Point d)) z =
        S.indicator 1 (homeomorphUnitSphereProd (Point d) z).1 *
          ENNReal.ofReal (Real.exp (-(3 / 4 *
            (((homeomorphUnitSphereProd (Point d) z).2 : Set.Ioi (0 : ℝ)) : ℝ) ^ 2))) := by
    intro z
    rw [homeomorphUnitSphereProd_apply_snd_coe]
    by_cases hz : (homeomorphUnitSphereProd (Point d) z).1 ∈ S
    · rw [Set.indicator_of_mem (show z ∈ (fun z : ({0}ᶜ : Set (Point d)) =>
        (homeomorphUnitSphereProd (Point d) z).1) ⁻¹' S from hz), Set.indicator_of_mem hz,
        Pi.one_apply, one_mul]
      rfl
    · rw [Set.indicator_of_notMem (show z ∉ (fun z : ({0}ᶜ : Set (Point d)) =>
        (homeomorphUnitSphereProd (Point d) z).1) ⁻¹' S from hz), Set.indicator_of_notMem hz,
        zero_mul]
  rw [lintegral_congr hpt]
  rw [(Measure.measurePreserving_homeomorphUnitSphereProd
    (volume : Measure (Point d))).lintegral_comp_emb (Homeomorph.measurableEmbedding _)
    (fun y : Metric.sphere (0 : Point d) 1 × Set.Ioi (0 : ℝ) =>
      S.indicator 1 y.1 * ENNReal.ofReal (Real.exp (-(3 / 4 * (y.2 : ℝ) ^ 2))))]
  have hm1 : AEMeasurable (S.indicator (1 : Metric.sphere (0 : Point d) 1 → ℝ≥0∞))
      (volume : Measure (Point d)).toSphere := (measurable_one.indicator hS).aemeasurable
  have hm2 : AEMeasurable (fun r : Set.Ioi (0 : ℝ) =>
      ENNReal.ofReal (Real.exp (-(3 / 4 * (r : ℝ) ^ 2))))
      (Measure.volumeIoiPow (Module.finrank ℝ (Point d) - 1)) :=
    (Real.measurable_exp.comp
      (((measurable_subtype_coe.pow_const 2).const_mul _).neg)).ennreal_ofReal.aemeasurable
  rw [lintegral_prod_mul hm1 hm2, lintegral_indicator_one hS]
  rfl

theorem gamma0_cone {S : Set (Metric.sphere (0 : Point d) 1)} (hS : MeasurableSet S) :
    gamma0 d (cone d S) =
      (partition (baseB d))⁻¹ * ((volume : Measure (Point d)).toSphere S * radInt d) := by
  unfold gamma0 gibbs
  rw [Measure.smul_apply, smul_eq_mul, withDensity_cone hS]

theorem gamma0_compl_zero (hd : 1 ≤ d) : gamma0 d ({0}ᶜ : Set (Point d)) = 1 := by
  have := gamma0_isProbabilityMeasure d
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hvol : (volume : Measure (Point (m + 1))) {0} = 0 := measure_singleton 0
  have hz : gamma0 (m + 1) ({0} : Set (Point (m + 1))) = 0 := by
    unfold gamma0 gibbs
    rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ (measurableSet_singleton 0),
      setLIntegral_measure_zero _ _ hvol, mul_zero]
  rw [prob_compl_eq_one_sub (measurableSet_singleton 0), hz, tsub_zero]

/-- Under `γ_0` the direction `x/‖x‖` is uniform on the sphere. -/
theorem sphereUnif_eq_gamma0_cone (hd : 1 ≤ d) {S : Set (Metric.sphere (0 : Point d) 1)}
    (hS : MeasurableSet S) : sphereUnif d S = gamma0 d (cone d S) := by
  have h1 : (partition (baseB d))⁻¹ *
      ((volume : Measure (Point d)).toSphere Set.univ * radInt d) = 1 := by
    rw [← gamma0_cone MeasurableSet.univ, cone_univ, gamma0_compl_zero hd]
  have h2 : (partition (baseB d))⁻¹ * radInt d =
      ((volume : Measure (Point d)).toSphere Set.univ)⁻¹ :=
    ENNReal.eq_inv_of_mul_eq_one_left (by rw [← h1]; ring)
  unfold sphereUnif
  rw [cond_apply MeasurableSet.univ, Set.univ_inter, ← h2, gamma0_cone hS]
  ring

/-! ## Duality between the direction and the point -/

theorem lat_dir_eq (z : ({0}ᶜ : Set (Point d))) (y : Point d) :
    lat d ((homeomorphUnitSphereProd (Point d) z).1 : Point d) y =
      lat d (‖y‖⁻¹ • y) (z : Point d) := by
  rw [homeomorphUnitSphereProd_apply_fst_coe, lat_eq, lat_eq, real_inner_smul_left,
    real_inner_smul_left, real_inner_comm (z : Point d) y]
  ring

theorem sphereUnif_lat_le (hd : 1 ≤ d) (y : Point d) (a : ℝ) :
    sphereUnif d {u : Metric.sphere (0 : Point d) 1 | a ≤ |lat d (u : Point d) y|} ≤
      gamma0 d {x | a ≤ |lat d (‖y‖⁻¹ • y) x|} := by
  have hS : MeasurableSet
      {u : Metric.sphere (0 : Point d) 1 | a ≤ |lat d (u : Point d) y|} :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp (measurable_lat_comp measurable_subtype_coe measurable_const))
  rw [sphereUnif_eq_gamma0_cone hd hS]
  refine measure_mono ?_
  rintro _ ⟨z, hz, rfl⟩
  show a ≤ |lat d (‖y‖⁻¹ • y) (z : Point d)|
  rw [← lat_dir_eq z y]
  exact hz

theorem gamma0_cap_eq {u : Point d}
    (hmap : (gamma0 d).map (lat d u) =
      volume.withDensity (fun s => ENNReal.ofReal (latDensity d s))) (a : ℝ) :
    gamma0 d {x | a ≤ |lat d u x|} =
      (volume.withDensity (fun s => ENNReal.ofReal (latDensity d s))) {s : ℝ | a ≤ |s|} := by
  rw [← hmap, Measure.map_apply (measurable_lat d u)
    (measurableSet_le measurable_const measurable_abs)]
  rfl

theorem ofReal_capTail (u : Point d) (a : ℝ) :
    ENNReal.ofReal (capTail d u a) = gamma0 d {x | a ≤ |lat d u x|} := by
  have := gamma0_isProbabilityMeasure d
  unfold capTail
  exact ofReal_measureReal (measure_ne_top _ _)

/-- For a fixed point `y`, the uniform measure of the directions `u` with `|s_u(y)| ≥ a` is at
most `p_d(a)`. -/
theorem sphereUnif_cap_le (hd : 1 ≤ d)
    (hmap : ∀ u : Point d, ‖u‖ = 1 → (gamma0 d).map (lat d u) =
      volume.withDensity (fun s => ENNReal.ofReal (latDensity d s)))
    {u₀ : Point d} (hu₀ : ‖u₀‖ = 1) (y : Point d) {a : ℝ} (ha : 0 < a) :
    sphereUnif d {u : Metric.sphere (0 : Point d) 1 | a ≤ |lat d (u : Point d) y|} ≤
      ENNReal.ofReal (capTail d u₀ a) := by
  by_cases hy : y = 0
  · have he : {u : Metric.sphere (0 : Point d) 1 | a ≤ |lat d (u : Point d) y|} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun u hu => ?_
      have hu' : a ≤ |lat d (u : Point d) y| := hu
      rw [hy, lat_eq, inner_zero_right, zero_div, mul_zero, abs_zero] at hu'
      linarith
    rw [he, measure_empty]
    exact zero_le
  · have hn : ‖‖y‖⁻¹ • y‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
    calc sphereUnif d {u : Metric.sphere (0 : Point d) 1 | a ≤ |lat d (u : Point d) y|}
        ≤ gamma0 d {x | a ≤ |lat d (‖y‖⁻¹ • y) x|} := sphereUnif_lat_le hd y a
      _ = gamma0 d {x | a ≤ |lat d u₀ x|} := by
          rw [gamma0_cap_eq (hmap _ hn), gamma0_cap_eq (hmap _ hu₀)]
      _ = ENNReal.ofReal (capTail d u₀ a) := (ofReal_capTail u₀ a).symm

/-! ## The bad events -/

/-- The perturbation region of the direction `u`: the shell points with `|s_u| > t - w`. -/
def capRegion (d : ℕ) (t : ℝ) (u : Point d) : Set (Point d) :=
  {y | ‖y‖ ∈ Set.Ioo (Real.sqrt d / 2) (6 * Real.sqrt d / 5) ∧ t - capWidth t < |lat d u y|}

/-- The pairs (direction, randomness) for which the `i`-th reference query lies in the
perturbation region of the direction. -/
def hitSet (A : WarmAlgorithm d) (t : ℝ) (i : ℕ) :
    Set (Metric.sphere (0 : Point d) 1 × (Point d × ℝ)) :=
  {z | refQuery A (baseB d) i z.2 ∈ capRegion d t (z.1 : Point d)}

/-- The pairs (direction, randomness) for which the reference run stops within `q` rounds with an
output in the cap of the direction. -/
def refCapSet (A : WarmAlgorithm d) (t : ℝ) (q : ℕ) :
    Set (Metric.sphere (0 : Point d) 1 × (Point d × ℝ)) :=
  {z | ∃ n ∈ Finset.range (q + 1), z.2 ∈ firstStop A (baseB d) n ∧
    refOut A (baseB d) n z.2 ∈ capSet d t (z.1 : Point d)}

theorem measurable_reply_baseB (d : ℕ) : Measurable (firstOrderReply (baseB d)) := by
  refine measurable_firstOrderReply ?_
  show Measurable (fun x : Point d => 3 / 4 * ‖x‖ ^ 2)
  exact (measurable_norm.pow_const 2).const_mul _

theorem measurableSet_hitSet (A : WarmAlgorithm d) (t : ℝ) (i : ℕ) :
    MeasurableSet (hitSet A t i) := by
  have hq : Measurable (fun z : Metric.sphere (0 : Point d) 1 × (Point d × ℝ) =>
      refQuery A (baseB d) i z.2) :=
    (measurable_refQuery A (measurable_reply_baseB d) i).comp measurable_snd
  have hu : Measurable (fun z : Metric.sphere (0 : Point d) 1 × (Point d × ℝ) =>
      (z.1 : Point d)) := measurable_subtype_coe.comp measurable_fst
  exact (hq.norm measurableSet_Ioo).inter
    (measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (measurable_lat_comp hu hq)))

theorem measurableSet_refCapSet (A : WarmAlgorithm d) (t : ℝ) (q : ℕ) :
    MeasurableSet (refCapSet A t q) := by
  have hu : Measurable (fun z : Metric.sphere (0 : Point d) 1 × (Point d × ℝ) =>
      (z.1 : Point d)) := measurable_subtype_coe.comp measurable_fst
  have e : refCapSet A t q = ⋃ n ∈ Finset.range (q + 1),
      ({z : Metric.sphere (0 : Point d) 1 × (Point d × ℝ) | z.2 ∈ firstStop A (baseB d) n} ∩
        {z | t ≤ |lat d (z.1 : Point d) (refOut A (baseB d) n z.2)|}) := by
    ext z
    constructor
    · rintro ⟨n, hn, h1, h2⟩
      exact Set.mem_iUnion₂.mpr ⟨n, hn, h1, h2⟩
    · intro hz
      obtain ⟨n, hn, h1, h2⟩ := Set.mem_iUnion₂.mp hz
      exact ⟨n, hn, h1, h2⟩
  rw [e]
  refine Finset.measurableSet_biUnion _ fun n _ => ?_
  have ho : Measurable (fun z : Metric.sphere (0 : Point d) 1 × (Point d × ℝ) =>
      refOut A (baseB d) n z.2) :=
    (measurable_refOut A (measurable_reply_baseB d) n).comp measurable_snd
  exact (measurable_snd (measurableSet_firstStop A (measurable_reply_baseB d) n)).inter
    (measurableSet_le measurable_const
      (continuous_abs.measurable.comp (measurable_lat_comp hu ho)))

/-! ## The coupling for a fixed direction -/

/-- If the output on `V_u` lies in the cap, then either the run on `V_u` makes more than `q`
queries, or a reference query enters the perturbation region, or the reference run stops within
`q` rounds with an output in the cap. -/
theorem preimage_cap_subset {ϱ χ : ℝ → ℝ} {t : ℝ} {q : ℕ} (A : WarmAlgorithm d)
    (u : Metric.sphere (0 : Point d) 1)
    (hagree : ∀ x : Point d,
      (‖x‖ ∉ Set.Ioo (Real.sqrt d / 2) (6 * Real.sqrt d / 5) ∨
        |lat d (u : Point d) x| ≤ t - capWidth t) →
      capV ϱ χ d t (u : Point d) x = baseB d x ∧
        gradient (capV ϱ χ d t (u : Point d)) x = gradient (baseB d) x) :
    (fun p : Point d × ℝ => A.output (capV ϱ χ d t (u : Point d)) p.1 p.2) ⁻¹'
        capSet d t (u : Point d) ⊆
      {p | ¬A.numQueries (capV ϱ χ d t (u : Point d)) p.1 p.2 ≤ (q : ℕ∞)} ∪
        ((⋃ i ∈ Finset.range q, Prod.mk u ⁻¹' hitSet A t i) ∪
          Prod.mk u ⁻¹' refCapSet A t q) := by
  intro p hp
  by_cases hN : A.numQueries (capV ϱ χ d t (u : Point d)) p.1 p.2 ≤ (q : ℕ∞)
  · right
    by_cases hhit : ∃ i < q, refQuery A (baseB d) i p ∈ capRegion d t (u : Point d)
    · left
      obtain ⟨i, hi, hmem⟩ := hhit
      exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hi, hmem⟩
    · right
      have hrep : ∀ i < q,
          firstOrderReply (capV ϱ χ d t (u : Point d)) (refQuery A (baseB d) i p) =
            firstOrderReply (baseB d) (refQuery A (baseB d) i p) := by
        intro i hi
        have hnot : refQuery A (baseB d) i p ∉ capRegion d t (u : Point d) :=
          fun h => hhit ⟨i, hi, h⟩
        have hcond : ‖refQuery A (baseB d) i p‖ ∉
              Set.Ioo (Real.sqrt d / 2) (6 * Real.sqrt d / 5) ∨
            |lat d (u : Point d) (refQuery A (baseB d) i p)| ≤ t - capWidth t := by
          by_contra hc
          rw [not_or, not_not, not_le] at hc
          exact hnot ⟨hc.1, hc.2⟩
        obtain ⟨h1, h2⟩ := hagree _ hcond
        unfold firstOrderReply
        rw [h1, h2]
      obtain ⟨n, hn, hfs, hout⟩ := output_eq_refOut A hrep hN
      have hp' : A.output (capV ϱ χ d t (u : Point d)) p.1 p.2 ∈ capSet d t (u : Point d) := hp
      rw [hout] at hp'
      exact ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hn), hfs, hp'⟩
  · left
    exact hN

theorem outputLaw_cap_le {ϱ χ : ℝ → ℝ} {t : ℝ} {q : ℕ} (A : WarmAlgorithm d)
    (ν₀ : Measure (Point d)) (u : Metric.sphere (0 : Point d) 1)
    (hagree : ∀ x : Point d,
      (‖x‖ ∉ Set.Ioo (Real.sqrt d / 2) (6 * Real.sqrt d / 5) ∨
        |lat d (u : Point d) x| ≤ t - capWidth t) →
      capV ϱ χ d t (u : Point d) x = baseB d x ∧
        gradient (capV ϱ χ d t (u : Point d)) x = gradient (baseB d) x)
    (hq : ∀ᵐ p ∂(ν₀.prod seedLaw),
      A.numQueries (capV ϱ χ d t (u : Point d)) p.1 p.2 ≤ (q : ℕ∞)) :
    outputLaw A (capV ϱ χ d t (u : Point d)) ν₀ (capSet d t (u : Point d)) ≤
      ∑ i ∈ Finset.range q, (ν₀.prod seedLaw) (Prod.mk u ⁻¹' hitSet A t i) +
        (ν₀.prod seedLaw) (Prod.mk u ⁻¹' refCapSet A t q) := by
  have hcap : MeasurableSet (capSet d t (u : Point d)) :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp (measurable_lat d (u : Point d)))
  have h1 : outputLaw A (capV ϱ χ d t (u : Point d)) ν₀ (capSet d t (u : Point d)) ≤
      (ν₀.prod seedLaw) ((fun p : Point d × ℝ =>
        A.output (capV ϱ χ d t (u : Point d)) p.1 p.2) ⁻¹' capSet d t (u : Point d)) := by
    unfold outputLaw
    by_cases hm : AEMeasurable (fun p : Point d × ℝ =>
        A.output (capV ϱ χ d t (u : Point d)) p.1 p.2) (ν₀.prod seedLaw)
    · rw [Measure.map_apply_of_aemeasurable hm hcap]
    · rw [Measure.map_of_not_aemeasurable hm]
      exact zero_le
  have h0 : (ν₀.prod seedLaw)
      {p | ¬A.numQueries (capV ϱ χ d t (u : Point d)) p.1 p.2 ≤ (q : ℕ∞)} = 0 := ae_iff.mp hq
  calc outputLaw A (capV ϱ χ d t (u : Point d)) ν₀ (capSet d t (u : Point d))
      ≤ (ν₀.prod seedLaw) ((fun p : Point d × ℝ =>
        A.output (capV ϱ χ d t (u : Point d)) p.1 p.2) ⁻¹' capSet d t (u : Point d)) := h1
    _ ≤ (ν₀.prod seedLaw)
          ({p | ¬A.numQueries (capV ϱ χ d t (u : Point d)) p.1 p.2 ≤ (q : ℕ∞)} ∪
            ((⋃ i ∈ Finset.range q, Prod.mk u ⁻¹' hitSet A t i) ∪
              Prod.mk u ⁻¹' refCapSet A t q)) := measure_mono (preimage_cap_subset A u hagree)
    _ ≤ (ν₀.prod seedLaw)
            {p | ¬A.numQueries (capV ϱ χ d t (u : Point d)) p.1 p.2 ≤ (q : ℕ∞)} +
          ((ν₀.prod seedLaw) (⋃ i ∈ Finset.range q, Prod.mk u ⁻¹' hitSet A t i) +
            (ν₀.prod seedLaw) (Prod.mk u ⁻¹' refCapSet A t q)) :=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
    _ ≤ ∑ i ∈ Finset.range q, (ν₀.prod seedLaw) (Prod.mk u ⁻¹' hitSet A t i) +
          (ν₀.prod seedLaw) (Prod.mk u ⁻¹' refCapSet A t q) := by
        rw [h0, zero_add]
        exact add_le_add (measure_biUnion_finset_le _ _) le_rfl

/-! ## Averaging over the direction -/

theorem lintegral_section_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {σ : Measure α} {μ : Measure β} [SFinite σ] [IsProbabilityMeasure μ] {S : Set (α × β)}
    (hS : MeasurableSet S) {c : ℝ≥0∞} (h : ∀ p, σ ((fun u => (u, p)) ⁻¹' S) ≤ c) :
    ∫⁻ u, μ (Prod.mk u ⁻¹' S) ∂σ ≤ c := by
  rw [← Measure.prod_apply hS, Measure.prod_apply_symm hS]
  calc ∫⁻ p, σ ((fun u => (u, p)) ⁻¹' S) ∂μ ≤ ∫⁻ _p, c ∂μ := lintegral_mono h
    _ = c := by rw [lintegral_const, measure_univ, mul_one]

theorem seedLaw_isProbabilityMeasure : IsProbabilityMeasure seedLaw := by
  constructor
  unfold seedLaw
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  simp

theorem capWidth_lt {t : ℝ} (ht : 4 ≤ t) : 0 < t - capWidth t := by
  have h1 : capWidth t ≤ 1 / 1000 := by
    unfold capWidth eta
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

theorem hitSet_section_le {t : ℝ} (ht : 4 ≤ t) (hd : 1 ≤ d)
    (hmap : ∀ u : Point d, ‖u‖ = 1 → (gamma0 d).map (lat d u) =
      volume.withDensity (fun s => ENNReal.ofReal (latDensity d s)))
    {u₀ : Point d} (hu₀ : ‖u₀‖ = 1) (A : WarmAlgorithm d) (i : ℕ) (p : Point d × ℝ) :
    sphereUnif d ((fun u : Metric.sphere (0 : Point d) 1 => (u, p)) ⁻¹' hitSet A t i) ≤
      ENNReal.ofReal (capTail d u₀ (t - capWidth t)) := by
  refine le_trans (measure_mono ?_)
    (sphereUnif_cap_le hd hmap hu₀ (refQuery A (baseB d) i p) (capWidth_lt ht))
  intro u hu
  exact hu.2.le

theorem refCapSet_section_le {t : ℝ} (ht : 4 ≤ t) (hd : 1 ≤ d)
    (hmap : ∀ u : Point d, ‖u‖ = 1 → (gamma0 d).map (lat d u) =
      volume.withDensity (fun s => ENNReal.ofReal (latDensity d s)))
    {u₀ : Point d} (hu₀ : ‖u₀‖ = 1) (A : WarmAlgorithm d) (q : ℕ) (p : Point d × ℝ) :
    sphereUnif d ((fun u : Metric.sphere (0 : Point d) 1 => (u, p)) ⁻¹' refCapSet A t q) ≤
      ENNReal.ofReal (capTail d u₀ t) := by
  by_cases hex : ∃ n, p ∈ firstStop A (baseB d) n
  · obtain ⟨n₀, hn₀⟩ := hex
    refine le_trans (measure_mono ?_)
      (sphereUnif_cap_le hd hmap hu₀ (refOut A (baseB d) n₀ p) (by linarith))
    rintro u ⟨n, -, hn, hcap⟩
    have hnn : n₀ = n := firstStop_unique A (baseB d) hn₀ hn
    subst hnn
    exact hcap
  · have he : (fun u : Metric.sphere (0 : Point d) 1 => (u, p)) ⁻¹' refCapSet A t q = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr ?_
      rintro u ⟨n, -, hn, -⟩
      exact hex ⟨n, hn⟩
    rw [he, measure_empty]
    exact zero_le

/-- The union bound: `E_U ρ_U(T_U) ≤ q p_d(t - w) + p_d(t)`. -/
theorem main_bound {ϱ χ : ℝ → ℝ} {t : ℝ} (ht : 4 ≤ t) (hd : 1 ≤ d)
    (hagree : ∀ u : Point d, ‖u‖ = 1 → ∀ x : Point d,
      (‖x‖ ∉ Set.Ioo (Real.sqrt d / 2) (6 * Real.sqrt d / 5) ∨ |lat d u x| ≤ t - capWidth t) →
      capV ϱ χ d t u x = baseB d x ∧ gradient (capV ϱ χ d t u) x = gradient (baseB d) x)
    (hmap : ∀ u : Point d, ‖u‖ = 1 → (gamma0 d).map (lat d u) =
      volume.withDensity (fun s => ENNReal.ofReal (latDensity d s)))
    (A : WarmAlgorithm d) (ν₀ : Measure (Point d)) [IsProbabilityMeasure ν₀] (q : ℕ)
    (hq : ∀ u : Point d, ‖u‖ = 1 →
      ∀ᵐ p ∂(ν₀.prod seedLaw), A.numQueries (capV ϱ χ d t u) p.1 p.2 ≤ (q : ℕ∞))
    {u₀ : Point d} (hu₀ : ‖u₀‖ = 1) :
    ∫⁻ u, outputLaw A (capV ϱ χ d t (u : Point d)) ν₀ (capSet d t (u : Point d))
        ∂sphereUnif d ≤
      q * ENNReal.ofReal (capTail d u₀ (t - capWidth t)) + ENNReal.ofReal (capTail d u₀ t) := by
  have := seedLaw_isProbabilityMeasure
  have : SFinite (sphereUnif d) := by
    unfold sphereUnif
    infer_instance
  have hnorm : ∀ u : Metric.sphere (0 : Point d) 1, ‖(u : Point d)‖ = 1 :=
    fun u => mem_sphere_zero_iff_norm.mp u.2
  calc ∫⁻ u, outputLaw A (capV ϱ χ d t (u : Point d)) ν₀ (capSet d t (u : Point d))
        ∂sphereUnif d
      ≤ ∫⁻ u, (∑ i ∈ Finset.range q, (ν₀.prod seedLaw) (Prod.mk u ⁻¹' hitSet A t i) +
          (ν₀.prod seedLaw) (Prod.mk u ⁻¹' refCapSet A t q)) ∂sphereUnif d :=
        lintegral_mono fun u =>
          outputLaw_cap_le A ν₀ u (hagree u (hnorm u)) (hq u (hnorm u))
    _ = ∑ i ∈ Finset.range q,
          ∫⁻ u, (ν₀.prod seedLaw) (Prod.mk u ⁻¹' hitSet A t i) ∂sphereUnif d +
        ∫⁻ u, (ν₀.prod seedLaw) (Prod.mk u ⁻¹' refCapSet A t q) ∂sphereUnif d := by
        rw [lintegral_add_right _ (measurable_measure_prodMk_left (measurableSet_refCapSet A t q)),
          lintegral_finsetSum _ fun i _ =>
            measurable_measure_prodMk_left (measurableSet_hitSet A t i)]
    _ ≤ ∑ _i ∈ Finset.range q, ENNReal.ofReal (capTail d u₀ (t - capWidth t)) +
          ENNReal.ofReal (capTail d u₀ t) :=
        add_le_add
          (Finset.sum_le_sum fun i _ => lintegral_section_le (measurableSet_hitSet A t i)
            (hitSet_section_le ht hd hmap hu₀ A i))
          (lintegral_section_le (measurableSet_refCapSet A t q)
            (refCapSet_section_le ht hd hmap hu₀ A q))
    _ = q * ENNReal.ofReal (capTail d u₀ (t - capWidth t)) + ENNReal.ofReal (capTail d u₀ t) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem final_bound {q : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ 1.002 * b) :
    (q : ℝ≥0∞) * ENNReal.ofReal a + ENNReal.ofReal b ≤
      ENNReal.ofReal ((1.002 * q + 1) * b) := by
  have h1 : (q : ℝ≥0∞) = ENNReal.ofReal (q : ℝ) := (ENNReal.ofReal_natCast q).symm
  rw [h1, ← ENNReal.ofReal_mul (Nat.cast_nonneg q),
    ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg q) ha) hb]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : (q : ℝ) * a ≤ q * (1.002 * b) := mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg q)
  linarith

end SampQueryLB.LSISampling.CapTest

open SampQueryLB.LSISampling SampQueryLB.LSISampling.CapTest

theorem solution (ϱ χ : ℝ → ℝ) (hϱ : IsMollifier ϱ) (hχ : IsRadialCutoff χ) :
    ∃ D : ℝ, 0 < D ∧ ∀ t : ℝ, 4 ≤ t → ∀ d : ℕ, D * t ^ 4 ≤ (d : ℝ) →
      ∀ (A : WarmAlgorithm d) (ν₀ : Measure (Point d)), IsProbabilityMeasure ν₀ → ∀ q : ℕ,
        (∀ u : Point d, ‖u‖ = 1 →
          ∀ᵐ p ∂(ν₀.prod seedLaw), A.numQueries (capV ϱ χ d t u) p.1 p.2 ≤ (q : ℕ∞)) →
        ∀ u₀ : Point d, ‖u₀‖ = 1 →
          ∫⁻ u, outputLaw A (capV ϱ χ d t (u : Point d)) ν₀ (capSet d t (u : Point d)) ∂sphereUnif d ≤
            ENNReal.ofReal ((1.002 * q + 1) * capTail d u₀ t) := by
  obtain ⟨Db, hDb, hbasic⟩ := basic_properties ϱ χ hϱ hχ
  obtain ⟨D5, -, cm, -, cp, -, h85⟩ := lemma_8_5
  refine ⟨max Db D5, lt_max_of_lt_left hDb, fun t ht d hd A ν₀ hν₀ q hq u₀ hu₀ => ?_⟩
  have ht0 : (0 : ℝ) < t ^ 4 := pow_pos (by linarith) 4
  have hdb : Db * t ^ 4 ≤ (d : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_left Db D5) ht0.le) hd
  have hd5 : D5 * t ^ 4 ≤ (d : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_right Db D5) ht0.le) hd
  have hd1 : 1 ≤ d := by
    have h : (0 : ℝ) < d := lt_of_lt_of_le (mul_pos hDb ht0) hdb
    exact Nat.one_le_iff_ne_zero.mpr fun h0 => by simp [h0] at h
  exact le_trans
    (main_bound ht hd1 (fun u hu => (hbasic t ht d hdb u hu).2.2.2)
      (fun u hu => (h85 t ht d hd5 u hu).1) A ν₀ q hq hu₀)
    (final_bound measureReal_nonneg measureReal_nonneg (h85 t ht d hd5 u₀ hu₀).2.2.2.2)
