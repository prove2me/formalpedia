-- Prove2me | solution 1 for TemporalVoter.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @holgerdell
-- created : 2026-12-04T10:45:31.065544+00:00
-- url     : https://prove2.me/submissions/3092c602-463e-4f2f-a598-7e3457a6474f

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Definitions.hex_bd.hex_dd.Def_TemporalVoter_minoritySet
import Mathlib.Probability.Martingale.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory TemporalVoter Finset Preorder
open scoped Classical ENNReal

noncomputable section

set_option maxHeartbeats 1600000

private theorem voterLaw_probability {V : Type} [Fintype V] (T : TemporalGraph V) (k : ℕ)
    (state : V → Fin k) : IsProbabilityMeasure (voterLaw T k state) := by
  unfold voterLaw
  infer_instance

private theorem voterLaw_condExp_step {V : Type} [Fintype V] (T : TemporalGraph V) {k : ℕ}
    (state : V → Fin k) (t : ℕ) (f : (V → Fin k) → ℝ) :
    (voterLaw T k state)[fun ω => f (ω (t + 1)) | Filtration.piLE (X := fun _ : ℕ => V → Fin k) t]
      =ᵐ[voterLaw T k state] fun ω => ∫ y, f y ∂stepLaw T t (ω t) := by
  have := voterLaw_probability T k state
  have hf : Measurable f := measurable_of_finite _
  have heval : Measurable (fun ω : ℕ → V → Fin k => ω (t + 1)) := measurable_pi_apply _
  have hf_int : Integrable (fun ω => f (ω (t + 1))) (voterLaw T k state) :=
    (Integrable.of_finite (μ := (voterLaw T k state).map _) (f := f)).comp_measurable heval
  have hce := @Kernel.condExp_traj (fun _ => V → Fin k) (fun _ => inferInstance)
    (stepKernel T k) (fun _ => inferInstance) ℝ inferInstance inferInstance inferInstance
    0 t (Nat.zero_le t) (fun _ => state) (fun ω => f (ω (t + 1))) hf_int
  change (voterLaw T k state)[fun ω => f (ω (t + 1)) |
    Filtration.piLE (X := fun _ : ℕ => V → Fin k) t] =ᵐ[voterLaw T k state] _ at hce
  refine hce.trans (ae_of_all _ fun ω => ?_)
  let ρ := Kernel.traj (stepKernel T k) t (frestrictLe t ω)
  have hmap : ρ.map (fun ω => ω (t + 1)) = stepLaw T t (ω t) := by
    change (Kernel.traj (stepKernel T k) t (frestrictLe t ω)).map (fun ω => ω (t + 1)) = _
    rw [← Kernel.map_apply _ heval _ , Kernel.map_traj_succ_self]
    rfl
  have hi := integral_map (μ := ρ) heval.aemeasurable hf.aestronglyMeasurable
  rw [hmap] at hi
  exact hi.symm

private def zeroVote (q : Fin 2) : ℝ := if q = 0 then 1 else 0

private theorem vertexLaw_zero_vote {V : Type} [Fintype V] (T : TemporalGraph V) (t : ℕ)
    (state : V → Fin 2) (v : V) :
    (∫ q, zeroVote q ∂(vertexLaw T t state v).toMeasure) =
      (zeroVote (state v) + (∑ w ∈ (T.G t).neighborFinset v, zeroVote (state w)) / T.d v) / 2 := by
  let : MeasurableSpace V := ⊤
  have : DiscreteMeasurableSpace V := ⟨fun _ => trivial⟩
  have hstate : Measurable state := measurable_of_finite _
  let N := (T.G t).neighborFinset v
  have hd : 0 < T.d v := T.one_le_d v
  have hNcard : N.card = T.d v := by simp [N, T.degree_eq]
  have hN : N.Nonempty := card_pos.mp (hNcard.symm ▸ hd)
  have hs : MeasurableSet ({(0 : Fin 2)} : Set (Fin 2)) := MeasurableSet.singleton _
  have hind : zeroVote = ({(0 : Fin 2)} : Set (Fin 2)).indicator (fun _ => (1 : ℝ)) := by
    funext q
    simp [zeroVote, Set.indicator]
  have hi : (∫ q, zeroVote q ∂(vertexLaw T t state v).toMeasure) =
      ((vertexLaw T t state v).toMeasure {0}).toReal := by
    rw [hind, integral_indicator_const 1 hs, measureReal_def, smul_eq_mul, mul_one]
  rw [hi]
  let p (copy : Bool) : PMF (Fin 2) :=
    if copy then (if h : N.Nonempty then (PMF.uniformOfFinset N h).map state else PMF.pure (state v))
    else PMF.pure (state v)
  change (((PMF.uniformOfFintype Bool).bind p).toMeasure {0}).toReal = _
  have hu : (univ : Finset Bool) = {false, true} := by decide
  rw [PMF.toMeasure_bind_apply _ _ _ hs, tsum_fintype, hu, Finset.sum_pair Bool.false_ne_true]
  simp only [p, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, Bool.false_eq_true,
    if_false, if_true, dif_pos hN]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))
    (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  rw [PMF.toMeasure_pure_apply _ _ hs,
    PMF.toMeasure_map_apply _ _ _ hstate hs,
    PMF.toMeasure_uniformOfFinset_apply hN _ (hstate hs), ENNReal.toReal_div, hNcard]
  simp only [ENNReal.toReal_natCast]
  have hcard : ((N.filter fun w => w ∈ state ⁻¹' ({0} : Set (Fin 2))).card : ℝ) =
      ∑ w ∈ N, zeroVote (state w) := by
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : state w = 0 <;> simp [hw, zeroVote]
  rw [hcard]
  by_cases hv : state v = 0 <;> simp [zeroVote, hv] <;> ring

private def edgeSum {V : Type} [Fintype V] (T : TemporalGraph V) (t : ℕ) (f : V → V → ℝ) : ℝ :=
  ∑ v, ∑ w ∈ (T.G t).neighborFinset v, f v w

private theorem edgeSum_swap {V : Type} [Fintype V] (T : TemporalGraph V) (t : ℕ) (f : V → V → ℝ) :
    edgeSum T t (fun v w => f w v) = edgeSum T t f := by
  simp only [edgeSum, SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun w _ => by rw [SimpleGraph.adj_comm]

private def oneWay {V : Type} (S : Finset V) (v w : V) : ℝ :=
  if v ∈ S ∧ w ∉ S then 1 else 0

private theorem cut_as_oneWay {V : Type} [Fintype V] (T : TemporalGraph V) (t : ℕ) (S : Finset V) :
    T.cut t S = edgeSum T t (oneWay S) := by
  unfold TemporalGraph.cut SpectralSparsify.Decomp.cutEdges
  rw [Finset.card_filter, Nat.cast_sum]
  push_cast
  rw [Finset.sum_product' S Sᶜ (fun v w => (if (T.G t).Adj v w then 1 else 0 : ℝ))]
  have hs : Sᶜ = Finset.univ.filter (fun w => w ∉ S) := by ext w; simp
  rw [hs]
  simp only [edgeSum, SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter, oneWay]
  trans ∑ v : V, if v ∈ S then
    ∑ w : V, if w ∉ S then (if (T.G t).Adj v w then (1 : ℝ) else 0) else 0 else 0
  · rw [← Finset.sum_filter]
    simp
  · refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ S
    · simp only [hv, if_true, true_and]
      exact Finset.sum_congr rfl fun w _ => by split_ifs <;> rfl
    · simp [hv]

private theorem cut_compl {V : Type} [Fintype V] (T : TemporalGraph V) (t : ℕ) (S : Finset V) :
    T.cut t Sᶜ = T.cut t S := by
  rw [cut_as_oneWay, cut_as_oneWay, ← edgeSum_swap T t (oneWay S)]
  congr 1
  funext v w
  simp [oneWay, and_comm]

private def gap {V : Type} (x : V → Fin 2) (v w : V) : ℝ :=
  |zeroVote (x v) - zeroVote (x w)|

private theorem gap_as_oneWay {V : Type} [Fintype V] (x : V → Fin 2) (v w : V) :
    gap x v w = oneWay (opinionZeroSet x) v w + oneWay (opinionZeroSet x) w v := by
  by_cases hv : x v = 0 <;> by_cases hw : x w = 0 <;>
    norm_num [gap, zeroVote, oneWay, opinionZeroSet, hv, hw]

private theorem expected_flip {V : Type} [Fintype V] (T : TemporalGraph V) (t : ℕ)
    (x : V → Fin 2) (v : V) :
    ∫ y, |zeroVote (y v) - zeroVote (x v)| ∂stepLaw T t x =
      (∑ w ∈ (T.G t).neighborFinset v, gap x v w) / (2 * T.d v) := by
  let ν := stepLaw T t x
  have : IsProbabilityMeasure ν := inferInstance
  let f (y : V → Fin 2) := zeroVote (y v)
  let N := (T.G t).neighborFinset v
  have hmp := measurePreserving_eval (μ := fun v => (vertexLaw T t x v).toMeasure) v
  change MeasurePreserving (Function.eval v) ν (vertexLaw T t x v).toMeasure at hmp
  have hmap := integral_map (μ := ν) hmp.measurable.aemeasurable
    (measurable_of_finite zeroVote).aestronglyMeasurable
  rw [hmp.map_eq] at hmap
  have hmean : ∫ y, f y ∂ν = (zeroVote (x v) + (∑ w ∈ N, zeroVote (x w)) / T.d v) / 2 :=
    hmap.symm.trans (vertexLaw_zero_vote T t x v)
  have hd : (T.d v : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp (T.one_le_d v))
  have hN : (N.card : ℝ) = T.d v := by simp [N, T.degree_eq]
  by_cases hv : x v = 0
  · have hf (y : V → Fin 2) : |zeroVote (y v) - zeroVote (x v)| = 1 - f y := by
      by_cases hy : y v = 0 <;> norm_num [zeroVote, hv, hy, f]
    have hg (w : V) : gap x v w = 1 - zeroVote (x w) := by
      by_cases hw : x w = 0 <;> norm_num [gap, zeroVote, hv, hw]
    change (∫ y, |zeroVote (y v) - zeroVote (x v)| ∂ν) = _
    simp_rw [hf, hg]
    rw [integral_sub (integrable_const _) (Integrable.of_finite (f := f)), hmean,
      Finset.sum_sub_distrib]
    rw [show zeroVote (x v) = 1 from if_pos hv]
    simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
      Finset.sum_const, nsmul_eq_mul, mul_one]
    change 1 - (1 + (∑ w ∈ N, zeroVote (x w)) / T.d v) / 2 =
      ((N.card : ℝ) - ∑ w ∈ N, zeroVote (x w)) / (2 * T.d v)
    rw [hN]
    field_simp
    ring
  · have hf (y : V → Fin 2) : |zeroVote (y v) - zeroVote (x v)| = f y := by
      by_cases hy : y v = 0 <;> norm_num [zeroVote, hv, hy, f]
    have hg (w : V) : gap x v w = zeroVote (x w) := by
      by_cases hw : x w = 0 <;> norm_num [gap, zeroVote, hv, hw]
    change (∫ y, |zeroVote (y v) - zeroVote (x v)| ∂ν) = _
    simp_rw [hf, hg]
    rw [hmean]
    simp [zeroVote, hv]
    ring

private theorem centered_sum_moments {ι Ω : Type} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Finite Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ι → Ω → ℝ) (hind : iIndepFun X P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (s : Finset ι) :
    (∫ ω, ∑ i ∈ s, X i ω ∂P) = 0 ∧
      (∫ ω, (∑ i ∈ s, X i ω) ^ 2 ∂P) = ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂P ∧
      (∫ ω, (∑ i ∈ s, X i ω) ^ 3 ∂P) = ∑ i ∈ s, ∫ ω, X i ω ^ 3 ∂P := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    let Y (ω : Ω) : ℝ := ∑ j ∈ s, X j ω
    have hXY : IndepFun (X i) Y P := by
      have hsum : (∑ j ∈ s, X j) = Y := by
        funext ω
        simp [Y]
      rw [← hsum]
      exact (hind.indepFun_finsetSum_of_notMem (fun _ => measurable_of_finite _) hi).symm
    have hY : (∫ ω, Y ω ∂P) = 0 := ih.1
    have hsq : Measurable (fun z : ℝ => z ^ 2) := by fun_prop
    have hX₂Y : IndepFun (fun ω => X i ω ^ 2) Y P := hXY.comp hsq measurable_id
    have hXY₂ : IndepFun (X i) (fun ω => Y ω ^ 2) P := hXY.comp measurable_id hsq
    have hfact {f g : Ω → ℝ} (hfg : IndepFun f g P) : (∫ ω, f ω * g ω ∂P) =
        (∫ ω, f ω ∂P) * ∫ ω, g ω ∂P :=
      hfg.integral_fun_mul_eq_mul_integral (measurable_of_finite _).aestronglyMeasurable
        (measurable_of_finite _).aestronglyMeasurable
    have hcross : (∫ ω, X i ω * Y ω ∂P) = 0 := by rw [hfact hXY, hmean, zero_mul]
    have hcross₁ : (∫ ω, X i ω ^ 2 * Y ω ∂P) = 0 := by rw [hfact hX₂Y, hY, mul_zero]
    have hcross₂ : (∫ ω, X i ω * Y ω ^ 2 ∂P) = 0 := by rw [hfact hXY₂, hmean, zero_mul]
    simp only [Finset.sum_insert hi]
    change (∫ ω, (X i ω + Y ω) ∂P) = 0 ∧ _
    refine ⟨?_, ?_, ?_⟩
    · rw [integral_add Integrable.of_finite Integrable.of_finite, hmean, hY, zero_add]
    · have hpoly (ω : Ω) : (X i ω + Y ω) ^ 2 = X i ω ^ 2 + 2 * (X i ω * Y ω) + Y ω ^ 2 := by ring
      simp_rw [← show ∀ ω, Y ω = ∑ j ∈ s, X j ω from fun _ => rfl, hpoly]
      rw [integral_add Integrable.of_finite Integrable.of_finite,
        integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul, hcross, mul_zero,
        add_zero, ih.2.1]
    · have hpoly (ω : Ω) : (X i ω + Y ω) ^ 3 =
          X i ω ^ 3 + 3 * (X i ω ^ 2 * Y ω) + 3 * (X i ω * Y ω ^ 2) + Y ω ^ 3 := by ring
      simp_rw [← show ∀ ω, Y ω = ∑ j ∈ s, X j ω from fun _ => rfl, hpoly]
      rw [integral_add Integrable.of_finite Integrable.of_finite,
        integral_add Integrable.of_finite Integrable.of_finite,
        integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul, integral_const_mul,
        hcross₁, hcross₂, ih.2.2]
      simp

private theorem sqrt_one_add_taylor (x : ℝ) (hx : -1 ≤ x) :
    Real.sqrt (1 + x) ≤ 1 + x / 2 - x ^ 2 / 8 + x ^ 3 / 16 := by
  have hp : 0 ≤ 1 + x / 2 - x ^ 2 / 8 + x ^ 3 / 16 := by
    nlinarith [sq_nonneg (x + 1), sq_nonneg x]
  have hsq : 1 + x ≤ (1 + x / 2 - x ^ 2 / 8 + x ^ 3 / 16) ^ 2 := by
    nlinarith [sq_nonneg (x ^ 2), sq_nonneg (x - 2), sq_nonneg x, sq_nonneg (x * (x + 1))]
  calc
    Real.sqrt (1 + x) ≤ Real.sqrt ((1 + x / 2 - x ^ 2 / 8 + x ^ 3 / 16) ^ 2) :=
      Real.sqrt_le_sqrt hsq
    _ = _ := by rw [Real.sqrt_sq hp]

private theorem taylor_sqrt_mean_le {Ω : Type} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Finite Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (v : ℝ) (hv : 0 < v) (Z : Ω → ℝ) (hZ : ∀ ω, -v ≤ Z ω)
    (hmean : ∫ ω, Z ω ∂P = 0) (hthird : ∫ ω, Z ω ^ 3 ∂P ≤ 0) :
    (∫ ω, Real.sqrt (v + Z ω) ∂P) ≤
      Real.sqrt v - (∫ ω, Z ω ^ 2 ∂P) / (8 * Real.sqrt v ^ 3) := by
  let r := Real.sqrt v
  have hr : 0 < r := Real.sqrt_pos.mpr hv
  have hrv : v = r ^ 2 := (Real.sq_sqrt hv.le).symm
  let F (ω : Ω) := r + Z ω / (2 * r) - Z ω ^ 2 / (8 * r ^ 3) + Z ω ^ 3 / (16 * r ^ 5)
  have hb (ω : Ω) : Real.sqrt (v + Z ω) ≤ F ω := by
    have hx : -1 ≤ Z ω / v := (le_div_iff₀ hv).2 (by simpa using hZ ω)
    have he : v + Z ω = v * (1 + Z ω / v) := by field_simp
    rw [he, Real.sqrt_mul hv.le]
    refine (mul_le_mul_of_nonneg_left (sqrt_one_add_taylor _ hx) hr.le).trans_eq ?_
    dsimp only [F]
    rw [hrv]
    field_simp [hr.ne']
  refine (integral_mono Integrable.of_finite Integrable.of_finite hb).trans ?_
  simp only [F]
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite, integral_const,
    integral_div, integral_div, integral_div, hmean, zero_div, add_zero,
    probReal_univ, one_smul]
  have hd := div_nonpos_of_nonpos_of_nonneg hthird (show 0 ≤ 16 * r ^ 5 by positivity)
  linarith

private theorem bernoulli_integral {Ω : Type} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Finite Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Ω → ℝ) (hB : ∀ ω, B ω = 0 ∨ B ω = 1) (f : ℝ → ℝ) :
    (∫ ω, f (B ω) ∂P) = f 0 + (f 1 - f 0) * ∫ ω, B ω ∂P := by
  have he (ω : Ω) : f (B ω) = f 0 + (f 1 - f 0) * B ω := by
    rcases hB ω with h | h <;> rw [h] <;> ring
  simp_rw [he]
  rw [integral_add (integrable_const _) Integrable.of_finite, integral_const, integral_const_mul,
    probReal_univ, one_smul]

private theorem sqrt_tangent (u w : ℝ) (hu : 0 ≤ u) (hw : 0 < w) :
    Real.sqrt u ≤ Real.sqrt w + (u - w) / (2 * Real.sqrt w) := by
  let r := Real.sqrt w
  have hr : 0 < r := Real.sqrt_pos.mpr hw
  have hsq : r ^ 2 = w := Real.sq_sqrt hw.le
  have hmul : (Real.sqrt u - r) * (2 * r) ≤ u - w := by
    nlinarith [sq_nonneg (Real.sqrt u - r), Real.sq_sqrt hu]
  have := (le_div_iff₀ (show 0 < 2 * r by positivity)).2 hmul
  change Real.sqrt u ≤ r + (u - w) / (2 * r)
  linarith

private theorem sqrt_drift_of_flips {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Finite Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ι → Ω → ℝ) (hB : ∀ i ω, B i ω = 0 ∨ B i ω = 1) (hind : iIndepFun B P)
    (w : ι → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) (hw : ∀ i, δ ≤ w i)
    (s : Finset ι) (v q : ℝ) (hv : 0 < v) (hv_eq : v = ∑ i ∈ s, w i)
    (p : ι → ℝ) (hp_def : ∀ i, (∫ ω, B i ω ∂P) = p i) (hp₀ : ∀ i, 0 ≤ p i)
    (hp₁ : ∀ i, p i ≤ 1 / 2) (hq₁ : ∑ i ∈ s, w i * p i = q / 2)
    (hq₂ : ∑ i ∈ sᶜ, w i * p i = q / 2) :
    (∫ ω, Real.sqrt (v - (∑ i ∈ s, w i * B i ω) + ∑ i ∈ sᶜ, w i * B i ω) ∂P) ≤
      Real.sqrt v - δ / 32 * (q / Real.sqrt v ^ 3) := by
  let gain (ω : Ω) := ∑ i ∈ sᶜ, w i * B i ω
  let loss (ω : Ω) := ∑ i ∈ s, w i * B i ω
  let Y (ω : Ω) := v - loss ω + gain ω
  let Z (ω : Ω) := v - loss ω + q / 2
  have hw₀ (i : ι) : 0 ≤ w i := hδ.trans (hw i)
  have hflip (i : ι) (ω : Ω) : 0 ≤ B i ω ∧ B i ω ≤ 1 := by
    rcases hB i ω with h | h <;> simp [h]
  have hq : 0 ≤ q := by
    have hb : 0 ≤ ∑ i ∈ s, w i * p i := Finset.sum_nonneg fun i _ => mul_nonneg (hw₀ i) (hp₀ i)
    linarith
  have hloss (ω : Ω) : loss ω ≤ v := by
    rw [hv_eq]
    exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hw₀ i) (hflip i ω).2
  have hY (ω : Ω) : 0 ≤ Y ω :=
    add_nonneg (sub_nonneg.mpr (hloss ω))
      (Finset.sum_nonneg fun i _ => mul_nonneg (hw₀ i) (hflip i ω).1)
  have hmean (r : Finset ι) : (∫ ω, ∑ i ∈ r, w i * B i ω ∂P) = ∑ i ∈ r, w i * p i := by
    rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    simp_rw [integral_const_mul, hp_def]
  have hgain : (∫ ω, gain ω ∂P) = q / 2 := (hmean sᶜ).trans hq₂
  have hYmean : (∫ ω, Y ω ∂P) = v := by
    dsimp only [Y]
    rw [integral_add Integrable.of_finite Integrable.of_finite,
      integral_sub (integrable_const _) Integrable.of_finite, integral_const, probReal_univ,
      one_smul, hmean, hq₁, hgain]
    ring
  change (∫ ω, Real.sqrt (Y ω) ∂P) ≤ _
  rcases hq.eq_or_lt with hqzero | hqpos
  · rw [← hqzero, zero_div, mul_zero, sub_zero]
    refine (integral_mono Integrable.of_finite Integrable.of_finite
      (fun ω => sqrt_tangent (Y ω) v (hY ω) hv)).trans_eq ?_
    rw [integral_add (integrable_const _) Integrable.of_finite,
      integral_const, probReal_univ, one_smul, integral_div,
      integral_sub Integrable.of_finite (integrable_const _), integral_const,
      probReal_univ, one_smul, hYmean, sub_self, zero_div, add_zero]
  have hZ (ω : Ω) : 0 < Z ω := by
    dsimp [Z]
    linarith [hloss ω]
  let invSlope (ω : Ω) := (2 * Real.sqrt (Z ω))⁻¹
  have hindep : IndepFun (fun ω => gain ω - q / 2) invSlope P := by
    have h := hind.indepFun_finset sᶜ s disjoint_compl_left (fun _ => measurable_of_finite _)
    let l (x : ↥(sᶜ) → ℝ) : ℝ := (∑ i : ↥(sᶜ), w i * x i) - q / 2
    let r (x : s → ℝ) : ℝ := (2 * Real.sqrt (v - (∑ i : s, w i * x i) + q / 2))⁻¹
    have hsum (t : Finset ι) (ω : Ω) :
        (∑ i : t, w (i : ι) * B (i : ι) ω) = ∑ i ∈ t, w i * B i ω :=
      Finset.sum_coe_sort t (fun i => w i * B i ω)
    have hl : l ∘ (fun (ω : Ω) (i : ↥(sᶜ)) => B i ω) = (fun ω => gain ω - q / 2) := by
      funext ω
      dsimp only [l, Function.comp_apply, gain]
      rw [hsum]
    have hr : r ∘ (fun (ω : Ω) (i : s) => B i ω) = invSlope := by
      funext ω
      dsimp only [r, Function.comp_apply, invSlope, Z, loss]
      rw [hsum]
    rw [← hl, ← hr]
    exact h.comp (show Measurable l by dsimp [l]; fun_prop) (show Measurable r by dsimp [r]; fun_prop)
  have hgap (ω : Ω) : (Y ω - Z ω) / (2 * Real.sqrt (Z ω)) = (gain ω - q / 2) * invSlope ω := by
    rw [show Y ω - Z ω = gain ω - q / 2 from by dsimp [Y, Z]; ring]
    rfl
  have hEgap : (∫ ω, (Y ω - Z ω) / (2 * Real.sqrt (Z ω)) ∂P) = 0 := by
    simp_rw [hgap]
    rw [hindep.integral_fun_mul_eq_mul_integral (measurable_of_finite _).aestronglyMeasurable
      (measurable_of_finite _).aestronglyMeasurable]
    rw [integral_sub Integrable.of_finite (integrable_const _), integral_const, probReal_univ, one_smul,
      hgain, sub_self, zero_mul]
  have hreplace : (∫ ω, Real.sqrt (Y ω) ∂P) ≤ ∫ ω, Real.sqrt (Z ω) ∂P := by
    refine (integral_mono Integrable.of_finite Integrable.of_finite
      (fun ω => sqrt_tangent (Y ω) (Z ω) (hY ω) (hZ ω))).trans_eq ?_
    rw [integral_add Integrable.of_finite Integrable.of_finite, hEgap, add_zero]
  let X (i : ι) (ω : Ω) := w i * (p i - B i ω)
  have hXind : iIndepFun X P := hind.comp (fun i z => w i * (p i - z)) (fun _ => by fun_prop)
  have hXmean (i : ι) : (∫ ω, X i ω ∂P) = 0 := by
    dsimp only [X]
    rw [integral_const_mul, integral_sub (integrable_const _) Integrable.of_finite,
      integral_const, probReal_univ, one_smul, hp_def, sub_self, mul_zero]
  have heq (ω : Ω) : Z ω = v + ∑ i ∈ s, X i ω := by
    dsimp only [Z, loss, X]
    simp only [mul_sub, Finset.sum_sub_distrib, hq₁]
    ring
  have hX₂ (i : ι) : (∫ ω, X i ω ^ 2 ∂P) = w i ^ 2 * p i * (1 - p i) := by
    simpa only [X, hp_def] using (bernoulli_integral P (B i) (hB i)
      (fun z => (w i * (p i - z)) ^ 2)).trans (by rw [hp_def]; ring)
  have hX₃ (i : ι) : (∫ ω, X i ω ^ 3 ∂P) = w i ^ 3 * p i * (1 - p i) * (2 * p i - 1) := by
    simpa only [X, hp_def] using (bernoulli_integral P (B i) (hB i)
      (fun z => (w i * (p i - z)) ^ 3)).trans (by rw [hp_def]; ring)
  obtain ⟨hmeanX, hsecondX, hthirdX⟩ := centered_sum_moments P X hXind hXmean s
  have ht : (∫ ω, (∑ i ∈ s, X i ω) ^ 3 ∂P) ≤ 0 := by
    rw [hthirdX]
    apply Finset.sum_nonpos
    intro i _
    rw [hX₃]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (pow_nonneg (hw₀ i) _) (hp₀ i)) (by linarith [hp₁ i]))
      (by linarith [hp₁ i])
  have hs : δ * q / 4 ≤ (∫ ω, (∑ i ∈ s, X i ω) ^ 2 ∂P) := by
    rw [hsecondX]
    have he : δ * q / 4 = ∑ i ∈ s, (1 / 2) * δ * (w i * p i) := by
      simp_rw [← Finset.mul_sum, hq₁]
      ring
    rw [he]
    apply Finset.sum_le_sum
    intro i _
    rw [hX₂]
    have hwi := mul_le_mul_of_nonneg_right (hw i) (mul_nonneg (hw₀ i) (hp₀ i))
    calc
      (1 / 2) * δ * (w i * p i) ≤ (1 / 2) * (w i * (w i * p i)) :=
        by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hwi (by norm_num : (0 : ℝ) ≤ 1 / 2)
      _ = (w i ^ 2 * p i) * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hp₁ i]) (mul_nonneg (sq_nonneg _) (hp₀ i))
  refine hreplace.trans ?_
  simp_rw [heq]
  have hlow (ω : Ω) : -v ≤ ∑ i ∈ s, X i ω := by linarith [hZ ω, heq ω]
  refine (taylor_sqrt_mean_le P v hv (fun ω => ∑ i ∈ s, X i ω) hlow hmeanX ht).trans ?_
  have hd := div_le_div_of_nonneg_right hs (show 0 ≤ 8 * Real.sqrt v ^ 3 by positivity)
  have hrw : (δ * q / 4) / (8 * Real.sqrt v ^ 3) = δ / 32 * (q / Real.sqrt v ^ 3) := by ring
  rw [hrw] at hd
  linarith


private theorem weighted_flips_on_side {V : Type} [Fintype V] (T : TemporalGraph V) (t : ℕ)
    (x : V → Fin 2) (S : Finset V) (hS : S = opinionZeroSet x ∨ S = (opinionZeroSet x)ᶜ) :
    ∑ v ∈ S, (T.d v : ℝ) * (∫ y, |zeroVote (y v) - zeroVote (x v)| ∂stepLaw T t x) =
      T.cut t S / 2 := by
  have hgap (v w : V) : gap x v w = oneWay S v w + oneWay S w v := by
    rw [gap_as_oneWay]
    rcases hS with rfl | rfl
    · rfl
    · simp [oneWay, and_comm, add_comm]
  calc
    _ = (∑ v ∈ S, ∑ w ∈ (T.G t).neighborFinset v, gap x v w) / 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro v _
      rw [expected_flip]
      have hd : (T.d v : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp (T.one_le_d v))
      field_simp
    _ = T.cut t S / 2 := by
      rw [cut_as_oneWay, edgeSum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
      have hfilter : Finset.univ.filter (· ∈ S) = S := by ext v; simp
      have hsum : ∑ v ∈ (Finset.univ.filter (· ∈ S)), ∑ w ∈ (T.G t).neighborFinset v,
          oneWay S v w = ∑ v ∈ S, ∑ w ∈ (T.G t).neighborFinset v, gap x v w := by
        rw [hfilter]
        refine Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun w _ => ?_
        simp [hgap, oneWay, hv]
      have hzero : (∑ v ∈ (Finset.univ.filter (· ∉ S)), ∑ w ∈ (T.G t).neighborFinset v,
          oneWay S v w) = 0 := by
        apply Finset.sum_eq_zero
        intro v hv
        simp [oneWay, (Finset.mem_filter.mp hv).2]
      rw [hzero, add_zero, hsum]

private theorem one_step_sqrt {V : Type} [Fintype V] (T : TemporalGraph V) (t : ℕ)
    (x : V → Fin 2) (hs : minoritySet T x ≠ ∅) :
    ∫ y, psi T (minoritySet T y) ∂stepLaw T t x ≤
      psi T (minoritySet T x) - T.dmin / 32 * (T.cut t (minoritySet T x) / psi T (minoritySet T x) ^ 3) := by
  let P := stepLaw T t x
  let B (v : V) (y : V → Fin 2) := |zeroVote (y v) - zeroVote (x v)|
  let p (v : V) := ∫ y, B v y ∂P
  let S := minoritySet T x
  let w (v : V) : ℝ := T.d v
  have : IsProbabilityMeasure P := inferInstance
  have hB (v : V) (y : V → Fin 2) : B v y = 0 ∨ B v y = 1 := by
    by_cases h₁ : y v = 0 <;> by_cases h₂ : x v = 0 <;> norm_num [B, zeroVote, h₁, h₂]
  have hind : iIndepFun B P :=
    iIndepFun_pi (μ := fun v => (vertexLaw T t x v).toMeasure)
      (X := fun v z => |zeroVote z - zeroVote (x v)|) (fun _ => (measurable_of_finite _).aemeasurable)
  have hpp (v : V) : 0 ≤ p v := integral_nonneg fun _ => abs_nonneg _
  have hpl (v : V) : p v ≤ 1 / 2 := by
    rw [show p v = _ from expected_flip T t x v]
    have hd : 0 < (T.d v : ℝ) := by exact_mod_cast T.one_le_d v
    apply (div_le_iff₀ (by positivity : 0 < 2 * (T.d v : ℝ))).2
    calc
      _ ≤ ∑ _w ∈ (T.G t).neighborFinset v, (1 : ℝ) := by
        refine Finset.sum_le_sum fun u _ => ?_
        by_cases h₁ : x v = 0 <;> by_cases h₂ : x u = 0 <;> norm_num [gap, zeroVote, h₁, h₂]
      _ = _ := by simp [T.degree_eq]
  have hδ : 0 ≤ T.dmin := Real.iInf_nonneg fun _ => Nat.cast_nonneg _
  have hdmin (v : V) : T.dmin ≤ w v :=
    ciInf_le ⟨0, by rintro _ ⟨u, rfl⟩; exact Nat.cast_nonneg _⟩ v
  have hv : 0 < T.vol S := by
    obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    exact (by exact_mod_cast T.one_le_d v : (0 : ℝ) < T.d v).trans_le
      (Finset.single_le_sum (fun _ _ => Nat.cast_nonneg _) hv)
  have hS : S = opinionZeroSet x ∨ S = (opinionZeroSet x)ᶜ := by
    unfold S minoritySet
    split_ifs <;> simp
  have hS' : Sᶜ = opinionZeroSet x ∨ Sᶜ = (opinionZeroSet x)ᶜ := by
    rcases hS with h | h <;> simp [h]
  have hbal := weighted_flips_on_side T t x S hS
  have hbal' := weighted_flips_on_side T t x Sᶜ hS'
  rw [cut_compl] at hbal'
  let track (y : V → Fin 2) :=
    if T.vol (opinionZeroSet x) ≤ T.vol (opinionZeroSet x)ᶜ then opinionZeroSet y else (opinionZeroSet y)ᶜ
  have htrack (y : V → Fin 2) (v : V) :
      (if v ∈ track y then (1 : ℝ) else 0) = if v ∈ S then 1 - B v y else B v y := by
    by_cases h₀ : T.vol (opinionZeroSet x) ≤ T.vol (opinionZeroSet x)ᶜ <;>
      simp only [track, S, minoritySet, h₀, if_true, if_false] <;>
      by_cases h₁ : x v = 0 <;> by_cases h₂ : y v = 0 <;>
      norm_num [opinionZeroSet, B, zeroVote, h₁, h₂]
  have hvol (y : V → Fin 2) : T.vol (track y) =
      T.vol S - (∑ v ∈ S, w v * B v y) + ∑ v ∈ Sᶜ, w v * B v y := by
    calc
      T.vol (track y) = ∑ v, w v * (if v ∈ track y then 1 else 0) := by
        conv_lhs => unfold TemporalGraph.vol
        have hfilter : Finset.univ.filter (· ∈ track y) = track y := by ext v; simp
        conv_lhs => rw [← hfilter, Finset.sum_filter]
        exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp [w, *]
      _ = _ := by
        rw [← Finset.sum_add_sum_compl S]
        simp_rw [htrack]
        have hinside : ∑ v ∈ S, w v * (if v ∈ S then 1 - B v y else B v y) =
            ∑ v ∈ S, w v * (1 - B v y) :=
          Finset.sum_congr rfl fun v hv => by rw [if_pos hv]
        have hout : ∑ v ∈ Sᶜ, w v * (if v ∈ S then 1 - B v y else B v y) =
            ∑ v ∈ Sᶜ, w v * B v y :=
          Finset.sum_congr rfl fun v hv => by rw [if_neg (Finset.mem_compl.mp hv)]
        rw [hinside, hout]
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
        rfl
  have htrack_le (y : V → Fin 2) : psi T (minoritySet T y) ≤ Real.sqrt (T.vol (track y)) := by
    apply Real.sqrt_le_sqrt
    dsimp only [track, minoritySet]
    split_ifs <;> first | exact le_rfl | assumption | linarith
  refine (integral_mono Integrable.of_finite Integrable.of_finite htrack_le).trans ?_
  simp_rw [hvol]
  exact sqrt_drift_of_flips P B hB hind w T.dmin hδ hdmin S (T.vol S) (T.cut t S)
    hv rfl p (fun _ => rfl) hpp hpl hbal hbal'

theorem solution {V : Type} [Fintype V] (T : TemporalGraph V) (σ₀ : V → Fin 2) (t : ℕ)
    (h : ℕ → V → Fin 2) (hpos : 0 < voterLaw T 2 σ₀ (historyEvent t h))
    (hs : minoritySet T (h t) ≠ ∅) :
    ∫ ω, psi T (minoritySet T (ω (t + 1))) ∂(voterLaw T 2 σ₀)[|historyEvent t h] ≤
      psi T (minoritySet T (h t)) -
        T.dmin / 32 * (T.cut t (minoritySet T (h t)) / psi T (minoritySet T (h t)) ^ 3) := by
  let P := voterLaw T 2 σ₀
  let E := historyEvent t h
  let F := Filtration.piLE (X := fun _ : ℕ => V → Fin 2)
  let f (z : V → Fin 2) := psi T (minoritySet T z)
  have : IsProbabilityMeasure P := voterLaw_probability T 2 σ₀
  have hE : MeasurableSet[F t] E := by
    rw [Filtration.piLE_eq_comap_frestrictLe]
    refine ⟨{frestrictLe t h}, MeasurableSet.singleton _, ?_⟩
    ext ω
    change frestrictLe t ω = frestrictLe t h ↔ ∀ s ≤ t, ω s = h s
    constructor
    · exact fun he s hs' => congrFun he (⟨s, Finset.mem_Iic.2 hs'⟩ : ↥(Finset.Iic t))
    · intro he
      funext i
      exact he i (Finset.mem_Iic.mp i.2)
  have hE₀ := F.le t E hE
  have heval : Measurable (fun ω : ℕ → V → Fin 2 => ω (t + 1)) := measurable_pi_apply _
  have hfi : Integrable (fun ω => f (ω (t + 1))) P :=
    (Integrable.of_finite (μ := P.map _) (f := f)).comp_measurable heval
  have hstep : ∫ ω in E, f (ω (t + 1)) ∂P = (P E).toReal * (∫ y, f y ∂stepLaw T t (h t)) := by
    rw [← setIntegral_condExp (F.le t) hfi hE]
    have he := voterLaw_condExp_step T σ₀ t f
    rw [integral_congr_ae (ae_restrict_of_ae he)]
    rw [setIntegral_congr_fun hE₀ (g := fun _ => ∫ y, f y ∂stepLaw T t (h t))]
    · rw [setIntegral_const, smul_eq_mul, measureReal_def]
    · intro ω hω
      change (∫ y, f y ∂stepLaw T t (ω t)) = ∫ y, f y ∂stepLaw T t (h t)
      rw [hω t le_rfl]
  change (∫ ω, f (ω (t + 1)) ∂P[|E]) ≤ _
  simp only [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul]
  rw [hstep, ← mul_assoc, ← ENNReal.toReal_mul,
    ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top P E), ENNReal.toReal_one, one_mul]
  exact one_step_sqrt T t (h t) hs
