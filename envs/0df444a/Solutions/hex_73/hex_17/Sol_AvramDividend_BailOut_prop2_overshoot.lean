-- Prove2me | solution 1 for AvramDividend.BailOut.prop2_overshoot
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:45:09.039705+00:00
-- url     : https://prove2.me/submissions/34b13e61-e30c-49c7-90d2-51d5a586d184

import Mathlib
import Definitions.hex_86.hex_40.Def_AvramDividend_BailOut_SpectrallyNegativeLevy
import Definitions.hex_5b.hex_2b.Def_AvramDividend_BailOut_ScaleFunction
import Definitions.hex_d5.hex_85.Def_AvramDividend_BailOut_BarrierCandidates
import Theorems.hex_62.hex_0d.Thm_AvramDividend_BailOut_classical_bridge
import Theorems.hex_5b.hex_dd.Thm_AvramDividend_BailOut_scale_basic_facts
import Theorems.hex_90.hex_1c.Thm_Avram2004_EX_S_one_sided


open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.DFAux

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- Independence of increments from the past filtration gives mutually independent increments. -/
lemma hasIndepIncrements_of_filtration [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Adapted 𝓕 X)
    (hind : ∀ s t : ℝ≥0, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => X t ω - X s ω) inferInstance) (𝓕 s) P) :
    HasIndepIncrements X P := by
  intro n t ht
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  classical
  induction S using Finset.induction_on_max with
  | empty =>
    simp only [Finset.notMem_empty, iInter_of_empty, iInter_univ, Finset.prod_empty]
    exact measure_univ
  | insert m S hlt ih =>
    have hmS : m ∉ S := fun h => lt_irrefl _ (hlt m h)
    have ih' := ih (fun i hi => hsets i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert hmS, ← ih']
    rw [Finset.set_biInter_insert]
    -- the set built from earlier increments is 𝓕 (t m.castSucc)-measurable
    have hA : MeasurableSet[𝓕 (t m.castSucc)]
        (⋂ i ∈ S, (fun ω => X (t i.succ) ω - X (t i.castSucc) ω) ⁻¹' sets i) := by
      refine Finset.measurableSet_biInter S fun i hi => ?_
      have hle1 : t i.succ ≤ t m.castSucc := ht (by
        have := hlt i hi
        rw [Fin.le_def]; simp only [Fin.val_succ, Fin.val_castSucc]; omega)
      have hle0 : t i.castSucc ≤ t m.castSucc := ht (by
        have := hlt i hi
        rw [Fin.le_def]; simp only [Fin.val_castSucc]; omega)
      have hm1 : Measurable[𝓕 (t m.castSucc)] (X (t i.succ)) :=
        ((hX (t i.succ)).mono (𝓕.mono hle1) le_rfl)
      have hm0 : Measurable[𝓕 (t m.castSucc)] (X (t i.castSucc)) :=
        ((hX (t i.castSucc)).mono (𝓕.mono hle0) le_rfl)
      exact (hm1.sub hm0) (hsets i (Finset.mem_insert_of_mem hi))
    have hB : MeasurableSet[MeasurableSpace.comap
        (fun ω => X (t m.succ) ω - X (t m.castSucc) ω) inferInstance]
        ((fun ω => X (t m.succ) ω - X (t m.castSucc) ω) ⁻¹' sets m) :=
      ⟨sets m, hsets m (Finset.mem_insert_self m S), rfl⟩
    have hmono : t m.castSucc ≤ t m.succ := ht (Fin.castSucc_le_succ m)
    exact (Indep_iff _ _ P).1 (hind _ _ hmono) _ _ hB hA

/-- A right-continuous function with left limits is bounded below on `[0, N]`. -/
lemma cadlag_bddBelow (f : ℝ≥0 → ℝ) (hrc : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hll : ∀ t, 0 < t → ∃ l : ℝ, Tendsto f (𝓝[<] t) (𝓝 l)) (N : ℝ≥0) :
    ∃ B : ℝ, ∀ t, t ≤ N → B ≤ f t := by
  have hloc : ∀ t : ℝ≥0, ∃ c : ℝ, ∀ᶠ s in 𝓝 t, c ≤ f s := by
    intro t
    have hr : ∀ᶠ s in 𝓝[≥] t, f t - 1 < f s :=
      (hrc t).eventually (lt_mem_nhds (by linarith))
    rcases eq_or_ne t 0 with h0 | hne
    · subst h0
      refine ⟨f 0 - 1, ?_⟩
      rw [← nhdsLT_sup_nhdsGE, eventually_sup]
      refine ⟨?_, hr.mono fun s hs => hs.le⟩
      have : Iio (0:ℝ≥0) = ∅ := by ext x; simp
      rw [this, nhdsWithin_empty]
      exact eventually_bot
    · obtain ⟨l, hl⟩ := hll t (pos_iff_ne_zero.2 hne)
      have hl' : ∀ᶠ s in 𝓝[<] t, l - 1 < f s := hl.eventually (lt_mem_nhds (by linarith))
      refine ⟨min (f t - 1) (l - 1), ?_⟩
      rw [← nhdsLT_sup_nhdsGE, eventually_sup]
      exact ⟨hl'.mono fun s hs => (min_le_right _ _).trans hs.le,
        hr.mono fun s hs => (min_le_left _ _).trans hs.le⟩
  choose c hc using hloc
  obtain ⟨T, -, hcov⟩ := (isCompact_Icc (a := (0:ℝ≥0)) (b := N)).elim_nhds_subcover
    (fun t => {s | c t ≤ f s}) (fun t _ => hc t)
  refine ⟨-(∑ t ∈ T, |c t|), fun s hs => ?_⟩
  have hsK : s ∈ Icc (0:ℝ≥0) N := ⟨bot_le, hs⟩
  obtain ⟨t, htT, hst⟩ := mem_iUnion₂.1 (hcov hsK)
  have h1 : |c t| ≤ ∑ t ∈ T, |c t| :=
    Finset.single_le_sum (f := fun t => |c t|) (fun _ _ => abs_nonneg _) htT
  have h2 : -|c t| ≤ c t := neg_abs_le _
  have h3 : c t ≤ f s := hst
  linarith

end AvramDividend.BailOut.DFAux



open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.DFAux

open AvramDividend.BailOut

lemma df_exp_sub_one_sub_le (u : ℝ) (hu : u ≤ 0) : Real.exp u - 1 - u ≤ u ^ 2 / 2 := by
  have hd : ∀ x, HasDerivAt (fun u : ℝ => u ^ 2 / 2 - (Real.exp u - 1 - u))
      (x - (Real.exp x - 1)) x := by
    intro x
    have h1 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) x x := by
      exact ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun u : ℝ => Real.exp u - 1 - u) (Real.exp x - 1) x := by
      exact ((Real.hasDerivAt_exp x).sub_const (1:ℝ)).sub (hasDerivAt_id x)
    exact h1.sub h2
  have hanti : Antitone (fun u : ℝ => u ^ 2 / 2 - (Real.exp u - 1 - u)) := by
    apply antitone_of_deriv_nonpos (fun x => (hd x).differentiableAt)
    intro x; rw [(hd x).deriv]; linarith [Real.add_one_le_exp x]
  have := hanti hu
  simp only at this
  norm_num at this
  linarith

/-- the jump integrand of the Laplace exponent -/
noncomputable def jf (θ y : ℝ) : ℝ := Real.exp (θ * y) - 1 - (if |y| < 1 then θ * y else 0)

lemma jf_measurable (θ : ℝ) : Measurable (jf θ) := by
  unfold jf
  refine ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).sub_const 1).sub ?_
  exact Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const)
    (measurable_const.mul measurable_id) measurable_const

lemma jf_integrable (T : LevyTriplet) (θ : ℝ) (hθ : 0 ≤ θ) : Integrable (jf θ) T.ν := by
  have hg : Integrable (fun y : ℝ => min 1 (y ^ 2)) T.ν := by
    refine ⟨(Measurable.min measurable_const (measurable_id.pow_const 2)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal]
    · exact T.ν_levy
    · exact Eventually.of_forall (fun y => le_min zero_le_one (sq_nonneg y))
  have hae : ∀ᵐ y ∂T.ν, y < 0 := by
    rw [ae_iff]; convert T.ν_nonneg_support using 2; ext y; simp
  refine (hg.const_mul (max (θ ^ 2 / 2) 1)).mono' (jf_measurable θ).aestronglyMeasurable ?_
  filter_upwards [hae] with y hy
  have hM1 : 1 ≤ max (θ ^ 2 / 2) 1 := le_max_right _ _
  have hM2 : θ ^ 2 / 2 ≤ max (θ ^ 2 / 2) 1 := le_max_left _ _
  unfold jf
  by_cases h1 : |y| < 1
  · rw [if_pos h1]
    have hy1 : y ^ 2 ≤ 1 := by nlinarith [abs_lt.1 h1]
    rw [min_eq_right hy1]
    have hu : θ * y ≤ 0 := by nlinarith
    have a1 := df_exp_sub_one_sub_le (θ * y) hu
    have a2 := Real.add_one_le_exp (θ * y)
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · nlinarith [sq_nonneg y]
    · have : (θ * y) ^ 2 / 2 ≤ max (θ ^ 2 / 2) 1 * y ^ 2 := by
        rw [mul_pow]; nlinarith [sq_nonneg y]
      linarith
  · rw [if_neg h1]
    have hy1 : 1 ≤ y ^ 2 := by
      push Not at h1; nlinarith [abs_nonneg y, sq_abs y]
    rw [min_eq_left hy1]
    have : Real.exp (θ * y) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have : 0 < Real.exp (θ * y) := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith

lemma laplaceExponent_eq_jf (T : LevyTriplet) (θ : ℝ) :
    T.laplaceExponent θ = T.c * θ + T.σ ^ 2 * θ ^ 2 / 2 + ∫ y, jf θ y ∂T.ν := rfl

/-- A linear Laplace exponent forces the pure-drift triplet. -/
lemma triplet_zero_of_linear (T : LevyTriplet) (m : ℝ)
    (h : ∀ θ : ℝ, 0 < θ → T.laplaceExponent θ = m * θ) : T.σ = 0 ∧ T.ν = 0 := by
  have h1 := h 1 one_pos
  have h2 := h 2 two_pos
  rw [laplaceExponent_eq_jf] at h1 h2
  have hi1 := jf_integrable T 1 zero_le_one
  have hi2 := jf_integrable T 2 zero_le_two
  have hsq : ∀ y, jf 2 y - 2 * jf 1 y = (Real.exp y - 1) ^ 2 := by
    intro y
    unfold jf
    have : Real.exp (2 * y) = Real.exp y ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    split_ifs <;> ring_nf
  have hint : ∫ y, (Real.exp y - 1) ^ 2 ∂T.ν = ∫ y, jf 2 y ∂T.ν - 2 * ∫ y, jf 1 y ∂T.ν := by
    rw [← integral_const_mul, ← integral_sub hi2 (hi1.const_mul 2)]
    exact integral_congr_ae (Eventually.of_forall fun y => (hsq y).symm)
  have hkey : T.σ ^ 2 + ∫ y, (Real.exp y - 1) ^ 2 ∂T.ν = 0 := by
    rw [hint]; nlinarith
  have hnn : 0 ≤ ∫ y, (Real.exp y - 1) ^ 2 ∂T.ν := integral_nonneg fun y => sq_nonneg _
  have hσ2 : T.σ ^ 2 = 0 := by nlinarith [sq_nonneg T.σ]
  refine ⟨pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hσ2, ?_⟩
  have hI : ∫ y, (Real.exp y - 1) ^ 2 ∂T.ν = 0 := by nlinarith [sq_nonneg T.σ]
  have hintsq : Integrable (fun y => (Real.exp y - 1) ^ 2) T.ν := by
    refine (hi2.sub (hi1.const_mul 2)).congr (Eventually.of_forall fun y => ?_)
    simp only [Pi.sub_apply]; exact hsq y
  have hae := (integral_eq_zero_iff_of_nonneg (fun y => sq_nonneg (Real.exp y - 1)) hintsq).1 hI
  have hnull : T.ν {y | (Real.exp y - 1) ^ 2 ≠ 0} = 0 := by
    rw [← ae_iff]; filter_upwards [hae] with y hy; simpa using hy
  have hsub : (univ : Set ℝ) ⊆ {y | (Real.exp y - 1) ^ 2 ≠ 0} ∪ Ici 0 := by
    intro y _
    by_cases hy : 0 ≤ y
    · exact Or.inr hy
    · left
      push Not at hy
      have : Real.exp y < 1 := Real.exp_lt_one_iff.2 hy
      simp only [mem_setOf_eq]
      exact pow_ne_zero 2 (by linarith)
  have : T.ν univ = 0 := by
    apply le_antisymm _ bot_le
    calc T.ν univ ≤ T.ν ({y | (Real.exp y - 1) ^ 2 ≠ 0} ∪ Ici 0) := measure_mono hsub
      _ ≤ T.ν {y | (Real.exp y - 1) ^ 2 ≠ 0} + T.ν (Ici 0) := measure_union_le _ _
      _ = 0 := by rw [hnull, T.ν_nonneg_support, add_zero]
  exact Measure.measure_univ_eq_zero.1 this

end AvramDividend.BailOut.DFAux



open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.DFAux

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

lemma df_exp_sub_one_sub_le_sq (u : ℝ) (hu : 0 ≤ u) :
    Real.exp u - 1 - u ≤ u ^ 2 * Real.exp u := by
  have h1 : Real.exp u - 1 ≤ u * Real.exp u := by
    have := Real.add_one_le_exp (-u)
    have h2 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos u]
  nlinarith [Real.add_one_le_exp u, Real.exp_pos u]

/-- Paths that are monotone, càdlàg and without positive jumps are continuous. -/
lemma continuous_of_monotone_noPosJumps (f : ℝ≥0 → ℝ) (hmono : Monotone f)
    (hrc : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hll : ∀ t, 0 < t → ∃ l : ℝ, Tendsto f (𝓝[<] t) (𝓝 l))
    (hnpj : ∀ t l, 0 < t → Tendsto f (𝓝[<] t) (𝓝 l) → f t ≤ l) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [continuousAt_iff_continuous_left_right]
  refine ⟨?_, hrc t⟩
  rw [← continuousWithinAt_Iio_iff_Iic]
  rcases eq_or_ne t 0 with h0 | hne
  · subst h0
    have : Iio (0:ℝ≥0) = ∅ := by ext x; simp
    rw [this, ContinuousWithinAt, nhdsWithin_empty]; exact tendsto_bot
  · have hpos : 0 < t := pos_iff_ne_zero.2 hne
    haveI : (𝓝[<] t).NeBot := nhdsWithin_Iio_self_neBot' ⟨0, hpos⟩
    obtain ⟨l, hl⟩ := hll t hpos
    have h1 : f t ≤ l := hnpj t l hpos hl
    have h2 : l ≤ f t := le_of_tendsto hl
      (eventually_nhdsWithin_of_forall fun s hs => hmono (le_of_lt hs))
    have : l = f t := le_antisymm h2 h1
    rw [ContinuousWithinAt, ← this]; exact hl

lemma tendsto_nat_mul_exp_sub_one (c : ℝ) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (Real.exp (c / ((n : ℝ) + 1)) - 1)) atTop (𝓝 c) := by
  have hd : HasDerivAt (fun s : ℝ => Real.exp (s * c)) c 0 := by
    have := ((hasDerivAt_id (0:ℝ)).mul_const c).exp
    simpa using this
  have hsl := hd.tendsto_slope_zero_right
  have hseq : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => ?_⟩
    simp only [mem_Ioi]; positivity
  refine (hsl.comp hseq).congr fun n => ?_
  simp only [Function.comp, smul_eq_mul, zero_add, zero_mul, Real.exp_zero]
  have : (0:ℝ) < (n : ℝ) + 1 := by positivity
  field_simp

/-- A process with independent stationary increments, a.s. monotone continuous paths and
`E e^{θ Y_t} = e^{tψ(θ)}` has a linear exponent. -/
lemma psi_linear_of_monotone [IsProbabilityMeasure P] (Y : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ)
    (hmeas : ∀ t, Measurable (Y t)) (hY0 : ∀ ω, Y 0 ω = 0)
    (hrc : ∀ ω t, ContinuousWithinAt (fun s => Y s ω) (Ici t) t)
    (hll : ∀ ω t, 0 < t → ∃ l : ℝ, Tendsto (fun s => Y s ω) (𝓝[<] t) (𝓝 l))
    (hnpj : ∀ ω t l, 0 < t → Tendsto (fun s => Y s ω) (𝓝[<] t) (𝓝 l) → Y t ω ≤ l)
    (hstat : ∀ s t : ℝ≥0, s ≤ t → IdentDistrib (fun ω => Y t ω - Y s ω) (Y (t - s)) P P)
    (hlap : ∀ (t : ℝ≥0) (θ : ℝ), 0 ≤ θ → Integrable (fun ω => Real.exp (θ * Y t ω)) P ∧
      ∫ ω, Real.exp (θ * Y t ω) ∂P = Real.exp (t * ψ θ))
    (hmono : ∀ᵐ ω ∂P, Monotone fun t => Y t ω) :
    ∃ m : ℝ, ∀ θ : ℝ, 0 < θ → ψ θ = m * θ := by
  have hnn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Y t ω := by
    filter_upwards [hmono] with ω hω t
    have := hω (show (0:ℝ≥0) ≤ t from zero_le); simp only [hY0] at this; exact this
  have hintY : ∀ t, Integrable (Y t) P := by
    intro t
    refine (hlap t 1 zero_le_one).1.mono' (hmeas t).aestronglyMeasurable ?_
    filter_upwards [hnn] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (hω t), one_mul]
    linarith [Real.add_one_le_exp (Y t ω)]
  refine ⟨∫ ω, Y 1 ω ∂P, fun θ hθ => ?_⟩
  -- grid quantities, with `N = n + 1` points
  set τ : ℕ → ℕ → ℝ≥0 := fun n k => (k : ℝ≥0) / ((n : ℝ≥0) + 1) with hτ
  have hτsucc : ∀ n k : ℕ, τ n (k + 1) - τ n k = 1 / ((n : ℝ≥0) + 1) := by
    intro n k
    simp only [hτ, Nat.cast_add, Nat.cast_one]
    rw [add_div, add_tsub_cancel_left]
  have hτle : ∀ n k : ℕ, τ n k ≤ τ n (k + 1) := by
    intro n k; simp only [hτ]; gcongr; simp
  set Δ : ℕ → ℕ → Ω → ℝ := fun n k ω => Y (τ n (k + 1)) ω - Y (τ n k) ω with hΔ
  set S : ℕ → Ω → ℝ := fun n ω =>
    ∑ k ∈ Finset.range (n + 1), (Real.exp (θ * Δ n k ω) - 1 - θ * Δ n k ω) with hS
  -- expectation of each exponential increment
  have hexpΔ : ∀ n k, Integrable (fun ω => Real.exp (θ * Δ n k ω)) P ∧
      ∫ ω, Real.exp (θ * Δ n k ω) ∂P = Real.exp (ψ θ / ((n : ℝ) + 1)) := by
    intro n k
    have hid := hstat _ _ (hτle n k)
    rw [hτsucc] at hid
    have hg : Measurable fun x : ℝ => Real.exp (θ * x) :=
      Real.measurable_exp.comp (measurable_const.mul measurable_id)
    have hid2 := hid.comp hg
    refine ⟨hid2.integrable_iff.2 (hlap _ θ hθ.le).1, ?_⟩
    have := hid2.integral_eq
    simp only [Function.comp] at this
    rw [show (fun ω => Real.exp (θ * Δ n k ω)) =
      fun ω => Real.exp (θ * (Y (τ n (k + 1)) ω - Y (τ n k) ω)) from rfl, this,
      (hlap _ θ hθ.le).2]
    congr 1
    push_cast
    field_simp
  -- expectation of S
  have hintΔ : ∀ n k, Integrable (Δ n k) P := fun n k => (hintY _).sub (hintY _)
  have hintS : ∀ n k, Integrable (fun ω => Real.exp (θ * Δ n k ω) - 1 - θ * Δ n k ω) P :=
    fun n k => ((hexpΔ n k).1.sub (integrable_const 1)).sub ((hintΔ n k).const_mul θ)
  have hES : ∀ n, ∫ ω, S n ω ∂P =
      ((n : ℝ) + 1) * (Real.exp (ψ θ / ((n : ℝ) + 1)) - 1) - θ * ∫ ω, Y 1 ω ∂P := by
    intro n
    simp only [hS]
    rw [integral_finsetSum _ fun k _ => hintS n k]
    have : ∀ k, ∫ ω, (Real.exp (θ * Δ n k ω) - 1 - θ * Δ n k ω) ∂P =
        (Real.exp (ψ θ / ((n : ℝ) + 1)) - 1) -
          θ * (∫ ω, Y (τ n (k + 1)) ω ∂P - ∫ ω, Y (τ n k) ω ∂P) := by
      intro k
      have i1 : Integrable (fun ω => Real.exp (θ * Δ n k ω) - 1) P :=
        (hexpΔ n k).1.sub (integrable_const 1)
      have i2 : Integrable (fun ω => θ * Δ n k ω) P := (hintΔ n k).const_mul θ
      rw [integral_sub i1 i2, integral_sub (hexpΔ n k).1 (integrable_const 1), (hexpΔ n k).2,
        integral_const_mul]
      simp only [hΔ]
      rw [integral_sub (hintY _) (hintY _)]
      simp
    simp_rw [this]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_range_sub (fun k => ∫ ω, Y (τ n k) ω ∂P)]
    have h1 : τ n (n + 1) = 1 := by
      simp only [hτ]; push_cast; exact div_self (by positivity)
    have h0 : τ n 0 = 0 := by simp [hτ]
    rw [h1, h0]
    simp [hY0]
    ring
  -- pointwise behaviour of S
  have hbound : ∀ᵐ ω ∂P, ∀ n, 0 ≤ S n ω ∧
      S n ω ≤ 2 * Real.exp (2 * θ * Y 1 ω) := by
    filter_upwards [hmono, hnn] with ω hω hω0 n
    have hΔnn : ∀ k, 0 ≤ Δ n k ω := fun k => sub_nonneg.2 (hω (hτle n k))
    have hsumΔ : ∑ k ∈ Finset.range (n + 1), Δ n k ω = Y 1 ω := by
      simp only [hΔ]
      rw [Finset.sum_range_sub (fun k => Y (τ n k) ω)]
      have h1 : τ n (n + 1) = 1 := by
        simp only [hτ]; push_cast; exact div_self (by positivity)
      simp [h1, hτ, hY0]
    have hΔle : ∀ k ∈ Finset.range (n + 1), Δ n k ω ≤ Y 1 ω := by
      intro k hk
      rw [← hsumΔ]
      exact Finset.single_le_sum (f := fun k => Δ n k ω) (fun j _ => hΔnn j) hk
    constructor
    · exact Finset.sum_nonneg fun k _ => by
        have := Real.add_one_le_exp (θ * Δ n k ω); linarith
    · have hY1 : 0 ≤ Y 1 ω := hω0 1
      calc S n ω ≤ ∑ k ∈ Finset.range (n + 1), θ ^ 2 * Real.exp (θ * Y 1 ω) * Y 1 ω * Δ n k ω := by
            apply Finset.sum_le_sum
            intro k hk
            have hu : 0 ≤ θ * Δ n k ω := mul_nonneg hθ.le (hΔnn k)
            have a1 := df_exp_sub_one_sub_le_sq _ hu
            have a2 : Real.exp (θ * Δ n k ω) ≤ Real.exp (θ * Y 1 ω) :=
              Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hΔle k hk) hθ.le)
            have a3 := hΔle k hk
            have a4 := hΔnn k
            calc Real.exp (θ * Δ n k ω) - 1 - θ * Δ n k ω
                ≤ (θ * Δ n k ω) ^ 2 * Real.exp (θ * Δ n k ω) := a1
              _ ≤ (θ * Δ n k ω) ^ 2 * Real.exp (θ * Y 1 ω) := by gcongr
              _ = θ ^ 2 * Real.exp (θ * Y 1 ω) * Δ n k ω * Δ n k ω := by ring
              _ ≤ θ ^ 2 * Real.exp (θ * Y 1 ω) * Y 1 ω * Δ n k ω := by
                gcongr
        _ = θ ^ 2 * Real.exp (θ * Y 1 ω) * Y 1 ω * Y 1 ω := by rw [← Finset.mul_sum, hsumΔ]
        _ ≤ 2 * Real.exp (2 * θ * Y 1 ω) := by
            have q1 := Real.quadratic_le_exp_of_nonneg (mul_nonneg hθ.le hY1)
            have q2 : Real.exp (2 * θ * Y 1 ω) = Real.exp (θ * Y 1 ω) * Real.exp (θ * Y 1 ω) := by
              rw [← Real.exp_add]; ring_nf
            rw [q2]
            have := Real.exp_pos (θ * Y 1 ω)
            nlinarith [sq_nonneg (θ * Y 1 ω), mul_nonneg hθ.le hY1]
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => S n ω) atTop (𝓝 0) := by
    filter_upwards [hmono, hnn] with ω hω hω0
    have hcont : Continuous fun s => Y s ω :=
      continuous_of_monotone_noPosJumps _ hω (hrc ω) (hll ω) (hnpj ω)
    have huc := (isCompact_Icc (a := (0:ℝ≥0)) (b := 1)).uniformContinuousOn_of_continuous
      hcont.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    set C : ℝ := θ ^ 2 * Real.exp (θ * Y 1 ω) * Y 1 ω + 1 with hC
    have hC0 : 0 < C := by
      have := hω0 1; have := Real.exp_pos (θ * Y 1 ω); positivity
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hδb⟩ := huc (ε / C) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    refine ⟨N, fun n hn => ?_⟩
    have hΔnn : ∀ k, 0 ≤ Δ n k ω := fun k => sub_nonneg.2 (hω (hτle n k))
    have hsmall : ∀ k ∈ Finset.range (n + 1), Δ n k ω < ε / C := by
      intro k hk
      have hk' : k + 1 ≤ n + 1 := Finset.mem_range.1 hk
      have hmem : ∀ j, j ≤ n + 1 → τ n j ∈ Icc (0:ℝ≥0) 1 := by
        intro j hj
        refine ⟨bot_le, ?_⟩
        simp only [hτ]
        rw [div_le_one (by positivity)]
        exact_mod_cast hj
      have hd : dist (τ n (k + 1)) (τ n k) < δ := by
        rw [NNReal.dist_eq]
        have : ((τ n (k + 1) : ℝ) - τ n k) = 1 / ((n : ℝ) + 1) := by
          simp only [hτ]; push_cast; field_simp; ring
        rw [this, abs_of_pos (by positivity)]
        have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hδ] at hN
        nlinarith
      have := hδb _ (hmem _ hk') _ (hmem _ (by omega)) hd
      rw [Real.dist_eq, abs_of_nonneg (hΔnn k)] at this
      exact this
    have hsumΔ : ∑ k ∈ Finset.range (n + 1), Δ n k ω = Y 1 ω := by
      simp only [hΔ]
      rw [Finset.sum_range_sub (fun k => Y (τ n k) ω)]
      have h1 : τ n (n + 1) = 1 := by
        simp only [hτ]; push_cast; exact div_self (by positivity)
      simp [h1, hτ, hY0]
    have hY1 : 0 ≤ Y 1 ω := hω0 1
    have hS0 : 0 ≤ S n ω := Finset.sum_nonneg fun k _ => by
      have := Real.add_one_le_exp (θ * Δ n k ω); linarith
    have hSle : S n ω ≤ θ ^ 2 * Real.exp (θ * Y 1 ω) * Y 1 ω * (ε / C) := by
      calc S n ω ≤ ∑ k ∈ Finset.range (n + 1),
            θ ^ 2 * Real.exp (θ * Y 1 ω) * (ε / C) * Δ n k ω := by
            apply Finset.sum_le_sum
            intro k hk
            have hu : 0 ≤ θ * Δ n k ω := mul_nonneg hθ.le (hΔnn k)
            have a1 := df_exp_sub_one_sub_le_sq _ hu
            have hle : Δ n k ω ≤ Y 1 ω := by
              rw [← hsumΔ]
              exact Finset.single_le_sum (f := fun k => Δ n k ω) (fun j _ => hΔnn j) hk
            have a2 : Real.exp (θ * Δ n k ω) ≤ Real.exp (θ * Y 1 ω) :=
              Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hle hθ.le)
            have a3 := (hsmall k hk).le
            have a4 := hΔnn k
            calc Real.exp (θ * Δ n k ω) - 1 - θ * Δ n k ω
                ≤ (θ * Δ n k ω) ^ 2 * Real.exp (θ * Δ n k ω) := a1
              _ ≤ (θ * Δ n k ω) ^ 2 * Real.exp (θ * Y 1 ω) := by gcongr
              _ = θ ^ 2 * Real.exp (θ * Y 1 ω) * Δ n k ω * Δ n k ω := by ring
              _ ≤ θ ^ 2 * Real.exp (θ * Y 1 ω) * (ε / C) * Δ n k ω := by
                gcongr
        _ = θ ^ 2 * Real.exp (θ * Y 1 ω) * Y 1 ω * (ε / C) := by
            rw [← Finset.mul_sum, hsumΔ]; ring
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hS0]
    have : θ ^ 2 * Real.exp (θ * Y 1 ω) * Y 1 ω * (ε / C) < ε := by
      rw [mul_div_assoc']
      rw [div_lt_iff₀ hC0]
      have : 0 ≤ θ ^ 2 * Real.exp (θ * Y 1 ω) * Y 1 ω := by
        have := Real.exp_pos (θ * Y 1 ω); positivity
      nlinarith
    linarith
  -- dominated convergence
  have hmeasS : ∀ n, AEStronglyMeasurable (S n) P := fun n =>
    (integrable_finsetSum (Finset.range (n + 1)) fun k _ => hintS n k).aestronglyMeasurable
  have hDC : Tendsto (fun n => ∫ ω, S n ω ∂P) atTop (𝓝 (∫ ω, (0:ℝ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => 2 * Real.exp (2 * θ * Y 1 ω))
      hmeasS ?_ ?_ hlim
    · have := (hlap 1 (2 * θ) (by positivity)).1
      exact this.const_mul 2
    · intro n
      filter_upwards [hbound] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (hω n).1]
      exact (hω n).2
  simp only [integral_zero] at hDC
  simp_rw [hES] at hDC
  have h2 := (tendsto_nat_mul_exp_sub_one (ψ θ)).sub_const (θ * ∫ ω, Y 1 ω ∂P)
  have := tendsto_nhds_unique h2 hDC
  linarith

end AvramDividend.BailOut.DFAux



open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.L1Aux

lemma W_intervalIntegrable (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (t : ℝ) (ht : 0 ≤ t) :
    IntervalIntegrable W volume 0 t := by
  apply ContinuousOn.intervalIntegrable
  apply hcont.mono
  intro x hx
  rw [uIcc_of_le ht] at hx
  exact hx.1

lemma Wbar_continuousOn (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (t : ℝ) (ht : 0 ≤ t) :
    ContinuousOn (Wbar W) (Icc 0 t) := by
  have := intervalIntegral.continuousOn_primitive_interval' (W_intervalIntegrable W hcont t ht)
    (left_mem_uIcc (a := (0:ℝ)) (b := t))
  rw [uIcc_of_le ht] at this
  exact this

lemma Wbar_hasDerivAt (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (Wbar W) (W x) x := by
  have hca : ContinuousAt W x := hcont.continuousAt (Ici_mem_nhds hx)
  apply intervalIntegral.integral_hasDerivAt_right (W_intervalIntegrable W hcont x hx.le)
  · exact (hcont.mono (fun z hz => le_of_lt hz)).stronglyMeasurableAtFilter isOpen_Ioi x hx
  · exact hca

lemma lemma1_core (W : ℝ → ℝ) (hnn : ∀ y, 0 ≤ W y)
    (hcont : ContinuousOn W (Ici 0)) (hpos : ∀ x, 0 < x → 0 < W x)
    (hd : ∀ x, 0 < x → 0 < deriv W x)
    (hratio : ∀ a b, 0 < a → a ≤ b → W a / deriv W a ≤ W b / deriv W b) :
    ∀ a y, 0 < a → y ∈ Icc 0 a → Wbar W y / Wbar W a ≤ W y / W a := by
  have hWd : ∀ x, 0 < x → HasDerivAt W (deriv W x) x := fun x hx =>
    (differentiableAt_of_deriv_ne_zero (hd x hx).ne').hasDerivAt
  -- Step 1: Wbar t * W' t ≤ W t ^ 2
  have key : ∀ t, 0 < t → Wbar W t * deriv W t ≤ W t ^ 2 := by
    intro t ht
    set r := W t / deriv W t with hr
    have hφmono : MonotoneOn (fun x => W x * r - Wbar W x) (Icc 0 t) := by
      have hderφ : ∀ x ∈ Ioo 0 t,
          HasDerivAt (fun x => W x * r - Wbar W x) (deriv W x * r - W x) x := by
        intro x hx
        exact ((hWd x hx.1).mul_const r).sub (Wbar_hasDerivAt W hcont x hx.1)
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      · apply ContinuousOn.sub
        · exact (hcont.mono Icc_subset_Ici_self).mul continuousOn_const
        · exact Wbar_continuousOn W hcont t ht.le
      · rw [interior_Icc]
        intro x hx; exact (hderφ x hx).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro x hx
        rw [(hderφ x hx).deriv]
        have h1 := hratio x t hx.1 hx.2.le
        have h2 := hd x hx.1
        have : W x = deriv W x * (W x / deriv W x) := by field_simp
        rw [this]
        have : deriv W x * (W x / deriv W x) ≤ deriv W x * r :=
          mul_le_mul_of_nonneg_left h1 h2.le
        linarith
    have := hφmono (left_mem_Icc.2 ht.le) (right_mem_Icc.2 ht.le) ht.le
    simp only at this
    have hW0 : Wbar W 0 = 0 := by simp [Wbar]
    rw [hW0] at this
    have h0 : 0 ≤ W 0 * r := mul_nonneg (hnn 0) (div_pos (hpos t ht) (hd t ht)).le
    have hle : Wbar W t ≤ W t * r := by linarith
    have hdt := hd t ht
    calc Wbar W t * deriv W t ≤ W t * r * deriv W t := mul_le_mul_of_nonneg_right hle hdt.le
      _ = W t ^ 2 := by rw [hr]; field_simp
  -- Step 2: Wbar / W is monotone on (0, ∞)
  have hgmono : MonotoneOn (fun x => Wbar W x / W x) (Ioi 0) := by
    have hderg : ∀ x ∈ Ioi (0:ℝ), HasDerivAt (fun x => Wbar W x / W x)
        ((W x * W x - Wbar W x * deriv W x) / W x ^ 2) x := by
      intro x hx
      exact (Wbar_hasDerivAt W hcont x hx).div (hWd x hx) (hpos x hx).ne'
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · intro x hx; exact (hderg x hx).continuousAt.continuousWithinAt
    · rw [interior_Ioi]; intro x hx; exact (hderg x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro x hx
      rw [(hderg x hx).deriv]
      apply div_nonneg _ (sq_nonneg _)
      have := key x hx
      nlinarith
  intro a y ha hy
  have hWa := hpos a ha
  have hWbara : 0 < Wbar W a := by
    have := key a ha
    -- Wbar W a > 0 since W > 0 on (0, a]
    unfold Wbar
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (W_intervalIntegrable W hcont a ha.le)
      (fun z hz => hpos z hz.1) ha
  rcases hy.1.lt_or_eq with hy0 | hy0
  · have := hgmono hy0 ha hy.2
    simp only at this
    rw [div_le_div_iff₀ hWbara hWa]
    rw [div_le_div_iff₀ (hpos y hy0) hWa] at this
    linarith
  · rw [← hy0]
    have : Wbar W 0 = 0 := by simp [Wbar]
    rw [this, zero_div]
    exact div_nonneg (hnn 0) hWa.le

end AvramDividend.BailOut.L1Aux



open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.SCalc

open AvramDividend.BailOut AvramDividend.BailOut.L1Aux

lemma Zq_hasDerivAt (q : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (Zq q W) (q * W x) x := by
  unfold Zq
  exact ((Wbar_hasDerivAt W hcont x hx).const_mul q).const_add 1

lemma Zq_continuousOn (q : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (t : ℝ) (ht : 0 ≤ t) :
    ContinuousOn (Zq q W) (Icc 0 t) := by
  unfold Zq
  exact continuousOn_const.add (continuousOn_const.mul (Wbar_continuousOn W hcont t ht))

lemma Zbar_hasDerivAt (q : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (Zbar q W) (Zq q W x) x := by
  unfold Zbar
  have hii : IntervalIntegrable (Zq q W) volume 0 x := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx.le]; exact Zq_continuousOn q W hcont x hx.le
  have hcOn : ContinuousOn (Zq q W) (Ioi 0) := fun z hz =>
    (Zq_hasDerivAt q W hcont z hz).continuousAt.continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right hii
    (hcOn.stronglyMeasurableAtFilter isOpen_Ioi x hx) (Zq_hasDerivAt q W hcont x hx).continuousAt

/-- For `0 < y < d*`, `G(y) > 0`. -/
lemma Gfun_pos_below (q φ : ℝ) (W : ℝ → ℝ) (y : ℝ) (hy : 0 < y)
    (hlt : ENNReal.ofReal y < dStar q φ W) : 0 < Gfun q φ W y := by
  by_contra h
  push Not at h
  have : dStar q φ W ≤ ENNReal.ofReal y := by
    unfold dStar
    exact iInf₂_le_of_le y hy (iInf_le_of_le h le_rfl)
  exact absurd hlt (not_lt.2 this)

/-- `G` is continuous at every `a > 0` given continuity of `W'` on `(0,∞)`. -/
lemma Gfun_continuousAt (q φ : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0))
    (hdc : ContinuousOn (deriv W) (Ioi 0)) (a : ℝ) (ha : 0 < a) :
    ContinuousAt (Gfun q φ W) a := by
  unfold Gfun
  have h1 : ContinuousAt (Zq q W) a := (Zq_hasDerivAt q W hcont a ha).continuousAt
  have h2 : ContinuousAt (deriv W) a := hdc.continuousAt (Ioi_mem_nhds ha)
  have h3 : ContinuousAt W a := hcont.continuousAt (Ici_mem_nhds ha)
  exact ((continuousAt_const.mul h1).sub continuousAt_const).mul h2 |>.sub
    (continuousAt_const.mul (h3.pow 2))

/-- If `0 < d* < ∞` then `G(d*) ≥ 0`. -/
lemma Gfun_dStar_nonneg (q φ : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0))
    (hdc : ContinuousOn (deriv W) (Ioi 0)) (hfin : dStar q φ W ≠ ⊤)
    (hpos : 0 < (dStar q φ W).toReal) : 0 ≤ Gfun q φ W (dStar q φ W).toReal := by
  set a := (dStar q φ W).toReal with ha
  have hc := (Gfun_continuousAt q φ W hcont hdc a hpos).continuousWithinAt (s := Iio a)
  have hev : ∀ᶠ y in 𝓝[<] a, 0 < Gfun q φ W y := by
    filter_upwards [Ioo_mem_nhdsLT hpos] with y hy
    apply Gfun_pos_below q φ W y hy.1
    rw [← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).2 hy.2
  exact ge_of_tendsto hc (hev.mono fun y hy => hy.le)

end AvramDividend.BailOut.SCalc



open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.DFAux

open AvramDividend.BailOut

/-- Deterministic core: if `Z - (q/κ) W → 0` then `G` takes a nonpositive value. -/
lemma exists_G_nonpos (q φ κ : ℝ) (hq : 0 < q) (hφ : 1 < φ) (hκ : 0 < κ) (W : ℝ → ℝ)
    (hcont : ContinuousOn W (Ici 0))
    (hpos : ∀ x : ℝ, 0 < x → 0 < W x) (hd : ∀ x : ℝ, 0 < x → 0 < deriv W x)
    (hdiff : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ W x)
    (hlim : Tendsto (fun x => Zq q W x - q / κ * W x) atTop (𝓝 0)) :
    ∃ a : ℝ, 0 < a ∧ Gfun q φ W a ≤ 0 := by
  by_contra hcon
  push Not at hcon
  -- W is monotone on [1, ∞)
  have hWmono : MonotoneOn W (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · exact fun x hx => (hdiff x (by simp at hx; linarith)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hdiff x (by simp at hx; linarith)).differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hd x (by simp at hx; linarith)).le
  have hW1 : 0 < W 1 := hpos 1 one_pos
  -- Z grows at least linearly
  have hZlin : ∀ x : ℝ, 1 ≤ x → Zq q W 1 + q * W 1 * (x - 1) ≤ Zq q W x := by
    have hmono : MonotoneOn (fun x => Zq q W x - q * W 1 * x) (Ici 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
      · intro x hx
        have : 0 < x := by simp at hx; linarith
        exact ((SCalc.Zq_hasDerivAt q W hcont x this).sub
          ((hasDerivAt_id x).const_mul (q * W 1))).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        have : 0 < x := by simp at hx; linarith
        exact ((SCalc.Zq_hasDerivAt q W hcont x this).sub
          ((hasDerivAt_id x).const_mul (q * W 1))).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        have h0 : 0 < x := by simp at hx; linarith
        have hd' : HasDerivAt (fun x => Zq q W x - q * W 1 * x) (q * W x - q * W 1 * 1) x :=
          (SCalc.Zq_hasDerivAt q W hcont x h0).sub ((hasDerivAt_id x).const_mul (q * W 1))
        rw [hd'.deriv]
        have : W 1 ≤ W x := hWmono (by simp) (by simp at hx ⊢; linarith) (by simp at hx; linarith)
        nlinarith
    intro x hx
    have := hmono (by simp) (show x ∈ Ici (1:ℝ) from hx) hx
    simp only at this
    nlinarith
  have hZtop : Tendsto (Zq q W) atTop atTop := by
    apply tendsto_atTop_mono' atTop
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
      exact hZlin x hx
    · apply tendsto_atTop_add_const_left
      apply Tendsto.const_mul_atTop (by positivity)
      exact tendsto_atTop_add_const_right _ _ tendsto_id
  -- W → ∞
  have hWtop : Tendsto W atTop atTop := by
    have h1 : Tendsto (fun x => Zq q W x - (Zq q W x - q / κ * W x)) atTop atTop := by
      have := hZtop.atTop_add hlim.neg
      simpa [sub_eq_add_neg] using this
    have h2 : (fun x => Zq q W x - (Zq q W x - q / κ * W x)) = fun x => q / κ * W x := by
      funext x; ring
    rw [h2] at h1
    have := h1.const_mul_atTop (show 0 < κ / q by positivity)
    refine this.congr' ?_
    filter_upwards with x
    field_simp
  -- u = (φZ - 1)/W is strictly antitone on (0,∞)
  set u : ℝ → ℝ := fun x => (φ * Zq q W x - 1) / W x with hu
  have hderiv : ∀ x : ℝ, 0 < x → HasDerivAt u
      ((φ * (q * W x) * W x - (φ * Zq q W x - 1) * deriv W x) / W x ^ 2) x := by
    intro x hx
    have hZ := SCalc.Zq_hasDerivAt q W hcont x hx
    have hnum : HasDerivAt (fun x => φ * Zq q W x - 1) (φ * (q * W x)) x :=
      (hZ.const_mul φ).sub_const 1
    exact hnum.div (hdiff x hx).hasDerivAt (hpos x hx).ne'
  have hanti : StrictAntiOn u (Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      rw [(hderiv x hx).deriv]
      apply div_neg_of_neg_of_pos _ (pow_pos (hpos x hx) 2)
      have := hcon x hx
      unfold Gfun at this
      nlinarith
  -- limit of u
  have hulim : Tendsto u atTop (𝓝 (φ * (q / κ))) := by
    have hinv : Tendsto (fun x => (W x)⁻¹) atTop (𝓝 0) := hWtop.inv_tendsto_atTop
    have hg : Tendsto (fun x => (Zq q W x - q / κ * W x) * (W x)⁻¹) atTop (𝓝 0) := by
      simpa using hlim.mul hinv
    have : Tendsto (fun x => φ * ((Zq q W x - q / κ * W x) * (W x)⁻¹) + φ * (q / κ)
        - (W x)⁻¹) atTop (𝓝 (φ * 0 + φ * (q / κ) - 0)) :=
      ((hg.const_mul φ).add_const _).sub hinv
    simp only [mul_zero, zero_add, sub_zero] at this
    refine this.congr' ?_
    filter_upwards [hWtop.eventually_gt_atTop 0] with x hx
    simp only [hu]
    field_simp
    ring
  -- hence u ≥ φ q/κ everywhere
  have hge : ∀ x : ℝ, 0 < x → φ * (q / κ) ≤ u x := by
    intro x hx
    apply le_of_tendsto hulim
    filter_upwards [eventually_gt_atTop x] with y hy
    exact (hanti (show x ∈ Ioi (0:ℝ) from hx) (show y ∈ Ioi (0:ℝ) from by simp; linarith) hy).le
  -- contradiction with Z - (q/κ)W → 0
  have hev := hlim.eventually (gt_mem_nhds (show (0:ℝ) < 1 / φ by positivity))
  obtain ⟨x, hx⟩ := (hev.and (eventually_gt_atTop (0:ℝ))).exists
  have h1 := hge x hx.2
  have hWx := hpos x hx.2
  simp only [hu] at h1
  rw [le_div_iff₀ hWx] at h1
  have h2 : 1 / φ * φ = 1 := by field_simp
  have h3 := hx.1
  have : φ * (Zq q W x - q / κ * W x) < 1 := by
    have := mul_lt_mul_of_pos_left h3 (show 0 < φ by linarith)
    rw [mul_one_div_cancel (by linarith)] at this
    exact this
  nlinarith

/-- From a nonpositive value of `G`, `d* < ∞`. -/
lemma dStar_lt_top_of (q φ : ℝ) (W : ℝ → ℝ) (a : ℝ) (ha : 0 < a) (hG : Gfun q φ W a ≤ 0) :
    dStar q φ W < ⊤ := by
  have : dStar q φ W ≤ ENNReal.ofReal a := by
    unfold dStar
    exact iInf₂_le_of_le a ha (iInf_le_of_le hG le_rfl)
  exact lt_of_le_of_lt this ENNReal.ofReal_lt_top

end AvramDividend.BailOut.DFAux



open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.DFAux

open AvramDividend.BailOut
open Avram2004.Markov92562e40 (kap kap_pos Phi_eq_kap psi_gt_of_kap_lt tilt_zero W_eq_Wq
  isScaleFun_Wq' isScaleFun_unique)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

lemma isSNLevyWrt_of [IsProbabilityMeasure P] (Lv : SpectrallyNegativeLevy P 𝓕)
    (hL : Lv.StandingAssumptions) {q : ℝ} (hq : 0 < q) {W : ℝ → ℝ}
    (hW : Lv.triplet.IsScaleFunction q W)
    (L : AvramDividend.Classical.SpectrallyNegativeLevy P 𝓕)
    (hψ : L.ψ = Lv.triplet.laplaceExponent) :
    Avram2004.Shared.IsSNLevyWrt 𝓕 P L.X := by
  have hmeas : ∀ t, Measurable (L.X t) := fun t => (L.adapted t).mono (𝓕.le t) le_rfl
  refine ⟨⟨hmeas, L.X_zero, hasIndepIncrements_of_filtration L.X L.adapted L.indepIncrements,
    ?_, L.rightCont, L.leftLim, ?_, ?_, ?_⟩, L.adapted, ?_, Lv.filtration_right_continuous⟩
  · intro s t
    have := L.stationaryIncrements s (s + t) le_self_add
    simpa only [add_tsub_cancel_left] using this
  · intro ω t ht
    obtain ⟨l, hl⟩ := L.leftLim ω t ht
    haveI hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
    rw [leftLim_eq_of_tendsto hl]
    exact L.noPosJumps ω t l ht hl
  · intro hmono
    obtain ⟨m, hm⟩ := psi_linear_of_monotone L.X L.ψ hmeas L.X_zero L.rightCont L.leftLim
      L.noPosJumps L.stationaryIncrements L.laplace hmono
    have := triplet_zero_of_linear Lv.triplet m (fun θ hθ => by rw [← hψ]; exact hm θ hθ)
    exact hL.1 (Or.inl this)
  · intro hanti
    have hle : ∀ θ : ℝ, 0 ≤ θ → Lv.triplet.laplaceExponent θ ≤ 0 := by
      intro θ hθ
      have hx : ∀ᵐ ω ∂P, L.X 1 ω ≤ 0 := by
        filter_upwards [hanti] with ω hω
        have h10 : L.X 1 ω ≤ L.X 0 ω := hω (show (0:ℝ≥0) ≤ 1 from zero_le_one)
        rw [L.X_zero] at h10
        exact h10
      have h1 := L.laplace 1 θ hθ
      have h2 : ∫ ω, Real.exp (θ * L.X 1 ω) ∂P ≤ ∫ ω, (1:ℝ) ∂P := by
        apply integral_mono_ae h1.1 (integrable_const _)
        filter_upwards [hx] with ω hω
        exact Real.exp_le_one_iff.2 (by nlinarith)
      rw [h1.2, integral_const] at h2
      simp only [NNReal.coe_one, one_mul, probReal_univ, smul_eq_mul, mul_one,
        Real.exp_le_one_iff] at h2
      rw [← hψ]
      exact h2
    have hPhi : Lv.triplet.Phi q = 0 := by
      unfold LevyTriplet.Phi
      have : {θ : ℝ | 0 ≤ θ ∧ Lv.triplet.laplaceExponent θ = q} = ∅ := by
        ext θ
        simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
        intro hθ heq
        have := hle θ hθ
        linarith
      rw [this, Real.sSup_empty]
    have h := hW.2.2.2.2 1 (by rw [hPhi]; exact one_pos)
    have hnn : 0 ≤ ∫ y in Ioi (0:ℝ), Real.exp (-1 * y) * W y :=
      setIntegral_nonneg measurableSet_Ioi fun y _ => mul_nonneg (Real.exp_pos _).le (hW.2.1 y)
    have h3 := hle 1 zero_le_one
    rw [h] at hnn
    have h4 : Lv.triplet.laplaceExponent 1 - q < 0 := by linarith
    have := one_div_neg.2 h4
    linarith
  · intro s t
    exact L.indepIncrements s (s + t) le_self_add

lemma wexp_top (X : ℝ≥0 → Ω → ℝ) (q x : ℝ) (ω : Ω) :
    Avram2004.EX.wexp X q 0 x ⊤ ω = 0 := rfl

lemma wexp_coe (X : ℝ≥0 → Ω → ℝ) (q x : ℝ) (t : ℝ≥0) (ω : Ω) :
    Avram2004.EX.wexp X q 0 x (t : WithTop ℝ≥0) ω = Real.exp (-q * t) := by
  show Real.exp (-q * (t : ℝ) + 0 * (x + X t ω)) = _
  simp

lemma wexp_bound (X : ℝ≥0 → Ω → ℝ) (q x : ℝ) (hq : 0 < q) (T : WithTop ℝ≥0) (ω : Ω) :
    0 ≤ Avram2004.EX.wexp X q 0 x T ω ∧ Avram2004.EX.wexp X q 0 x T ω ≤ 1 := by
  cases T with
  | top => rw [wexp_top]; exact ⟨le_rfl, zero_le_one⟩
  | coe t =>
    rw [wexp_coe]
    refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 ?_⟩
    have : (0:ℝ) ≤ t := t.2
    nlinarith

theorem dStar_finite_core [IsProbabilityMeasure P] (Lv : SpectrallyNegativeLevy P 𝓕)
    (hL : Lv.StandingAssumptions) {q : ℝ} (hq : 0 < q) {φ : ℝ} (hφ : 1 < φ) {W : ℝ → ℝ}
    (hW : Lv.triplet.IsScaleFunction q W) : dStar q φ W < ⊤ := by
  obtain ⟨L, -, -, -, -, hψ, -⟩ := classical_bridge Lv
  set X := L.X with hXdef
  have hX : Avram2004.Shared.IsSNLevyWrt 𝓕 P X := isSNLevyWrt_of Lv hL hq hW L hψ
  have hpsi : ∀ θ : ℝ, 0 ≤ θ →
      Avram2004.Shared.psi P X θ = Lv.triplet.laplaceExponent θ := by
    intro θ hθ
    simp only [Avram2004.Shared.psi, cgf, mgf]
    rw [(L.laplace 1 θ hθ).2, Real.log_exp, ← hψ]
    simp [AvramDividend.Classical.SpectrallyNegativeLevy.ψ]
  have hpsi0 : Avram2004.Shared.psi P X 0 = 0 := by simp [Avram2004.Shared.psi]
  set κ := kap P X q with hκ
  have hκpos : 0 < κ := kap_pos 𝓕 P X hX hq
  have hPhi : Lv.triplet.Phi q = κ := by
    rw [hκ, ← Phi_eq_kap 𝓕 P X hX hq]
    unfold LevyTriplet.Phi Avram2004.Shared.Phi
    congr 1
    ext θ
    simp only [mem_setOf_eq]
    constructor
    · rintro ⟨h0, h⟩
      exact ⟨h0, by rw [hpsi θ h0]; exact h⟩
    · rintro ⟨h0, h⟩
      exact ⟨h0, by rw [← hpsi θ h0]; exact h⟩
  set W₀ : ℝ → ℝ := fun y => if y ≤ 0 then 0 else W y with hW₀
  have hW₀sc : Avram2004.Shared.IsScaleFun (Avram2004.Shared.tilt P X 0) q W₀ := by
    rw [tilt_zero]
    refine ⟨fun x => ?_, fun x hx => if_pos hx, ?_, fun θ hθ => ?_⟩
    · simp only [hW₀]
      split_ifs
      · exact le_rfl
      · exact hW.2.1 x
    · exact (hW.2.2.1.mono Ioi_subset_Ici_self).congr fun y hy => if_neg (not_le.2 hy)
    · rw [Phi_eq_kap 𝓕 P X hX hq] at hθ
      have hθ0 : 0 ≤ θ := by linarith
      have hcongr : ∫ x in Ioi (0:ℝ), Real.exp (-θ * x) * W₀ x
          = ∫ x in Ioi (0:ℝ), Real.exp (-θ * x) * W x :=
        setIntegral_congr_fun measurableSet_Ioi fun y hy => by
          simp only [hW₀, if_neg (not_le.2 (show (0:ℝ) < y from hy))]
      have hval := hW.2.2.2.2 θ (by rw [hPhi]; exact hθ)
      have hgt := psi_gt_of_kap_lt 𝓕 P X hX hq hθ
      rw [hpsi θ hθ0] at hgt
      have hint : ∫ x in Ioi (0:ℝ), Real.exp (-θ * x) * W₀ x
          = (Avram2004.Shared.psi P X θ - q)⁻¹ := by
        rw [hcongr, hval, hpsi θ hθ0, one_div]
      refine ⟨?_, hint⟩
      by_contra hni
      have h0 := integral_undef hni
      rw [h0, hpsi θ hθ0] at hint
      have : 0 < (Lv.triplet.laplaceExponent θ - q)⁻¹ := inv_pos.2 (by linarith)
      linarith
  have hWW : Avram2004.EX.WW P X q = W₀ := by
    show Avram2004.Shared.W P X 0 q = W₀
    rw [W_eq_Wq 𝓕 P X hX hq]
    exact isScaleFun_unique (isScaleFun_Wq' 𝓕 P X hX hq) hW₀sc
  -- the exit identity at v = 0
  have hE : ∀ x : ℝ, 0 < x →
      Integrable (fun ω => Avram2004.EX.wexp X q 0 x (Avram2004.Exit.Tminus x X 0 ω) ω) P ∧
      ∫ ω, Avram2004.EX.wexp X q 0 x (Avram2004.Exit.Tminus x X 0 ω) ω ∂P
        = Zq q W x - q / κ * W x := by
    intro x hx
    obtain ⟨hi, he⟩ := Avram2004.EX.S_one_sided 𝓕 P X hX hq le_rfl hκpos hx
    refine ⟨hi, ?_⟩
    have hZ : Avram2004.EX.ZZ P X q 0 x = Zq q W x := by
      unfold Avram2004.EX.ZZ Zq Wbar
      rw [hpsi0, hWW]
      simp only [zero_mul, Real.exp_zero, neg_zero, one_mul, sub_zero]
      congr 2
      rw [intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_of_le hx.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun y hy => by
        simp only [hW₀, if_neg (not_le.2 hy.1)]
    rw [he, hZ, hpsi0, hWW]
    simp only [hW₀, if_neg (not_le.2 hx), sub_zero]
    rfl
  -- the exit time from (0, ∞) tends to infinity with the starting point
  have hpt : ∀ ω, Tendsto (fun x => Avram2004.EX.wexp X q 0 x
      (Avram2004.Exit.Tminus x X 0 ω) ω) atTop (𝓝 0) := by
    intro ω
    have key : ∀ N : ℝ≥0, ∀ᶠ x in atTop,
        (N : WithTop ℝ≥0) ≤ Avram2004.Exit.Tminus x X 0 ω := by
      intro N
      obtain ⟨B, hB⟩ := cadlag_bddBelow (fun t => X t ω) (L.rightCont ω) (L.leftLim ω) N
      filter_upwards [eventually_gt_atTop (-B)] with x hx
      unfold Avram2004.Exit.Tminus
      refine le_iInf₂ fun s hs => ?_
      obtain ⟨-, hsx⟩ := hs
      by_contra hlt
      have hsN : s ≤ N := by
        rw [not_le] at hlt
        exact_mod_cast hlt.le
      have := hB s hsN
      linarith
    have hexp : Tendsto (fun n : ℕ => Real.exp (-q * n)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith))
    rw [tendsto_order]
    refine ⟨fun a ha => Eventually.of_forall fun x =>
      lt_of_lt_of_le ha (wexp_bound X q x hq _ ω).1, fun ε hε => ?_⟩
    obtain ⟨n, hn⟩ := (hexp.eventually (gt_mem_nhds hε)).exists
    filter_upwards [key (n : ℝ≥0)] with x hx
    revert hx
    cases Avram2004.Exit.Tminus x X 0 ω with
    | top => intro _; rw [wexp_top]; exact hε
    | coe t =>
      intro hx
      rw [wexp_coe]
      have hnt : ((n : ℝ≥0) : ℝ) ≤ t := by exact_mod_cast hx
      simp only [NNReal.coe_natCast] at hnt
      calc Real.exp (-q * t) ≤ Real.exp (-q * n) := Real.exp_le_exp.2 (by nlinarith)
        _ < ε := hn
  have hlimE : Tendsto (fun x => ∫ ω, Avram2004.EX.wexp X q 0 x
      (Avram2004.Exit.Tminus x X 0 ω) ω ∂P) atTop (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
      (by
        filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
        exact (hE x hx).1.aestronglyMeasurable)
      (Eventually.of_forall fun x => Eventually.of_forall fun ω => by
        have := wexp_bound X q x hq (Avram2004.Exit.Tminus x X 0 ω) ω
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith)
      (integrable_const 1) (Eventually.of_forall hpt)
    simpa using this
  have hlim : Tendsto (fun x => Zq q W x - q / κ * W x) atTop (𝓝 0) :=
    hlimE.congr' (by
      filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      exact (hE x hx).2)
  obtain ⟨hpos, hd, hdiff, -⟩ := scale_basic_facts Lv hL hq hW
  obtain ⟨a, ha, hG⟩ := exists_G_nonpos q φ κ hq hφ hκpos W hW.2.2.1 hpos hd hdiff hlim
  exact dStar_lt_top_of q φ W a ha hG

end AvramDividend.BailOut.DFAux



open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.SCalc

open AvramDividend.BailOut AvramDividend.BailOut.L1Aux

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- Derivative of the candidate `v̄_a` (for `a > 0`, `W(a) > 0`). -/
lemma vbar_hasDerivAt (Lv : SpectrallyNegativeLevy P 𝓕) (q φ : ℝ) (hq : 0 < q) (W : ℝ → ℝ)
    (hcont : ContinuousOn W (Ici 0)) (a : ℝ) (ha : 0 < a) (hWa : 0 < W a) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (vbar Lv q φ W a)
      (if x ≤ a then φ * Zq q W x + q * W x * ((1 - φ * Zq q W a) / (q * W a)) else 1) x := by
  set K := (1 - φ * Zq q W a) / (q * W a) with hK
  set g1 : ℝ → ℝ := fun x => φ * (Zbar q W x + Lv.psiDerivZero / q) + Zq q W x * K with hg1
  set g2 : ℝ → ℝ := fun x => x - a + g1 a with hg2
  have hf1 : ∀ x, x ≤ a → vbar Lv q φ W a x = g1 x := fun x hx => by
    simp only [vbar, if_pos hx, hg1, hK]
  have hf2 : ∀ x, a ≤ x → vbar Lv q φ W a x = g2 x := fun x hx => by
    rcases hx.lt_or_eq with h | h
    · simp only [vbar, if_neg (not_le.2 h), hg2, hg1, hK]
    · subst h; simp only [vbar, le_refl, if_true, hg2, hg1, hK]; ring
  have hd1 : ∀ x, 0 < x → HasDerivAt g1 (φ * Zq q W x + q * W x * K) x := fun x hx => by
    have := (((Zbar_hasDerivAt q W hcont x hx).add_const (Lv.psiDerivZero / q)).const_mul φ).add
      ((Zq_hasDerivAt q W hcont x hx).mul_const K)
    exact this
  have hd2 : ∀ x, HasDerivAt g2 1 x := fun x => by
    simpa [hg2] using ((hasDerivAt_id x).sub_const a).add_const (g1 a)
  rcases lt_trichotomy x a with hxa | hxa | hxa
  · rw [if_pos hxa.le]
    apply (hd1 x hx).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hxa] with y hy using hf1 y (le_of_lt hy)
  · subst hxa
    rw [if_pos le_rfl]
    have h1 : φ * Zq q W x + q * W x * K = 1 := by
      rw [hK]; field_simp; ring
    rw [h1]
    have hl : HasDerivWithinAt (vbar Lv q φ W x) 1 (Iic x) x := by
      have := (hd1 x hx).hasDerivWithinAt (s := Iic x)
      rw [h1] at this
      exact this.congr (fun y hy => hf1 y hy) (hf1 x le_rfl)
    have hr : HasDerivWithinAt (vbar Lv q φ W x) 1 (Ici x) x :=
      (hd2 x).hasDerivWithinAt.congr (fun y hy => hf2 y hy) (hf2 x le_rfl)
    have := hl.union hr
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · rw [if_neg (not_le.2 hxa)]
    apply (hd2 x).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hxa] with y hy using hf2 y (le_of_lt hy)

/-- Analytic core of Lemma 3(iv). -/
lemma vbar_concave_core (Lv : SpectrallyNegativeLevy P 𝓕) (q φ : ℝ) (hq : 0 < q) (hφ : 1 < φ)
    (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (hpos : ∀ x, 0 < x → 0 < W x)
    (hd : ∀ x, 0 < x → 0 < deriv W x) (hdc : ContinuousOn (deriv W) (Ioi 0))
    (hratio : ∀ a b, 0 < a → a ≤ b → W a / deriv W a ≤ W b / deriv W b) :
    ConcaveOn ℝ (Ioi 0) (vbar Lv q φ W (dStar q φ W).toReal) := by
  set a := (dStar q φ W).toReal with ha_def
  rcases (ENNReal.toReal_nonneg (a := dStar q φ W)).lt_or_eq with ha | ha
  · -- 0 < a: then d* is finite
    have hfin : dStar q φ W ≠ ⊤ := by
      intro h; rw [h, ENNReal.toReal_top] at ha; exact lt_irrefl _ ha
    have hG := Gfun_dStar_nonneg q φ W hcont hdc hfin ha
    rw [← ha_def] at hG ha
    have hWa := hpos a ha
    have hWda := hd a ha
    set K := (1 - φ * Zq q W a) / (q * W a) with hK
    set D : ℝ → ℝ := fun x => if x ≤ a then φ * Zq q W x + q * W x * K else 1 with hD
    have hder : ∀ x ∈ Ioi (0:ℝ), HasDerivAt (vbar Lv q φ W a) (D x) x := fun x hx =>
      vbar_hasDerivAt Lv q φ hq W hcont a ha hWa x hx
    have hWd : ∀ x, 0 < x → HasDerivAt W (deriv W x) x := fun x hx =>
      (differentiableAt_of_deriv_ne_zero (hd x hx).ne').hasDerivAt
    -- D antitone on (0, a]
    have hanti1 : AntitoneOn (fun x => φ * Zq q W x + q * W x * K) (Ioc 0 a) := by
      have hd1 : ∀ x ∈ Ioi (0:ℝ), HasDerivAt (fun x => φ * Zq q W x + q * W x * K)
          (φ * (q * W x) + q * deriv W x * K) x := fun x hx => by
        have := ((Zq_hasDerivAt q W hcont x hx).const_mul φ).add
          (((hWd x hx).const_mul q).mul_const K)
        exact this
      apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 a)
      · intro x hx; exact (hd1 x hx.1).continuousAt.continuousWithinAt
      · rw [interior_Ioc]; intro x hx
        exact (hd1 x hx.1).differentiableAt.differentiableWithinAt
      · rw [interior_Ioc]; intro x hx
        rw [(hd1 x hx.1).deriv]
        have hWx := hpos x hx.1
        have hWdx := hd x hx.1
        have hr := hratio x a hx.1 hx.2.le
        rw [div_le_div_iff₀ hWdx hWda] at hr
        -- G(a) ≥ 0 : (φ Z(a) - 1) W'(a) ≥ φ q W(a)^2
        unfold Gfun at hG
        have hqK : q * K = (1 - φ * Zq q W a) / W a := by
          rw [hK]; field_simp
        have e : φ * (q * W x) + q * deriv W x * K
            = (φ * q * W x * W a - (φ * Zq q W a - 1) * deriv W x) / W a := by
          rw [show q * deriv W x * K = deriv W x * (q * K) by ring, hqK]
          field_simp; ring
        rw [e]
        apply div_nonpos_of_nonpos_of_nonneg _ hWa.le
        -- φ q W x W a * W'a ≤ φ q W a^2 W'x ≤ (φZa-1) W'a W'x
        have h1 : φ * q * W x * W a * deriv W a ≤ φ * q * W a ^ 2 * deriv W x := by
          have := mul_le_mul_of_nonneg_left hr (show 0 ≤ φ * q * W a by positivity)
          nlinarith
        have h2 : φ * q * W a ^ 2 * deriv W x ≤ (φ * Zq q W a - 1) * deriv W a * deriv W x :=
          mul_le_mul_of_nonneg_right (by linarith) hWdx.le
        have h3 : (φ * q * W x * W a - (φ * Zq q W a - 1) * deriv W x) * deriv W a ≤ 0 := by
          nlinarith
        by_contra hc
        push Not at hc
        have := mul_pos hc hWda
        linarith
    have hDa : φ * Zq q W a + q * W a * K = 1 := by rw [hK]; field_simp; ring
    have hanti : AntitoneOn D (Ioi 0) := by
      intro x hx y hy hxy
      simp only [hD]
      by_cases hya : y ≤ a
      · rw [if_pos hya, if_pos (hxy.trans hya)]
        exact hanti1 ⟨hx, hxy.trans hya⟩ ⟨hy, hya⟩ hxy
      · rw [if_neg hya]
        by_cases hxa : x ≤ a
        · rw [if_pos hxa, ← hDa]
          exact hanti1 ⟨hx, hxa⟩ ⟨ha, le_rfl⟩ hxa
        · rw [if_neg hxa]
    apply AntitoneOn.concaveOn_of_deriv (convex_Ioi 0)
    · intro x hx; exact (hder x hx).continuousAt.continuousWithinAt
    · rw [interior_Ioi]; intro x hx; exact (hder x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro x hx y hy hxy
      rw [(hder x hx).deriv, (hder y hy).deriv]
      exact hanti hx hy hxy
  · -- a = 0: v̄_0 is affine on (0, ∞)
    have ha0 : a = 0 := by rw [ha_def]; exact ha.symm
    rw [ha0]
    refine ⟨convex_Ioi 0, fun x hx y hy s t hs ht hst => ?_⟩
    have hx' : ¬ x ≤ 0 := not_le.2 hx
    have hy' : ¬ y ≤ 0 := not_le.2 hy
    have hxy : ¬ s * x + t * y ≤ 0 := not_le.2 ((convex_Ioi (0:ℝ)) hx hy hs ht hst)
    simp only [smul_eq_mul]
    simp only [vbar, if_neg hx', if_neg hy', if_neg hxy]
    apply le_of_eq
    have : t = 1 - s := by linarith
    subst this; ring

end AvramDividend.BailOut.SCalc



open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.VPAux

open AvramDividend.BailOut AvramDividend.BailOut.L1Aux AvramDividend.BailOut.SCalc

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

lemma W_ii (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (hneg : ∀ y, y < 0 → W y = 0)
    (a b : ℝ) : IntervalIntegrable W volume a b := by
  have h0 : ∀ t, IntervalIntegrable W volume 0 t := by
    intro t
    rcases le_or_gt 0 t with ht | ht
    · exact W_intervalIntegrable W hcont t ht
    · rw [intervalIntegrable_iff, uIoc_of_ge ht.le]
      have h1 : IntegrableOn W (Ioo t 0) volume :=
        (integrableOn_zero).congr_fun (fun y hy => (hneg y hy.2).symm) measurableSet_Ioo
      have h2 : IntegrableOn W {0} volume := by
        rw [integrableOn_singleton_iff]; right; simp
      rw [← Ioo_union_right ht]
      exact h1.union h2
  exact (h0 a).symm.trans (h0 b)

lemma Wbar_nonpos (W : ℝ → ℝ) (hneg : ∀ y, y < 0 → W y = 0) (y : ℝ) (hy : y ≤ 0) :
    Wbar W y = 0 := by
  unfold Wbar
  have h : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.uIoc (0:ℝ) y → W x = (fun _ => (0:ℝ)) x := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0:ℝ))] with x hx hmem
    rw [uIoc_of_ge hy] at hmem
    have hx0 : x ≠ 0 := hx
    exact hneg x (lt_of_le_of_ne hmem.2 hx0)
  rw [intervalIntegral.integral_congr_ae h]
  simp

lemma Zq_nonpos (q : ℝ) (W : ℝ → ℝ) (hneg : ∀ y, y < 0 → W y = 0) (y : ℝ) (hy : y ≤ 0) :
    Zq q W y = 1 := by
  unfold Zq; rw [Wbar_nonpos W hneg y hy]; ring

lemma Zbar_nonpos (q : ℝ) (W : ℝ → ℝ) (hneg : ∀ y, y < 0 → W y = 0) (y : ℝ) (hy : y ≤ 0) :
    Zbar q W y = y := by
  unfold Zbar
  have : Set.EqOn (Zq q W) (fun _ => (1:ℝ)) (uIcc 0 y) := by
    intro x hx
    rw [uIcc_of_ge hy] at hx
    exact Zq_nonpos q W hneg x hx.2
  rw [intervalIntegral.integral_congr this]
  simp

lemma Wbar_continuous (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0))
    (hneg : ∀ y, y < 0 → W y = 0) : Continuous (Wbar W) :=
  intervalIntegral.continuous_primitive (W_ii W hcont hneg) 0

lemma Zq_continuous (q : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0))
    (hneg : ∀ y, y < 0 → W y = 0) : Continuous (Zq q W) := by
  unfold Zq
  exact continuous_const.add (continuous_const.mul (Wbar_continuous W hcont hneg))

lemma Zbar_hasDerivAt' (q : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0))
    (hneg : ∀ y, y < 0 → W y = 0) (x : ℝ) : HasDerivAt (Zbar q W) (Zq q W x) x :=
  ((Zq_continuous q W hcont hneg).integral_hasStrictDerivAt 0 x).hasDerivAt

lemma Zbar_continuous (q : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0))
    (hneg : ∀ y, y < 0 → W y = 0) : Continuous (Zbar q W) :=
  continuous_iff_continuousAt.2 fun x => (Zbar_hasDerivAt' q W hcont hneg x).continuousAt

lemma Wbar_nonneg (W : ℝ → ℝ) (hnn : ∀ y, 0 ≤ W y) (y : ℝ) (hy : 0 ≤ y) : 0 ≤ Wbar W y := by
  unfold Wbar
  exact intervalIntegral.integral_nonneg hy (fun x _ => hnn x)

/-- `G(d*) = 0` when `0 < d* < ∞`. -/
lemma Gfun_dStar_eq_zero (q φ : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0))
    (hdc : ContinuousOn (deriv W) (Ioi 0)) (hfin : dStar q φ W ≠ ⊤)
    (hpos : 0 < (dStar q φ W).toReal) : Gfun q φ W (dStar q φ W).toReal = 0 := by
  set a := (dStar q φ W).toReal with ha
  refine le_antisymm ?_ (Gfun_dStar_nonneg q φ W hcont hdc hfin hpos)
  by_contra hG
  push Not at hG
  have hc := Gfun_continuousAt q φ W hcont hdc a hpos
  have hev : ∀ᶠ y in 𝓝 a, 0 < Gfun q φ W y := hc.eventually (lt_mem_nhds hG)
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.mp hev
  have hlt : dStar q φ W < ENNReal.ofReal (a + δ) := by
    rw [← ENNReal.ofReal_toReal hfin, ← ha]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  have hd : dStar q φ W = ⨅ (y : ℝ) (_ : 0 < y) (_ : Gfun q φ W y ≤ 0), ENNReal.ofReal y := rfl
  rw [hd] at hlt
  obtain ⟨y, hy⟩ := iInf_lt_iff.1 hlt
  obtain ⟨hy0, hy'⟩ := iInf_lt_iff.1 hy
  obtain ⟨hGy, hy''⟩ := iInf_lt_iff.1 hy'
  have hya : a ≤ y := by
    have : dStar q φ W ≤ ENNReal.ofReal y := by
      unfold dStar; exact iInf₂_le_of_le y hy0 (iInf_le_of_le hGy le_rfl)
    rw [ha]
    exact ENNReal.toReal_le_of_le_ofReal hy0.le this
  have hyd : y < a + δ := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).1 hy''
  have : dist y a < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  exact absurd hGy (not_le.2 (hδb this))

/-- The first four properties of `vbar_dstar_props`. -/
theorem vbar_props_core (Lv : SpectrallyNegativeLevy P 𝓕) (q φ : ℝ) (hq : 0 < q) (hφ : 1 < φ)
    (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (hneg : ∀ y, y < 0 → W y = 0)
    (hnn : ∀ y, 0 ≤ W y) (hpos : ∀ x, 0 < x → 0 < W x)
    (hd : ∀ x, 0 < x → 0 < deriv W x) (hdc : ContinuousOn (deriv W) (Ioi 0))
    (hratio : ∀ a b, 0 < a → a ≤ b → W a / deriv W a ≤ W b / deriv W b) :
    Continuous (vbar Lv q φ W (dStar q φ W).toReal) ∧
      (∀ x : ℝ, x ≤ 0 → vbar Lv q φ W (dStar q φ W).toReal x =
        vbar Lv q φ W (dStar q φ W).toReal 0 + φ * x) ∧
      ContDiffOn ℝ 2 (vbar Lv q φ W (dStar q φ W).toReal) (Set.Ioi 0) ∧
      (∀ x : ℝ, 0 < x → 1 ≤ deriv (vbar Lv q φ W (dStar q φ W).toReal) x ∧
        deriv (vbar Lv q φ W (dStar q φ W).toReal) x ≤ φ) := by
  have hconc := vbar_concave_core Lv q φ hq hφ W hcont hpos hd hdc hratio
  set a := (dStar q φ W).toReal with ha_def
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hZqc := Zq_continuous q W hcont hneg
  have hZbc := Zbar_continuous q W hcont hneg
  -- continuity
  have hC : Continuous (vbar Lv q φ W a) := by
    unfold vbar
    apply Continuous.if_le
    · exact (continuous_const.mul (hZbc.add continuous_const)).add
        (hZqc.mul continuous_const)
    · exact (continuous_id.sub continuous_const).add continuous_const
    · exact continuous_id
    · exact continuous_const
    · intro x hx; rw [hx]; ring
  -- linear part
  have hlin : ∀ x : ℝ, x ≤ 0 → vbar Lv q φ W a x = vbar Lv q φ W a 0 + φ * x := by
    intro x hx
    have hxa : x ≤ a := hx.trans ha0
    simp only [vbar, if_pos hxa, if_pos ha0, Zbar_nonpos q W hneg x hx,
      Zq_nonpos q W hneg x hx, Zbar_nonpos q W hneg 0 le_rfl, Zq_nonpos q W hneg 0 le_rfl]
    ring
  refine ⟨hC, hlin, ?_⟩
  rcases ha0.lt_or_eq with ha | ha
  · -- case a > 0
    have hfin : dStar q φ W ≠ ⊤ := by
      intro h; rw [ha_def, h, ENNReal.toReal_top] at ha; exact lt_irrefl _ ha
    have hG : Gfun q φ W a = 0 := Gfun_dStar_eq_zero q φ W hcont hdc hfin ha
    have hWa := hpos a ha
    set K := (1 - φ * Zq q W a) / (q * W a) with hK
    set D : ℝ → ℝ := fun x => if x ≤ a then φ * Zq q W x + q * W x * K else 1 with hD
    have hder : ∀ x, 0 < x → HasDerivAt (vbar Lv q φ W a) (D x) x := fun x hx =>
      vbar_hasDerivAt Lv q φ hq W hcont a ha hWa x hx
    have hdv : ∀ x, 0 < x → deriv (vbar Lv q φ W a) x = D x := fun x hx => (hder x hx).deriv
    have hWd : ∀ x, 0 < x → HasDerivAt W (deriv W x) x := fun x hx =>
      (differentiableAt_of_deriv_ne_zero (hd x hx).ne').hasDerivAt
    have hDa : φ * Zq q W a + q * W a * K = 1 := by rw [hK]; field_simp; ring
    set g : ℝ → ℝ := fun x => φ * Zq q W x + q * W x * K with hg
    set e : ℝ → ℝ := fun x => φ * (q * W x) + q * deriv W x * K with he
    have hgd : ∀ x, 0 < x → HasDerivAt g (e x) x := fun x hx => by
      have := ((Zq_hasDerivAt q W hcont x hx).const_mul φ).add
        (((hWd x hx).const_mul q).mul_const K)
      exact this
    have hea : e a = 0 := by
      have h1 : e a = -(Gfun q φ W a) / W a := by
        simp only [he, Gfun, hK]; field_simp; ring
      rw [h1, hG]; simp
    set E : ℝ → ℝ := fun x => if x ≤ a then e x else 0 with hE
    have hDE : ∀ x, 0 < x → HasDerivAt D (E x) x := by
      intro x hx
      rcases lt_trichotomy x a with hxa | hxa | hxa
      · simp only [hE, if_pos hxa.le]
        apply (hgd x hx).congr_of_eventuallyEq
        filter_upwards [Iio_mem_nhds hxa] with y hy
        simp only [hD, hg, if_pos (Set.mem_Iio.1 hy).le]
      · rw [hxa] at hx ⊢
        simp only [hE, if_pos le_rfl, hea]
        have hl : HasDerivWithinAt D 0 (Iic a) a := by
          have := (hgd a hx).hasDerivWithinAt (s := Iic a)
          rw [hea] at this
          exact this.congr (fun y hy => by simp only [hD, hg, if_pos (show y ≤ a from hy)])
            (by simp only [hD, hg, if_pos le_rfl])
        have hr : HasDerivWithinAt D 0 (Ici a) a := by
          have := (hasDerivAt_const a (1:ℝ)).hasDerivWithinAt (s := Ici a)
          refine this.congr (fun y hy => ?_) ?_
          · rcases (show a ≤ y from hy).lt_or_eq with h | h
            · simp only [hD, if_neg (not_le.2 h)]
            · subst h; simp only [hD, if_pos le_rfl]; exact hDa
          · simp only [hD, if_pos le_rfl]; exact hDa
        have := hl.union hr
        rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
      · simp only [hE, if_neg (not_le.2 hxa)]
        apply (hasDerivAt_const x (1:ℝ)).congr_of_eventuallyEq
        filter_upwards [Ioi_mem_nhds hxa] with y hy
        simp only [hD, if_neg (not_le.2 (Set.mem_Ioi.1 hy))]
    have hec : ∀ x, 0 < x → ContinuousAt e x := fun x hx => by
      have h1 : ContinuousAt W x := hcont.continuousAt (Ici_mem_nhds hx)
      have h2 : ContinuousAt (deriv W) x := hdc.continuousAt (Ioi_mem_nhds hx)
      simp only [he]
      exact (continuousAt_const.mul (continuousAt_const.mul h1)).add
        ((continuousAt_const.mul h2).mul continuousAt_const)
    have hEc : ContinuousOn E (Ioi 0) := by
      intro x hx
      apply ContinuousAt.continuousWithinAt
      have hx' : 0 < x := hx
      rcases lt_trichotomy x a with hxa | hxa | hxa
      · apply (hec x hx').congr_of_eventuallyEq
        filter_upwards [Iio_mem_nhds hxa] with y hy
        simp only [hE, he, if_pos (Set.mem_Iio.1 hy).le]
      · rw [hxa] at hx' ⊢
        have hl : ContinuousWithinAt E (Iic a) a := by
          have := (hec a hx').continuousWithinAt (s := Iic a)
          exact this.congr (fun y hy => by simp only [hE, he, if_pos (show y ≤ a from hy)])
            (by simp only [hE, he, if_pos le_rfl])
        have hr : ContinuousWithinAt E (Ici a) a := by
          have := (continuousAt_const (x := a) (y := (0:ℝ))).continuousWithinAt (s := Ici a)
          refine this.congr (fun y hy => ?_) ?_
          · rcases (show a ≤ y from hy).lt_or_eq with h | h
            · simp only [hE, if_neg (not_le.2 h)]
            · subst h; simp only [hE, if_pos le_rfl, hea]
          · simp only [hE, if_pos le_rfl, hea]
        have := hl.union hr
        rwa [Iic_union_Ici, continuousWithinAt_univ] at this
      · apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
        filter_upwards [Ioi_mem_nhds hxa] with y hy
        simp only [hE, if_neg (not_le.2 (Set.mem_Ioi.1 hy))]
    have hD1 : ContDiffOn ℝ 1 D (Ioi 0) := by
      rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨fun x hx => (hDE x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      rw [contDiffOn_zero]
      exact hEc.congr (fun x hx => (hDE x hx).deriv)
    refine ⟨?_, ?_⟩
    · rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨fun x hx => (hder x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      exact hD1.congr (fun x hx => hdv x hx)
    · intro x hx
      have hanti := hconc.antitoneOn_deriv (fun y hy => (hder y hy).differentiableAt)
      constructor
      · by_cases hxa : x ≤ a
        · have := hanti hx (show (0:ℝ) < a from ha) hxa
          rw [hdv a ha] at this
          simp only [hD, if_pos le_rfl] at this
          rw [hDa] at this
          exact this
        · rw [hdv x hx]; simp only [hD, if_neg hxa]; exact le_rfl
      · -- deriv ≤ φ: limit at 0+
        have hKneg : K ≤ 0 := by
          rw [hK]
          apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
          have : 1 ≤ Zq q W a := by
            unfold Zq; have := Wbar_nonneg W hnn a ha.le; nlinarith
          nlinarith
        have hlim : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := by
          have h1 : ContinuousWithinAt W (Ioi 0) 0 :=
            (hcont 0 (Set.mem_Ici.2 le_rfl)).mono Ioi_subset_Ici_self
          have h2 : ContinuousAt (Zq q W) 0 := hZqc.continuousAt
          simp only [hg]
          exact ((continuousAt_const.mul h2).continuousWithinAt.add
            ((continuousWithinAt_const.mul h1).mul continuousWithinAt_const))
        have hg0 : g 0 ≤ φ := by
          simp only [hg, Zq_nonpos q W hneg 0 le_rfl]
          have : q * W 0 * K ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hq.le (hnn 0)) hKneg
          linarith
        have hev : ∀ᶠ y in 𝓝[>] (0:ℝ), deriv (vbar Lv q φ W a) x ≤ g y := by
          filter_upwards [Ioo_mem_nhdsGT (lt_min hx ha)] with y hy
          have hy0 : 0 < y := hy.1
          have hyx : y ≤ x := hy.2.le.trans (min_le_left _ _)
          have hya : y ≤ a := hy.2.le.trans (min_le_right _ _)
          have := hanti hy0 hx hyx
          rw [hdv y hy0] at this
          simp only [hD, if_pos hya] at this
          exact this
        exact (ge_of_tendsto hlim hev).trans hg0
  · -- case a = 0: affine on (0, ∞)
    rw [← ha]
    set c := φ * (Zbar q W 0 + Lv.psiDerivZero / q) +
      Zq q W 0 * ((1 - φ * Zq q W 0) / (q * W 0)) with hc
    have heq : ∀ x, 0 < x → vbar Lv q φ W 0 x = x - 0 + c := fun x hx => by
      simp only [vbar, if_neg (not_le.2 hx), hc]
    have hderiv : ∀ x, 0 < x → HasDerivAt (vbar Lv q φ W 0) 1 x := fun x hx => by
      have : HasDerivAt (fun y : ℝ => y - 0 + c) 1 x := by
        simpa using ((hasDerivAt_id x).sub_const (0:ℝ)).add_const c
      apply this.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hx] with y hy using heq y hy
    refine ⟨?_, fun x hx => ?_⟩
    · have : ContDiffOn ℝ 2 (fun y : ℝ => y - 0 + c) (Ioi 0) := by fun_prop
      exact this.congr (fun x hx => heq x hx)
    · rw [(hderiv x hx).deriv]; exact ⟨le_rfl, hφ.le⟩

end AvramDividend.BailOut.VPAux



open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.L3P2Aux

variable {Ω : Type*}

/-- First strict passage time below `0` of `x + X`. -/
noncomputable def T0 (X : ℝ≥0 → Ω → ℝ) (x : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : x + X t ω < 0), (t : ℝ≥0∞)

/-- `e^{-q T0 + v (x + X_{T0})}` on `{T0 < ∞}`. -/
noncomputable def gfun (X : ℝ≥0 → Ω → ℝ) (q v x : ℝ) (ω : Ω) : ℝ :=
  if T0 X x ω < ⊤ then
    Real.exp (-q * (T0 X x ω).toReal + v * (x + X (T0 X x ω).toNNReal ω)) else 0

lemma T0_eq_top (X : ℝ≥0 → Ω → ℝ) (x : ℝ) (ω : Ω) (h : T0 X x ω = ⊤) (t : ℝ≥0) :
    0 ≤ x + X t ω := by
  by_contra hlt
  push Not at hlt
  have : T0 X x ω ≤ (t : ℝ≥0∞) := iInf₂_le t hlt
  rw [h] at this
  exact ENNReal.coe_ne_top (top_le_iff.mp this)

lemma wexp_nonneg (X : ℝ≥0 → Ω → ℝ) (q v x : ℝ) (T : WithTop ℝ≥0) (ω : Ω) :
    0 ≤ Avram2004.EX.wexp X q v x T ω := by
  cases T with
  | top => exact le_refl 0
  | coe t => exact (Real.exp_pos _).le

/-- At a (finite) first passage time the path is `≤ 0`, so `wexp ≤ 1` for `v ≥ 0`, `q ≥ 0`. -/
lemma wexp_le_one (X : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hrc : ∀ t, ContinuousWithinAt (fun s => X s ω) (Ici t) t) (q v y : ℝ) (hq : 0 ≤ q)
    (hv : 0 ≤ v) :
    Avram2004.EX.wexp X q v y (Avram2004.Exit.Tminus y X 0 ω) ω ≤ 1 := by
  cases h : Avram2004.Exit.Tminus y X 0 ω with
  | top => exact zero_le_one
  | coe t =>
    show Real.exp (-q * (t : ℝ) + v * (y + X t ω)) ≤ 1
    -- the path at the passage time is `≤ 0`
    have hle : y + X t ω ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have hev : ∀ᶠ s in 𝓝[Ici t] t, 0 < y + X s ω :=
        ((continuousWithinAt_const.add (hrc t)).eventually (lt_mem_nhds hpos))
      obtain ⟨u, hu, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hev
      obtain ⟨b, hb, hbsub⟩ := exists_Ico_subset_of_mem_nhds hu ⟨t + 1, by simp⟩
      -- every point of the passage set is `≥ b`
      have : ((b : ℝ≥0) : WithTop ℝ≥0) ≤ Avram2004.Exit.Tminus y X 0 ω := by
        unfold Avram2004.Exit.Tminus
        refine le_iInf₂ fun s hs => ?_
        by_contra hlt
        push Not at hlt
        have hlt' : s < b := by exact_mod_cast hlt
        have hts : t ≤ s := by
          have : Avram2004.Exit.Tminus y X 0 ω ≤ (s : WithTop ℝ≥0) := by
            unfold Avram2004.Exit.Tminus
            exact iInf₂_le s hs
          rw [h] at this; exact WithTop.coe_le_coe.mp this
        have := hsub ⟨hbsub ⟨hts, hlt'⟩, hts⟩
        have h2 := hs.2
        simp only [Set.mem_ofPred_eq] at this
        linarith
      rw [h] at this
      have : b ≤ t := WithTop.coe_le_coe.mp this
      linarith [hb]
    have ht : (0:ℝ) ≤ t := t.2
    rw [Real.exp_le_one_iff]
    nlinarith

/-- Pointwise convergence of the shifted-start passage functionals to the strict passage
functional. -/
lemma passage_limit (X : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hrc : ∀ t, ContinuousWithinAt (fun s => X s ω) (Ici t) t) (h0 : X 0 ω = 0)
    (x : ℝ) (hx : 0 ≤ x) (q v : ℝ) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hεt : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => Avram2004.EX.wexp X q v (x + ε n)
      (Avram2004.Exit.Tminus (x + ε n) X 0 ω) ω) atTop (𝓝 (gfun X q v x ω)) := by
  by_cases hT : T0 X x ω < ⊤
  · set τ : ℝ≥0 := (T0 X x ω).toNNReal with hτ
    have hTτ : T0 X x ω = (τ : ℝ≥0∞) := (ENNReal.coe_toNNReal hT.ne).symm
    -- lower bound: every passage point is `≥ τ`
    have hlow : ∀ n, (τ : WithTop ℝ≥0) ≤ Avram2004.Exit.Tminus (x + ε n) X 0 ω := by
      intro n
      unfold Avram2004.Exit.Tminus
      refine le_iInf₂ fun s hs => ?_
      obtain ⟨-, hs2⟩ := hs
      have hneg : x + X s ω < 0 := by linarith [hε n]
      have : T0 X x ω ≤ (s : ℝ≥0∞) := iInf₂_le s hneg
      rw [hTτ] at this
      exact_mod_cast this
    -- upper bound: for every `b > τ`, eventually the passage time is `< b`
    have hup : ∀ b : ℝ≥0, τ < b → ∀ᶠ n in atTop,
        Avram2004.Exit.Tminus (x + ε n) X 0 ω < (b : WithTop ℝ≥0) := by
      intro b hb
      have hlt : T0 X x ω < (b : ℝ≥0∞) := by rw [hTτ]; exact_mod_cast hb
      obtain ⟨t, ht⟩ := iInf_lt_iff.1 hlt
      obtain ⟨htneg, htb⟩ := iInf_lt_iff.1 ht
      have htb' : t < b := by exact_mod_cast htb
      have htpos : 0 < t := by
        rcases eq_or_ne t 0 with h | h
        · exfalso; rw [h, h0] at htneg; linarith
        · exact pos_iff_ne_zero.2 h
      have hev : ∀ᶠ n in atTop, ε n < -(x + X t ω) :=
        hεt.eventually (gt_mem_nhds (by linarith))
      filter_upwards [hev] with n hn
      have hmem : t ∈ {s : ℝ≥0 | 0 < s ∧ x + ε n + X s ω ≤ 0} := ⟨htpos, by linarith⟩
      have : Avram2004.Exit.Tminus (x + ε n) X 0 ω ≤ (t : WithTop ℝ≥0) := by
        unfold Avram2004.Exit.Tminus
        exact iInf₂_le t hmem
      exact lt_of_le_of_lt this (by exact_mod_cast htb')
    -- the passage times are eventually finite
    have hfinev : ∀ᶠ n in atTop, Avram2004.Exit.Tminus (x + ε n) X 0 ω ≠ ⊤ := by
      filter_upwards [hup (τ + 1) (by simp)] with n hn
      exact ne_top_of_lt hn
    set tn : ℕ → ℝ≥0 := fun n => WithTop.untopD 0 (Avram2004.Exit.Tminus (x + ε n) X 0 ω)
      with htn
    have htn_eq : ∀ᶠ n in atTop, Avram2004.Exit.Tminus (x + ε n) X 0 ω = (tn n : WithTop ℝ≥0) := by
      filter_upwards [hfinev] with n hn
      simp only [htn]
      revert hn
      cases Avram2004.Exit.Tminus (x + ε n) X 0 ω with
      | top => intro hn; exact absurd rfl hn
      | coe a => intro _; rfl
    have htn_tend : Tendsto tn atTop (𝓝[Ici τ] τ) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · rw [tendsto_order]
        refine ⟨fun a ha => ?_, fun b hb => ?_⟩
        · filter_upwards [htn_eq] with n hn
          have := hlow n
          rw [hn] at this
          exact lt_of_lt_of_le ha (by exact_mod_cast this)
        · filter_upwards [htn_eq, hup b hb] with n hn hb'
          rw [hn] at hb'
          exact_mod_cast hb'
      · filter_upwards [htn_eq] with n hn
        have := hlow n
        rw [hn] at this
        exact_mod_cast this
    have hX : Tendsto (fun n => X (tn n) ω) atTop (𝓝 (X τ ω)) := (hrc τ).tendsto.comp htn_tend
    have htnR : Tendsto (fun n => ((tn n : ℝ≥0) : ℝ)) atTop (𝓝 (τ : ℝ)) :=
      (NNReal.continuous_coe.tendsto τ).comp (tendsto_nhdsWithin_iff.1 htn_tend).1
    have hlim : Tendsto (fun n => Real.exp (-q * (tn n : ℝ) + v * (x + ε n + X (tn n) ω))) atTop
        (𝓝 (Real.exp (-q * (τ : ℝ) + v * (x + 0 + X τ ω)))) := by
      refine (Real.continuous_exp.tendsto _).comp ?_
      exact (htnR.const_mul (-q)).add ((((tendsto_const_nhds (x := x)).add hεt).add hX).const_mul v)
    have hg : gfun X q v x ω = Real.exp (-q * (τ : ℝ) + v * (x + 0 + X τ ω)) := by
      simp only [gfun, if_pos hT, add_zero]
      rfl
    rw [hg]
    refine hlim.congr' ?_
    filter_upwards [htn_eq] with n hn
    rw [hn]
    rfl
  · have hT' : T0 X x ω = ⊤ := not_lt_top_iff.mp hT
    have hg : gfun X q v x ω = 0 := by simp only [gfun, if_neg hT]
    rw [hg]
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    have hTm : Avram2004.Exit.Tminus (x + ε n) X 0 ω = ⊤ := by
      unfold Avram2004.Exit.Tminus
      refine iInf₂_eq_top.2 fun s hs => ?_
      exfalso
      obtain ⟨-, hs2⟩ := hs
      have := T0_eq_top X x ω hT' s
      linarith [hε n]
    show (0:ℝ) = Avram2004.EX.wexp X q v (x + ε n) (Avram2004.Exit.Tminus (x + ε n) X 0 ω) ω
    rw [hTm]
    rfl

end AvramDividend.BailOut.L3P2Aux



open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.L3P2Aux

open AvramDividend.BailOut

lemma abs_exp_sub_one_bound (v Y : ℝ) (hv : 0 < v) (hv1 : v ≤ 1) :
    ‖(Real.exp (v * Y) - 1) / v‖ ≤ |Y| + Real.exp (2 * Y) := by
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hv, div_le_iff₀ hv]
  have he2 : Real.exp (2 * Y) = Real.exp Y * Real.exp Y := by
    rw [← Real.exp_add]; ring_nf
  rcases le_or_gt 0 Y with hY | hY
  · have ha : 0 ≤ v * Y := mul_nonneg hv.le hY
    have h1 : 1 ≤ Real.exp (v * Y) := Real.one_le_exp ha
    rw [abs_of_nonneg (by linarith)]
    have h2 := Real.add_one_le_exp (-(v * Y))
    have h3 : Real.exp (-(v * Y)) * Real.exp (v * Y) = 1 := by
      rw [← Real.exp_add]; simp
    have h4 : Real.exp (v * Y) - 1 ≤ v * Y * Real.exp (v * Y) := by nlinarith
    have h5 : Real.exp (v * Y) ≤ Real.exp Y := Real.exp_le_exp.2 (by nlinarith)
    have h6 : Y ≤ Real.exp Y := by linarith [Real.add_one_le_exp Y]
    have h7 : 0 < Real.exp Y := Real.exp_pos Y
    have h8 : v * Y * Real.exp (v * Y) ≤ v * (Y * Real.exp Y) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hY) hv.le
    have h9 : Y * Real.exp Y ≤ Real.exp (2 * Y) := by
      rw [he2]; exact mul_le_mul_of_nonneg_right h6 h7.le
    have h10 : 0 ≤ |Y| := abs_nonneg Y
    nlinarith
  · have ha : v * Y ≤ 0 := by nlinarith
    have h1 : Real.exp (v * Y) ≤ 1 := Real.exp_le_one_iff.2 ha
    rw [abs_of_nonpos (by linarith)]
    have h2 := Real.add_one_le_exp (v * Y)
    rw [abs_of_neg hY]
    have h3 : 0 ≤ Real.exp (2 * Y) := (Real.exp_pos _).le
    nlinarith

/-- Right derivative at `0` of `θ ↦ E[e^{θ Y}]`. -/
lemma mgf_hasDerivWithinAt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Integrable Y P)
    (hexp : ∀ θ : ℝ, 0 ≤ θ → Integrable (fun ω => Real.exp (θ * Y ω)) P) :
    HasDerivWithinAt (fun θ => ∫ ω, Real.exp (θ * Y ω) ∂P) (∫ ω, Y ω ∂P) (Ici 0) 0 := by
  have hset : Ici (0:ℝ) \ {0} = Ioi 0 := by
    ext v; simp only [mem_diff, mem_Ici, mem_singleton_iff, mem_Ioi]
    constructor
    · rintro ⟨h1, h2⟩; exact lt_of_le_of_ne h1 (Ne.symm h2)
    · intro h; exact ⟨h.le, h.ne'⟩
  rw [hasDerivWithinAt_iff_tendsto_slope, hset]
  have hev : ∀ᶠ v in 𝓝[>] (0:ℝ), v ∈ Ioc (0:ℝ) 1 := Ioc_mem_nhdsGT one_pos
  have hslope : ∀ v ∈ Ioc (0:ℝ) 1, slope (fun θ => ∫ ω, Real.exp (θ * Y ω) ∂P) 0 v
      = ∫ ω, (Real.exp (v * Y ω) - 1) / v ∂P := by
    intro v hv
    rw [slope_def_field, integral_div, integral_sub (hexp v hv.1.le) (integrable_const _)]
    simp
  have hlim : Tendsto (fun v => ∫ ω, (Real.exp (v * Y ω) - 1) / v ∂P) (𝓝[>] 0)
      (𝓝 (∫ ω, Y ω ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ω => |Y ω| + Real.exp (2 * Y ω)) ?_ ?_ (hY.abs.add (hexp 2 zero_le_two)) ?_
    · filter_upwards [hev] with v hv
      exact (((hexp v hv.1.le).sub (integrable_const _)).div_const v).aestronglyMeasurable
    · filter_upwards [hev] with v hv
      exact Eventually.of_forall fun ω => abs_exp_sub_one_bound v (Y ω) hv.1 hv.2
    · refine Eventually.of_forall fun ω => ?_
      have hd : HasDerivAt (fun v => Real.exp (v * Y ω)) (Real.exp (0 * Y ω) * Y ω) 0 := by
        have := ((hasDerivAt_id (0:ℝ)).mul_const (Y ω)).exp
        simpa using this
      have hs := hd.tendsto_slope_zero_right
      simp only [zero_mul, Real.exp_zero, one_mul, zero_add, smul_eq_mul] at hs
      refine hs.congr' (Eventually.of_forall fun v => ?_)
      simp only
      ring
  exact hlim.congr' (by filter_upwards [hev] with v hv; exact (hslope v hv).symm)

/-- Derivative of `v ↦ ∫_0^x e^{-v y} W(y) dy` at `0`. -/
lemma I_hasDerivAt (W : ℝ → ℝ) (hWi : ∀ a b : ℝ, IntervalIntegrable W volume a b) (x : ℝ) :
    HasDerivAt (fun v => ∫ y in (0:ℝ)..x, Real.exp (-(v * y)) * W y)
      (-∫ y in (0:ℝ)..x, y * W y) 0 := by
  have hmeas : ∀ v : ℝ, AEStronglyMeasurable (fun y => Real.exp (-(v * y)) * W y)
      (volume.restrict (Set.uIoc (0:ℝ) x)) := fun v =>
    (by fun_prop : Continuous fun y : ℝ => Real.exp (-(v * y))).aestronglyMeasurable.mul
      (intervalIntegrable_iff.1 (hWi 0 x)).aestronglyMeasurable
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := x) (x₀ := (0:ℝ))
    (F := fun v y => Real.exp (-(v * y)) * W y)
    (F' := fun v y => Real.exp (-(v * y)) * (-y) * W y)
    (bound := fun y => (|x| * Real.exp |x|) * |W y|) (s := Ioo (-1) 1)
    (Ioo_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall hmeas) ?_ ?_ ?_ ?_ ?_
  · obtain ⟨-, h2⟩ := h
    have : (∫ y in (0:ℝ)..x, Real.exp (-(0 * y)) * (-y) * W y) = -∫ y in (0:ℝ)..x, y * W y := by
      rw [← intervalIntegral.integral_neg]
      congr 1; ext y; simp
    rwa [this] at h2
  · exact (hWi 0 x).continuousOn_mul (by fun_prop)
  · exact (by fun_prop : Continuous fun y : ℝ => Real.exp (-(0 * y)) * (-y)).aestronglyMeasurable.mul
      (intervalIntegrable_iff.1 (hWi 0 x)).aestronglyMeasurable
  · refine Eventually.of_forall fun y hy v hv => ?_
    have hyx : |y| ≤ |x| := by
      rcases le_total 0 x with h0 | h0
      · rw [uIoc_of_le h0] at hy
        rw [abs_of_pos hy.1, abs_of_nonneg h0]; exact hy.2
      · rw [uIoc_of_ge h0] at hy
        rw [abs_of_nonpos hy.2, abs_of_nonpos h0]; linarith [hy.1]
    have hvy : -(v * y) ≤ |x| := by
      have : |v * y| ≤ |y| := by
        rw [abs_mul]
        have : |v| ≤ 1 := abs_le.2 ⟨hv.1.le, hv.2.le⟩
        nlinarith [abs_nonneg y]
      linarith [neg_abs_le (v * y), neg_le_abs (v * y)]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.abs_exp, abs_neg]
    have h1 : Real.exp (-(v * y)) ≤ Real.exp |x| := Real.exp_le_exp.2 hvy
    have h2 : 0 ≤ Real.exp (-(v * y)) := (Real.exp_pos _).le
    calc Real.exp (-(v * y)) * |y| * |W y| ≤ Real.exp |x| * |x| * |W y| := by
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          exact mul_le_mul h1 hyx (abs_nonneg _) (Real.exp_pos _).le
      _ = (|x| * Real.exp |x|) * |W y| := by ring
  · exact (hWi 0 x).abs.const_mul _
  · refine Eventually.of_forall fun y _ v _ => ?_
    have := ((hasDerivAt_id v).mul_const y).neg.exp.mul_const (W y)
    simpa [mul_comm] using this

/-- `Z̄(x) = x Z(x) - q ∫_0^x y W(y) dy` for `x ≥ 0`. -/
lemma Zbar_eq (q : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0))
    (hneg : ∀ y, y < 0 → W y = 0) (x : ℝ) (hx : 0 ≤ x) :
    Zbar q W x = x * Zq q W x - q * ∫ y in (0:ℝ)..x, y * W y := by
  have hWi := VPAux.W_ii W hcont hneg
  have hWbc := VPAux.Wbar_continuous W hcont hneg
  have hyW : IntervalIntegrable (fun y => y * W y) volume 0 x :=
    (hWi 0 x).continuousOn_mul (by fun_prop)
  have hparts : ∫ y in (0:ℝ)..x, (Wbar W y + y * W y) = x * Wbar W x - 0 * Wbar W 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx
    · exact (continuous_id.mul hWbc).continuousOn
    · intro y hy
      have hd : HasDerivAt (Wbar W) (W y) y := L1Aux.Wbar_hasDerivAt W hcont y hy.1
      have := (hasDerivAt_id y).mul hd
      simp only [id, one_mul] at this
      exact this.hasDerivWithinAt
    · exact (hWbc.intervalIntegrable 0 x).add hyW
  rw [intervalIntegral.integral_add (hWbc.intervalIntegrable 0 x) hyW] at hparts
  unfold Zbar
  rw [show (fun z => Zq q W z) = fun z => 1 + q * Wbar W z from rfl,
    intervalIntegral.integral_add intervalIntegrable_const
      ((hWbc.intervalIntegrable 0 x).const_mul q),
    intervalIntegral.integral_const_mul]
  unfold Zq
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at *
  linear_combination q * hparts

/-- The right-hand side of the one-sided exit identity, as a function of `v`. -/
noncomputable def Vf (ψ : ℝ → ℝ) (κ q : ℝ) (W : ℝ → ℝ) (x v : ℝ) : ℝ :=
  Real.exp (v * x) * (1 + (q - ψ v) * ∫ y in (0:ℝ)..x, Real.exp (-(v * y)) * W y)
    - (q - ψ v) / (κ - v) * W x

lemma Vf_hasDerivWithinAt (ψ : ℝ → ℝ) (m κ q : ℝ) (hκ : κ ≠ 0) (W : ℝ → ℝ)
    (hcont : ContinuousOn W (Ici 0)) (hneg : ∀ y, y < 0 → W y = 0)
    (hψ : HasDerivWithinAt ψ m (Ici 0) 0) (hψ0 : ψ 0 = 0) (x : ℝ) (hx : 0 ≤ x) :
    HasDerivWithinAt (Vf ψ κ q W x)
      (Zbar q W x - m * Wbar W x - (q - m * κ) / κ ^ 2 * W x) (Ici 0) 0 := by
  have hWi := VPAux.W_ii W hcont hneg
  have hI := (I_hasDerivAt W hWi x).hasDerivWithinAt (s := Ici 0)
  have hE : HasDerivWithinAt (fun v => Real.exp (v * x)) (Real.exp (0 * x) * x) (Ici 0) 0 :=
    (((hasDerivAt_id (0:ℝ)).mul_const x).exp.hasDerivWithinAt).congr_deriv (by simp)
  have hA := (hasDerivWithinAt_const (0:ℝ) (Ici 0) q).sub hψ
  have hB := hA.mul hI
  have hC := (hasDerivWithinAt_const (0:ℝ) (Ici 0) (1:ℝ)).add hB
  have hD := hE.mul hC
  have hden := (hasDerivWithinAt_const (0:ℝ) (Ici 0) κ).sub (hasDerivWithinAt_id (0:ℝ) (Ici 0))
  have hF := (hA.div hden (by simpa using hκ)).mul_const (W x)
  have hG := hD.sub hF
  unfold Vf
  refine hG.congr_deriv ?_
  rw [Zbar_eq q W hcont hneg x hx]
  have hI0 : (∫ y in (0:ℝ)..x, Real.exp (-(0 * y)) * W y) = Wbar W x := by
    unfold Wbar; congr 1; ext y; simp
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id, hI0, hψ0]
  simp only [zero_mul, Real.exp_zero, one_mul, sub_zero, zero_add]
  unfold Zq
  field_simp
  ring

end AvramDividend.BailOut.L3P2Aux



open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.L3P2Aux

open AvramDividend.BailOut
open Avram2004.Markov92562e40 (kap kap_pos Phi_eq_kap psi_gt_of_kap_lt tilt_zero W_eq_Wq
  isScaleFun_Wq' isScaleFun_unique)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- The discounted overshoot functional. -/
noncomputable def fL (X : ℝ≥0 → Ω → ℝ) (q x : ℝ) (ω : Ω) : ℝ :=
  if T0 X x ω < ⊤ then Real.exp (-q * (T0 X x ω).toReal) * (x + X (T0 X x ω).toNNReal ω) else 0

lemma T0_val_nonpos (X : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hrc : ∀ t, ContinuousWithinAt (fun s => X s ω) (Ici t) t) (x : ℝ) (hT : T0 X x ω < ⊤) :
    x + X (T0 X x ω).toNNReal ω ≤ 0 := by
  set τ := (T0 X x ω).toNNReal with hτ
  have hTτ : T0 X x ω = (τ : ℝ≥0∞) := (ENNReal.coe_toNNReal hT.ne).symm
  by_contra hpos
  push Not at hpos
  have hev : ∀ᶠ s in 𝓝[Ici τ] τ, 0 < x + X s ω :=
    ((continuousWithinAt_const.add (hrc τ)).eventually (lt_mem_nhds hpos))
  obtain ⟨u, hu, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hev
  obtain ⟨b, hb, hbsub⟩ := exists_Ico_subset_of_mem_nhds hu ⟨τ + 1, by simp⟩
  have hbT : ((b : ℝ≥0) : ℝ≥0∞) ≤ T0 X x ω := by
    unfold T0
    refine le_iInf₂ fun s hs => ?_
    by_contra hlt
    push Not at hlt
    have hlt' : s < b := by exact_mod_cast hlt
    have hts : τ ≤ s := by
      have : T0 X x ω ≤ (s : ℝ≥0∞) := iInf₂_le s hs
      rw [hTτ] at this; exact_mod_cast this
    have := hsub ⟨hbsub ⟨hts, hlt'⟩, hts⟩
    simp only [Set.mem_ofPred_eq] at this
    linarith
  rw [hTτ] at hbT
  have : b ≤ τ := by exact_mod_cast hbT
  exact absurd this (not_le.2 hb)

/-- Step 2: differentiate the exit identity at `v = 0+`. -/
lemma step2 [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ)
    (hrc : ∀ ω t, ContinuousWithinAt (fun s => X s ω) (Ici t) t) (q x κ : ℝ) (hκ : 0 < κ)
    (V : ℝ → ℝ) (V' : ℝ) (hV : HasDerivWithinAt V V' (Ici 0) 0)
    (hg : ∀ v, 0 ≤ v → v < κ → Integrable (gfun X q v x) P ∧ ∫ ω, gfun X q v x ω ∂P = V v) :
    Integrable (fL X q x) P ∧ ∫ ω, fL X q x ω ∂P = V' := by
  set vn : ℕ → ℝ := fun n => κ / ((n:ℝ) + 2) with hvn
  have hvpos : ∀ n, 0 < vn n := fun n => by simp only [hvn]; positivity
  have hvlt : ∀ n, vn n < κ := fun n => by
    simp only [hvn]
    rw [div_lt_iff₀ (by positivity)]
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hvt : Tendsto vn atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n:ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa using h1.inv_tendsto_atTop.const_mul κ |>.congr (fun n => by simp [hvn, div_eq_mul_inv])
  have hvt' : Tendsto vn atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hvt, Eventually.of_forall hvpos⟩
  set h : ℕ → Ω → ℝ := fun n ω => (gfun X q 0 x ω - gfun X q (vn n) x ω) / vn n with hh
  set F : Ω → ℝ := fun ω => -fL X q x ω with hF
  have hint : ∀ n, Integrable (h n) P := fun n =>
    ((hg 0 le_rfl hκ).1.sub (hg (vn n) (hvpos n).le (hvlt n)).1).div_const _
  -- pointwise facts
  have hpt : ∀ ω, 0 ≤ F ω ∧ (∀ n, 0 ≤ h n ω ∧ h n ω ≤ F ω) ∧
      Tendsto (fun n => h n ω) atTop (𝓝 (F ω)) := by
    intro ω
    by_cases hT : T0 X x ω < ⊤
    · set a := -q * (T0 X x ω).toReal with ha
      set u := x + X (T0 X x ω).toNNReal ω with hu
      have hu0 : u ≤ 0 := T0_val_nonpos X ω (hrc ω) x hT
      have hgv : ∀ v, gfun X q v x ω = Real.exp (a + v * u) := fun v => by
        simp only [gfun, if_pos hT, ha, hu]
      have hFω : F ω = -(Real.exp a * u) := by simp only [hF, fL, if_pos hT, ha, hu]
      have hhn : ∀ n, h n ω = Real.exp a * ((1 - Real.exp (vn n * u)) / vn n) := fun n => by
        simp only [hh, hgv, zero_mul, add_zero, Real.exp_add]
        ring
      refine ⟨?_, fun n => ⟨?_, ?_⟩, ?_⟩
      · rw [hFω]; have := Real.exp_pos a; nlinarith
      · rw [hhn]
        apply mul_nonneg (Real.exp_pos a).le
        apply div_nonneg _ (hvpos n).le
        have : Real.exp (vn n * u) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hvpos n])
        linarith
      · rw [hhn, hFω]
        have h1 := Real.add_one_le_exp (vn n * u)
        have h2 : (1 - Real.exp (vn n * u)) / vn n ≤ -u := by
          rw [div_le_iff₀ (hvpos n)]; nlinarith
        have := mul_le_mul_of_nonneg_left h2 (Real.exp_pos a).le
        linarith
      · rw [hFω]
        have hd : HasDerivAt (fun v => Real.exp (v * u)) (Real.exp (0 * u) * u) 0 := by
          have := ((hasDerivAt_id (0:ℝ)).mul_const u).exp
          simpa using this
        have hs := (hd.tendsto_slope_zero_right).comp hvt'
        simp only [zero_mul, Real.exp_zero, one_mul, zero_add, smul_eq_mul] at hs
        have := (hs.const_mul (Real.exp a)).neg
        refine this.congr (fun n => ?_)
        simp only [Function.comp, hhn]
        field_simp
        ring
    · have hgv : ∀ v, gfun X q v x ω = 0 := fun v => by simp only [gfun, if_neg hT]
      have hFω : F ω = 0 := by simp only [hF, fL, if_neg hT, neg_zero]
      have hhn : ∀ n, h n ω = 0 := fun n => by simp only [hh, hgv, sub_zero, zero_div]
      refine ⟨hFω.ge, fun n => ⟨(hhn n).ge, by rw [hhn, hFω]⟩, ?_⟩
      rw [hFω]
      exact tendsto_const_nhds.congr (fun n => (hhn n).symm)
  -- the integrals of `h n`
  have hslope := (hasDerivWithinAt_iff_tendsto_slope.1 hV)
  have hset : Ici (0:ℝ) \ {0} = Ioi 0 := by
    ext v; simp only [mem_diff, mem_Ici, mem_singleton_iff, mem_Ioi]
    constructor
    · rintro ⟨h1, h2⟩; exact lt_of_le_of_ne h1 (Ne.symm h2)
    · intro h; exact ⟨h.le, h.ne'⟩
  rw [hset] at hslope
  have hIh : ∀ n, ∫ ω, h n ω ∂P = -slope V 0 (vn n) := by
    intro n
    simp only [hh]
    rw [integral_div, integral_sub (hg 0 le_rfl hκ).1 (hg (vn n) (hvpos n).le (hvlt n)).1,
      (hg 0 le_rfl hκ).2, (hg (vn n) (hvpos n).le (hvlt n)).2, slope_def_field]
    rw [sub_zero]
    ring
  have hIlim : Tendsto (fun n => ∫ ω, h n ω ∂P) atTop (𝓝 (-V')) :=
    ((hslope.comp hvt').neg).congr (fun n => (hIh n).symm)
  -- measurability and integrability of `F`
  have hFm : AEStronglyMeasurable F P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hint n).aestronglyMeasurable)
      (Eventually.of_forall fun ω => (hpt ω).2.2)
  have hlin : ∫⁻ ω, ENNReal.ofReal (F ω) ∂P ≤ ENNReal.ofReal (-V') := by
    have hfat := lintegral_liminf_le' (μ := P) (u := (atTop : Filter ℕ))
      (f := fun n ω => ENNReal.ofReal (h n ω))
      (fun n => (hint n).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
    have hl1 : (fun ω => liminf (fun n => ENNReal.ofReal (h n ω)) atTop)
        = fun ω => ENNReal.ofReal (F ω) := by
      funext ω
      exact ((ENNReal.continuous_ofReal.tendsto _).comp (hpt ω).2.2).liminf_eq
    have hl2 : liminf (fun n => ∫⁻ ω, ENNReal.ofReal (h n ω) ∂P) atTop = ENNReal.ofReal (-V') := by
      have : (fun n => ∫⁻ ω, ENNReal.ofReal (h n ω) ∂P)
          = fun n => ENNReal.ofReal (∫ ω, h n ω ∂P) := by
        funext n
        exact (ofReal_integral_eq_lintegral_ofReal (hint n)
          (Eventually.of_forall fun ω => ((hpt ω).2.1 n).1)).symm
      rw [this]
      exact ((ENNReal.continuous_ofReal.tendsto _).comp hIlim).liminf_eq
    rw [hl1, hl2] at hfat
    exact hfat
  have hFint : Integrable F P := by
    refine ⟨hFm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => (hpt ω).1)]
    exact lt_of_le_of_lt hlin ENNReal.ofReal_lt_top
  have hDCT : Tendsto (fun n => ∫ ω, h n ω ∂P) atTop (𝓝 (∫ ω, F ω ∂P)) :=
    tendsto_integral_of_dominated_convergence F (fun n => (hint n).aestronglyMeasurable) hFint
      (fun n => Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg ((hpt ω).2.1 n).1]
        exact ((hpt ω).2.1 n).2)
      (Eventually.of_forall fun ω => (hpt ω).2.2)
  have hEq : ∫ ω, F ω ∂P = -V' := tendsto_nhds_unique hDCT hIlim
  have hfF : fL X q x = fun ω => -F ω := by funext ω; simp [hF]
  refine ⟨?_, ?_⟩
  · rw [hfF]; exact hFint.neg
  · rw [hfF, integral_neg, hEq, neg_neg]

end AvramDividend.BailOut.L3P2Aux



open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.L3P2Aux

open AvramDividend.BailOut
open Avram2004.Markov92562e40 (kap kap_pos Phi_eq_kap psi_gt_of_kap_lt tilt_zero W_eq_Wq
  isScaleFun_Wq' isScaleFun_unique)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- Step 1: the one-sided exit identity for the strict passage time, started at `x ≥ 0`. -/
lemma step1 [IsProbabilityMeasure P] (L : AvramDividend.Classical.SpectrallyNegativeLevy P 𝓕)
    (hX : Avram2004.Shared.IsSNLevyWrt 𝓕 P L.X) {q : ℝ} (hq : 0 < q) (W : ℝ → ℝ)
    (hcont : ContinuousOn W (Ici 0)) (hneg : ∀ y, y < 0 → W y = 0)
    (ψ : ℝ → ℝ) (hpsi : ∀ θ, 0 ≤ θ → Avram2004.Shared.psi P L.X θ = ψ θ)
    (hWW : ∀ y, 0 < y → Avram2004.EX.WW P L.X q y = W y)
    {v : ℝ} (hv0 : 0 ≤ v) (hvk : v < kap P L.X q) (x : ℝ) (hx : 0 ≤ x) :
    Integrable (gfun L.X q v x) P ∧
      ∫ ω, gfun L.X q v x ω ∂P = Vf ψ (kap P L.X q) q W x v := by
  set ε : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 1) with hε
  have hεpos : ∀ n, 0 < ε n := fun n => by simp only [hε]; positivity
  have hεt : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hy : ∀ n, 0 < x + ε n := fun n => by linarith [hεpos n]
  have hS := fun n => Avram2004.EX.S_one_sided 𝓕 P L.X hX hq hv0 hvk (hy n)
  set F : ℕ → Ω → ℝ := fun n ω =>
    Avram2004.EX.wexp L.X q v (x + ε n) (Avram2004.Exit.Tminus (x + ε n) L.X 0 ω) ω with hF
  have hbd : ∀ n ω, ‖F n ω‖ ≤ 1 := fun n ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (wexp_nonneg _ _ _ _ _ _)]
    exact wexp_le_one L.X ω (L.rightCont ω) q v _ hq.le hv0
  have hpt : ∀ ω, Tendsto (fun n => F n ω) atTop (𝓝 (gfun L.X q v x ω)) := fun ω =>
    passage_limit L.X ω (L.rightCont ω) (L.X_zero ω) x hx q v ε hεpos hεt
  have hmeas : AEStronglyMeasurable (gfun L.X q v x) P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hS n).1.aestronglyMeasurable)
      (Eventually.of_forall hpt)
  have hgb : ∀ ω, ‖gfun L.X q v x ω‖ ≤ 1 := fun ω =>
    le_of_tendsto' ((continuous_norm.tendsto _).comp (hpt ω)) (fun n => hbd n ω)
  have hint : Integrable (gfun L.X q v x) P :=
    (integrable_const (1:ℝ)).mono' hmeas (Eventually.of_forall hgb)
  have hlimL : Tendsto (fun n => ∫ ω, F n ω ∂P) atTop (𝓝 (∫ ω, gfun L.X q v x ω ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      (fun n => (hS n).1.aestronglyMeasurable) (integrable_const 1)
      (fun n => Eventually.of_forall (hbd n)) (Eventually.of_forall hpt)
  have hWi := VPAux.W_ii W hcont hneg
  have hgi : ∀ a b : ℝ, IntervalIntegrable (fun y => Real.exp (-(v * y)) * W y) volume a b :=
    fun a b => (hWi a b).continuousOn_mul (by fun_prop)
  have hInt : ∀ y : ℝ, 0 < y → (∫ z in (0:ℝ)..y, Real.exp (-(v * z)) * Avram2004.EX.WW P L.X q z)
      = ∫ z in (0:ℝ)..y, Real.exp (-(v * z)) * W z := by
    intro y hy0
    rw [intervalIntegral.integral_of_le hy0.le, intervalIntegral.integral_of_le hy0.le]
    exact setIntegral_congr_fun measurableSet_Ioc fun z hz => by
      simp only [hWW z hz.1]
  have hR : ∀ n, ∫ ω, F n ω ∂P = Vf ψ (kap P L.X q) q W (x + ε n) v := by
    intro n
    rw [(hS n).2]
    unfold Avram2004.EX.ZZ Vf
    rw [hpsi v hv0, hInt _ (hy n), hWW _ (hy n)]
  have hxn : Tendsto (fun n => x + ε n) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add hεt
  have hlimR : Tendsto (fun n => Vf ψ (kap P L.X q) q W (x + ε n) v) atTop
      (𝓝 (Vf ψ (kap P L.X q) q W x v)) := by
    unfold Vf
    have hE : Tendsto (fun n => Real.exp (v * (x + ε n))) atTop (𝓝 (Real.exp (v * x))) :=
      (Real.continuous_exp.tendsto _).comp (hxn.const_mul v)
    have hP : Tendsto (fun n => ∫ y in (0:ℝ)..(x + ε n), Real.exp (-(v * y)) * W y) atTop
        (𝓝 (∫ y in (0:ℝ)..x, Real.exp (-(v * y)) * W y)) :=
      ((intervalIntegral.continuous_primitive hgi 0).tendsto x).comp hxn
    have hWl : Tendsto (fun n => W (x + ε n)) atTop (𝓝 (W x)) :=
      (hcont x hx).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hxn, Eventually.of_forall fun n => show (0:ℝ) ≤ x + ε n from (hy n).le⟩)
    exact (hE.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul hP))).sub
      (tendsto_const_nhds.mul hWl)
  refine ⟨hint, tendsto_nhds_unique hlimL ?_⟩
  exact hlimR.congr (fun n => (hR n).symm)

theorem prop2_core [IsProbabilityMeasure P] (Lv : SpectrallyNegativeLevy P 𝓕)
    (hL : Lv.StandingAssumptions) {q : ℝ} (hq : 0 < q) {W : ℝ → ℝ}
    (hW : Lv.triplet.IsScaleFunction q W) (x : ℝ) (hx : 0 ≤ x) :
    Integrable (fL Lv.X q x) P ∧
      ∫ ω, fL Lv.X q x ω ∂P = Zbar q W x - Lv.psiDerivZero * Wbar W x
        - (q - Lv.psiDerivZero * Lv.triplet.Phi q) / Lv.triplet.Phi q ^ 2 * W x := by
  obtain ⟨L, -, -, -, hXae, hψ, -, -, -, hmean, -⟩ := classical_bridge Lv
  set X := L.X with hXdef
  have hX : Avram2004.Shared.IsSNLevyWrt 𝓕 P X := DFAux.isSNLevyWrt_of Lv hL hq hW L hψ
  have hpsi : ∀ θ : ℝ, 0 ≤ θ →
      Avram2004.Shared.psi P X θ = Lv.triplet.laplaceExponent θ := by
    intro θ hθ
    simp only [Avram2004.Shared.psi, cgf, mgf]
    rw [(L.laplace 1 θ hθ).2, Real.log_exp, ← hψ]
    simp [AvramDividend.Classical.SpectrallyNegativeLevy.ψ]
  have hpsi0 : Avram2004.Shared.psi P X 0 = 0 := by simp [Avram2004.Shared.psi]
  set κ := kap P X q with hκ
  have hκpos : 0 < κ := kap_pos 𝓕 P X hX hq
  have hPhi : Lv.triplet.Phi q = κ := by
    rw [hκ, ← Phi_eq_kap 𝓕 P X hX hq]
    unfold LevyTriplet.Phi Avram2004.Shared.Phi
    congr 1
    ext θ
    simp only [mem_setOf_eq]
    constructor
    · rintro ⟨h0, h⟩
      exact ⟨h0, by rw [hpsi θ h0]; exact h⟩
    · rintro ⟨h0, h⟩
      exact ⟨h0, by rw [← hpsi θ h0]; exact h⟩
  set W₀ : ℝ → ℝ := fun y => if y ≤ 0 then 0 else W y with hW₀
  have hW₀sc : Avram2004.Shared.IsScaleFun (Avram2004.Shared.tilt P X 0) q W₀ := by
    rw [tilt_zero]
    refine ⟨fun x => ?_, fun x hx => if_pos hx, ?_, fun θ hθ => ?_⟩
    · simp only [hW₀]
      split_ifs
      · exact le_rfl
      · exact hW.2.1 x
    · exact (hW.2.2.1.mono Ioi_subset_Ici_self).congr fun y hy => if_neg (not_le.2 hy)
    · rw [Phi_eq_kap 𝓕 P X hX hq] at hθ
      have hθ0 : 0 ≤ θ := by linarith
      have hcongr : ∫ x in Ioi (0:ℝ), Real.exp (-θ * x) * W₀ x
          = ∫ x in Ioi (0:ℝ), Real.exp (-θ * x) * W x :=
        setIntegral_congr_fun measurableSet_Ioi fun y hy => by
          simp only [hW₀, if_neg (not_le.2 (show (0:ℝ) < y from hy))]
      have hval := hW.2.2.2.2 θ (by rw [hPhi]; exact hθ)
      have hgt := psi_gt_of_kap_lt 𝓕 P X hX hq hθ
      rw [hpsi θ hθ0] at hgt
      have hint : ∫ x in Ioi (0:ℝ), Real.exp (-θ * x) * W₀ x
          = (Avram2004.Shared.psi P X θ - q)⁻¹ := by
        rw [hcongr, hval, hpsi θ hθ0, one_div]
      refine ⟨?_, hint⟩
      by_contra hni
      have h0 := integral_undef hni
      rw [h0, hpsi θ hθ0] at hint
      have : 0 < (Lv.triplet.laplaceExponent θ - q)⁻¹ := inv_pos.2 (by linarith)
      linarith
  have hWW0 : Avram2004.EX.WW P X q = W₀ := by
    show Avram2004.Shared.W P X 0 q = W₀
    rw [W_eq_Wq 𝓕 P X hX hq]
    exact isScaleFun_unique (isScaleFun_Wq' 𝓕 P X hX hq) hW₀sc
  have hWW : ∀ y, 0 < y → Avram2004.EX.WW P X q y = W y := fun y hy => by
    rw [hWW0]; simp only [hW₀, if_neg (not_le.2 hy)]
  -- the right derivative of the Laplace exponent at `0`
  have hX1 : Integrable (X 1) P := by
    refine hL.2.2.congr ?_
    filter_upwards [hXae] with ω hω
    exact (hω 1).symm
  set m : ℝ := ∫ ω, X 1 ω ∂P with hm
  have hψder : HasDerivWithinAt Lv.triplet.laplaceExponent m (Ici 0) 0 := by
    have hmg := mgf_hasDerivWithinAt hX1 (fun θ hθ => (L.laplace 1 θ hθ).1)
    have h1 : (fun θ => ∫ ω, Real.exp (θ * X 1 ω) ∂P) 0 ≠ 0 := by simp
    have hlog := hmg.log h1
    have hval : ∫ ω, Real.exp (0 * X 1 ω) ∂P = 1 := by simp
    rw [hval, div_one] at hlog
    refine hlog.congr (fun θ hθ => ?_) ?_
    · rw [← hpsi θ hθ]
      simp only [Avram2004.Shared.psi, cgf, mgf]
    · rw [← hpsi 0 le_rfl]
      simp only [Avram2004.Shared.psi, cgf, mgf]
  have hψ0 : Lv.triplet.laplaceExponent 0 = 0 := by rw [← hpsi 0 le_rfl, hpsi0]
  have hV := Vf_hasDerivWithinAt Lv.triplet.laplaceExponent m κ q hκpos.ne' W hW.2.2.1 hW.1
    hψder hψ0 x hx
  have hst := step2 X (fun ω t => L.rightCont ω t) q x κ hκpos _ _ hV
    (fun v hv0 hvk => step1 L hX hq W hW.2.2.1 hW.1 Lv.triplet.laplaceExponent hpsi hWW hv0 hvk
      x hx)
  -- transfer from `L.X` to `Lv.X`
  have hae : fL X q x =ᵐ[P] fL Lv.X q x := by
    filter_upwards [hXae] with ω hω
    have hω' : ∀ t, L.X t ω = Lv.X t ω := hω
    simp only [fL, T0, hXdef, hω']
    rfl
  have hm' : m = Lv.psiDerivZero := hmean
  rw [hPhi, ← hm']
  exact ⟨hst.1.congr hae, by rw [← integral_congr_ae hae]; exact hst.2⟩

end AvramDividend.BailOut.L3P2Aux


theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P]
    {𝓕 : MeasureTheory.Filtration NNReal mΩ} (Lv : AvramDividend.BailOut.SpectrallyNegativeLevy P 𝓕)
    (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q)
    {W : ℝ → ℝ} (hW : Lv.triplet.IsScaleFunction q W) (x : ℝ) (hx : 0 ≤ x) :
    let T0 : Ω → ENNReal := fun ω => ⨅ (t : NNReal) (_ : x + Lv.X t ω < 0), ((t : NNReal) : ENNReal)
    let f : Ω → ℝ := fun ω =>
      if T0 ω < ⊤ then Real.exp (-q * (T0 ω).toReal) * (x + Lv.X (T0 ω).toNNReal ω) else 0
    let D : ℝ := (q - Lv.psiDerivZero * Lv.triplet.Phi q) / Lv.triplet.Phi q ^ 2
    MeasureTheory.Integrable f P ∧
      ∫ ω, f ω ∂P = AvramDividend.BailOut.Zbar q W x - Lv.psiDerivZero * AvramDividend.BailOut.Wbar W x
        - D * W x := by
  intro T0 f D
  exact AvramDividend.BailOut.L3P2Aux.prop2_core Lv hL hq hW x hx

