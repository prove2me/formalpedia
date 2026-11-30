-- Prove2me | solution 1 for EthierKurtz.levy_type_rcll_marginal_unique
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:57:33.658663+00:00
-- url     : https://prove2.me/submissions/3237345b-1789-4958-b037-b077a6fc4b0c

import Mathlib
import Theorems.hex_25.hex_cb.Thm_EthierKurtz_levy_type_martingale_existence
import Theorems.hex_d0.hex_cd.Thm_EthierKurtz_levy_type_rcll_modification
import Theorems.hex_e8.hex_c9.Thm_EthierKurtz_levy_type_rcll_unique_of_local
import Theorems.hex_4c.hex_6e.Thm_EthierKurtz_levy_type_small_oscillation_unique

section SBasic

open MeasureTheory Filter Topology Metric
open scoped NNReal ENNReal

namespace LevyJ2

variable {d : ℕ}

/-- ellipticity constant from pointwise positivity (finite dimension) -/
lemma exists_ell [NeZero d] (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hpos : ∀ u, u ≠ 0 → 0 < inner ℝ u (A u)) :
    ∃ c : ℝ, 0 < c ∧ ∀ u, c * ‖u‖ ^ 2 ≤ inner ℝ u (A u) := by
  have hne : (sphere (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty := by
    refine NormedSpace.sphere_nonempty.2 zero_le_one
  have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin d) => inner ℝ u (A u)) := by fun_prop
  obtain ⟨u0, hu0, hmin⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).exists_isMinOn hne
    hcont.continuousOn
  have hu0' : u0 ≠ 0 := by
    intro h; rw [h, mem_sphere, dist_self] at hu0; norm_num at hu0
  refine ⟨inner ℝ u0 (A u0), hpos u0 hu0', fun u => ?_⟩
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
  set v := ‖u‖⁻¹ • u
  have hv : v ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have h1 := hmin hv
  simp only [Set.mem_setOf_eq] at h1
  have e : inner ℝ v (A v) = ‖u‖⁻¹ ^ 2 * inner ℝ u (A u) := by
    simp only [v, map_smul, inner_smul_left, inner_smul_right]; simp; ring
  rw [e] at h1
  have : inner ℝ u0 (A u0) * ‖u‖ ^ 2 ≤ ‖u‖⁻¹ ^ 2 * inner ℝ u (A u) * ‖u‖ ^ 2 := by
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  calc inner ℝ u0 (A u0) * ‖u‖ ^ 2 ≤ _ := this
    _ = inner ℝ u (A u) := by field_simp

/-- clamp time into `[s₀, s₀+δ]` -/
def cl (s₀ δ : ℝ≥0) (t : ℝ≥0) : ℝ≥0 := min (max t s₀) (s₀ + δ)

lemma continuous_cl (s₀ δ : ℝ≥0) : Continuous (cl s₀ δ) := by unfold cl; fun_prop

lemma cl_eq {s₀ δ t : ℝ≥0} (h1 : s₀ ≤ t) (h2 : t ≤ s₀ + δ) : cl s₀ δ t = t := by
  unfold cl; rw [max_eq_left h1, min_eq_left h2]

lemma cl_mem (s₀ δ t : ℝ≥0) : s₀ ≤ cl s₀ δ t ∧ cl s₀ δ t ≤ s₀ + δ := by
  unfold cl; constructor
  · exact le_min (le_max_right _ _) (le_self_add)
  · exact min_le_right _ _

/-- radial projection onto `closedBall x₀ r` -/
noncomputable def pr (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  x₀ + (r / max r ‖x - x₀‖) • (x - x₀)

lemma continuous_pr (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) : Continuous (pr x₀ r) := by
  unfold pr
  have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin d) => r / max r ‖x - x₀‖) :=
    continuous_const.div (continuous_const.max (continuous_id.sub continuous_const).norm)
      (fun x => (lt_of_lt_of_le hr (le_max_left _ _)).ne')
  exact continuous_const.add (h1.smul (continuous_id.sub continuous_const))

lemma pr_eq (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x - x₀‖ ≤ r) : pr x₀ r x = x := by
  unfold pr; rw [max_eq_left hx, div_self hr.ne', one_smul, add_sub_cancel]

lemma dist_pr_le (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) (x : EuclideanSpace ℝ (Fin d)) :
    ‖pr x₀ r x - x₀‖ ≤ r := by
  unfold pr
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hm : 0 < max r ‖x - x₀‖ := lt_of_lt_of_le hr (le_max_left _ _)
  rw [div_mul_eq_mul_div, div_le_iff₀ hm]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le

/-- cutoff: `1` on `closedBall x₀ r`, `0` outside `ball x₀ (2r)` -/
noncomputable def cut (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  max 0 (min 1 (2 - ‖x - x₀‖ / r))

lemma continuous_cut (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ) : Continuous (cut x₀ r) := by
  unfold cut; fun_prop

lemma cut_nonneg (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ cut x₀ r x := le_max_left _ _

lemma cut_le_one (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    cut x₀ r x ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma cut_eq_one (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x - x₀‖ ≤ r) : cut x₀ r x = 1 := by
  unfold cut
  have : 1 ≤ 2 - ‖x - x₀‖ / r := by
    have : ‖x - x₀‖ / r ≤ 1 := (div_le_one hr).2 hx
    linarith
  rw [min_eq_left this, max_eq_right zero_le_one]

lemma cut_eq_zero (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) {x : EuclideanSpace ℝ (Fin d)}
    (hx : 2 * r ≤ ‖x - x₀‖) : cut x₀ r x = 0 := by
  unfold cut
  have : 2 ≤ ‖x - x₀‖ / r := by rw [le_div_iff₀ hr]; linarith
  have h2 : 2 - ‖x - x₀‖ / r ≤ 0 := by linarith
  rw [min_eq_right (by linarith), max_eq_left h2]

end LevyJ2

end SBasic

section SNu

open MeasureTheory Filter Topology Metric
open scoped NNReal ENNReal

namespace LevyJ2

variable {d : ℕ}

/-- **Small jumps are uniformly small on compacts** (Dini). -/
lemma small_jumps {X : Type*} [TopologicalSpace X] (ν : X → Measure (EuclideanSpace ℝ (Fin d)))
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hcont : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)))
    {K : Set X} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ z ∈ K, ∫ y in closedBall 0 ρ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z) ≤ ε := by
  set w : EuclideanSpace ℝ (Fin d) → ℝ := fun y => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)
  have hw0 : ∀ y, 0 ≤ w y := fun y => by positivity
  set s : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n => closedBall 0 (1 / ((n : ℝ) + 1))
  have hs_anti : Antitone s := by
    intro m n hmn
    refine closedBall_subset_closedBall ?_
    gcongr
  have hinter : (⋂ n, s n) = {0} := by
    ext y; simp only [Set.mem_iInter, Set.mem_singleton_iff, s, mem_closedBall, dist_zero_right]
    constructor
    · intro h
      by_contra hy
      have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      linarith [h n]
    · rintro rfl n; simp; positivity
  set F : ℕ → X → ℝ := fun n z => ∫ y in s n, w y ∂(ν z)
  have hF_tend : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 0) := by
    intro z
    have := tendsto_setIntegral_of_antitone (μ := ν z) (f := w) (fun n => measurableSet_closedBall)
      hs_anti ⟨0, (hfinite z).integrableOn⟩
    rw [hinter] at this
    have h0 : ∫ y in ({0} : Set (EuclideanSpace ℝ (Fin d))), w y ∂(ν z) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
      rw [Set.mem_singleton_iff] at hy; simp [w, hy]
    rwa [h0] at this
  have hU := Monotone.tendstoUniformlyOn_of_forall_tendsto (F := fun n z => -F n z) (f := fun _ => (0:ℝ))
    hK (fun n => (hcont _ measurableSet_closedBall).neg.continuousOn)
    (fun z _ m n hmn => by
      simp only [neg_le_neg_iff, F]
      exact setIntegral_mono_set (hfinite z).integrableOn (Eventually.of_forall fun y => hw0 y)
        (Eventually.of_forall (hs_anti hmn)))
    continuousOn_const (fun z _ => by simpa using (hF_tend z).neg)
  rw [Metric.tendstoUniformlyOn_iff] at hU
  obtain ⟨n, hn⟩ := (hU ε hε).exists
  refine ⟨1 / ((n : ℝ) + 1), by positivity, fun z hz => ?_⟩
  have := hn z hz
  rw [dist_eq_norm, zero_sub, norm_neg, Real.norm_eq_abs] at this
  have h' : F n z ≤ ε := by rw [abs_neg] at this; exact (le_abs_self _).trans this.le
  exact h'

end LevyJ2

end SNu

section SMain

open MeasureTheory Filter Topology Metric
open scoped NNReal ENNReal ContDiff

namespace LevyJ2

variable {d : ℕ}

/-- weighted setwise integral of a scaled measure -/
lemma setIntegral_w_smul (c : ℝ) (hc : 0 ≤ c) (m : Measure (EuclideanSpace ℝ (Fin d)))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ENNReal.ofReal c • m) =
      c * ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂m := by
  rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul]

theorem j2 (d : ℕ) [NeZero d]
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (ha : Continuous a) (hb : Measurable b)
    (hbounded : ∃ M : ℝ, ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (hsym : ∀ z u v, inner ℝ (a z u) v = inner ℝ u (a z v))
    (hpos : ∀ z u, u ≠ 0 → 0 < inner ℝ u (a z u))
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
      ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hsetwise : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    ∀ (Ω₁ : Type) (m₁ : MeasurableSpace Ω₁),
      letI : MeasurableSpace Ω₁ := m₁
      ∀ P₁ : Measure Ω₁, IsProbabilityMeasure P₁ →
        ∀ X₁ : ℝ≥0 → Ω₁ → EuclideanSpace ℝ (Fin d),
          (∀ w (t : ℝ≥0), ContinuousWithinAt (fun s => X₁ s w) (Set.Ici t) t) →
          (∀ w (t : ℝ≥0), 0 < t → ∃ l, Tendsto (fun s => X₁ s w) (𝓝[<] t) (𝓝 l)) →
          EthierKurtz.SolvesLevyTypeMartingaleProblem a b ν μ P₁ X₁ →
          ∀ (Ω₂ : Type) (m₂ : MeasurableSpace Ω₂),
            letI : MeasurableSpace Ω₂ := m₂
            ∀ P₂ : Measure Ω₂, IsProbabilityMeasure P₂ →
              ∀ X₂ : ℝ≥0 → Ω₂ → EuclideanSpace ℝ (Fin d),
                (∀ w (t : ℝ≥0), ContinuousWithinAt (fun s => X₂ s w) (Set.Ici t) t) →
                (∀ w (t : ℝ≥0), 0 < t → ∃ l, Tendsto (fun s => X₂ s w) (𝓝[<] t) (𝓝 l)) →
                EthierKurtz.SolvesLevyTypeMartingaleProblem a b ν μ P₂ X₂ →
                ∀ t : ℝ≥0, Measure.map (X₁ t) P₁ = Measure.map (X₂ t) P₂ := by
  obtain ⟨M, hM⟩ := hbounded
  refine EthierKurtz.levy_type_rcll_unique_of_local d a b ν
    ⟨ha.measurable, hb, ⟨M, hM⟩, hfinite, fun Γ hΓ => ⟨(hsetwise Γ hΓ).1.measurable, (hsetwise Γ hΓ).2⟩⟩
    ?_ μ
  intro s₀ x₀
  set a₀ := a (s₀, x₀)
  obtain ⟨c, hc, hell⟩ := exists_ell a₀ (hpos (s₀, x₀))
  obtain ⟨ε, hε, hJS⟩ := EthierKurtz.levy_type_small_oscillation_unique d a₀ c hc (hsym (s₀, x₀)) hell
  obtain ⟨η, hη, hcont⟩ := Metric.continuous_iff.1 ha (s₀, x₀) ε hε
  set r : ℝ := η / 2 with hr
  have hr0 : 0 < r := by positivity
  set δ : ℝ≥0 := ⟨η / 2, by positivity⟩ with hδ
  have hδ0 : 0 < δ := by rw [hδ]; exact_mod_cast (by positivity : (0:ℝ) < η / 2)
  set K : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)) := Set.Icc s₀ (s₀ + δ) ×ˢ closedBall x₀ r
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨ρ, hρ, hsmall⟩ := small_jumps ν hfinite (fun Γ hΓ => (hsetwise Γ hΓ).1) hK hε
  -- local coefficients
  set q : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ≥0 × EuclideanSpace ℝ (Fin d) :=
    fun z => (cl s₀ δ z.1, pr x₀ r z.2) with hq
  have hq_cont : Continuous q := ((continuous_cl s₀ δ).comp continuous_fst).prodMk
    ((continuous_pr x₀ hr0).comp continuous_snd)
  have hqK : ∀ z, q z ∈ K := fun z =>
    ⟨⟨(cl_mem s₀ δ z.1).1, (cl_mem s₀ δ z.1).2⟩, by
      rw [mem_closedBall, dist_eq_norm]; exact dist_pr_le x₀ hr0 z.2⟩
  have hqdist : ∀ z, dist (q z) (s₀, x₀) < η := by
    intro z
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · have h1 := cl_mem s₀ δ z.1
      have : dist (cl s₀ δ z.1) s₀ ≤ η / 2 := by
        rw [NNReal.dist_eq, abs_le]
        constructor
        · have : (s₀ : ℝ) ≤ cl s₀ δ z.1 := by exact_mod_cast h1.1
          linarith [show (0:ℝ) ≤ η / 2 by positivity]
        · have : (cl s₀ δ z.1 : ℝ) ≤ s₀ + δ := by exact_mod_cast h1.2
          have hδe : (δ : ℝ) = η / 2 := rfl
          linarith
      simp only [q]; linarith
    · simp only [q]; rw [dist_eq_norm]; linarith [dist_pr_le x₀ hr0 z.2]
  set a' : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    fun z => a (q z) with ha'
  set ν' : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)) :=
    fun z => ENNReal.ofReal (cut x₀ r z.2) • ν (q z) with hν'
  have ha'_cont : Continuous a' := ha.comp hq_cont
  have ha'_close : ∀ z, ‖a' z - a₀‖ ≤ ε := fun z => by
    have := hcont (q z) (hqdist z); rw [dist_eq_norm] at this; exact this.le
  have ha'_bdd : ∀ z, ‖a' z‖ ≤ M ∧ ‖b z‖ ≤ M := fun z => ⟨(hM (q z)).1, (hM z).2⟩
  have ha'_sym : ∀ z u v, inner ℝ (a' z u) v = inner ℝ u (a' z v) := fun z => hsym (q z)
  have ha'_pos : ∀ z u, u ≠ 0 → 0 < inner ℝ u (a' z u) := fun z => hpos (q z)
  have hν'_fin : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν' z) :=
    fun z => (hfinite (q z)).smul_measure ENNReal.ofReal_ne_top
  have hν'_eq : ∀ Γ z, ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν' z) =
      cut x₀ r z.2 * ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν (q z)) := fun Γ z =>
    setIntegral_w_smul _ (cut_nonneg x₀ r z.2) _ Γ
  have hν'_set : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν' z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν' z)| ≤ M := by
    intro Γ hΓ
    obtain ⟨MΓ, hMΓ⟩ := (hsetwise Γ hΓ).2
    refine ⟨?_, MΓ, fun z => ?_⟩
    · simp_rw [hν'_eq Γ]
      exact ((continuous_cut x₀ r).comp continuous_snd).mul ((hsetwise Γ hΓ).1.comp hq_cont)
    · rw [hν'_eq Γ, abs_mul, abs_of_nonneg (cut_nonneg x₀ r z.2)]
      calc cut x₀ r z.2 * |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν (q z))|
          ≤ 1 * MΓ := mul_le_mul (cut_le_one x₀ r z.2) (hMΓ (q z)) (abs_nonneg _) zero_le_one
        _ = MΓ := one_mul _
  have hν'_small : ∀ z, ∫ y in closedBall 0 ρ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν' z) ≤ ε := by
    intro z
    rw [hν'_eq]
    have h1 := hsmall (q z) (hqK z)
    have h0 : 0 ≤ ∫ y in closedBall 0 ρ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν (q z)) :=
      setIntegral_nonneg measurableSet_closedBall (fun y _ => by positivity)
    calc cut x₀ r z.2 * _ ≤ 1 * ε := mul_le_mul (cut_le_one x₀ r z.2) h1 h0 zero_le_one
      _ = ε := one_mul _
  have hν'_loc : ∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)), ‖x₀‖ + 2 * r < ‖x‖ → ν' (t, x) = 0 := by
    intro t x hx
    have : 2 * r ≤ ‖x - x₀‖ := by
      have := norm_sub_norm_le x x₀; linarith
    simp only [ν', cut_eq_zero x₀ hr0 this, ENNReal.ofReal_zero, zero_smul]
  -- shifted versions
  refine ⟨δ, hδ0, r, hr0, a', b, ν', ⟨ha'_cont.measurable, hb, ⟨M, ha'_bdd⟩, hν'_fin,
    fun Γ hΓ => ⟨(hν'_set Γ hΓ).1.measurable, (hν'_set Γ hΓ).2⟩⟩, ?_, ?_, ?_⟩
  · intro t x h1 h2 hx
    have hq' : q (t, x) = (t, x) := by
      simp only [q, cl_eq h1 h2, pr_eq x₀ hr0 hx.le]
    refine ⟨by simp only [a', hq'], rfl, ?_⟩
    simp only [ν', hq', cut_eq_one x₀ hr0 hx.le, ENNReal.ofReal_one, one_smul]
  · intro s μ' hμ'
    have hsh : Continuous (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) => ((z.1 + s, z.2) : ℝ≥0 × _)) := by
      fun_prop
    obtain ⟨Ω, m, P, hP, X, hX⟩ := EthierKurtz.levy_type_martingale_existence d
      (fun z => a' (z.1 + s, z.2)) (fun z => b (z.1 + s, z.2)) (fun z => ν' (z.1 + s, z.2))
      (ha'_cont.comp hsh) (hb.comp hsh.measurable) ⟨M, fun z => ha'_bdd _⟩ (fun z => ha'_sym _)
      (fun z => ha'_pos _) (fun z => hν'_fin _)
      (fun Γ hΓ => ⟨(hν'_set Γ hΓ).1.comp hsh, (hν'_set Γ hΓ).2.imp fun _ h z => h _⟩) μ'
    obtain ⟨Y, hr1, hl1, -, hY⟩ := EthierKurtz.levy_type_rcll_modification d
      (fun z => a' (z.1 + s, z.2)) (fun z => b (z.1 + s, z.2)) (fun z => ν' (z.1 + s, z.2))
      (ha'_cont.comp hsh) (hb.comp hsh.measurable) ⟨M, fun z => ha'_bdd _⟩ (fun z => ha'_sym _)
      (fun z => ha'_pos _) (fun z => hν'_fin _)
      (fun Γ hΓ => ⟨(hν'_set Γ hΓ).1.comp hsh, (hν'_set Γ hΓ).2.imp fun _ h z => h _⟩) μ'
      Ω m P hP X hX
    exact ⟨Ω, m, P, hP, Y, hr1, hl1, hY⟩
  · intro s μ' hμ'
    have hsh : Continuous (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) => ((z.1 + s, z.2) : ℝ≥0 × _)) := by
      fun_prop
    exact hJS (fun z => a' (z.1 + s, z.2)) (fun z => b (z.1 + s, z.2)) (fun z => ν' (z.1 + s, z.2))
      (ha'_cont.comp hsh).measurable (hb.comp hsh.measurable) ⟨M, fun z => (hM _).2⟩
      (fun z => ha'_sym _) (fun z => ha'_close _) (fun z => hν'_fin _)
      (fun Γ hΓ => ⟨((hν'_set Γ hΓ).1.comp hsh).measurable, (hν'_set Γ hΓ).2.imp fun _ h z => h _⟩)
      ⟨ρ, hρ, fun z => hν'_small _⟩ ⟨‖x₀‖ + 2 * r, fun t x hx => hν'_loc _ x hx⟩ μ' hμ'

end LevyJ2

end SMain

open MeasureTheory Filter Topology
open scoped NNReal ENNReal ContDiff

theorem solution (d : ℕ) [NeZero d]
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (ha : Continuous a) (hb : Measurable b)
    (hbounded : ∃ M : ℝ, ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (hsym : ∀ z u v, inner ℝ (a z u) v = inner ℝ u (a z v))
    (hpos : ∀ z u, u ≠ 0 → 0 < inner ℝ u (a z u))
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
      ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hsetwise : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    ∀ (Ω₁ : Type) (m₁ : MeasurableSpace Ω₁),
      letI : MeasurableSpace Ω₁ := m₁
      ∀ P₁ : Measure Ω₁, IsProbabilityMeasure P₁ →
        ∀ X₁ : ℝ≥0 → Ω₁ → EuclideanSpace ℝ (Fin d),
          (∀ w (t : ℝ≥0), ContinuousWithinAt (fun s => X₁ s w) (Set.Ici t) t) →
          (∀ w (t : ℝ≥0), 0 < t → ∃ l, Tendsto (fun s => X₁ s w) (𝓝[<] t) (𝓝 l)) →
          EthierKurtz.SolvesLevyTypeMartingaleProblem a b ν μ P₁ X₁ →
          ∀ (Ω₂ : Type) (m₂ : MeasurableSpace Ω₂),
            letI : MeasurableSpace Ω₂ := m₂
            ∀ P₂ : Measure Ω₂, IsProbabilityMeasure P₂ →
              ∀ X₂ : ℝ≥0 → Ω₂ → EuclideanSpace ℝ (Fin d),
                (∀ w (t : ℝ≥0), ContinuousWithinAt (fun s => X₂ s w) (Set.Ici t) t) →
                (∀ w (t : ℝ≥0), 0 < t → ∃ l, Tendsto (fun s => X₂ s w) (𝓝[<] t) (𝓝 l)) →
                EthierKurtz.SolvesLevyTypeMartingaleProblem a b ν μ P₂ X₂ →
                ∀ t : ℝ≥0, Measure.map (X₁ t) P₁ = Measure.map (X₂ t) P₂ :=
  LevyJ2.j2 d a b ν ha hb hbounded hsym hpos hfinite hsetwise μ
