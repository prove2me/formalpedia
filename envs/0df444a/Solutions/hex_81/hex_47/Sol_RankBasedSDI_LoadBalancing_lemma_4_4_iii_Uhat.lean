-- Prove2me | solution 1 for RankBasedSDI.LoadBalancing.lemma_4_4_iii_Uhat
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:53:53.043629+00:00
-- url     : https://prove2.me/submissions/c55b43c3-fa27-4dac-8849-3ffb6996c6a8

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_00.hex_66.Def_RankBasedSDI_LoadBalancing_Rank
import Definitions.hex_3e.hex_bc.Def_RankBasedSDI_LoadBalancing_PoissonProcess
import Definitions.hex_81.hex_d4.Def_RankBasedSDI_LoadBalancing_StochasticBasis
import Definitions.hex_c5.hex_dc.Def_RankBasedSDI_LoadBalancing_Reflection
import Definitions.hex_3d.hex_fe.Def_RankBasedSDI_LoadBalancing_CTight
import Definitions.hex_5f.hex_c4.Def_RankBasedSDI_LoadBalancing_RankBasedEquations
import Definitions.hex_47.hex_bd.Def_RankBasedSDI_LoadBalancing_Model
import Definitions.hex_4b.hex_aa.Def_RankBasedSDI_LoadBalancing_ScaledProcesses
import Theorems.hex_20.hex_7f.Thm_RankBasedSDI_LoadBalancing_lemma_4_4_ii_ctight
import Theorems.hex_6d.hex_6d.Thm_RankBasedSDI_LoadBalancing_lemma_4_4_iii_Mhat
import Theorems.hex_f1.hex_97.Thm_RankBasedSDI_LoadBalancing_lemma_4_4_iii_Phat
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open BellWilliams2001.ThresholdPolicy

namespace Aux_RankBasedSDI_Uhat
open RankBasedSDI.LoadBalancing

/-- A càdlàg path, frozen at its value at time zero for negative times, is Borel measurable. -/
theorem cadlag_measurable_max (f : ℝ → ℝ) (hf : IsCadlag f) :
    Measurable (fun s => f (max s 0)) := by
  set g : ℕ → ℝ → ℝ := fun n s => ((⌊((n : ℝ) + 1) * s⌋₊ : ℝ) + 1) / ((n : ℝ) + 1) with hg
  have hgm : ∀ n, Measurable (fun s => f (g n s)) := by
    intro n
    have : (fun s => f (g n s)) =
        (fun k : ℕ => f (((k : ℝ) + 1) / ((n : ℝ) + 1))) ∘ (fun s : ℝ => ⌊((n : ℝ) + 1) * s⌋₊) :=
      rfl
    rw [this]
    exact measurable_from_nat.comp (Nat.measurable_floor.comp (measurable_const.mul measurable_id))
  refine measurable_of_tendsto_metrizable hgm ?_
  rw [tendsto_pi_nhds]
  intro s
  have hc := hf.1 (max s 0) (le_max_right _ _)
  refine hc.tendsto.comp ?_
  have hlow : ∀ n : ℕ, max s 0 < g n s := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    simp only [hg]
    rw [lt_div_iff₀ hn]
    rcases le_total 0 s with hs | hs
    · rw [max_eq_left hs]
      have := Nat.lt_floor_add_one (((n : ℝ) + 1) * s)
      linarith
    · rw [max_eq_right hs]
      have : (0 : ℝ) ≤ (⌊((n : ℝ) + 1) * s⌋₊ : ℝ) := Nat.cast_nonneg _
      linarith
  have hup : ∀ n : ℕ, g n s ≤ max s 0 + 1 / ((n : ℝ) + 1) := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    show ((⌊((n : ℝ) + 1) * s⌋₊ : ℝ) + 1) / ((n : ℝ) + 1) ≤ max s 0 + 1 / ((n : ℝ) + 1)
    rw [div_le_iff₀ hn]
    have key : (max s 0 + 1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) = ((n : ℝ) + 1) * max s 0 + 1 := by
      field_simp
    rw [key]
    have : (⌊((n : ℝ) + 1) * s⌋₊ : ℝ) ≤ ((n : ℝ) + 1) * max s 0 := by
      rcases le_total 0 s with hs | hs
      · rw [max_eq_left hs]; exact Nat.floor_le (by positivity)
      · rw [max_eq_right hs, Nat.floor_eq_zero.2 (by nlinarith)]; simp
    linarith
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Filter.Eventually.of_forall fun n => (hlow n).le⟩
  have h2 : Tendsto (fun n : ℕ => max s 0 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (max s 0)) := by
    have := (tendsto_const_nhds (x := max s 0)).add tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [add_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun n => (hlow n).le) hup

theorem modulus_mono {m : ℕ} (f : ℝ → Fin m → ℝ) (t : ℝ) {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) :
    modulus f t δ₁ ≤ modulus f t δ₂ := by
  unfold modulus
  exact iSup_mono fun u => iSup_mono fun s => iSup_le fun hh =>
    le_iSup_of_le (⟨hh.1, hh.2.1, hh.2.2.trans h⟩ : u ∈ Set.Icc 0 t ∧ s ∈ Set.Icc 0 t ∧ |u - s| ≤ δ₂) le_rfl

/-- C-tightness transfers along a pathwise domination by a constant multiple. -/
theorem ctight_of_dom {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m m' : ℕ}
    (Z : ℕ → Ω → ℝ → Fin m → ℝ) (U : ℕ → Ω → ℝ → Fin m' → ℝ) (c : ℕ) (hc : 0 < c)
    (hdom : ∀ n, ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → ∀ δ : ℝ, 0 < δ →
      supDist (Z n ω) (fun _ _ => 0) t ≤ c * supDist (U n ω) (fun _ _ => 0) t ∧
      modulus (Z n ω) t δ ≤ c * modulus (U n ω) t δ)
    (hU : IsCTight P U) : IsCTight P Z := by
  have hc0 : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  have hct : (c : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top c
  constructor
  · intro t ht η hη
    obtain ⟨K, hK⟩ := hU.1 t ht η hη
    refine ⟨c * max K 0, ?_⟩
    filter_upwards [hK] with n hn
    refine le_trans (measure_mono_ae ?_) hn
    filter_upwards [hdom n] with ω hω
    intro hlt
    have h1 := (hω t ht 1 one_pos).1
    have hlt' : ENNReal.ofReal (c * max K 0) < supDist (Z n ω) (fun _ _ => 0) t := hlt
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg c), ENNReal.ofReal_natCast] at hlt'
    have h2 := lt_of_lt_of_le hlt' h1
    rw [ENNReal.mul_lt_mul_iff_right hc0 hct] at h2
    show ENNReal.ofReal K < supDist (U n ω) (fun _ _ => 0) t
    calc ENNReal.ofReal K ≤ ENNReal.ofReal (max K 0) :=
          ENNReal.ofReal_le_ofReal (le_max_left _ _)
      _ < _ := h2
  · intro t ht ε hε η hη
    obtain ⟨δ, hδ, hK⟩ := hU.2 t ht (ε / c) (by positivity) η hη
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [hK] with n hn
    refine le_trans (measure_mono_ae ?_) hn
    filter_upwards [hdom n] with ω hω
    intro hlt
    have hlt' : ENNReal.ofReal ε < modulus (Z n ω) t δ := hlt
    have h1 := (hω t ht δ hδ).2
    have h2 := lt_of_lt_of_le hlt' h1
    have e : ENNReal.ofReal ε = c * ENNReal.ofReal (ε / c) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg c)]
      congr 1
      have : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
      field_simp
    rw [e, ENNReal.mul_lt_mul_iff_right hc0 hct] at h2
    exact h2

/-- C-tightness is preserved under pathwise domination by a sum. -/
theorem ctight_of_add {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m m1 m2 : ℕ}
    (Z : ℕ → Ω → ℝ → Fin m → ℝ) (U : ℕ → Ω → ℝ → Fin m1 → ℝ) (V : ℕ → Ω → ℝ → Fin m2 → ℝ)
    (hdom : ∀ n, ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → ∀ δ : ℝ, 0 < δ →
      supDist (Z n ω) (fun _ _ => 0) t ≤
        supDist (U n ω) (fun _ _ => 0) t + supDist (V n ω) (fun _ _ => 0) t ∧
      modulus (Z n ω) t δ ≤ modulus (U n ω) t δ + modulus (V n ω) t δ)
    (hU : IsCTight P U) (hV : IsCTight P V) : IsCTight P Z := by
  have hhalf : ∀ x : ℝ, 0 < x → ENNReal.ofReal (x / 2) + ENNReal.ofReal (x / 2) = ENNReal.ofReal x := by
    intro x hx
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  constructor
  · intro t ht η hη
    obtain ⟨K1, hK1⟩ := hU.1 t ht (η / 2) (by positivity)
    obtain ⟨K2, hK2⟩ := hV.1 t ht (η / 2) (by positivity)
    refine ⟨max K1 0 + max K2 0, ?_⟩
    filter_upwards [hK1, hK2] with n h1 h2
    calc P {ω | ENNReal.ofReal (max K1 0 + max K2 0) < supDist (Z n ω) (fun _ _ => 0) t}
        ≤ P ({ω | ENNReal.ofReal K1 < supDist (U n ω) (fun _ _ => 0) t} ∪
            {ω | ENNReal.ofReal K2 < supDist (V n ω) (fun _ _ => 0) t}) := by
          refine measure_mono_ae ?_
          filter_upwards [hdom n] with ω hω
          intro hlt
          have hlt' : ENNReal.ofReal (max K1 0 + max K2 0) < supDist (Z n ω) (fun _ _ => 0) t :=
            hlt
          by_contra hcon
          change ¬ (_ ∨ _) at hcon
          simp only [not_or] at hcon
          have hc1 : supDist (U n ω) (fun _ _ => 0) t ≤ ENNReal.ofReal K1 := not_lt.1 hcon.1
          have hc2 : supDist (V n ω) (fun _ _ => 0) t ≤ ENNReal.ofReal K2 := not_lt.1 hcon.2
          have h3 : supDist (Z n ω) (fun _ _ => 0) t ≤ ENNReal.ofReal (max K1 0 + max K2 0) := by
            rw [ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
            refine (hω t ht 1 one_pos).1.trans (add_le_add (hc1.trans ?_) (hc2.trans ?_))
            · exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
            · exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
          exact absurd hlt' (not_lt.2 h3)
      _ ≤ P {ω | ENNReal.ofReal K1 < supDist (U n ω) (fun _ _ => 0) t} +
            P {ω | ENNReal.ofReal K2 < supDist (V n ω) (fun _ _ => 0) t} := measure_union_le _ _
      _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add h1 h2
      _ = ENNReal.ofReal η := hhalf η hη
  · intro t ht ε hε η hη
    obtain ⟨δ1, hδ1, hK1⟩ := hU.2 t ht (ε / 2) (by positivity) (η / 2) (by positivity)
    obtain ⟨δ2, hδ2, hK2⟩ := hV.2 t ht (ε / 2) (by positivity) (η / 2) (by positivity)
    refine ⟨min δ1 δ2, lt_min hδ1 hδ2, ?_⟩
    filter_upwards [hK1, hK2] with n h1 h2
    calc P {ω | ENNReal.ofReal ε < modulus (Z n ω) t (min δ1 δ2)}
        ≤ P ({ω | ENNReal.ofReal (ε / 2) < modulus (U n ω) t δ1} ∪
            {ω | ENNReal.ofReal (ε / 2) < modulus (V n ω) t δ2}) := by
          refine measure_mono_ae ?_
          filter_upwards [hdom n] with ω hω
          intro hlt
          have hlt' : ENNReal.ofReal ε < modulus (Z n ω) t (min δ1 δ2) := hlt
          by_contra hcon
          change ¬ (_ ∨ _) at hcon
          simp only [not_or] at hcon
          have hc1 : modulus (U n ω) t δ1 ≤ ENNReal.ofReal (ε / 2) := not_lt.1 hcon.1
          have hc2 : modulus (V n ω) t δ2 ≤ ENNReal.ofReal (ε / 2) := not_lt.1 hcon.2
          have h3 : modulus (Z n ω) t (min δ1 δ2) ≤ ENNReal.ofReal ε := by
            rw [← hhalf ε hε]
            refine (hω t ht _ (lt_min hδ1 hδ2)).2.trans (add_le_add ?_ ?_)
            · exact (modulus_mono _ t (min_le_left _ _)).trans hc1
            · exact (modulus_mono _ t (min_le_right _ _)).trans hc2
          exact absurd hlt' (not_lt.2 h3)
      _ ≤ P {ω | ENNReal.ofReal (ε / 2) < modulus (U n ω) t δ1} +
            P {ω | ENNReal.ofReal (ε / 2) < modulus (V n ω) t δ2} := measure_union_le _ _
      _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add h1 h2
      _ = ENNReal.ofReal η := hhalf η hη

/-- C-tightness of `U + σ V` for `|σ| ≤ 1`. -/
theorem ctight_lincomb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m : ℕ}
    (Z U V : ℕ → Ω → ℝ → Fin m → ℝ) (σ : ℝ) (hσ : |σ| ≤ 1)
    (hZ : ∀ n ω t i, Z n ω t i = U n ω t i + σ * V n ω t i)
    (hU : IsCTight P U) (hV : IsCTight P V) : IsCTight P Z := by
  refine ctight_of_add P Z U V (fun n => Filter.Eventually.of_forall fun ω t ht δ hδ => ?_) hU hV
  have hb : ∀ a b : ℝ, |a + σ * b| ≤ |a| + |b| := by
    intro a b
    calc |a + σ * b| ≤ |a| + |σ * b| := abs_add_le _ _
      _ = |a| + |σ| * |b| := by rw [abs_mul]
      _ ≤ |a| + 1 * |b| := by gcongr
      _ = |a| + |b| := by ring
  constructor
  · unfold supDist
    refine iSup₂_le fun s hs => ?_
    have e : ∑ i, |Z n ω s i - 0| ≤ ∑ i, |U n ω s i - 0| + ∑ i, |V n ω s i - 0| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hZ, sub_zero, sub_zero, sub_zero]
      exact hb _ _
    refine (ENNReal.ofReal_le_ofReal e).trans ?_
    rw [ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => abs_nonneg _)
      (Finset.sum_nonneg fun i _ => abs_nonneg _)]
    exact add_le_add (le_iSup₂_of_le (f := fun r (_ : r ∈ Set.Icc 0 t) =>
        ENNReal.ofReal (∑ j, |U n ω r j - 0|)) s hs le_rfl)
      (le_iSup₂_of_le (f := fun r (_ : r ∈ Set.Icc 0 t) =>
        ENNReal.ofReal (∑ j, |V n ω r j - 0|)) s hs le_rfl)
  · conv_lhs => unfold modulus
    refine iSup_le fun u => iSup_le fun s => iSup_le fun h => ?_
    have e : ∑ i, |Z n ω u i - Z n ω s i| ≤
        ∑ i, |U n ω u i - U n ω s i| + ∑ i, |V n ω u i - V n ω s i| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hZ, hZ]
      have := hb (U n ω u i - U n ω s i) (V n ω u i - V n ω s i)
      calc |U n ω u i + σ * V n ω u i - (U n ω s i + σ * V n ω s i)|
          = |(U n ω u i - U n ω s i) + σ * (V n ω u i - V n ω s i)| := by ring_nf
        _ ≤ _ := this
    refine (ENNReal.ofReal_le_ofReal e).trans ?_
    rw [ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => abs_nonneg _)
      (Finset.sum_nonneg fun i _ => abs_nonneg _)]
    refine add_le_add ?_ ?_
    · unfold modulus; exact le_iSup_of_le u (le_iSup_of_le s (le_iSup_of_le h le_rfl))
    · unfold modulus; exact le_iSup_of_le u (le_iSup_of_le s (le_iSup_of_le h le_rfl))

/-- Uniform convergence to zero in probability implies C-tightness. -/
theorem ctight_of_uoc {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m : ℕ}
    (Z : ℕ → Ω → ℝ → Fin m → ℝ) (hZ : UocInProb P Z (fun _ _ => 0)) : IsCTight P Z := by
  constructor
  · intro t ht η hη
    refine ⟨1, ?_⟩
    have h := ENNReal.tendsto_nhds_zero.1 (hZ t ht 1 one_pos) (ENNReal.ofReal η) (by positivity)
    filter_upwards [h] with n hn
    refine le_trans (measure_mono fun ω hω => ?_) hn
    show ENNReal.ofReal 1 ≤ supDist (Z n ω) (fun _ _ => 0) t
    exact le_of_lt (hω : ENNReal.ofReal 1 < supDist (Z n ω) (fun _ _ => 0) t)
  · intro t ht ε hε η hη
    refine ⟨1, one_pos, ?_⟩
    have h := ENNReal.tendsto_nhds_zero.1 (hZ t ht (ε / 2) (by positivity)) (ENNReal.ofReal η)
      (by positivity)
    filter_upwards [h] with n hn
    refine le_trans (measure_mono fun ω hω => ?_) hn
    have hω' : ENNReal.ofReal ε < modulus (Z n ω) t 1 := hω
    show ENNReal.ofReal (ε / 2) ≤ supDist (Z n ω) (fun _ _ => 0) t
    by_contra hcon
    push_neg at hcon
    have hmod : modulus (Z n ω) t 1 ≤ supDist (Z n ω) (fun _ _ => 0) t +
        supDist (Z n ω) (fun _ _ => 0) t := by
      conv_lhs => unfold modulus
      refine iSup_le fun u => iSup_le fun s => iSup_le fun h => ?_
      have e : ∑ i, |Z n ω u i - Z n ω s i| ≤ ∑ i, |Z n ω u i - 0| + ∑ i, |Z n ω s i - 0| := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [sub_zero, sub_zero]
        exact abs_sub _ _
      refine (ENNReal.ofReal_le_ofReal e).trans ?_
      rw [ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => abs_nonneg _)
        (Finset.sum_nonneg fun i _ => abs_nonneg _)]
      unfold supDist
      exact add_le_add (le_iSup₂_of_le (f := fun r (_ : r ∈ Set.Icc 0 t) =>
          ENNReal.ofReal (∑ j, |Z n ω r j - 0|)) u h.1 le_rfl)
        (le_iSup₂_of_le (f := fun r (_ : r ∈ Set.Icc 0 t) =>
          ENNReal.ofReal (∑ j, |Z n ω r j - 0|)) s h.2.1 le_rfl)
    have : modulus (Z n ω) t 1 ≤ ENNReal.ofReal ε := by
      refine hmod.trans ?_
      calc supDist (Z n ω) (fun _ _ => 0) t + supDist (Z n ω) (fun _ _ => 0) t
          ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hcon.le hcon.le
        _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    exact absurd hω' (not_lt.2 this)

/-- A time-constant sequence of random vectors that converges in law is C-tight. -/
theorem ctight_initial {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (S : LoadBalancingSequence Ω N) (μ₀ : ProbabilityMeasure (Fin N → ℝ)) (hIC : IC0 S μ₀) :
    IsCTight S.P (fun n ω (_ : ℝ) => Xhat0 S n ω) := by
  obtain ⟨ν, hν, hlim⟩ := hIC
  have hmeas : ∀ n, Measurable (Xhat0 S n) := fun n =>
    measurable_pi_lambda _ fun i => (measurable_from_nat.comp (S.X0m_measurable n i)).div_const _
  set F : ℕ → Set (Fin N → ℝ) := fun k => {x | (k : ℝ) ≤ ∑ i, |x i|} with hF
  have hFc : ∀ k, IsClosed (F k) := fun k =>
    isClosed_le continuous_const (continuous_finset_sum _ fun i _ => (continuous_apply i).abs)
  have hFanti : Antitone F := by
    intro k l hkl x hx
    simp only [hF, Set.mem_setOf_eq] at hx ⊢
    exact le_trans (by exact_mod_cast hkl) hx
  have hFinter : (⋂ k, F k) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    obtain ⟨k, hk⟩ := exists_nat_gt (∑ i, |x i|)
    exact ⟨k, fun h => absurd h (not_le.2 hk)⟩
  have htend := tendsto_measure_iInter_atTop (μ := (μ₀ : Measure (Fin N → ℝ)))
    (fun k => (hFc k).measurableSet.nullMeasurableSet) hFanti ⟨0, measure_ne_top _ _⟩
  rw [hFinter, measure_empty] at htend
  constructor
  · intro t ht η hη
    obtain ⟨k, hk⟩ := (ENNReal.tendsto_nhds_zero.1 htend (ENNReal.ofReal η / 2)
      (by simp [hη])).exists
    have hlt : ((μ₀ : Measure (Fin N → ℝ)) (F k)) < ENNReal.ofReal η := by
      refine lt_of_le_of_lt hk (ENNReal.half_lt_self (by simp [hη]) ENNReal.ofReal_ne_top)
    have hls := (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim (hFc k)).trans_lt hlt
    have hev := eventually_lt_of_limsup_lt hls
    refine ⟨k, ?_⟩
    filter_upwards [hev] with n hn
    rw [hν n, Measure.map_apply (hmeas n) (hFc k).measurableSet] at hn
    refine le_trans (measure_mono fun ω hω => ?_) hn.le
    have hω' : ENNReal.ofReal k < supDist (fun _ => Xhat0 S n ω) (fun _ _ => 0) t := hω
    unfold supDist at hω'
    obtain ⟨s, hs⟩ := lt_iSup_iff.1 hω'
    obtain ⟨_, hs⟩ := lt_iSup_iff.1 hs
    have := (ENNReal.ofReal_lt_ofReal_iff'.1 hs).1
    simp only [sub_zero] at this
    show (k : ℝ) ≤ ∑ i, |Xhat0 S n ω i|
    exact this.le
  · intro t ht ε hε η hη
    refine ⟨1, one_pos, Filter.Eventually.of_forall fun n => ?_⟩
    have : {ω | ENNReal.ofReal ε < modulus (fun (_ : ℝ) => Xhat0 S n ω) t 1} = ∅ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      unfold modulus
      simp
    rw [this, measure_empty]
    exact zero_le'

/-- The busy-time process is `1`-Lipschitz and `0 ≤ T(s) ≤ s`. -/
theorem busy_lip (X T : ℝ → ℝ) (hX : IsCadlag X)
    (hT : ∀ t : ℝ, 0 ≤ t → T t = ∫ s in (0 : ℝ)..t, if 0 < X s then (1 : ℝ) else 0) :
    (∀ s : ℝ, 0 ≤ s → 0 ≤ T s ∧ T s ≤ s) ∧
      ∀ u s : ℝ, 0 ≤ u → 0 ≤ s → |T u - T s| ≤ |u - s| := by
  set f : ℝ → ℝ := fun s => if 0 < X s then (1 : ℝ) else 0 with hf
  set f' : ℝ → ℝ := fun s => if 0 < X (max s 0) then (1 : ℝ) else 0 with hf'
  have hf'm : Measurable f' :=
    Measurable.ite (measurableSet_lt measurable_const (cadlag_measurable_max X hX))
      measurable_const measurable_const
  have hfb : ∀ s, |f s| ≤ 1 := by
    intro s; simp only [hf]; split_ifs <;> simp
  have hII : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable f volume a b := by
    intro a b ha hb
    have hsub : Set.uIcc a b ⊆ Set.Ici 0 := fun x hx =>
      Set.mem_Ici.2 (le_trans (le_min ha hb) hx.1)
    have h1 : IntegrableOn f' (Set.uIcc a b) := by
      refine Measure.integrableOn_of_bounded (M := 1) measure_Icc_lt_top.ne
        hf'm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs]; simp only [hf']; split_ifs <;> simp
    have h2 : IntegrableOn f (Set.uIcc a b) := by
      refine h1.congr_fun (fun x hx => ?_) measurableSet_uIcc
      simp only [hf, hf', max_eq_left (Set.mem_Ici.1 (hsub hx))]
    exact h2.intervalIntegrable
  have hbound : ∀ a b : ℝ, |∫ s in a..b, f s| ≤ |b - a| := by
    intro a b
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := 1)
      (f := f) (fun x _ => by rw [Real.norm_eq_abs]; exact hfb x)
    rwa [Real.norm_eq_abs, one_mul] at this
  constructor
  · intro s hs
    rw [hT s hs]
    refine ⟨intervalIntegral.integral_nonneg hs (fun u _ => by split_ifs <;> norm_num), ?_⟩
    have := hbound 0 s
    rw [sub_zero, abs_of_nonneg hs] at this
    exact (le_abs_self _).trans this
  · intro u s hu hs
    rw [hT u hu, hT s hs,
      intervalIntegral.integral_interval_sub_left (hII 0 u le_rfl hu) (hII 0 s le_rfl hs)]
    exact hbound s u

/-- `Ŝⁿ ∘ Tⁿ` is dominated pathwise by `Ŝⁿ`, hence C-tight. -/
theorem ctight_ST {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (S : LoadBalancingSequence Ω N)
    (hS : IsCTight S.P (Shat S)) :
    IsCTight S.P (fun n ω t => fun i => Shat S n ω (S.T n i ω t) i) := by
  refine ctight_of_dom S.P _ (Shat S) (N + 1) (Nat.succ_pos N) (fun n => ?_) hS
  have hb := ae_all_iff.2 (fun i => S.busy n i)
  filter_upwards [hb] with ω hω t ht δ hδ
  have hT : ∀ i, (∀ s : ℝ, 0 ≤ s → 0 ≤ S.T n i ω s ∧ S.T n i ω s ≤ s) ∧
      ∀ u s : ℝ, 0 ≤ u → 0 ≤ s → |S.T n i ω u - S.T n i ω s| ≤ |u - s| :=
    fun i => busy_lip (S.X n i ω) (S.T n i ω) (S.X_cadlag n i ω) (hω i)
  have hNle : ∀ a : ℝ≥0∞, (N : ℝ≥0∞) * a ≤ ((N + 1 : ℕ) : ℝ≥0∞) * a := fun a =>
    mul_le_mul_left (by exact_mod_cast Nat.le_succ N) a
  constructor
  · refine le_trans ?_ (hNle _)
    conv_lhs => unfold supDist
    refine iSup₂_le fun s hs => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _)]
    calc ∑ i, ENNReal.ofReal |Shat S n ω (S.T n i ω s) i - 0|
        ≤ ∑ _i : Fin N, supDist (Shat S n ω) (fun _ _ => 0) t := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hr : S.T n i ω s ∈ Set.Icc 0 t :=
            ⟨((hT i).1 s hs.1).1, ((hT i).1 s hs.1).2.trans hs.2⟩
          unfold supDist
          refine le_iSup₂_of_le (f := fun r (_ : r ∈ Set.Icc 0 t) =>
            ENNReal.ofReal (∑ j, |Shat S n ω r j - 0|)) _ hr (ENNReal.ofReal_le_ofReal ?_)
          exact Finset.single_le_sum (f := fun j => |Shat S n ω (S.T n i ω s) j - 0|)
            (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      _ = N * supDist (Shat S n ω) (fun _ _ => 0) t := by simp
  · refine le_trans ?_ (hNle _)
    conv_lhs => unfold modulus
    refine iSup_le fun u => iSup_le fun s => iSup_le fun h => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _)]
    calc ∑ i, ENNReal.ofReal |Shat S n ω (S.T n i ω u) i - Shat S n ω (S.T n i ω s) i|
        ≤ ∑ _i : Fin N, modulus (Shat S n ω) t δ := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hu' : S.T n i ω u ∈ Set.Icc 0 t :=
            ⟨((hT i).1 u h.1.1).1, ((hT i).1 u h.1.1).2.trans h.1.2⟩
          have hs' : S.T n i ω s ∈ Set.Icc 0 t :=
            ⟨((hT i).1 s h.2.1.1).1, ((hT i).1 s h.2.1.1).2.trans h.2.1.2⟩
          have hd : |S.T n i ω u - S.T n i ω s| ≤ δ :=
            ((hT i).2 u s h.1.1 h.2.1.1).trans h.2.2
          unfold modulus
          refine le_iSup_of_le _ (le_iSup_of_le _ (le_iSup_of_le ⟨hu', hs', hd⟩ ?_))
          refine ENNReal.ofReal_le_ofReal ?_
          exact Finset.single_le_sum (f := fun j =>
            |Shat S n ω (S.T n i ω u) j - Shat S n ω (S.T n i ω s) j|)
            (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      _ = N * modulus (Shat S n ω) t δ := by simp

/-- The drift term `m̂ⁿ t` is C-tight. -/
theorem ctight_drift {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (S : LoadBalancingSequence Ω N)
    (H : HeavyTraffic S) : IsCTight S.P (fun n (_ : Ω) t => fun i => mhatN H n i * t) := by
  have hlim : ∀ i, Tendsto (fun n => mhatN H n i) atTop (𝓝 (H.lamHat i - H.muHat i)) :=
    fun i => (H.tendsto_lamHat i).sub (H.tendsto_muHat i)
  set c : ℝ := ∑ i, (|H.lamHat i - H.muHat i| + 1) with hc
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun i _ => by positivity
  have hev : ∀ᶠ n in atTop, ∀ i, |mhatN H n i| < |H.lamHat i - H.muHat i| + 1 :=
    Filter.eventually_all.2 fun i =>
      ((hlim i).abs).eventually (gt_mem_nhds (by linarith))
  have hinc : ∀ n, (∀ i, |mhatN H n i| < |H.lamHat i - H.muHat i| + 1) → ∀ u s : ℝ,
      ∑ i, |mhatN H n i * u - mhatN H n i * s| ≤ c * |u - s| := by
    intro n hn u s
    rw [hc, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right (hn i).le (abs_nonneg _)
  constructor
  · intro t ht η hη
    refine ⟨c * t, ?_⟩
    filter_upwards [hev] with n hn
    have : {ω : Ω | ENNReal.ofReal (c * t) <
        supDist (fun t => fun i => mhatN H n i * t) (fun _ _ => 0) t} = ∅ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      refine iSup₂_le fun s hs => ENNReal.ofReal_le_ofReal ?_
      have h := hinc n hn s 0
      simp only [mul_zero, sub_zero] at h ⊢
      rw [abs_of_nonneg hs.1] at h
      exact h.trans (mul_le_mul_of_nonneg_left hs.2 hc0)
    rw [this, measure_empty]
    exact zero_le'
  · intro t ht ε hε η hη
    refine ⟨ε / (c + 1), by positivity, ?_⟩
    filter_upwards [hev] with n hn
    have : {ω : Ω | ENNReal.ofReal ε <
        modulus (fun t => fun i => mhatN H n i * t) t (ε / (c + 1))} = ∅ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      refine iSup_le fun u => iSup_le fun s => iSup_le fun h => ENNReal.ofReal_le_ofReal ?_
      refine (hinc n hn u s).trans ?_
      calc c * |u - s| ≤ c * (ε / (c + 1)) := mul_le_mul_of_nonneg_left h.2.2 hc0
        _ ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
    rw [this, measure_empty]
    exact zero_le'

end Aux_RankBasedSDI_Uhat

open RankBasedSDI.LoadBalancing Aux_RankBasedSDI_Uhat in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (S : LoadBalancingSequence Ω N) (H : HeavyTraffic S) (μ₀ : ProbabilityMeasure (Fin N → ℝ))
    (hIC : IC0 S μ₀) :
    IsCTight S.P (Uhat H) := by
  obtain ⟨hE, hS⟩ := lemma_4_4_ii_ctight S H
  have hM := ctight_of_uoc S.P (Mhat S) (lemma_4_4_iii_Mhat S H)
  have hP := lemma_4_4_iii_Phat S H
  have hA : IsCTight S.P (Ahat S) :=
    ctight_lincomb S.P (Ahat S) (Mhat S) (Phat S) 1 (by simp)
      (fun n ω t i => by simp [Mhat]) hM hP
  have h0 := ctight_initial S μ₀ hIC
  have h1 : IsCTight S.P (fun n ω t => fun i => Xhat0 S n ω i + Ehat S n ω t i) :=
    ctight_lincomb S.P _ _ (Ehat S) 1 (by simp) (fun n ω t i => by simp) h0 hE
  have h2 : IsCTight S.P (fun n ω t => fun i => Xhat0 S n ω i + Ehat S n ω t i + Ahat S n ω t i) :=
    ctight_lincomb S.P _ _ (Ahat S) 1 (by simp) (fun n ω t i => by simp) h1 hA
  have h3 : IsCTight S.P (fun n ω t => fun i => Xhat0 S n ω i + Ehat S n ω t i +
      Ahat S n ω t i - Shat S n ω (S.T n i ω t) i) :=
    ctight_lincomb S.P _ _ _ (-1) (by simp) (fun n ω t i => by simp; ring) h2 (ctight_ST S hS)
  exact ctight_lincomb S.P (Uhat H) _ _ 1 (by simp) (fun n ω t i => by simp [Uhat]) h3
    (ctight_drift S H)
