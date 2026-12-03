-- Prove2me | solution 1 for LL_Decomp349PrimeRiemann2.prc_closed_riemann
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-02T18:33:23.639034+00:00
-- url     : https://prove2.me/submissions/6c244af7-aee1-4777-82f3-fd5587173001

import Definitions.hex_13.hex_36.Def_LL_Decomp349PrimeRiemann2_prcClosed
import Definitions.hex_2d.hex_7e.Def_LL_Decomp349PrimeRiemann2_prcMertens
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.TietzeExtension

section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology Classical BoundedContinuousFunction

namespace PrimeRiemann

noncomputable section

def scale (N p : ℕ) : ℝ := Real.log (p : ℝ) / Real.log (N : ℝ)

def primeSet (c : ℝ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (N + 1)).filter (fun p => p.Prime ∧ scale N p ∈ Icc c 1)

def atom (N p : ℕ) : Measure ℝ :=
  ENNReal.ofReal (1 / (p : ℝ)) • Measure.dirac (scale N p)

instance atom_finite (N p : ℕ) : IsFiniteMeasure (atom N p) := by
  refine ⟨?_⟩
  simp [atom, Measure.smul_apply, smul_eq_mul]

def empirical (c : ℝ) (N : ℕ) : FiniteMeasure ℝ :=
  ⟨∑ p ∈ primeSet c N, atom N p, inferInstance⟩

private theorem empirical_apply (c : ℝ) (N : ℕ) {s : Set ℝ} (hs : MeasurableSet s) :
    (((empirical c N : Measure ℝ) s).toReal) =
      ∑ p ∈ (primeSet c N).filter (fun p => scale N p ∈ s), (1 / (p : ℝ)) := by
  classical
  change ((∑ p ∈ primeSet c N, atom N p) s).toReal = _
  rw [Measure.finsetSum_apply, ENNReal.toReal_sum, Finset.sum_filter]
  · apply Finset.sum_congr rfl
    intro p hp
    by_cases hm : scale N p ∈ s
    · simp [atom, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem hm, hm]
    · simp [atom, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs, hm]
  · intro p hp
    exact measure_ne_top _ _

theorem empirical_apply_Icc (c l r : ℝ) (N : ℕ) (hl : c ≤ l) (hr : r ≤ 1) :
    (((empirical c N : Measure ℝ) (Icc l r)).toReal) =
      ∑ p ∈ (Finset.range (N + 1)).filter (fun p : ℕ => p.Prime ∧ scale N p ∈ Icc l r),
      (1 / (p : ℝ)) := by
  classical
  rw [empirical_apply c N measurableSet_Icc]
  congr 1
  ext p
  simp only [primeSet, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨⟨h₁, h₂, _⟩, h₃⟩
    exact ⟨h₁, h₂, h₃⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨⟨h₁, h₂, ⟨hl.trans h₃.1, h₃.2.trans hr⟩⟩, h₃⟩

theorem empirical_supported (c : ℝ) (N : ℕ) :
    (empirical c N : Measure ℝ) (Icc c 1)ᶜ = 0 := by
  classical
  change (∑ p ∈ primeSet c N, atom N p) (Icc c 1)ᶜ = 0
  rw [Measure.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro p hp
  have hm := (Finset.mem_filter.mp hp).2.2
  simp [atom, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Icc.compl, hm]

private theorem atom_prod (N p q : ℕ) :
    (atom N p).prod (atom N q) =
      ENNReal.ofReal (1 / ((p : ℝ) * q)) • Measure.dirac (scale N p, scale N q) := by
  rw [atom, atom, Measure.prod_smul_left, Measure.prod_smul_right, Measure.dirac_prod_dirac,
    smul_smul, ← ENNReal.ofReal_mul (by positivity), ← one_div_mul_one_div]

theorem empirical_prod_integral (c : ℝ) (N : ℕ) {s : Set (ℝ × ℝ)} (hs : MeasurableSet s)
    (F : (ℝ × ℝ) →ᵇ ℝ) :
    (∫ z in s, F z ∂((empirical c N : Measure ℝ).prod (empirical c N : Measure ℝ))) =
      ∑ q ∈ ((primeSet c N) ×ˢ (primeSet c N)).filter
        (fun q => (scale N q.1, scale N q.2) ∈ s),
        F (scale N q.1, scale N q.2) / ((q.1 : ℝ) * q.2) := by
  classical
  let A := primeSet c N
  let M : (A × A) → Measure (ℝ × ℝ) := fun q => (atom N q.1).prod (atom N q.2)
  change (∫ z in s, F z ∂((∑ p ∈ A, atom N p).prod (∑ p ∈ A, atom N p))) = _
  rw [← Measure.sum_coe_finset, Measure.prod_sum (fun p : A => atom N p) (fun p : A => atom N p)]
  change (∫ z in s, F z ∂(Measure.sum M)) = _
  rw [Measure.sum_fintype, ← integral_indicator hs, integral_finsetSum_measure]
  · simp_rw [M, atom_prod, integral_smul_measure, integral_dirac]
    rw [Fintype.sum_prod_type, Finset.sum_filter, Finset.sum_product]
    let term (p q : ℕ) : ℝ := if (scale N p, scale N q) ∈ s then
      F (scale N p, scale N q) / ((p : ℝ) * q) else 0
    change _ = ∑ p ∈ A, ∑ q ∈ A, term p q
    rw [← Finset.sum_coe_sort A (fun p => ∑ q ∈ A, term p q)]
    apply Finset.sum_congr rfl
    intro p hp
    rw [← Finset.sum_coe_sort A (term p)]
    apply Finset.sum_congr rfl
    intro q hq
    have hnonneg : 0 ≤ 1 / (((p : ℕ) : ℝ) * ((q : ℕ) : ℝ)) := by positivity
    rw [ENNReal.toReal_ofReal hnonneg]
    by_cases hmem : (scale N p, scale N q) ∈ s
    · simp only [term, indicator_of_mem hmem, if_pos hmem, smul_eq_mul]
      ring
    · simp [term, hmem]
  · intro i hi
    change Integrable (s.indicator fun z => F z) (M i)
    have : IsFiniteMeasure (M i) := by dsimp [M]; infer_instance
    exact (F.integrable (μ := M i)).indicator hs

end

end PrimeRiemann

end

section

open MeasureTheory Set
open scoped BoundedContinuousFunction

namespace PrimeRiemann

/-- The region with first coordinate in `[a,b]` and second coordinate in `[lo t,hi t]`. -/
def region (a b : ℝ) (lo hi : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Icc a b ∧ z.2 ∈ Icc (lo z.1) (hi z.1)}

variable {a b : ℝ} {lo hi : ℝ → ℝ}

private theorem continuous_clamp {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    Continuous (fun t => f (projIcc a b hab t : ℝ)) :=
  hf.domRestrict.comp continuous_projIcc

theorem region_isClosed (hab : a ≤ b)
    (hlo : ContinuousOn lo (Icc a b)) (hhi : ContinuousOn hi (Icc a b)) :
    IsClosed (region a b lo hi) := by
  let lower : ℝ × ℝ → ℝ := fun z => lo (projIcc a b hab z.1 : ℝ)
  let upper : ℝ × ℝ → ℝ := fun z => hi (projIcc a b hab z.1 : ℝ)
  have hlower : Continuous lower := (continuous_clamp hab hlo).comp continuous_fst
  have hupper : Continuous upper := (continuous_clamp hab hhi).comp continuous_fst
  have heq : region a b lo hi = Prod.fst ⁻¹' Icc a b ∩
      ({z | lower z ≤ z.2} ∩ {z | z.2 ≤ upper z}) := by
    ext z
    change (z.1 ∈ Icc a b ∧ lo z.1 ≤ z.2 ∧ z.2 ≤ hi z.1) ↔
      (z.1 ∈ Icc a b ∧ lower z ≤ z.2 ∧ z.2 ≤ upper z)
    apply and_congr_right
    intro hz
    simp [lower, upper, projIcc_of_mem hab hz]
  rw [heq]
  exact (isClosed_Icc.preimage continuous_fst).inter
    ((isClosed_le hlower continuous_snd).inter (isClosed_le continuous_snd hupper))

theorem region_subset_box (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hlo : ContinuousOn lo (Icc a b)) (hlo0 : ∀ t ∈ Icc a b, 0 < lo t)
    (hhi1 : ∀ t ∈ Icc a b, hi t ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ region a b lo hi ⊆ Icc c 1 ×ˢ Icc c 1 := by
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hlo
  have hpos : 0 < min a (lo t) := lt_min ha (hlo0 t ht)
  have hhalf : min a (lo t) / 2 < min a (lo t) := div_lt_self hpos one_lt_two
  refine ⟨min a (lo t) / 2, div_pos hpos zero_lt_two, ?_, ?_⟩
  · exact hhalf.trans_le ((min_le_left a (lo t)).trans (hab.trans hb1))
  · intro z hz
    rcases hz with ⟨hz₁, hz₂⟩
    exact ⟨⟨hhalf.le.trans ((min_le_left a (lo t)).trans hz₁.1), hz₁.2.trans hb1⟩,
      ⟨hhalf.le.trans ((min_le_right a (lo t)).trans ((hmin hz₁).trans hz₂.1)),
        hz₂.2.trans (hhi1 z.1 hz₁)⟩⟩

private theorem mem_interior_region (hab : a ≤ b)
    (hlo : ContinuousOn lo (Icc a b)) (hhi : ContinuousOn hi (Icc a b))
    {z : ℝ × ℝ} (ht : z.1 ∈ Ioo a b) (hl : lo z.1 < z.2) (hu : z.2 < hi z.1) :
    z ∈ interior (region a b lo hi) := by
  let lower : ℝ × ℝ → ℝ := fun w => lo (projIcc a b hab w.1 : ℝ)
  let upper : ℝ × ℝ → ℝ := fun w => hi (projIcc a b hab w.1 : ℝ)
  have hlower : Continuous lower := (continuous_clamp hab hlo).comp continuous_fst
  have hupper : Continuous upper := (continuous_clamp hab hhi).comp continuous_fst
  let s : Set (ℝ × ℝ) := Prod.fst ⁻¹' Ioo a b ∩
    ({w | lower w < w.2} ∩ {w | w.2 < upper w})
  have hs : IsOpen s := (isOpen_Ioo.preimage continuous_fst).inter
    ((isOpen_lt hlower continuous_snd).inter (isOpen_lt continuous_snd hupper))
  have hsub : s ⊆ region a b lo hi := by
    rintro w ⟨hw, hwlo, hwhi⟩
    change lower w < w.2 at hwlo
    change w.2 < upper w at hwhi
    have hw' : w.1 ∈ Icc a b := Ioo_subset_Icc_self hw
    exact ⟨hw', by
      simpa [lower, upper, projIcc_of_mem hab hw'] using And.intro hwlo.le hwhi.le⟩
  apply (hs.subset_interior_iff.mpr hsub)
  have ht' : z.1 ∈ Icc a b := Ioo_subset_Icc_self ht
  exact ⟨ht, by simpa [lower, upper, projIcc_of_mem hab ht'] using And.intro hl hu⟩

/-- Away from the two endpoint abscissas, frontier sections lie in the two boundary graphs. -/
theorem region_frontier_null (hab : a ≤ b)
    (hlo : ContinuousOn lo (Icc a b)) (hhi : ContinuousOn hi (Icc a b))
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ ≪ volume) (hν : ν ≪ volume) :
    (μ.prod ν) (frontier (region a b lo hi)) = 0 := by
  have hclosed := region_isClosed hab hlo hhi
  rw [Measure.prod_apply isClosed_frontier.measurableSet]
  have hend : μ ({a} ∪ {b}) = 0 := hμ (measure_union_null (by simp) (by simp))
  have hae : ∀ᵐ t ∂μ, t ∈ ({a} ∪ {b} : Set ℝ)ᶜ := compl_mem_ae_iff.mpr hend
  calc
    _ = ∫⁻ _ : ℝ, 0 ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hae] with t ht
      have hgraphs : ν ({lo t} ∪ {hi t}) = 0 := hν (measure_union_null (by simp) (by simp))
      apply measure_mono_null _ hgraphs
      intro u hu
      change (t, u) ∈ frontier (region a b lo hi) at hu
      rw [hclosed.frontier_eq] at hu
      have hz : (t, u) ∈ region a b lo hi := hu.1
      have ht' : t ∈ Ioo a b :=
        ⟨lt_of_le_of_ne hz.1.1 (fun h => ht (Or.inl h.symm)),
          lt_of_le_of_ne hz.1.2 (fun h => ht (Or.inr h))⟩
      by_contra h
      exact hu.2 (mem_interior_region hab hlo hhi ht'
        (lt_of_le_of_ne hz.2.1 (fun heq => h (Or.inl heq.symm)))
        (lt_of_le_of_ne hz.2.2 (fun heq => h (Or.inr heq))))
    _ = 0 := lintegral_zero

theorem region_exists_extension (hab : a ≤ b)
    (hlo : ContinuousOn lo (Icc a b)) (hhi : ContinuousOn hi (Icc a b))
    {c : ℝ} (hbox : region a b lo hi ⊆ Icc c 1 ×ˢ Icc c 1)
    {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g (region a b lo hi)) :
    ∃ F : (ℝ × ℝ) →ᵇ ℝ, EqOn F g (region a b lo hi) := by
  have hclosed := region_isClosed hab hlo hhi
  let : CompactSpace (region a b lo hi) := isCompact_iff_compactSpace.mp
    ((isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed hbox)
  let f : (region a b lo hi) →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨_, hg.domRestrict⟩
  obtain ⟨F, _, hF⟩ := f.exists_norm_eq_domRestrict_eq_of_closed hclosed
  refine ⟨F, fun z hz => ?_⟩
  exact congrArg (fun h : (region a b lo hi) →ᵇ ℝ => h ⟨z, hz⟩) hF

end PrimeRiemann

end

section

open Filter MeasureTheory Set
open scoped Topology

namespace PrimeRiemann

/-- Convergence on closed intervals and convergence of total masses give weak convergence
of the normalized measures when the limiting mass is positive. -/
theorem tendsto_normalize_of_Icc {μ : ℕ → FiniteMeasure ℝ} {ν : FiniteMeasure ℝ}
    (hIcc : ∀ a b : ℝ, Tendsto (fun n ↦ μ n (Icc a b)) atTop (𝓝 (ν (Icc a b))))
    (hmass : Tendsto (fun n ↦ (μ n).mass) atTop (𝓝 ν.mass)) (hν : 0 < ν.mass) :
    Tendsto (fun n ↦ (μ n).normalize) atTop (𝓝 ν.normalize) := by
  have hνne := ne_of_gt hν
  have hevent := hmass.eventually_ne hνne
  refine (isPiSystem_Icc (id : ℝ → ℝ) id).tendsto_probabilityMeasure_of_tendsto_of_mem ?_ ?_ ?_
  · rintro _ ⟨a, b, _, rfl⟩
    exact measurableSet_Icc
  · intro u hu x hx
    obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hu.mem_nhds hx)
    obtain ⟨l, hal, hlx⟩ := exists_between hab.1
    obtain ⟨r, hxr, hrb⟩ := exists_between hab.2
    exact ⟨Icc l r, ⟨l, r, hlx.le.trans hxr.le, rfl⟩, Icc_mem_nhds hlx hxr,
      fun _ hy ↦ hsub ⟨hal.trans_le hy.1, hy.2.trans_lt hrb⟩⟩
  · rintro _ ⟨a, b, _, rfl⟩
    rw [ν.normalize_eq_of_nonzero (ν.mass_nonzero_iff.mp hνne)]
    refine ((hmass.inv₀ hνne).mul (hIcc a b)).congr' ?_
    filter_upwards [hevent] with n hn
    exact ((μ n).normalize_eq_of_nonzero ((μ n).mass_nonzero_iff.mp hn) _).symm

/-- Restriction to a measurable set with null frontier preserves weak convergence,
with the restrictions viewed as finite measures. -/
theorem tendsto_restrict_probability
    {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
    [SecondCountableTopology X] [OpensMeasurableSpace X]
    {P : ℕ → ProbabilityMeasure X} {Q : ProbabilityMeasure X}
    {s : Set X} (hs : MeasurableSet s)
    (hP : Tendsto P atTop (𝓝 Q)) (hfront : (Q : Measure X) (frontier s) = 0) :
    Tendsto (fun n ↦ (P n).toFiniteMeasure.restrict s) atTop
      (𝓝 (Q.toFiniteMeasure.restrict s)) := by
  have hmass : Tendsto (fun n ↦ ((P n).toFiniteMeasure.restrict s).mass) atTop
      (𝓝 (Q.toFiniteMeasure.restrict s).mass) := by
    simpa only [FiniteMeasure.restrict_mass, ProbabilityMeasure.toFiniteMeasure_apply_eq_apply]
      using ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hP
        (E := s) (by simpa using hfront)
  by_cases hQ : (Q.toFiniteMeasure.restrict s).mass = 0
  · have hzero := (Q.toFiniteMeasure.restrict s).mass_zero_iff.mp hQ
    rw [hzero]
    exact FiniteMeasure.tendsto_zero_of_tendsto_zero_mass (hQ ▸ hmass)
  · let _ := Q.nonempty
    apply FiniteMeasure.tendsto_of_tendsto_normalize_testAgainstNN_of_tendsto_mass _ hmass
    have hπ : IsPiSystem {t : Set X | MeasurableSet t ∧ (Q : Measure X) (frontier t) = 0} :=
      fun _ ht _ hu _ ↦ ⟨ht.1.inter hu.1, null_frontier_inter ht.2 hu.2⟩
    refine hπ.tendsto_probabilityMeasure_of_tendsto_of_mem (fun _ ht ↦ ht.1) ?_ ?_
    · intro u hu x hx
      obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hu x hx
      obtain ⟨r, hr, hnull⟩ := exists_null_frontier_thickening (Q : Measure X) {x} hε
      rw [Metric.thickening_singleton] at hnull
      exact ⟨Metric.ball x r, ⟨Metric.isOpen_ball.measurableSet, hnull⟩,
        Metric.ball_mem_nhds x hr.1, (Metric.ball_subset_ball hr.2.le).trans hsub⟩
    · intro t ht
      have hrestrict (R : ProbabilityMeasure X) : (R.toFiniteMeasure.restrict s) t = R (t ∩ s) :=
        congrArg ENNReal.toNNReal (Measure.restrict_apply' hs)
      have hinter := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hP
        (E := t ∩ s) (by simpa using null_frontier_inter ht.2 hfront)
      rw [(Q.toFiniteMeasure.restrict s).normalize_eq_of_nonzero
        ((Q.toFiniteMeasure.restrict s).mass_nonzero_iff.mp hQ), hrestrict]
      refine ((hmass.inv₀ hQ).mul hinter).congr' ?_
      filter_upwards [hmass.eventually_ne hQ] with n hn
      rw [((P n).toFiniteMeasure.restrict s).normalize_eq_of_nonzero
        (((P n).toFiniteMeasure.restrict s).mass_nonzero_iff.mp hn), hrestrict]

end PrimeRiemann

end

section

open MeasureTheory Set
open scoped BoundedContinuousFunction

namespace PrimeRiemann

/-- Lebesgue measure on `[c, 1]` weighted by the reciprocal of the coordinate. -/
noncomputable def densityMeasure (c : ℝ) : Measure ℝ :=
  (volume.restrict (Icc c 1)).withDensity (fun x => ENNReal.ofReal (x⁻¹))

private theorem integrableOn_inv_Icc {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => x⁻¹) (Icc c 1) volume :=
  ((continuousOn_id : ContinuousOn id (Icc c 1)).inv₀
    (fun _ hx => (hc.trans_le hx.1).ne')).integrableOn_Icc

theorem densityMeasure_finite {c : ℝ} (hc : 0 < c) : IsFiniteMeasure (densityMeasure c) :=
  isFiniteMeasure_withDensity_ofReal (integrableOn_inv_Icc hc).hasFiniteIntegral

theorem densityMeasure_absolutelyContinuous (c : ℝ) : densityMeasure c ≪ volume :=
  (withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict

theorem densityMeasure_Icc {c l r : ℝ} (hc : 0 < c)
    (hcl : c ≤ l) (hlr : l ≤ r) (hr1 : r ≤ 1) :
    densityMeasure c (Icc l r) = ENNReal.ofReal (Real.log r - Real.log l) := by
  have hs : Icc l r ⊆ Icc c 1 := Icc_subset_Icc hcl hr1
  have hl := hc.trans_le hcl
  have hr := hl.trans_le hlr
  have hn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Icc l r)] (fun x => x⁻¹) :=
    ae_restrict_of_forall_mem measurableSet_Icc (fun _ hx => inv_nonneg.mpr (hl.le.trans hx.1))
  rw [densityMeasure, withDensity_apply _ measurableSet_Icc,
    Measure.restrict_restrict_of_subset hs,
    ← ofReal_integral_eq_lintegral_ofReal ((integrableOn_inv_Icc hc).mono_set hs) hn,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlr,
    integral_inv_of_pos hl hr, Real.log_div hr.ne' hl.ne']

private theorem setIntegral_densityMeasure {c : ℝ} (hc : 0 < c) {s : Set ℝ}
    (hs : MeasurableSet s) (hsub : s ⊆ Icc c 1) (f : ℝ → ℝ) :
    (∫ x in s, f x ∂densityMeasure c) = ∫ x in s, x⁻¹ * f x := by
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (x⁻¹)) :=
    (measurable_id.inv : Measurable (fun x : ℝ => x⁻¹)).ennreal_ofReal
  rw [densityMeasure, setIntegral_withDensity_eq_setIntegral_toReal_smul hm
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) f hs,
    Measure.restrict_restrict_of_subset hsub]
  apply setIntegral_congr_fun hs
  intro x hx
  change (ENNReal.ofReal (x⁻¹)).toReal • f x = x⁻¹ * f x
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (hc.le.trans (hsub hx).1)), smul_eq_mul]

private theorem measurableSet_densityRegion {a b : ℝ} {lo hi : ℝ → ℝ}
    (hlo : ContinuousOn lo (Icc a b)) (hhi : ContinuousOn hi (Icc a b)) :
    MeasurableSet {z : ℝ × ℝ | z.1 ∈ Icc a b ∧ z.2 ∈ Icc (lo z.1) (hi z.1)} := by
  classical
  let lower := (Icc a b).piecewise lo (fun _ => 0)
  let upper := (Icc a b).piecewise hi (fun _ => 0)
  have hlower : Measurable lower := hlo.measurable_piecewise continuousOn_const measurableSet_Icc
  have hupper : Measurable upper := hhi.measurable_piecewise continuousOn_const measurableSet_Icc
  have heq : {z : ℝ × ℝ | z.1 ∈ Icc a b ∧ z.2 ∈ Icc (lo z.1) (hi z.1)} =
      Prod.fst ⁻¹' Icc a b ∩ ({z | lower z.1 ≤ z.2} ∩ {z | z.2 ≤ upper z.1}) := by
    ext z
    change (z.1 ∈ Icc a b ∧ lo z.1 ≤ z.2 ∧ z.2 ≤ hi z.1) ↔
      (z.1 ∈ Icc a b ∧ lower z.1 ≤ z.2 ∧ z.2 ≤ upper z.1)
    exact and_congr_right (fun hz => by simp [lower, upper, piecewise_eq_of_mem _ _ _ hz])
  rw [heq]
  exact (measurableSet_Icc.preimage measurable_fst).inter
    ((measurableSet_le (hlower.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hupper.comp measurable_fst)))

/-- Fubini's formula for the product of the reciprocal densities on a region with
continuous vertical bounds. The box inclusion ensures both coordinates lie in `[c, 1]`. -/
theorem density_integral_eq_iterated {a b c : ℝ} {lo hi : ℝ → ℝ}
    (hc : 0 < c) (hab : a ≤ b)
    (hlo : ContinuousOn lo (Icc a b)) (hhi : ContinuousOn hi (Icc a b))
    (hlohi : ∀ t ∈ Icc a b, lo t ≤ hi t)
    (hbox : {z : ℝ × ℝ | z.1 ∈ Icc a b ∧ z.2 ∈ Icc (lo z.1) (hi z.1)} ⊆
      Icc c 1 ×ˢ Icc c 1) (F : (ℝ × ℝ) →ᵇ ℝ) :
    (∫ z in {z : ℝ × ℝ | z.1 ∈ Icc a b ∧ z.2 ∈ Icc (lo z.1) (hi z.1)},
      F z ∂((densityMeasure c).prod (densityMeasure c))) =
      ∫ t in a..b, ∫ u in lo t..hi t, F (t, u) / (t * u) := by
  let R := {z : ℝ × ℝ | z.1 ∈ Icc a b ∧ z.2 ∈ Icc (lo z.1) (hi z.1)}
  change (∫ z in R, F z ∂((densityMeasure c).prod (densityMeasure c))) = _
  have hR : MeasurableSet R := measurableSet_densityRegion hlo hhi
  let _ := densityMeasure_finite hc
  have hF := F.integrable ((densityMeasure c).prod (densityMeasure c))
  let G : ℝ → ℝ := fun t => ∫ u in Icc (lo t) (hi t), F (t, u) ∂densityMeasure c
  have hsection (t : ℝ) :
      (∫ u, R.indicator (⇑F) (t, u) ∂densityMeasure c) = (Icc a b).indicator G t := by
    by_cases ht : t ∈ Icc a b
    · rw [indicator_of_mem ht]
      unfold G
      rw [← integral_indicator measurableSet_Icc]
      congr 1
      funext u
      by_cases hu : u ∈ Icc (lo t) (hi t)
      · rw [indicator_of_mem (show (t, u) ∈ R from ⟨ht, hu⟩), indicator_of_mem hu]
      · rw [indicator_of_notMem (fun hz : (t, u) ∈ R => hu hz.2), indicator_of_notMem hu]
    · have hzero : (fun u => R.indicator (⇑F) (t, u)) = 0 := by
        funext u
        exact indicator_of_notMem (fun hz : (t, u) ∈ R => ht hz.1) _
      rw [indicator_of_notMem ht, hzero, integral_zero']
  have htbox : Icc a b ⊆ Icc c 1 := fun t ht =>
    (hbox (show (t, lo t) ∈ R from ⟨ht, le_rfl, hlohi t ht⟩)).1
  rw [← integral_indicator hR, integral_prod _ (hF.indicator hR)]
  simp_rw [hsection]
  rw [integral_indicator measurableSet_Icc, setIntegral_densityMeasure hc measurableSet_Icc htbox,
    intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  have hubox : Icc (lo t) (hi t) ⊆ Icc c 1 := fun u hu =>
    (hbox (show (t, u) ∈ R from ⟨ht, hu⟩)).2
  dsimp only [G]
  rw [setIntegral_densityMeasure hc measurableSet_Icc hubox, ← integral_const_mul,
    intervalIntegral.integral_of_le (hlohi t ht), ← integral_Icc_eq_integral_Ioc]
  congr 1
  funext u
  simp [div_eq_mul_inv, mul_comm, mul_assoc]

end PrimeRiemann

end

section

open MeasureTheory Filter Set Real PrimeRiemann LL_Decomp349PrimeRiemann2
open scoped Classical Topology ENNReal NNReal BoundedContinuousFunction

namespace PrimeRiemann

noncomputable section

private theorem density_supported (c : ℝ) : densityMeasure c (Icc c 1)ᶜ = 0 := by
  rw [densityMeasure, withDensity_apply _ measurableSet_Icc.compl,
    Measure.restrict_restrict measurableSet_Icc.compl, compl_inter_self,
    Measure.restrict_empty, lintegral_zero_measure]

private theorem finite_apply_inter {μ : FiniteMeasure ℝ} {K : Set ℝ}
    (hμ : (μ : Measure ℝ) Kᶜ = 0) (s : Set ℝ) : μ (s ∩ K) = μ s := by
  have hae : ∀ᵐ x ∂(μ : Measure ℝ), x ∈ K := by
    change K ∈ ae (μ : Measure ℝ)
    simpa only [compl_compl] using compl_mem_ae_iff.mpr hμ
  rw [inter_comm]
  exact congrArg ENNReal.toNNReal (Measure.measure_inter_eq_of_ae (s := s) hae)

private theorem absolute_normalize {ν : FiniteMeasure ℝ}
    (hν : 0 < ν.mass) (hac : (ν : Measure ℝ) ≪ volume) :
    (ν.normalize : Measure ℝ) ≪ volume := by
  have hn : ν ≠ 0 := by intro h; simp [h] at hν
  rw [ν.toMeasure_normalize_eq_of_nonzero hn]
  intro s hs
  simp [Measure.smul_apply, hac hs]

private theorem restrict_prod_eq_smul (μ : FiniteMeasure ℝ) (s : Set (ℝ × ℝ)) :
    (μ.prod μ).restrict s = (μ.mass * μ.mass) • ((μ.normalize.prod μ.normalize).toFiniteMeasure.restrict s) := by
  apply Subtype.ext
  change ((μ : Measure ℝ).prod (μ : Measure ℝ)).restrict s =
    ((μ.mass * μ.mass) • ((μ.normalize : Measure ℝ).prod (μ.normalize : Measure ℝ)).restrict s)
  have hμ : (μ : Measure ℝ) = μ.mass • (μ.normalize : Measure ℝ) :=
    congrArg (fun ν : FiniteMeasure ℝ => (ν : Measure ℝ)) μ.self_eq_mass_smul_normalize
  conv_lhs => rw [hμ]
  simp only [Measure.prod_smul_left, Measure.prod_smul_right, Measure.restrict_smul, smul_smul]

private theorem empirical_region_eq {a b c : ℝ} {lo hi : ℝ → ℝ}
    (hbox : region a b lo hi ⊆ Icc c 1 ×ˢ Icc c 1) (N : ℕ) :
    (((primeSet c N) ×ˢ (primeSet c N)).filter
      (fun q => (scale N q.1, scale N q.2) ∈ region a b lo hi)) = prcClosed a b lo hi N := by
  ext q
  simp only [Finset.mem_filter, Finset.mem_product, primeSet, prcClosed]
  constructor
  · rintro ⟨⟨⟨h₁, hp, _⟩, h₂, hq, _⟩, hz⟩
    exact ⟨⟨h₁, h₂⟩, hp, hq, hz⟩
  · rintro ⟨⟨h₁, h₂⟩, hp, hq, hz⟩
    have hz' : (scale N q.1, scale N q.2) ∈ region a b lo hi := hz
    exact ⟨⟨⟨h₁, hp, (hbox hz').1⟩, h₂, hq, (hbox hz').2⟩, hz'⟩

end

end PrimeRiemann

noncomputable section

theorem solution {a b : ℝ} {lo hi : ℝ → ℝ} {g : ℝ × ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hlo : ContinuousOn lo (Icc a b)) (hhi : ContinuousOn hi (Icc a b))
    (hlo0 : ∀ t ∈ Icc a b, 0 < lo t) (hlohi : ∀ t ∈ Icc a b, lo t ≤ hi t)
    (hhi1 : ∀ t ∈ Icc a b, hi t ≤ 1)
    (hg : ContinuousOn g {x : ℝ × ℝ | x.1 ∈ Icc a b ∧ x.2 ∈ Icc (lo x.1) (hi x.1)})
    (hM : ∀ a' b' : ℝ, 0 < a' → a' ≤ b' → b' ≤ 1 →
      Tendsto (fun N : ℕ => prcMertens a' b' N) atTop (𝓝 (log b' - log a'))) :
    Tendsto (fun N : ℕ => ∑ q ∈ prcClosed a b lo hi N,
      g (log (q.1 : ℝ) / log N, log (q.2 : ℝ) / log N) / ((q.1 : ℝ) * q.2)) atTop
      (𝓝 (∫ t in a..b, ∫ u in lo t..hi t, g (t, u) / (t * u))) := by
  obtain ⟨c, hc, hc1, hbox⟩ := region_subset_box ha hab hb1 hlo hlo0 hhi1
  let K := Icc c 1
  let R := region a b lo hi
  have hR : MeasurableSet R := (region_isClosed hab hlo hhi).measurableSet
  obtain ⟨F, hF⟩ := region_exists_extension hab hlo hhi hbox hg
  let μ : ℕ → FiniteMeasure ℝ := empirical c
  let ν : FiniteMeasure ℝ := ⟨densityMeasure c, densityMeasure_finite hc⟩
  have hlocal (l r : ℝ) (hl : c ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
      Tendsto (fun N => μ N (Icc l r)) atTop (𝓝 (ν (Icc l r))) := by
    have hN (N : ℕ) : μ N (Icc l r) = (prcMertens l r N).toNNReal := by
      change ((empirical c N : Measure ℝ) (Icc l r)).toNNReal = _
      simpa [ENNReal.toReal, prcMertens, scale] using
        congrArg Real.toNNReal (empirical_apply_Icc c l r N hl hr)
    have hνeval : ν (Icc l r) = (Real.log r - Real.log l).toNNReal := by
      change ((densityMeasure c (Icc l r)).toNNReal) = _
      simp only [densityMeasure_Icc hc hl hlr hr, ENNReal.ofReal, ENNReal.toNNReal_coe]
    simp_rw [hN, hνeval]
    exact (continuous_real_toNNReal.tendsto _).comp (hM l r (hc.trans_le hl) hlr hr)
  have hsupportN (N : ℕ) : (μ N : Measure ℝ) Kᶜ = 0 := empirical_supported c N
  have hsupportν : (ν : Measure ℝ) Kᶜ = 0 := density_supported c
  have hmass : Tendsto (fun N => (μ N).mass) atTop (𝓝 ν.mass) := by
    simpa only [FiniteMeasure.mass, ← finite_apply_inter (hsupportN _) univ,
      ← finite_apply_inter hsupportν univ, univ_inter, K] using hlocal c 1 le_rfl hc1.le le_rfl
  have hν : 0 < ν.mass := by
    rw [FiniteMeasure.mass, ← finite_apply_inter hsupportν univ, univ_inter]
    change 0 < (densityMeasure c (Icc c 1)).toNNReal
    rw [densityMeasure_Icc hc le_rfl hc1.le le_rfl, ENNReal.ofReal, ENNReal.toNNReal_coe]
    simp [Real.log_neg hc hc1]
  have hIcc (l r : ℝ) : Tendsto (fun N => μ N (Icc l r)) atTop (𝓝 (ν (Icc l r))) := by
    have hclipN (N : ℕ) : μ N (Icc l r) = μ N (Icc (max l c) (min r 1)) := by
      rw [← Icc_inter_Icc]
      exact (finite_apply_inter (hsupportN N) _).symm
    have hclipν : ν (Icc l r) = ν (Icc (max l c) (min r 1)) := by
      rw [← Icc_inter_Icc]
      exact (finite_apply_inter hsupportν _).symm
    simp_rw [hclipN, hclipν]
    by_cases h : max l c ≤ min r 1
    · exact hlocal _ _ (le_max_right _ _) h (min_le_right _ _)
    · simp [Icc_eq_empty h]
  have hnorm := tendsto_normalize_of_Icc hIcc hmass hν
  have hprod : Tendsto (fun N => (μ N).normalize.prod (μ N).normalize) atTop
      (𝓝 (ν.normalize.prod ν.normalize)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hnorm.prodMk_nhds hnorm)
  have hac : (ν.normalize : Measure ℝ) ≪ volume :=
    absolute_normalize hν (densityMeasure_absolutelyContinuous c)
  have hfront : (ν.normalize.prod ν.normalize : Measure (ℝ × ℝ)) (frontier R) = 0 :=
    region_frontier_null hab hlo hhi hac hac
  have hrest := tendsto_restrict_probability hR hprod hfront
  have hfinite : Tendsto (fun N => ((μ N).prod (μ N)).restrict R) atTop
      (𝓝 ((ν.prod ν).restrict R)) := by
    simpa only [restrict_prod_eq_smul] using (hmass.mul hmass).smul hrest
  have hintegrals := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hfinite F
  change Tendsto (fun N => ∫ z in R, F z ∂((μ N : Measure ℝ).prod (μ N : Measure ℝ))) atTop
    (𝓝 (∫ z in R, F z ∂((densityMeasure c).prod (densityMeasure c)))) at hintegrals
  have hsum (N : ℕ) : (∫ z in R, F z ∂((μ N : Measure ℝ).prod (μ N : Measure ℝ))) =
      ∑ q ∈ prcClosed a b lo hi N, g (scale N q.1, scale N q.2) / ((q.1 : ℝ) * q.2) := by
    change (∫ z in R, F z ∂((empirical c N : Measure ℝ).prod (empirical c N : Measure ℝ))) = _
    rw [empirical_prod_integral c N hR F, empirical_region_eq hbox N]
    apply Finset.sum_congr rfl
    intro q hq
    exact congrArg (fun v : ℝ => v / ((q.1 : ℝ) * q.2))
      (hF ((Finset.mem_filter.mp hq).2.2.2))
  simp_rw [hsum] at hintegrals
  have hlim : (∫ z in R, F z ∂((densityMeasure c).prod (densityMeasure c))) =
      ∫ t in a..b, ∫ u in lo t..hi t, F (t, u) / (t * u) :=
    density_integral_eq_iterated hc hab hlo hhi hlohi hbox F
  rw [hlim] at hintegrals
  change Tendsto (fun N : ℕ => ∑ q ∈ prcClosed a b lo hi N,
    g (scale N q.1, scale N q.2) / ((q.1 : ℝ) * q.2)) atTop _
  convert hintegrals using 2
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc a b := by simpa [uIcc_of_le hab] using ht
  apply intervalIntegral.integral_congr
  intro u hu
  have hu' : u ∈ Icc (lo t) (hi t) := by simpa [uIcc_of_le (hlohi t ht')] using hu
  exact congrArg (fun v : ℝ => v / (t * u))
    (hF (show (t, u) ∈ region a b lo hi from ⟨ht', hu'⟩)).symm

end

end
