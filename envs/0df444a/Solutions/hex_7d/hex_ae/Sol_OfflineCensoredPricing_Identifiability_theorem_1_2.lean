-- Prove2me | solution 2 for OfflineCensoredPricing.Identifiability.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-07T22:41:14.435145+00:00
-- url     : https://prove2.me/submissions/983abdaf-8c51-4067-ac7b-dc4e7ce768e0

import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic
import Mathlib.Data.List.GetD
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_92.hex_74.Def_OfflineCensoredPricing_Identifiability_Model
import Definitions.hex_8f.hex_9c.Def_OfflineCensoredPricing_Identifiability_D2ACD
import Theorems.hex_04.hex_66.Thm_OfflineCensoredPricing_Identifiability_proposition_2
import Theorems.hex_01.hex_47.Thm_OfflineCensoredPricing_Identifiability_proposition_6
import Theorems.hex_23.hex_03.Thm_OfflineCensoredPricing_Identifiability_proposition_7
import Theorems.hex_51.hex_5d.Thm_UnderstandingML_hoeffding_inequality

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped BigOperators Topology
namespace OfflineCensoredPricing.Identifiability

theorem atom_omission_measure_checked {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {a : Set α} (ha : MeasurableSet a) (n : ℕ) :
    (Measure.pi (fun _ : Fin n => μ)).real {ω : Fin n → α | ∀ j, ω j ∉ a}
      = (1 - μ.real a)^n := by
  have E : {ω : Fin n → α | ∀ j, ω j ∉ a} = Set.pi univ (fun _ => aᶜ) := by
    ext ω
    simp [Set.mem_pi]
  rw [E, measureReal_def, Measure.pi_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
  rw [← measureReal_def, measureReal_compl ha]
  simp

/-- Missing some atom in a finite list has the ordinary union-bound probability,
with the individual miss terms computed from the exact product measure. -/
theorem atom_omission_union_checked {ι α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (s : Finset ι) (A : ι → Set α)
    (hA : ∀ i ∈ s, MeasurableSet (A i)) (n : ℕ) :
    (Measure.pi (fun _ : Fin n => μ)).real
      {ω : Fin n → α | ∃ i ∈ s, ∀ j, ω j ∉ A i}
      ≤ ∑ i ∈ s, (1 - μ.real (A i))^n := by
  have E : {ω : Fin n → α | ∃ i ∈ s, ∀ j, ω j ∉ A i} =
      ⋃ i ∈ s, ({ω : Fin n → α | ∀ j, ω j ∉ A i} : Set (Fin n → α)) := by
    ext ω
    simp
  rw [E]
  refine (measureReal_biUnion_finset_le s _).trans ?_
  exact Finset.sum_le_sum (fun i hi => (atom_omission_measure_checked μ (hA i hi) n).le)

end OfflineCensoredPricing.Identifiability
open Filter Finset
open scoped BigOperators Topology

namespace OfflineCensoredPricing.Identifiability

/-- Fixed strictly positive atom masses give a vanishing finite union bound,
even when some of the masses are too small for a useful uniform finite-sample rate. -/
theorem atom_omission_bound_tends_to_zero_checked {ι : Type*}
    (s : Finset ι) (m : ι → ℝ)
    (hpos : ∀ i ∈ s, 0 < m i) (hle : ∀ i ∈ s, m i ≤ 1) :
    Tendsto (fun n : ℕ => ∑ i ∈ s, (1 - m i) ^ n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  | @insert a s ha ih =>
    have hp : Tendsto (fun n : ℕ => (1 - m a)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one
        (sub_nonneg.mpr (hle a (mem_insert_self _ _)))
        (by linarith [hpos a (mem_insert_self a s)])
    have hs := ih (fun i hi => hpos i (mem_insert_of_mem hi))
        (fun i hi => hle i (mem_insert_of_mem hi))
    simpa [sum_insert, ha] using hp.add hs

end OfflineCensoredPricing.Identifiability
namespace OfflineCensoredPricing.Identifiability
open MeasureTheory Set
open scoped BigOperators

/-- The probability of omitting an atom at one price under the actual
platform product law, not under a simplified two-price sampling law. -/
theorem atom_omission_dataLaw_checked {K : ℕ} (I : Instance K)
    [IsProbabilityMeasure I.μξ] (Nv : Fin K → ℕ) (i : Fin K) (z : ℝ) :
    (dataLaw I Nv).real {ω : Sample K Nv | ∀ j, ω i j ≠ z} =
      (1 - I.μξ.real {z})^(Nv i) := by
  let μ : (i : Fin K) → Measure (Fin (Nv i) → ℝ) :=
    fun i => Measure.pi (fun _ : Fin (Nv i) => I.μξ)
  let A : Set (Fin (Nv i) → ℝ) := {w | ∀ j, w j ≠ z}
  have hA : MeasurableSet A := by
    have he : A = ⋂ j : Fin (Nv i), (Function.eval j) ⁻¹' ({z} : Set ℝ)ᶜ := by
      ext w
      simp [A, Function.eval]
    rw [he]
    exact MeasurableSet.iInter (fun j => (measurable_pi_apply j) ((measurableSet_singleton z).compl))
  have hp : MeasurePreserving (Function.eval i) (Measure.pi μ) (μ i) :=
    measurePreserving_eval μ i
  have he : (dataLaw I Nv).real {ω : Sample K Nv | ∀ j, ω i j ≠ z} = (μ i).real A := by
    simp only [measureReal_def]
    exact congrArg ENNReal.toReal (hp.measure_preimage hA.nullMeasurableSet)
  rw [he]
  exact atom_omission_measure_checked I.μξ (measurableSet_singleton z) (Nv i)

/-- A finite collection of required visible atoms may be different at
every price. A union bound under the actual joint sample law suffices. -/
theorem atom_omission_all_prices_checked {K : ℕ} (I : Instance K)
    [IsProbabilityMeasure I.μξ] (Nv : Fin K → ℕ) (A : Fin K → Finset ℝ) :
    (dataLaw I Nv).real {ω : Sample K Nv | ∃ i, ∃ z ∈ A i, ∀ j, ω i j ≠ z} ≤
      ∑ i, ∑ z ∈ A i, (1 - I.μξ.real {z})^(Nv i) := by
  let E : (i : Fin K) → ℝ → Set (Sample K Nv) := fun i z => {ω | ∀ j, ω i j ≠ z}
  have he : {ω : Sample K Nv | ∃ i, ∃ z ∈ A i, ∀ j, ω i j ≠ z} =
      ⋃ i ∈ (Finset.univ : Finset (Fin K)), ⋃ z ∈ A i, E i z := by
    ext w
    simp [E]
  rw [he]
  apply (measureReal_biUnion_finset_le Finset.univ _).trans
  refine Finset.sum_le_sum (fun i _ => (measureReal_biUnion_finset_le (A i) _).trans ?_)
  refine Finset.sum_le_sum (fun z _ => ?_)
  exact (atom_omission_dataLaw_checked I Nv i z).le

open Filter
open scoped Topology

/-- All fixed positive-mass visible atoms are seen at all historical prices
with probability tending to one as every price's sample grows. This is
pointwise in the demand law; it asserts no false uniform rare-atom rate. -/
theorem atom_omission_all_prices_small_checked {K : ℕ} (I : Instance K)
    [IsProbabilityMeasure I.μξ] (A : Fin K → Finset ℝ)
    (hpos : ∀ i z, z ∈ A i → 0 < I.μξ.real {z}) (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ Nv : Fin K → ℕ, (∀ i, N ≤ Nv i) →
      (dataLaw I Nv).real {ω : Sample K Nv | ∃ i, ∃ z ∈ A i, ∀ j, ω i j ≠ z} < η := by
  have hm (z : ℝ) : I.μξ.real {z} ≤ 1 := by
    simpa using measureReal_mono (μ := I.μξ) (subset_univ ({z} : Set ℝ))
  have hs : Tendsto (fun n : ℕ => ∑ i, ∑ z ∈ A i, (1 - I.μξ.real {z})^n) atTop (𝓝 0) := by
    have hh := tendsto_finsetSum (Finset.univ : Finset (Fin K)) (fun i _ =>
      atom_omission_bound_tends_to_zero_checked (A i) (fun z => I.μξ.real {z})
        (hpos i) (fun z _ => hm z))
    simpa using hh
  obtain ⟨n, hn⟩ := eventually_atTop.1 ((tendsto_order.1 hs).2 η hη)
  refine ⟨n, fun Nv hNv => ?_⟩
  apply (atom_omission_all_prices_checked I Nv A).trans_lt
  apply LT.lt.trans_le' (hn n le_rfl)
  refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun z hz => ?_))
  apply pow_le_pow_of_le_one (sub_nonneg.mpr (hm z)) _ (hNv i)
  linarith [hpos i z hz]

end OfflineCensoredPricing.Identifiability

namespace OfflineCensoredPricing.Identifiability
open Set

theorem uncensored_sale_iff_checked {K : ℕ} (I : Instance K)
    {Nv : Fin K → ℕ} (ω : Sample K Nv) (i : Fin K) (j : Fin (Nv i)) :
    sales I ω i j < I.yh i ↔ ω i j < I.yh i + I.b * I.p i := by
  change min (ω i j - I.b * I.p i) (I.yh i) < I.yh i ↔ _
  rw [min_lt_iff]
  simp only [lt_self_iff_false, or_false]
  exact sub_lt_iff_lt_add

theorem uncensored_sale_eq_checked {K : ℕ} (I : Instance K)
    {Nv : Fin K → ℕ} (ω : Sample K Nv) (i : Fin K) (j : Fin (Nv i))
    (h : ω i j < I.yh i + I.b * I.p i) :
    sales I ω i j = ω i j - I.b * I.p i := by
  exact min_eq_left ((sub_lt_iff_lt_add.mpr h).le)

/-- The empirical visible sales knots are exactly an affine shift of
the base-demand atoms seen below the observation cutoff. -/
theorem visible_breakpoints_image_checked {K : ℕ} (I : Instance K)
    {Nv : Fin K → ℕ} (ω : Sample K Nv) (i : Fin K) :
    {t : ℝ | t ∈ breakpts (sales I ω) i ∧ t < I.yh i} =
      (fun z : ℝ => z - I.b * I.p i) ''
        {z : ℝ | z < I.yh i + I.b * I.p i ∧ ∃ j : Fin (Nv i), ω i j = z} := by
  classical
  ext t
  change (t ∈ (Finset.univ.image (sales I ω i)).sort (· ≤ ·) ∧ t < I.yh i) ↔ _
  rw [Finset.mem_sort]
  constructor
  · intro ht
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp ht.1
    have hu : sales I ω i j < I.yh i := hj.symm ▸ ht.2
    have h := (uncensored_sale_iff_checked I ω i j).mp hu
    exact ⟨ω i j, ⟨h, j, rfl⟩, (uncensored_sale_eq_checked I ω i j h).symm.trans hj⟩
  · rintro ⟨z, ⟨hz, j, hj⟩, rfl⟩
    have h : ω i j < I.yh i + I.b * I.p i := hj.symm ▸ hz
    refine ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩, sub_lt_iff_lt_add.mpr hz⟩
    rw [uncensored_sale_eq_checked I ω i j h, hj]

end OfflineCensoredPricing.Identifiability
namespace OfflineCensoredPricing.Identifiability
open MeasureTheory Set Filter
open scoped BigOperators

theorem measure_range_atom_sum_checked {M : ℕ} (β : Fin M → ℝ)
    (hβ : Function.Injective β) (μ : Measure ℝ) :
    μ (range β) = ∑ k, μ {β k} := by
  classical
  have he : range β = ⋃ k ∈ (Finset.univ : Finset (Fin M)), ({β k} : Set ℝ) := by
    ext x
    simp [eq_comm]
  rw [he]
  apply measure_biUnion_finset
  · intro j _ k _ hjk
    exact disjoint_singleton.mpr (hβ.ne hjk)
  · intro k _
    exact measurableSet_singleton _

/-- The discrete support assumption accounts for the entire mass below the
observation boundary, not just for a lower bound on mass at the listed atoms. -/
theorem discrete_support_leftover_zero_checked {K M : ℕ} (I : Instance K)
    [IsProbabilityMeasure I.μξ] (β : Fin M → ℝ) (hβ : StrictMono β)
    (hlt : ∀ k, β k < lam I)
    (hmass : I.μξ (Iio (lam I)) = ∑ k, I.μξ {β k}) :
    I.μξ (Iio (lam I) \ range β) = 0 := by
  have hsub : range β ⊆ Iio (lam I) := by
    rintro _ ⟨i, rfl⟩
    exact hlt i
  have hr : MeasurableSet (range β) := (finite_range β).countable.measurableSet
  rw [measure_sdiff hsub hr.nullMeasurableSet (measure_ne_top _ _),
    measure_range_atom_sum_checked β hβ.injective, hmass, tsub_self]

theorem discrete_samples_no_spurious_visible_atoms_checked {K M : ℕ} (I : Instance K)
    [IsProbabilityMeasure I.μξ] (β : Fin M → ℝ) (hβ : StrictMono β)
    (hlt : ∀ k, β k < lam I)
    (hmass : I.μξ (Iio (lam I)) = ∑ k, I.μξ {β k})
    (Nv : Fin K → ℕ) :
    ∀ᵐ ω ∂dataLaw I Nv, ∀ i (j : Fin (Nv i)),
      ω i j < I.yh i + I.b * I.p i → ω i j ∈ range β := by
  have hrem := discrete_support_leftover_zero_checked I β hβ hlt hmass
  simp only [ae_all_iff]
  intro i j
  have hbound : I.yh i + I.b * I.p i ≤ lam I := by
    unfold lam
    exact le_ciSup (finite_range (fun j : Fin K => I.yh j + I.b * I.p j)).bddAbove i
  rw [ae_iff]
  have hsub :
      {ω : Sample K Nv | ¬ (ω i j < I.yh i + I.b * I.p i → ω i j ∈ range β)} ⊆
      Function.eval i ⁻¹' (Function.eval j ⁻¹' (Iio (lam I) \ range β)) := by
    intro ω hω
    have hh := _root_.not_imp.mp hω
    exact ⟨hh.1.trans_le hbound, hh.2⟩
  apply measure_mono_null hsub
  unfold dataLaw
  exact Measure.pi_eval_preimage_null _ (Measure.pi_eval_preimage_null _ hrem)

end OfflineCensoredPricing.Identifiability
namespace OfflineCensoredPricing.Identifiability
open MeasureTheory Set
open scoped BigOperators

noncomputable def visibleBaseAtoms {K M : ℕ} (I : Instance K) (β : Fin M → ℝ)
    (i : Fin K) : Finset ℝ :=
  (Finset.univ.filter (fun k => β k < I.yh i + I.b * I.p i)).image β

theorem mem_visibleBaseAtoms_checked {K M : ℕ} (I : Instance K) (β : Fin M → ℝ)
    (i : Fin K) (x : ℝ) :
    x ∈ visibleBaseAtoms I β i ↔ x < I.yh i + I.b * I.p i ∧ x ∈ range β := by
  classical
  unfold visibleBaseAtoms
  constructor
  · intro hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨(Finset.mem_filter.mp hk).2, ⟨k,rfl⟩⟩
  · rintro ⟨hx,k,rfl⟩
    exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩

theorem visible_knots_recovered_checked {K M : ℕ} (I : Instance K)
    (β : Fin M → ℝ) {Nv : Fin K → ℕ} (ω : Sample K Nv)
    (hno : ∀ i j, ω i j < I.yh i + I.b * I.p i → ω i j ∈ range β)
    (hseen : ∀ i z, z ∈ visibleBaseAtoms I β i → ∃ j, ω i j = z) (i : Fin K) :
    {t : ℝ | t ∈ breakpts (sales I ω) i ∧ t < I.yh i} =
      (fun z : ℝ => z - I.b * I.p i) '' (↑(visibleBaseAtoms I β i) : Set ℝ) := by
  rw [visible_breakpoints_image_checked]
  congr 1
  ext z
  change (z < I.yh i + I.b * I.p i ∧ ∃ j : Fin (Nv i), ω i j = z) ↔ z ∈ visibleBaseAtoms I β i
  rw [mem_visibleBaseAtoms_checked]
  constructor
  · rintro ⟨hz,j,hj⟩
    have hh := hno i j (hj.symm ▸ hz)
    exact ⟨hz,hj ▸ hh⟩
  · intro hz
    exact ⟨hz.1,hseen i z ((mem_visibleBaseAtoms_checked I β i z).2 hz)⟩

/-- Under the actual law, full recovery of the visible breakpoints at all
prices has probability tending to one for any fixed discrete demand law. -/
theorem visible_knots_recovery_probability_checked {K M : ℕ} (I : Instance K)
    [IsProbabilityMeasure I.μξ] (β : Fin M → ℝ) (hβ : StrictMono β)
    (hlt : ∀ k, β k < lam I) (hpos : ∀ k, 0 < I.μξ {β k})
    (hmass : I.μξ (Iio (lam I)) = ∑ k, I.μξ {β k})
    (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ Nv : Fin K → ℕ, (∀ i, N ≤ Nv i) →
      (dataLaw I Nv).real {ω : Sample K Nv | ¬ ∀ i,
        {t : ℝ | t ∈ breakpts (sales I ω) i ∧ t < I.yh i} =
          (fun z : ℝ => z - I.b * I.p i) '' (↑(visibleBaseAtoms I β i) : Set ℝ)} < η := by
  have ha (i : Fin K) (z : ℝ) (hz : z ∈ visibleBaseAtoms I β i) : 0 < I.μξ.real {z} := by
    obtain ⟨j,rfl⟩ := ((mem_visibleBaseAtoms_checked I β i z).mp hz).2
    exact ENNReal.toReal_pos (hpos j).ne' (measure_ne_top _ _)
  obtain ⟨N,hN⟩ := atom_omission_all_prices_small_checked I (visibleBaseAtoms I β) ha η hη
  refine ⟨N, fun Nv hNv => ?_⟩
  let _ : IsProbabilityMeasure (dataLaw I Nv) := by unfold dataLaw; infer_instance
  let missing := {ω : Sample K Nv | ∃ i, ∃ z ∈ visibleBaseAtoms I β i, ∀ j, ω i j ≠ z}
  let extra := {ω : Sample K Nv | ¬ ∀ i (j : Fin (Nv i)),
      ω i j < I.yh i + I.b * I.p i → ω i j ∈ range β}
  have hz : (dataLaw I Nv).real extra = 0 := by
    rw [measureReal_def]
    have hn := ae_iff.mp (discrete_samples_no_spurious_visible_atoms_checked I β hβ hlt hmass Nv)
    change dataLaw I Nv extra = 0 at hn
    simp [hn]
  have hsub :
      {ω : Sample K Nv | ¬ ∀ i, {t : ℝ | t ∈ breakpts (sales I ω) i ∧ t < I.yh i} =
          (fun z : ℝ => z - I.b * I.p i) '' (↑(visibleBaseAtoms I β i) : Set ℝ)} ⊆ missing ∪ extra := by
    intro w hw
    by_contra ht
    have hn : w ∉ missing ∧ w ∉ extra := by simpa [not_or] using ht
    have hx : ∀ i (j : Fin (Nv i)), w i j < I.yh i + I.b * I.p i → w i j ∈ range β := by
      exact not_not.mp hn.2
    have hs : ∀ i z, z ∈ visibleBaseAtoms I β i → ∃ j, w i j = z := by
      intro i z h
      by_contra hh
      exact hn.1 ⟨i,z,h,fun j hj => hh ⟨j,hj⟩⟩
    exact hw (visible_knots_recovered_checked I β w hx hs)
  apply (measureReal_mono hsub).trans_lt
  apply (measureReal_union_le missing extra).trans_lt
  rw [hz, add_zero]
  exact hN Nv hNv

end OfflineCensoredPricing.Identifiability
namespace OfflineCensoredPricing.Identifiability
open MeasureTheory Set Filter
open scoped BigOperators

noncomputable def empiricalFraction {n : ℕ} (w : Fin n → ℝ) (A : Set ℝ) : ℝ :=
  (∑ j, A.indicator (fun _ => (1 : ℝ)) (w j)) / (n : ℝ)

theorem empiricalFraction_count_checked {n : ℕ} (w : Fin n → ℝ) (A : Set ℝ) [DecidablePred fun j => w j ∈ A] :
    empiricalFraction w A = ((Finset.univ.filter (fun j => w j ∈ A)).card : ℝ) / (n : ℝ) := by
  classical
  unfold empiricalFraction
  simp only [Set.indicator_apply, Finset.sum_boole]

theorem empiricalFraction_measurable_checked {n : ℕ} (A : Set ℝ) (hA : MeasurableSet A) :
    Measurable (fun w : Fin n → ℝ => empiricalFraction w A) := by
  unfold empiricalFraction
  exact (Finset.measurable_sum _ fun j _ => (measurable_const.indicator hA).comp (measurable_pi_apply j)).div_const _

/-- At every knot strictly below the stockout, the market-observed ECDF
equals the empirical base-demand fraction at the untranslated knot. -/
theorem ecdfS_sales_below_cut_checked {K : ℕ} (I : Instance K)
    {Nv : Fin K → ℕ} (ω : Sample K Nv) (i : Fin K) (z : ℝ)
    (hz : z < I.yh i + I.b * I.p i) :
    ecdfS (sales I ω) i (z - I.b * I.p i) = empiricalFraction (ω i) (Set.Iic z) := by
  classical
  rw [empiricalFraction_count_checked]
  unfold ecdfS
  have he : (Finset.univ.filter (fun j => sales I ω i j ≤ z - I.b * I.p i)) =
      (Finset.univ.filter (fun j => ω i j ∈ Set.Iic z)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Iic, sales, min_le_iff]
    have hn : ¬ I.yh i ≤ z - I.b * I.p i := not_le.mpr ((sub_lt_iff_lt_add).2 hz)
    simp only [hn, or_false, sub_le_sub_iff_right]
  rw [he]

theorem gammaHat_sales_checked {K : ℕ} (I : Instance K)
    {Nv : Fin K → ℕ} (ω : Sample K Nv) (i : Fin K) :
    gammaHat I.toPublic (sales I ω) i =
      empiricalFraction (ω i) (Set.Iio (I.yh i + I.b * I.p i)) := by
  classical
  rw [empiricalFraction_count_checked]
  unfold gammaHat
  have he : (Finset.univ.filter (fun j => sales I ω i j < I.yh i)) =
      (Finset.univ.filter (fun j => ω i j ∈ Set.Iio (I.yh i + I.b * I.p i))) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Iio]
    exact uncensored_sale_iff_checked I ω i j
  rw [he]

/-- Adapter for the verified Hoeffding theorem on an independent product
law, specialized to a measurable event. The public theorem is an explicit
argument here, rather than a local axiom or placeholder proof. -/
theorem indicator_hoeffding_adapter_checked {D : Measure ℝ} [IsProbabilityMeasure D]
    (H : ∀ (θ : ℝ → ℝ) (_ : Measurable θ), (∀ᵐ w ∂D, 0 ≤ θ w ∧ θ w ≤ 1) →
      ∀ n : ℕ, ∀ δ > 0, (Measure.pi (fun _ : Fin n => D))
        {w : Fin n → ℝ | δ < |(∑ j, θ (w j)) / n - ∫ x, θ x ∂D|}
          ≤ ENNReal.ofReal (2 * Real.exp (-(2 * n * δ^2))))
    (A : Set ℝ) (hA : MeasurableSet A) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi (fun _ : Fin n => D)) {w : Fin n → ℝ |
      δ < |empiricalFraction w A - D.real A|} ≤ ENNReal.ofReal (2 * Real.exp (-(2 * n * δ^2))) := by
  let θ := A.indicator (fun _ => (1 : ℝ))
  have hm : Measurable θ := measurable_const.indicator hA
  have hb : ∀ᵐ w ∂D, 0 ≤ θ w ∧ θ w ≤ 1 := Filter.Eventually.of_forall (fun w => by
    classical
    by_cases hw : w ∈ A <;> simp [θ,Set.indicator_apply,hw])
  have hi : (∫ x, θ x ∂D) = D.real A := by
    dsimp [θ]
    rw [integral_indicator_const 1 hA]
    simp
  have hh := H θ hm hb n δ hδ
  rw [hi] at hh
  exact hh

end OfflineCensoredPricing.Identifiability
namespace OfflineCensoredPricing.Identifiability
open MeasureTheory Set Filter
open scoped BigOperators

/-- The probability statement here has the precise finite product law of
the source theorem already proved on Prove2Me, with a=0, b=1. -/
def UnitHoeffding (D : Measure ℝ) : Prop :=
  ∀ (θ : ℝ → ℝ) (_ : Measurable θ), (∀ᵐ w ∂D, 0 ≤ θ w ∧ θ w ≤ 1) →
    ∀ n : ℕ, ∀ δ > 0, (Measure.pi (fun _ : Fin n => D))
      {w : Fin n → ℝ | δ < |(∑ j, θ (w j)) / n - ∫ x, θ x ∂D|}
        ≤ ENNReal.ofReal (2 * Real.exp (-(2 * n * δ^2)))

theorem empirical_event_joint_bound_checked {K : ℕ} (I : Instance K)
    [IsProbabilityMeasure I.μξ] (H : UnitHoeffding I.μξ)
    (Nv : Fin K → ℕ) (i : Fin K) (A : Set ℝ) (hA : MeasurableSet A)
    {δ : ℝ} (hδ : 0 < δ) :
    (dataLaw I Nv).real {ω : Sample K Nv |
      δ < |empiricalFraction (ω i) A - I.μξ.real A|} ≤ 2 * Real.exp (-(2 * (Nv i) * δ^2)) := by
  let μ : (i : Fin K) → Measure (Fin (Nv i) → ℝ) :=
    fun i => Measure.pi (fun _ : Fin (Nv i) => I.μξ)
  let E : Set (Fin (Nv i) → ℝ) :=
    {u | δ < |empiricalFraction u A - I.μξ.real A|}
  have hAbs : Measurable (fun u : Fin (Nv i) → ℝ => |empiricalFraction u A - I.μξ.real A|) :=
    continuous_abs.measurable.comp ((empiricalFraction_measurable_checked A hA).sub_const _)
  have hE : MeasurableSet E := measurableSet_lt measurable_const hAbs
  have hp : MeasurePreserving (Function.eval i) (Measure.pi μ) (μ i) :=
    measurePreserving_eval μ i
  have he : (dataLaw I Nv).real {ω : Sample K Nv |
      δ < |empiricalFraction (ω i) A - I.μξ.real A|} = (μ i).real E := by
    simp only [measureReal_def]
    exact congrArg ENNReal.toReal (hp.measure_preimage hE.nullMeasurableSet)
  rw [he, measureReal_def]
  have hw := indicator_hoeffding_adapter_checked H A hA (Nv i) hδ
  have hb : 0 ≤ 2 * Real.exp (-(2 * (Nv i) * δ^2)) := by positivity
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hw).trans_eq (ENNReal.toReal_ofReal hb)

/-- Bound all chosen threshold errors simultaneously across historical
prices without assuming any independence between thresholds at one price. -/
theorem empirical_events_finite_joint_bound_checked {K : ℕ} (I : Instance K)
    [IsProbabilityMeasure I.μξ] (H : UnitHoeffding I.μξ)
    (Nv : Fin K → ℕ) (A : Fin K → Finset (Set ℝ))
    (hA : ∀ i B, B ∈ A i → MeasurableSet B) {δ : ℝ} (hδ : 0 < δ) :
    (dataLaw I Nv).real {ω : Sample K Nv | ∃ i, ∃ B ∈ A i,
        δ < |empiricalFraction (ω i) B - I.μξ.real B|} ≤
      ∑ i, (A i).card * (2 * Real.exp (-(2 * (Nv i) * δ^2))) := by
  let E : (i : Fin K) → Set ℝ → Set (Sample K Nv) := fun i B =>
    {ω | δ < |empiricalFraction (ω i) B - I.μξ.real B|}
  have he : {ω : Sample K Nv | ∃ i, ∃ B ∈ A i,
        δ < |empiricalFraction (ω i) B - I.μξ.real B|} =
      ⋃ i ∈ (Finset.univ : Finset (Fin K)), ⋃ B ∈ A i, E i B := by
    ext w
    simp [E]
  let _ : IsProbabilityMeasure (dataLaw I Nv) := by unfold dataLaw; infer_instance
  rw [he]
  apply (measureReal_biUnion_finset_le Finset.univ _).trans
  refine Finset.sum_le_sum (fun i _ => (measureReal_biUnion_finset_le (A i) _).trans ?_)
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum (fun B hB => empirical_event_joint_bound_checked I H Nv i B (hA i B hB) hδ)

end OfflineCensoredPricing.Identifiability
namespace OfflineCensoredPricing.Identifiability
open MeasureTheory Set Filter
open scoped BigOperators Topology

theorem finite_empirical_errors_small_checked {K : ℕ} (I : Instance K)
    [IsProbabilityMeasure I.μξ] (H : UnitHoeffding I.μξ)
    (A : Fin K → Finset (Set ℝ)) (hA : ∀ i B, B ∈ A i → MeasurableSet B)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ Nv : Fin K → ℕ, (∀ i, N ≤ Nv i) →
      (dataLaw I Nv).real {ω : Sample K Nv | ∃ i, ∃ B ∈ A i,
        δ < |empiricalFraction (ω i) B - I.μξ.real B|} < η := by
  let c : ℝ := Real.exp (-(2 * δ^2))
  let C : ℝ := ∑ i, ((A i).card : ℝ) * 2
  have hc : 0 ≤ c := Real.exp_nonneg _
  have hclt : c < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have he (n : ℕ) : Real.exp (-(2 * n * δ^2)) = c^n := by
    dsimp [c]
    rw [← Real.exp_nat_mul]
    congr 1 <;> ring
  have hs : Tendsto (fun n : ℕ => C * c^n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one hc hclt)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hs).2 η hη)
  refine ⟨N, fun Nv hNv => ?_⟩
  apply (empirical_events_finite_joint_bound_checked I H Nv A hA hδ).trans_lt
  apply LT.lt.trans_le' (hN N le_rfl)
  unfold C
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [he, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hc hclt.le (hNv i)) (by norm_num)

end OfflineCensoredPricing.Identifiability
namespace OfflineCensoredPricing.Identifiability
open MeasureTheory ProbabilityTheory Set Filter

noncomputable def empiricalThresholds {K M : ℕ} (I : Instance K) (β : Fin M → ℝ)
    (i : Fin K) : Finset (Set ℝ) :=
  by classical exact insert (Set.Iio (I.yh i + I.b * I.p i)) ((visibleBaseAtoms I β i).image Set.Iic)

def discreteGoodData {K M : ℕ} (I : Instance K) (β : Fin M → ℝ)
    {Nv : Fin K → ℕ} (ω : Sample K Nv) (δ : ℝ) : Prop :=
  ∀ i, ({t : ℝ | t ∈ breakpts (sales I ω) i ∧ t < I.yh i} =
    (fun z : ℝ => z - I.b * I.p i) '' (↑(visibleBaseAtoms I β i) : Set ℝ)) ∧
  |gammaHat I.toPublic (sales I ω) i - gammaI I i| ≤ δ ∧
  ∀ z ∈ visibleBaseAtoms I β i,
    |ecdfS (sales I ω) i (z - I.b * I.p i) - cdf I.μξ z| ≤ δ

/-- With high probability the data contain all and only the true visible
knots, and at every price the recovered cutoff mass and all visible CDF
values are accurate. This is the data event needed for discrete inverse
stability and holds for every fixed law, not uniformly over rare atoms. -/
theorem discrete_good_data_high_probability_checked {K M : ℕ} (I : Instance K)
    [IsProbabilityMeasure I.μξ] (H : UnitHoeffding I.μξ)
    (β : Fin M → ℝ) (hβ : StrictMono β) (hlt : ∀ k, β k < lam I)
    (hpos : ∀ k, 0 < I.μξ {β k}) (hmass : I.μξ (Set.Iio (lam I)) = ∑ k, I.μξ {β k})
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ Nv : Fin K → ℕ, (∀ i, N ≤ Nv i) →
      (dataLaw I Nv).real {ω : Sample K Nv | ¬ discreteGoodData I β ω δ} < η := by
  classical
  let A := empiricalThresholds I β
  have hm : ∀ i (T : Set ℝ), T ∈ A i → MeasurableSet T := by
    intro i T ht
    change T ∈ insert (Set.Iio (I.yh i + I.b * I.p i)) ((visibleBaseAtoms I β i).image Set.Iic) at ht
    rcases Finset.mem_insert.mp ht with h|h
    · rw [h]; exact measurableSet_Iio
    · obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp h
      exact measurableSet_Iic
  obtain ⟨N₁,h₁⟩ := visible_knots_recovery_probability_checked I β hβ hlt hpos hmass (η/2) (by linarith)
  obtain ⟨N₂,h₂⟩ := finite_empirical_errors_small_checked I H A hm hδ (show 0 < η/2 by linarith)
  refine ⟨max N₁ N₂, fun Nv hNv => ?_⟩
  let _ : IsProbabilityMeasure (dataLaw I Nv) := by unfold dataLaw; infer_instance
  let bad₁ := {ω : Sample K Nv | ¬ ∀ i,
    {t : ℝ | t ∈ breakpts (sales I ω) i ∧ t < I.yh i} =
      (fun z : ℝ => z - I.b * I.p i) '' (↑(visibleBaseAtoms I β i) : Set ℝ)}
  let bad₂ := {ω : Sample K Nv | ∃ i, ∃ T ∈ A i, δ < |empiricalFraction (ω i) T - I.μξ.real T|}
  have ht : {ω : Sample K Nv | ¬ discreteGoodData I β ω δ} ⊆ bad₁ ∪ bad₂ := by
    intro ω hω
    by_contra hb
    have hh : ω ∉ bad₁ ∧ ω ∉ bad₂ := by simpa [not_or] using hb
    have hKnots := not_not.mp hh.1
    have hFor (i : Fin K) (T : Set ℝ) (hT : T ∈ A i) :
        |empiricalFraction (ω i) T - I.μξ.real T| ≤ δ :=
      le_of_not_gt (fun hf => hh.2 ⟨i,T,hT,hf⟩)
    apply hω
    intro i
    refine ⟨hKnots i, ?_, ?_⟩
    · rw [gammaHat_sales_checked, gammaI]
      exact hFor i _ (Finset.mem_insert_self _ _)
    · intro z hz
      have hlt' := ((mem_visibleBaseAtoms_checked I β i z).mp hz).1
      rw [ecdfS_sales_below_cut_checked I ω i z hlt', cdf_eq_real]
      exact hFor i _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨z,hz,rfl⟩))
  apply (measureReal_mono ht).trans_lt
  apply (measureReal_union_le bad₁ bad₂).trans_lt
  have hu : (dataLaw I Nv).real bad₁ < η/2 := h₁ Nv (fun i => (le_max_left _ _).trans (hNv i))
  have hv : (dataLaw I Nv).real bad₂ < η/2 := h₂ Nv (fun i => (le_max_right _ _).trans (hNv i))
  linarith

end OfflineCensoredPricing.Identifiability
namespace OfflineCensoredPricing.Identifiability
open Set

theorem filter_threshold_eq_prefix_checked (l : List ℝ) (c : ℝ)
    (hs : l.Pairwise (· ≤ ·)) :
    l.filter (fun t => decide (t < c)) = l.takeWhile (fun t => decide (t < c)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨hl,hs'⟩ := List.pairwise_cons.mp hs
    by_cases h : a < c
    · simp [List.filter_cons, List.takeWhile_cons, h, ih hs']
    · have hnil : l.filter (fun t => decide (t < c)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx
        have hn : ¬ x < c := fun hx' => h ((hl x hx).trans_lt hx')
        simpa using hn
      simp [List.filter_cons, List.takeWhile_cons, h, hnil]

/-- On the exact support recovery event, the visible part of the site's
sorted breakpoint list is the sorted list of translated true atoms.
It is an initial prefix, so the single censored pileup cannot enter an
inverse interpolation at a visible knot. -/
theorem actual_sorted_visible_prefix_checked {K M : ℕ} (I : Instance K)
    (β : Fin M → ℝ) {Nv : Fin K → ℕ} (ω : Sample K Nv) (i : Fin K)
    (hrec : {t : ℝ | t ∈ breakpts (sales I ω) i ∧ t < I.yh i} =
      (fun z : ℝ => z - I.b * I.p i) '' (↑(visibleBaseAtoms I β i) : Set ℝ)) :
    (breakpts (sales I ω) i).takeWhile (fun t => decide (t < I.yh i)) =
      ((visibleBaseAtoms I β i).image (fun z => z - I.b * I.p i)).sort := by
  classical
  let l := breakpts (sales I ω) i
  have hs : l.SortedLT := Finset.sortedLT_sort (Finset.univ.image (sales I ω i))
  have hs' : l.Pairwise (· ≤ ·) := hs.pairwise.imp (fun h => h.le)
  change l.takeWhile _ = _
  rw [← filter_threshold_eq_prefix_checked l (I.yh i) hs']
  have hf : (l.filter (fun t => decide (t < I.yh i))).SortedLT :=
    (hs.pairwise.filter _).sortedLT
  apply hf.eq_of_mem_iff (Finset.sortedLT_sort _)
  intro x
  have he := Set.ext_iff.mp hrec x
  simp only [List.mem_filter, decide_eq_true_eq, Finset.mem_sort, Finset.mem_image]
  exact he

end OfflineCensoredPricing.Identifiability
namespace OfflineCensoredPricing.Identifiability

theorem ecdfS_mono_checked {K : ℕ} {Nv : Fin K → ℕ} (S : Sample K Nv) (i : Fin K) :
    Monotone (ecdfS S i) := by
  intro x y hxy
  unfold ecdfS
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h : (Finset.univ.filter (fun j => S i j ≤ x)) ⊆
      (Finset.univ.filter (fun j => S i j ≤ y)) := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.trans hxy⟩
  exact_mod_cast Finset.card_le_card h

theorem ecdfS_strict_at_observed_right_checked {K : ℕ} {Nv : Fin K → ℕ}
    (S : Sample K Nv) (i : Fin K) {x y : ℝ} (hxy : x < y)
    (j : Fin (Nv i)) (hj : S i j = y) : ecdfS S i x < ecdfS S i y := by
  unfold ecdfS
  apply div_lt_div_of_pos_right _ (by exact_mod_cast Nat.zero_lt_of_lt j.isLt)
  apply Nat.cast_lt.mpr
  apply Finset.card_lt_card
  have hs : (Finset.univ.filter (fun k => S i k ≤ x)) ⊆
      (Finset.univ.filter (fun k => S i k ≤ y)) :=
    fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hk).2.trans hxy.le⟩
  exact (Finset.ssubset_iff_of_subset hs).mpr
    ⟨j, by simp [hj], by simp [hj, not_le.mpr hxy]⟩

/-- Two ordered adjacent knot intervals cannot both contain the cutoff. -/
theorem quantile_bracket_unique_checked
    (F : ℕ → ℝ) (M k l : ℕ) {x : ℝ}
    (hmon : ∀ a b, a ≤ b → b < M → F a ≤ F b)
    (hk : k + 1 < M) (hl : l + 1 < M)
    (hFk : F k < x) (hFk' : x ≤ F (k+1))
    (hFl : F l < x) (hFl' : x ≤ F (l+1)) : k = l := by
  rcases lt_trichotomy k l with h|h|h
  · have hh := hmon (k+1) l (by omega) (by omega)
    exact (not_lt_of_ge (hFk'.trans hh) hFl).elim
  · exact h
  · have hh := hmon (l+1) k (by omega) (by omega)
    exact (not_lt_of_ge (hFl'.trans hh) hFk).elim

/-- In a verified knot interval the actual platform quantile uses exactly
one chord. Unlike interpolation at a raw CDF jump, this includes the right knot. -/
theorem quantMod_eq_chord_checked {K : ℕ} {Nv : Fin K → ℕ}
    (S : Sample K Nv) (i : Fin K) (x : ℝ) (k : ℕ)
    (M : ℕ := (breakpts S i).length)
    (B : ℕ → ℝ := fun j => (breakpts S i).getD j 0)
    (F : ℕ → ℝ := fun j => ecdfS S i (B j))
    (hM : M = (breakpts S i).length)
    (hB : B = fun j => (breakpts S i).getD j 0)
    (hF : F = fun j => ecdfS S i (B j))
    (hk : k+1 < M) (hm : ∀ a b, a ≤ b → b < M → F a ≤ F b)
    (hl : F k < x) (hh : x ≤ F (k+1)) :
    quantMod S i x = (x - F k) * (B (k+1) - B k) / (F (k+1) - F k) + B k := by
  have hlo : F 0 < x := (hm 0 k (by omega) (by omega)).trans_lt hl
  have hhi : x ≤ F (M-1) := hh.trans (hm (k+1) (M-1) (by omega) (by omega))
  let G : ℕ → ℝ := fun j => if F j < x ∧ x ≤ F (j+1) then
    (x - F j) * (B (j+1) - B j) / (F (j+1) - F j) + B j else 0
  have hs : (∑ j ∈ Finset.range (M-1), G j) = G k := by
    apply Finset.sum_eq_single
    · intro j hj hjk
      have hj' := Finset.mem_range.mp hj
      dsimp [G]
      apply if_neg
      intro hjF
      exact hjk (quantile_bracket_unique_checked F M j k hm (by omega) hk hjF.1 hjF.2 hl hh)
    · intro hn
      exact (hn (Finset.mem_range.mpr (by omega))).elim
  rw [show quantMod S i x = ∑ j ∈ Finset.range (M-1), G j by
    unfold quantMod
    subst F
    subst B
    subst M
    simp only [if_neg (by omega : (breakpts S i).length ≠ 0),
      if_neg (not_le.mpr hlo), if_neg (not_lt.mpr hhi), G]]
  rw [hs]
  exact if_pos ⟨hl, hh⟩

theorem empirical_knots_strict_checked {K : ℕ} {Nv : Fin K → ℕ}
    (S : Sample K Nv) (i : Fin K) (a b : ℕ) (hab : a < b)
    (hb : b < (breakpts S i).length) :
    ecdfS S i ((breakpts S i).getD a 0) < ecdfS S i ((breakpts S i).getD b 0) := by
  classical
  have ha : a < (breakpts S i).length := hab.trans hb
  let V : Finset ℝ := Finset.univ.image (S i)
  have he : breakpts S i = V.sort := rfl
  have hs : (breakpts S i).SortedLT := he ▸ Finset.sortedLT_sort V
  have hknots : (breakpts S i).getD a 0 < (breakpts S i).getD b 0 := by
    rw [List.getD_eq_getElem (breakpts S i) 0 ha, List.getD_eq_getElem (breakpts S i) 0 hb]
    exact hs (show (⟨a,ha⟩ : Fin (breakpts S i).length) < ⟨b,hb⟩ from hab)
  have hy : (breakpts S i).getD b 0 ∈ V := by
    have hm : (breakpts S i).getD b 0 ∈ breakpts S i := by
      rw [List.getD_eq_getElem (breakpts S i) 0 hb]
      exact List.getElem_mem hb
    rw [he] at hm
    exact (V.mem_sort (· ≤ ·)).mp hm
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hy
  exact ecdfS_strict_at_observed_right_checked S i hknots j hj

theorem quantile_bracket_exists_checked (F : ℕ → ℝ) (M : ℕ) {x : ℝ}
    (hM : 0 < M) (hlo : F 0 < x) (hhi : x ≤ F (M-1)) :
    ∃ k, k+1 < M ∧ F k < x ∧ x ≤ F (k+1) := by
  classical
  let P := fun j : ℕ => j < M ∧ x ≤ F j
  have hp : ∃ j, P j := ⟨M-1, by dsimp [P]; exact ⟨by omega, hhi⟩⟩
  let n := Nat.find hp
  have hn : P n := Nat.find_spec hp
  have hn0 : 0 < n := by
    by_contra h
    have hn' : n = 0 := by omega
    exact (not_le.mpr hlo) (hn' ▸ hn.2)
  have hprev : ¬ P (n-1) := Nat.find_min hp (by change n-1 < n; omega)
  have hlt : F (n-1) < x := by
    apply lt_of_not_ge
    intro h
    exact hprev ⟨by have := hn.1; omega, h⟩
  refine ⟨n-1, ?_, hlt, ?_⟩
  · have := hn.1
    omega
  · have hstep : n-1+1 = n := by omega
    rw [hstep]
    exact hn.2

/-- At the last uncensored observation its ECDF value is exactly the
uncensored fraction. Hence the common level never exceeds this knot. -/
theorem common_level_le_last_uncensored_checked {K : ℕ} [NeZero K]
    (P : Public K) {Nv : Fin K → ℕ} (S : Sample K Nv) (i : Fin K)
    (t : ℝ) (ht : t < P.yh i)
    (hmax : ∀ j, S i j < P.yh i → S i j ≤ t) :
    gammaHatMin P S ≤ ecdfS S i t := by
  have hf : (Finset.univ.filter (fun j => S i j < P.yh i)) =
      (Finset.univ.filter (fun j => S i j ≤ t)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hmax j, fun h => h.trans_lt ht⟩
  have he : gammaHat P S i = ecdfS S i t := by
    rw [gammaHat, ecdfS, hf]
  rw [← he]
  exact ciInf_le (Set.finite_range (gammaHat P S)).bddBelow i

theorem upper_bracket_not_past_cutoff_checked
    (F : ℕ → ℝ) (M k m : ℕ) {x : ℝ}
    (hmon : ∀ a b, a ≤ b → b < M → F a ≤ F b)
    (hk : k+1 < M) (_hm : m < M) (hl : F k < x) (hx : x ≤ F m) :
    k+1 ≤ m := by
  by_contra h
  have hh := hmon m k (by omega) (by omega)
  exact (not_lt_of_ge (hx.trans hh) hl)

end OfflineCensoredPricing.Identifiability
namespace OfflineCensoredPricing.Identifiability
open scoped BigOperators

noncomputable def inverseChord (B F : ℕ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (x - F k) * (B (k+1) - B k) / (F (k+1) - F k) + B k

noncomputable def prefixQuantile (B F : ℕ → ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  open Classical in
  if m = 0 then 0 else
    if x ≤ F 0 then B 0 else
      if F (m-1) < x then B (m-1) else
        ∑ k ∈ Finset.range (m-1), if F k < x ∧ x ≤ F (k+1)
          then inverseChord B F k x else 0

/-- Prefix invariance: if there is at least one visible knot and the query
does not exceed the last visible ECDF value, censoring knots outside the
prefix cannot affect the reported inverse. Includes a singleton prefix. -/
theorem prefixQuantile_stable_checked (B F : ℕ → ℝ) (m M : ℕ) (x : ℝ)
    (hm : 0 < m) (hmM : m ≤ M)
    (hmon : ∀ a b, a ≤ b → b < M → F a ≤ F b)
    (hhi : x ≤ F (m-1)) :
    prefixQuantile B F M x = prefixQuantile B F m x := by
  classical
  have hM : 0 < M := hm.trans_le hmM
  have hMhi : x ≤ F (M-1) := hhi.trans (hmon _ _ (by omega) (by omega))
  by_cases hx : x ≤ F 0
  · simp [prefixQuantile, Nat.ne_of_gt hm, Nat.ne_of_gt hM, hx]
  have h0 : F 0 < x := lt_of_not_ge hx
  obtain ⟨k,hk,h1,h2⟩ := quantile_bracket_exists_checked F m hm h0 hhi
  let G : ℕ → ℝ := fun j => if F j < x ∧ x ≤ F (j+1) then inverseChord B F j x else 0
  have hs (n : ℕ) (hn : m ≤ n) (hn' : n ≤ M) :
      (∑ j ∈ Finset.range (n-1), G j) = G k := by
    apply Finset.sum_eq_single
    · intro j hj hjk
      have hh := Finset.mem_range.mp hj
      dsimp [G]
      apply if_neg
      intro hjF
      exact hjk (quantile_bracket_unique_checked F M j k hmon (by omega) (by omega) hjF.1 hjF.2 h1 h2)
    · intro hnmem
      exact (hnmem (Finset.mem_range.mpr (by omega))).elim
  simp only [prefixQuantile, if_neg (Nat.ne_of_gt hM), if_neg (Nat.ne_of_gt hm),
    if_neg hx, if_neg (not_lt.mpr hhi), if_neg (not_lt.mpr hMhi)]
  exact (hs M hmM le_rfl).trans (hs m le_rfl hmM).symm

theorem quantMod_visible_prefix_checked {K : ℕ} {Nv : Fin K → ℕ}
    (S : Sample K Nv) (i : Fin K) (m : ℕ) (x : ℝ)
    (hm : 0 < m) (hmM : m ≤ (breakpts S i).length)
    (hhi : x ≤ ecdfS S i ((breakpts S i).getD (m-1) 0)) :
    quantMod S i x =
      prefixQuantile (fun j => (breakpts S i).getD j 0)
        (fun j => ecdfS S i ((breakpts S i).getD j 0)) m x := by
  let B : ℕ → ℝ := fun j => (breakpts S i).getD j 0
  let F : ℕ → ℝ := fun j => ecdfS S i (B j)
  have he : quantMod S i x = prefixQuantile B F (breakpts S i).length x := rfl
  rw [he]
  apply prefixQuantile_stable_checked B F m _ x hm hmM _ hhi
  intro a b hab hb
  by_cases e : a = b
  · subst b; exact le_rfl
  exact (empirical_knots_strict_checked S i a b (lt_of_le_of_ne hab e) hb).le

end OfflineCensoredPricing.Identifiability
namespace OfflineCensoredPricing.Identifiability
open Set

noncomputable def visibleSalesPrefix {K : ℕ} (P : Public K)
    {Nv : Fin K → ℕ} (S : Sample K Nv) (i : Fin K) : List ℝ :=
  (breakpts S i).takeWhile (fun t => decide (t < P.yh i))

theorem mem_visibleSalesPrefix_checked {K : ℕ} (P : Public K)
    {Nv : Fin K → ℕ} (S : Sample K Nv) (i : Fin K) (z : ℝ) :
    z ∈ visibleSalesPrefix P S i ↔ z ∈ breakpts S i ∧ z < P.yh i := by
  have hs : (breakpts S i).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  rw [visibleSalesPrefix, ← filter_threshold_eq_prefix_checked _ _ hs]
  simp

/-- The actual response at price i is precisely the inverse on its
uncensored prefix, not merely on a hypothetical shared-support polygon. -/
theorem dHat_actual_uncensored_inverse_checked {K : ℕ} [NeZero K] (P : Public K)
    {Nv : Fin K → ℕ} (S : Sample K Nv) (i : Fin K)
    (hpos : 0 < (visibleSalesPrefix P S i).length) :
    let l := visibleSalesPrefix P S i
    dHat P S i = prefixQuantile (fun j => l.getD j 0)
      (fun j => ecdfS S i (l.getD j 0)) l.length (gammaHatMin P S) := by
  classical
  let l := visibleSalesPrefix P S i
  let B := breakpts S i
  have hp : l <+: B := List.takeWhile_prefix _
  have hL : l.length ≤ B.length := hp.length_le
  have hpos' : 0 < l.length := hpos
  have hK : l.length - 1 < l.length := by omega
  let t := l.getD (l.length-1) 0
  have hget (j : ℕ) (hj : j < l.length) : l.getD j 0 = B.getD j 0 := by
    rw [List.getD_eq_getElem l 0 hj, List.getD_eq_getElem B 0 (hj.trans_le hL)]
    exact hp.getElem hj
  have ht_mem : t ∈ l := by
    dsimp [t]
    rw [List.getD_eq_getElem l 0 hK]
    exact List.getElem_mem hK
  have htt : t < P.yh i := (mem_visibleSalesPrefix_checked P S i t).mp ht_mem |>.2
  have hl : l.Pairwise (· ≤ ·) :=
    List.Pairwise.sublist hp.sublist (Finset.pairwise_sort _ _)
  have hmax : ∀ j, S i j < P.yh i → S i j ≤ t := by
    intro j hj
    have hm : S i j ∈ B := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have hmem : S i j ∈ l := (mem_visibleSalesPrefix_checked P S i _).mpr ⟨hm,hj⟩
    obtain ⟨k,hk,hv⟩ := List.mem_iff_getElem.mp hmem
    rw [← hv, show t = l[l.length-1]'hK from List.getD_eq_getElem l 0 hK]
    exact hl.rel_get_of_le (show (⟨k,hk⟩ : Fin l.length) ≤ ⟨l.length-1,hK⟩ from by change k ≤ l.length-1; omega)
  have he : gammaHat P S i = ecdfS S i t := by
    unfold gammaHat ecdfS
    have hf : (Finset.univ.filter (fun j => S i j < P.yh i)) =
        (Finset.univ.filter (fun j => S i j ≤ t)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hmax j, fun h => h.trans_lt htt⟩
    rw [hf]
  have hhi : gammaHatMin P S ≤ ecdfS S i (B.getD (l.length-1) 0) := by
    rw [← hget _ hK, show l.getD (l.length-1) 0 = t from rfl, ← he]
    exact ciInf_le (Set.finite_range (gammaHat P S)).bddBelow i
  have hq := quantMod_visible_prefix_checked S i l.length (gammaHatMin P S) hpos hL hhi
  change quantMod S i (gammaHatMin P S) = _
  rw [hq]
  let x := gammaHatMin P S
  let BA : ℕ → ℝ := fun j => B.getD j 0
  let BL : ℕ → ℝ := fun j => l.getD j 0
  let FA : ℕ → ℝ := fun j => ecdfS S i (BA j)
  let FL : ℕ → ℝ := fun j => ecdfS S i (BL j)
  have heB (j : ℕ) (hj : j < l.length) : BA j = BL j := (hget j hj).symm
  have heF (j : ℕ) (hj : j < l.length) : FA j = FL j := congrArg (ecdfS S i) (heB j hj)
  have hsum : (∑ j ∈ Finset.range (l.length-1),
      if FA j < x ∧ x ≤ FA (j+1) then inverseChord BA FA j x else 0) =
      ∑ j ∈ Finset.range (l.length-1),
      if FL j < x ∧ x ≤ FL (j+1) then inverseChord BL FL j x else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    have h1 := Finset.mem_range.mp hj
    simp only [inverseChord, heB j (by omega : j < l.length), heB (j+1) (by omega : j+1 < l.length),
      heF j (by omega : j < l.length), heF (j+1) (by omega : j+1 < l.length)]
  change prefixQuantile BA FA l.length x = prefixQuantile BL FL l.length x
  simp only [prefixQuantile, heF _ hpos', heF _ hK, heB _ hpos', heB _ hK, hsum]

end OfflineCensoredPricing.Identifiability
namespace OfflineCensoredPricing.Identifiability
open scoped BigOperators

theorem prefixQuantile_eq_active_checked (B F : ℕ → ℝ) (m k : ℕ) (u : ℝ)
    (hk : k+1 < m) (hm : ∀ a b, a ≤ b → b < m → F a ≤ F b)
    (hl : F k < u) (hh : u ≤ F (k+1)) :
    prefixQuantile B F m u = inverseChord B F k u := by
  classical
  have hlo : F 0 < u := (hm 0 k (by omega) (by omega)).trans_lt hl
  have hhi : u ≤ F (m-1) := hh.trans (hm (k+1) (m-1) (by omega) (by omega))
  let G : ℕ → ℝ := fun j => if F j < u ∧ u ≤ F (j+1) then inverseChord B F j u else 0
  have hs : (∑ j ∈ Finset.range (m-1), G j) = G k := by
    apply Finset.sum_eq_single
    · intro j hj hjk
      have hh' := Finset.mem_range.mp hj
      dsimp [G]
      apply if_neg
      intro hjF
      exact hjk (quantile_bracket_unique_checked F m j k hm (by omega) hk hjF.1 hjF.2 hl hh)
    · intro hn
      exact (hn (Finset.mem_range.mpr (by omega))).elim
  have hz : m ≠ 0 := by omega
  simp only [prefixQuantile, if_neg hz, if_neg (not_le.mpr hlo), if_neg (not_lt.mpr hhi)]
  change (∑ j ∈ Finset.range (m-1), G j) = _
  rw [hs]
  exact if_pos ⟨hl,hh⟩

/-- Shifting every atom location does not affect the recovered common
percentile except by that same shift. This also handles a single atom. -/
theorem prefixQuantile_sub_shift_checked (B F : ℕ → ℝ) (m : ℕ) (u c : ℝ)
    (hm : 0 < m) (hmon : ∀ a b, a ≤ b → b < m → F a ≤ F b)
    (hhi : u ≤ F (m-1)) :
    prefixQuantile (fun j => B j - c) F m u = prefixQuantile B F m u - c := by
  by_cases hx : u ≤ F 0
  · simp [prefixQuantile, Nat.ne_of_gt hm, hx]
  obtain ⟨k,hk,h1,h2⟩ := quantile_bracket_exists_checked F m hm (lt_of_not_ge hx) hhi
  rw [prefixQuantile_eq_active_checked _ F m k u hk hmon h1 h2,
    prefixQuantile_eq_active_checked B F m k u hk hmon h1 h2]
  unfold inverseChord
  simp only [sub_sub_sub_cancel_right]
  ring

/-- Historical prices can have different inventory cutoffs, hence
different visible prefix lengths. A common true percentile still gives
one common base-demand value, shifted by b times the price. -/
theorem true_common_percentile_shift_checked (B F : ℕ → ℝ) (m M : ℕ)
    (u b p : ℝ) (hm : 0 < m) (hmM : m ≤ M)
    (hmon : ∀ a k, a ≤ k → k < M → F a ≤ F k)
    (hhi : u ≤ F (m-1)) :
    prefixQuantile (fun j => B j - b*p) F m u =
      prefixQuantile B F M u - b*p := by
  rw [prefixQuantile_sub_shift_checked B F m u (b*p) hm
    (fun a k h hk => hmon a k h (hk.trans_le hmM)) hhi,
    prefixQuantile_stable_checked B F m M u hm hmM hmon hhi]

end OfflineCensoredPricing.Identifiability
namespace OfflineCensoredPricing.Identifiability

noncomputable def clippedSpan (a b x : ℝ) : ℝ := max a (min b x) - a

theorem clippedSpan_mono_checked (a b : ℝ) : Monotone (clippedSpan a b) := by
  intro x y h
  exact sub_le_sub_right (max_le_max le_rfl (min_le_min le_rfl h)) _

theorem clippedSpan_telescope_term_checked (a b x : ℝ) (hab : a ≤ b) :
    clippedSpan a b x = (max x a - max x b) + (b - a) := by
  unfold clippedSpan
  rcases le_or_gt x a with h|h
  · rw [min_eq_right (h.trans hab), max_eq_left h, max_eq_right h, max_eq_right (h.trans hab)]
    ring
  · rcases le_or_gt x b with h'|h'
    · rw [min_eq_right h', max_eq_right h.le, max_eq_left h.le, max_eq_right h']
      ring
    · rw [min_eq_left h'.le, max_eq_right hab, max_eq_left h.le, max_eq_left h'.le]
      ring

theorem sum_clippedSpan_checked (a : ℕ → ℝ) (n : ℕ) (x : ℝ)
    (hstep : ∀ i < n, a i ≤ a (i+1)) (hlo : a 0 ≤ x) (hhi : x ≤ a n) :
    ∑ i ∈ Finset.range n, clippedSpan (a i) (a (i+1)) x = x - a 0 := by
  calc
    (∑ i ∈ Finset.range n, clippedSpan (a i) (a (i+1)) x) =
        ∑ i ∈ Finset.range n, ((max x (a i) - max x (a (i+1))) + (a (i+1) - a i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact clippedSpan_telescope_term_checked _ _ _ (hstep i (Finset.mem_range.mp hi))
    _ = x - a 0 := by
      rw [Finset.sum_add_distrib, Finset.sum_range_sub' (fun i => max x (a i)),
        Finset.sum_range_sub a, max_eq_left hlo, max_eq_right hhi]
      ring

/-- If every chord has slope at least g, the joined interpolant increases
by at least g times displacement even across any number of atom knots. -/
theorem finite_chord_slope_floor_checked (a s : ℕ → ℝ) (n : ℕ) (g x y : ℝ)
    (hstep : ∀ i < n, a i ≤ a (i+1)) (hsl : ∀ i < n, g ≤ s i)
    (hx : a 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ a n) :
    g * (y - x) ≤
      (∑ i ∈ Finset.range n, s i * clippedSpan (a i) (a (i+1)) y) -
      ∑ i ∈ Finset.range n, s i * clippedSpan (a i) (a (i+1)) x := by
  have Hx := sum_clippedSpan_checked a n x hstep hx (hxy.trans hy)
  have Hy := sum_clippedSpan_checked a n y hstep (hx.trans hxy) hy
  have Hd :
      (∑ i ∈ Finset.range n, (clippedSpan (a i) (a (i+1)) y -
          clippedSpan (a i) (a (i+1)) x)) = y - x := by
    rw [Finset.sum_sub_distrib, Hx, Hy]
    ring
  rw [← Hd, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i hi
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_right (hsl i (Finset.mem_range.mp hi))
    (sub_nonneg.mpr (clippedSpan_mono_checked (a i) (a (i+1)) hxy))

end OfflineCensoredPricing.Identifiability
namespace OfflineCensoredPricing.Identifiability
open scoped BigOperators

noncomputable def finiteChord (a v : ℕ → ℝ) (n : ℕ) (x : ℝ) :=
  v 0 + ∑ i ∈ Finset.range n,
    ((v (i+1) - v i) / (a (i+1) - a i)) * clippedSpan (a i) (a (i+1)) x

/-- A joined polygon equals its familiar chord formula inside each
segment. The result holds at both endpoints, which may be cutoff atoms. -/
theorem finiteChord_eq_local_checked (a v : ℕ → ℝ) (n k : ℕ) (x : ℝ)
    (ha : StrictMono a) (hk : k < n)
    (hx : a k ≤ x) (hx' : x ≤ a (k+1)) :
    finiteChord a v n x =
      v k + ((v (k+1) - v k) / (a (k+1) - a k)) * (x - a k) := by
  let T : ℕ → ℝ := fun i =>
    ((v (i+1) - v i) / (a (i+1) - a i)) * clippedSpan (a i) (a (i+1)) x
  have ht : ∀ i < k, T i = v (i+1) - v i := by
    intro i hi
    have hix : a (i+1) ≤ x := (ha.monotone (by omega : i+1 ≤ k)).trans hx
    have hne : a (i+1) - a i ≠ 0 := sub_ne_zero.mpr (ha (by omega : i < i+1)).ne'
    dsimp [T,clippedSpan]
    rw [min_eq_left hix, max_eq_right (ha.monotone (by omega : i ≤ i+1))]
    exact div_mul_cancel₀ _ hne
  have hu : ∀ i, k+1 ≤ i → T i = 0 := by
    intro i hi
    have hxi : x ≤ a i := hx'.trans (ha.monotone hi)
    have hxi' : x ≤ a (i+1) := hxi.trans (ha.monotone (by omega : i ≤ i+1))
    dsimp [T,clippedSpan]
    rw [min_eq_right hxi', max_eq_left hxi, sub_self, mul_zero]
  have hr : (∑ i ∈ Finset.range n, T i) = ∑ i ∈ Finset.range (k+1), T i := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i _ hi
    apply hu
    exact Nat.le_of_not_gt (fun h => hi (Finset.mem_range.mpr h))
  have hs : (∑ i ∈ Finset.range k, T i) = v k - v 0 := by
    rw [← Finset.sum_range_sub v k]
    apply Finset.sum_congr rfl
    intro i hi
    exact ht i (Finset.mem_range.mp hi)
  have hc : T k = ((v (k+1) - v k) / (a (k+1) - a k)) * (x - a k) := by
    dsimp [T,clippedSpan]
    rw [min_eq_right hx', max_eq_right hx]
  change v 0 + ∑ i ∈ Finset.range n, T i = _
  rw [hr, Finset.sum_range_succ, hs, hc]
  ring

end OfflineCensoredPricing.Identifiability
namespace OfflineCensoredPricing.Identifiability

/-- Linear interpolation between corresponding CDF knots preserves an endpoint
error bound. Common support then gives this bound across the entire interpolant. -/
theorem cdf_segment_perturbation_checked (a b a' b' θ ε : ℝ)
    (ht : 0 ≤ θ) (ht' : θ ≤ 1) (ha : |a - a'| ≤ ε) (hb : |b - b'| ≤ ε) :
    |((1 - θ) * a + θ * b) - ((1 - θ) * a' + θ * b')| ≤ ε := by
  have he : ((1 - θ) * a + θ * b) - ((1 - θ) * a' + θ * b') =
      (1 - θ) * (a - a') + θ * (b - b') := by ring
  rw [he]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht'), abs_of_nonneg ht]
  calc
    (1 - θ) * |a - a'| + θ * |b - b'| ≤ (1 - θ) * ε + θ * ε :=
      add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht'))
        (mul_le_mul_of_nonneg_left hb ht)
    _ = ε := by ring

/-- A slope floor for the true interpolant converts CDF error to price-response error. -/
theorem inverse_slope_perturbation_checked (F : ℝ → ℝ) (x y g ε : ℝ)
    (hg : 0 < g) (hs : g * |x - y| ≤ |F x - F y|) (hε : |F x - F y| ≤ ε) :
    |x - y| ≤ ε / g := by
  apply (le_div_iff₀ hg).2
  rw [mul_comm]
  exact hs.trans hε

end OfflineCensoredPricing.Identifiability
namespace OfflineCensoredPricing.Identifiability

/-- Two polygons need only share the local pair of knots, not all of
their supports or the same number of segments. -/
theorem finiteChord_common_segment_stable_checked (a ah v vh : ℕ → ℝ)
    (n nh k kh : ℕ) (x ε : ℝ)
    (ha : StrictMono a) (hah : StrictMono ah) (hk : k < n) (hkh : kh < nh)
    (hleft : ah kh = a k) (hright : ah (kh+1) = a (k+1))
    (hx : a k ≤ x) (hx' : x ≤ a (k+1))
    (hlo : |v k - vh kh| ≤ ε) (hhi : |v (k+1) - vh (kh+1)| ≤ ε) :
    |finiteChord a v n x - finiteChord ah vh nh x| ≤ ε := by
  rw [finiteChord_eq_local_checked a v n k x ha hk hx hx',
    finiteChord_eq_local_checked ah vh nh kh x hah hkh (hleft.symm ▸ hx) (hright.symm ▸ hx'),
    hleft, hright]
  let θ := (x-a k) / (a (k+1)-a k)
  have hpos : 0 < a (k+1)-a k := sub_pos.mpr (ha (by omega : k < k+1))
  have hθ : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hx) hpos.le
  have hθ' : θ ≤ 1 := (div_le_iff₀ hpos).2 (by linarith)
  have eq1 : v k + (v (k+1) - v k) / (a (k+1) - a k) * (x - a k) =
      (1-θ) * v k + θ * v (k+1) := by
    dsimp [θ]
    ring
  have eq2 : vh kh + (vh (kh+1) - vh kh) / (a (k+1) - a k) * (x - a k) =
      (1-θ) * vh kh + θ * vh (kh+1) := by
    dsimp [θ]
    ring
  rw [eq1, eq2]
  exact cdf_segment_perturbation_checked (v k) (v (k+1)) (vh kh) (vh (kh+1)) θ ε hθ hθ' hlo hhi

theorem finiteChord_inverse_segment_checked (a v : ℕ → ℝ) (n k : ℕ) (t : ℝ)
    (ha : StrictMono a) (hk : k < n)
    (hv : v k < v (k+1)) (hlo : v k ≤ t) (hhi : t ≤ v (k+1)) :
    let x := a k + (t-v k)*(a (k+1)-a k)/(v (k+1)-v k)
    a k ≤ x ∧ x ≤ a (k+1) ∧ finiteChord a v n x = t := by
  let L := a (k+1) - a k
  let D := v (k+1) - v k
  have hL : 0 < L := sub_pos.mpr (ha (by omega : k < k+1))
  have hD : 0 < D := sub_pos.mpr hv
  let x := a k + (t-v k)*L/D
  have hx : a k ≤ x := le_add_of_nonneg_right (div_nonneg (mul_nonneg (sub_nonneg.mpr hlo) hL.le) hD.le)
  have hxx : (t-v k)*L/D ≤ L := (div_le_iff₀ hD).2 (by
    have hh : t-v k ≤ D := sub_le_sub_right hhi _
    simpa [mul_comm] using mul_le_mul_of_nonneg_right hh hL.le)
  have hx' : x ≤ a (k+1) := by dsimp [x,L] at hxx ⊢; linarith
  refine ⟨hx,hx',?_⟩
  rw [finiteChord_eq_local_checked a v n k x ha hk hx hx']
  dsimp [x,L,D]
  field_simp [show a (k+1)-a k ≠ 0 from hL.ne', show v (k+1)-v k ≠ 0 from hD.ne']
  ring

end OfflineCensoredPricing.Identifiability
namespace OfflineCensoredPricing.Identifiability

/-- A common probability level can move as samples change. A known slope floor
then controls the effect on the inverse even when the level itself is perturbed. -/
theorem inverse_level_and_knot_error_checked (F : ℝ → ℝ)
    (x xhat u uhat g δ η : ℝ) (hg : 0 < g)
    (hs : g * |xhat - x| ≤ |F xhat - F x|)
    (hx : F x = u) (hh : |F xhat - uhat| ≤ δ)
    (hu : |uhat - u| ≤ η) : |xhat - x| ≤ (δ + η) / g := by
  apply (le_div_iff₀ hg).2
  rw [mul_comm]
  apply hs.trans
  rw [hx, show F xhat - u = (F xhat - uhat) + (uhat - u) by ring]
  exact (abs_add_le ..).trans (add_le_add hh hu)

/-- Projection to a feasible parameter interval does not inflate error. -/
theorem clipped_slope_stable_checked (lo hi z zhat : ℝ) (hl : lo ≤ z) (hh : z ≤ hi) :
    |max lo (min hi zhat) - z| ≤ |zhat - z| := by
  have h₁ := abs_max_sub_max_le_max lo (min hi zhat) lo (min hi z)
  have h₂ := abs_min_sub_min_le_max hi zhat hi z
  have hc : |max lo (min hi zhat) - z| ≤ |min hi zhat - z| := by
    simpa only [min_eq_right hh, max_eq_right hl, sub_self, abs_zero,
      max_eq_right (abs_nonneg (min hi zhat - z))] using h₁
  have hm : |min hi zhat - z| ≤ |zhat - z| := by
    simpa only [min_eq_right hh, sub_self, abs_zero,
      max_eq_right (abs_nonneg (zhat - z))] using h₂
  exact hc.trans hm

/-- For two historical prices, response errors at either price control the
error in the slope fitted to the two responses. -/
theorem two_price_clipped_slope_error_checked
    (lo hi b p0 p1 q0 q1 q0hat q1hat ε0 ε1 : ℝ)
    (hprice : p0 < p1) (hl : lo ≤ b) (hh : b ≤ hi)
    (hmodel : q0 - q1 = b * (p1 - p0))
    (h0 : |q0hat - q0| ≤ ε0) (h1 : |q1hat - q1| ≤ ε1) :
    |max lo (min hi ((q0hat - q1hat) / (p1 - p0))) - b| ≤ (ε0 + ε1) / (p1 - p0) := by
  have hpos : 0 < p1 - p0 := sub_pos.mpr hprice
  apply (clipped_slope_stable_checked lo hi b _ hl hh).trans
  have hb : (q0 - q1) / (p1 - p0) = b := (div_eq_iff (ne_of_gt hpos)).2 hmodel
  rw [← hb, ← sub_div, abs_div, abs_of_pos hpos]
  apply div_le_div_of_nonneg_right _ hpos.le
  rw [show (q0hat - q1hat) - (q0 - q1) = (q0hat - q0) + -(q1hat - q1) by ring]
  exact (abs_add_le ..).trans (by rw [abs_neg]; exact add_le_add h0 h1)

end OfflineCensoredPricing.Identifiability
namespace OfflineCensoredPricing.Identifiability

/-- Two quantile responses supported on the same uncensored knot range
differ by at most combined cutoff and knot errors divided by the true slope
floor. No empirical slope floor or minimum mass uniform across laws is used. -/
theorem discrete_quantile_transfer_checked (a v vh : ℕ → ℝ)
    (n k : ℕ) (g x xh u uh δ η : ℝ)
    (ha : StrictMono a) (hk : k < n)
    (hg : 0 < g)
    (hsl : ∀ i < n, g ≤ (v (i+1)-v i)/(a (i+1)-a i))
    (hxl : a 0 ≤ x) (hxr : x ≤ a n)
    (hkl : a k ≤ xh) (hkr : xh ≤ a (k+1))
    (hlo : |v k - vh k| ≤ δ) (hhi : |v (k+1) - vh (k+1)| ≤ δ)
    (hx : finiteChord a v n x = u) (hxh : finiteChord a vh n xh = uh)
    (hu : |uh - u| ≤ η) : |xh-x| ≤ (δ+η)/g := by
  let F : ℝ → ℝ := finiteChord a v n
  let s : ℕ → ℝ := fun i => (v (i+1)-v i)/(a (i+1)-a i)
  have hlo' := (ha.monotone (Nat.zero_le k)).trans hkl
  have hhi' := hkr.trans (ha.monotone (by omega : k+1 ≤ n))
  have hstrength (z w : ℝ) (hz : a 0 ≤ z) (hzw : z ≤ w) (hw : w ≤ a n) :
      g * (w-z) ≤ F w - F z := by
    have h := finite_chord_slope_floor_checked a s n g z w
      (fun i _ => ha.monotone (by omega : i ≤ i+1)) hsl hz hzw hw
    dsimp [F,finiteChord,s] at h ⊢
    linarith
  have hinv : g * |xh-x| ≤ |F xh-F x| := by
    rcases le_total x xh with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact (hstrength x xh hxl h hhi').trans (le_abs_self _)
    · rw [abs_sub_comm xh x, abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm (F xh) (F x)]
      exact (hstrength xh x hlo' h hxr).trans (le_abs_self _)
  have herr : |F xh - uh| ≤ δ := by
    rw [← hxh]
    exact finiteChord_common_segment_stable_checked a a v vh n n k k xh δ
      ha ha hk hk rfl rfl hkl hkr hlo hhi
  exact inverse_level_and_knot_error_checked F x xh u uh g δ η hg hinv hx herr hu

end OfflineCensoredPricing.Identifiability
namespace OfflineCensoredPricing.Identifiability

/-- The clamped inverse lies in the knot interval and evaluates to the
clamped probability level on the polygon. Independent of empirical law. -/
theorem prefixQuantile_polygon_checked (B F : ℕ → ℝ) (m : ℕ) (u : ℝ)
    (hm : 1 < m) (hB : StrictMono B)
    (hF : ∀ a b, a < b → b < m → F a < F b)
    (hu : u ≤ F (m-1)) :
    let q := prefixQuantile B F m u
    B 0 ≤ q ∧ q ≤ B (m-1) ∧ finiteChord B F (m-1) q = max (F 0) u := by
  let q := prefixQuantile B F m u
  have hmo : ∀ a b, a ≤ b → b < m → F a ≤ F b := by
    intro a b hab hb
    rcases lt_or_eq_of_le hab with hh|rfl
    · exact (hF a b hh hb).le
    · exact le_rfl
  by_cases hx : u ≤ F 0
  · have hq : q = B 0 := by simp [q,prefixQuantile, Nat.ne_of_gt (by omega : 0 < m), hx]
    change B 0 ≤ q ∧ q ≤ B (m-1) ∧ finiteChord B F (m-1) q = max (F 0) u
    rw [hq, max_eq_left hx]
    refine ⟨le_rfl, hB.monotone (Nat.zero_le _), ?_⟩
    rw [finiteChord_eq_local_checked B F (m-1) 0 (B 0) hB (by omega) le_rfl (hB.monotone (by omega))]
    simp
  have h0 := lt_of_not_ge hx
  obtain ⟨k,hk,h1,h2⟩ := quantile_bracket_exists_checked F m (by omega) h0 hu
  have hq : q = inverseChord B F k u := prefixQuantile_eq_active_checked B F m k u hk hmo h1 h2
  have hb : (k : ℕ) < m - 1 := by omega
  have hi := finiteChord_inverse_segment_checked B F (m-1) k u hB hb (hF k (k+1) (by omega) hk) h1.le h2
  dsimp only at hi
  have he : inverseChord B F k u = B k + (u - F k) * (B (k+1) - B k) / (F (k+1) - F k) := by
    unfold inverseChord
    ring
  change B 0 ≤ q ∧ q ≤ B (m-1) ∧ finiteChord B F (m-1) q = max (F 0) u
  rw [hq, he, max_eq_right h0.le]
  exact ⟨(hB.monotone (Nat.zero_le _)).trans hi.1,
    hi.2.1.trans (hB.monotone (by omega : k+1 ≤ m-1)), hi.2.2⟩

/-- Quantitative comparison of two clamped inverses on an exact common
finite prefix; unlike the paper's refuted bound, this is deterministic
conditional on matched support and individual CDF/level error bounds. -/
theorem prefixQuantile_stability_on_matched_atoms_checked (B F Fh : ℕ → ℝ)
    (m : ℕ) (u uh g δ : ℝ)
    (hm : 0 < m) (hB : StrictMono B) (hg : 0 < g) (hδ : 0 ≤ δ)
    (hF : ∀ a b, a < b → b < m → F a < F b)
    (hFh : ∀ a b, a < b → b < m → Fh a < Fh b)
    (hsl : ∀ i < m-1, g ≤ (F (i+1)-F i)/(B (i+1)-B i))
    (hval : ∀ i < m, |Fh i - F i| ≤ δ)
    (hu : u ≤ F (m-1)) (huh : uh ≤ Fh (m-1))
    (hlevel : |uh-u| ≤ δ) :
    |prefixQuantile B Fh m uh - prefixQuantile B F m u| ≤ (δ+δ)/g := by
  by_cases hm1 : m = 1
  · subst m
    simp [prefixQuantile, show u ≤ F 0 from hu, show uh ≤ Fh 0 from huh, div_nonneg (by positivity : 0 ≤ δ+δ) hg.le]
  have hbig : 1 < m := by omega
  let q := prefixQuantile B F m u
  let qh := prefixQuantile B Fh m uh
  obtain ⟨hql,hqr,hqv⟩ := prefixQuantile_polygon_checked B F m u hbig hB hF hu
  obtain ⟨hqhl,hqhr,hqhv⟩ := prefixQuantile_polygon_checked B Fh m uh hbig hB hFh huh
  obtain ⟨k,hk,hkl,hkr⟩ : ∃ k, k < m-1 ∧ B k ≤ qh ∧ qh ≤ B (k+1) := by
    by_cases h : qh = B 0
    · exact ⟨0, by omega, h.ge, h ▸ hB.monotone (by omega : 0 ≤ 0+1)⟩
    · have hlt : B 0 < qh := lt_of_le_of_ne hqhl (Ne.symm h)
      obtain ⟨j,hj,hjl,hjr⟩ := quantile_bracket_exists_checked B m hm hlt hqhr
      exact ⟨j, by omega, hjl.le, hjr⟩
  have hf (i : ℕ) (hi : i < m) : |F i - Fh i| ≤ δ := by rw [abs_sub_comm]; exact hval i hi
  have ht : |max (Fh 0) uh - max (F 0) u| ≤ δ :=
    (abs_max_sub_max_le_max ..).trans (max_le (hval 0 hm) hlevel)
  exact discrete_quantile_transfer_checked B F Fh (m-1) k g q qh
    (max (F 0) u) (max (Fh 0) uh) δ δ hB hk hg hsl hql hqr hkl hkr
    (hf k (by omega)) (hf (k+1) (by omega)) hqv hqhv ht

end OfflineCensoredPricing.Identifiability
namespace OfflineCensoredPricing.Identifiability
open scoped BigOperators

theorem prefixQuantile_congr_checked (a a' F F' : ℕ → ℝ) (m : ℕ) (u : ℝ)
    (ha : ∀ j < m, a j = a' j) (hF : ∀ j < m, F j = F' j) :
    prefixQuantile a F m u = prefixQuantile a' F' m u := by
  by_cases hm : m = 0
  · simp [prefixQuantile, hm]
  have hpos : 0 < m := Nat.pos_of_ne_zero hm
  have hlast : m-1 < m := by omega
  have hsum : (∑ j ∈ Finset.range (m-1),
      if F j < u ∧ u ≤ F (j+1) then inverseChord a F j u else 0) =
      ∑ j ∈ Finset.range (m-1),
      if F' j < u ∧ u ≤ F' (j+1) then inverseChord a' F' j u else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    have hh := Finset.mem_range.mp hj
    simp only [inverseChord, ha j (by omega : j < m), ha (j+1) (by omega : j+1 < m),
      hF j (by omega : j < m), hF (j+1) (by omega : j+1 < m)]
  simp only [prefixQuantile, hF 0 hpos, hF (m-1) hlast, ha 0 hpos, ha (m-1) hlast, hsum]

end OfflineCensoredPricing.Identifiability
namespace OfflineCensoredPricing.Identifiability
open scoped BigOperators

noncomputable def centeredPrice {K : ℕ} (P : Public K) (i : Fin K) : ℝ :=
  P.p i - (1 / (K : ℝ)) * ∑ j, P.p j

theorem sum_centeredPrice_checked {K : ℕ} [NeZero K] (P : Public K) :
    ∑ i, centeredPrice P i = 0 := by
  have hn : (K : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne K
  simp only [centeredPrice, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_fin]
  field_simp
  ring

theorem exact_bDagger_weighted_checked {K : ℕ} [NeZero K] (P : Public K)
    {Nv : Fin K → ℕ} (S : Sample K Nv) :
    bDagger P S =
      -(∑ i, centeredPrice P i * dHat P S i) / ∑ i, (centeredPrice P i)^2 := by
  let a := (1 / (K : ℝ)) * ∑ i, dHat P S i
  have hnum : (∑ i, centeredPrice P i * (dHat P S i - a)) =
      ∑ i, centeredPrice P i * dHat P S i := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_centeredPrice_checked, zero_mul, sub_zero]
  change -(∑ i, centeredPrice P i * (dHat P S i - a)) / _ = _
  rw [hnum]
  rfl

theorem centeredPrice_den_positive_checked {K : ℕ} (P : Public K)
    (hK : 2 ≤ K) (hp : Function.Injective P.p) :
    0 < ∑ i, (centeredPrice P i)^2 := by
  let i : Fin K := ⟨0, by omega⟩
  let j : Fin K := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro he
    have := congrArg Fin.val he
    simp [i, j] at this
  have hne : centeredPrice P i ≠ centeredPrice P j := by
    intro he
    apply hij
    apply hp
    dsimp [centeredPrice] at he
    linarith
  obtain ⟨k, hk⟩ : ∃ k, centeredPrice P k ≠ 0 := by
    by_cases h : centeredPrice P i = 0
    · exact ⟨j, fun he => hne (h.trans he.symm)⟩
    · exact ⟨i, h⟩
  have hpos : 0 < (centeredPrice P k)^2 := sq_pos_of_ne_zero hk
  exact hpos.trans_le (Finset.single_le_sum (fun i _ => sq_nonneg (centeredPrice P i)) (Finset.mem_univ k))

/-- The actual D2ACD estimator is stable given accurate regression responses.
No concentration result or previously refuted rate is assumed. -/
theorem weighted_response_error_checked {ι : Type*}
    (s : Finset ι) (w d dhat : ι → ℝ) (ε : ℝ)
    (h : ∀ i ∈ s, |dhat i - d i| ≤ ε) :
    |(∑ i ∈ s, w i * dhat i) - (∑ i ∈ s, w i * d i)| ≤ ∑ i ∈ s, |w i| * ε := by
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)

theorem exact_bHat_response_transfer_checked {K : ℕ} [NeZero K] (P : Public K)
    {Nv : Fin K → ℕ} (S : Sample K Nv) (a b ε : ℝ)
    (hlo : P.blo ≤ b) (hhi : b ≤ P.bhi)
    (hden : 0 < ∑ i, (centeredPrice P i)^2)
    (hresp : ∀ i, |dHat P S i - (a - b * P.p i)| ≤ ε) :
    |bHat P S - b| ≤ (∑ i, |centeredPrice P i| * ε) / ∑ i, (centeredPrice P i)^2 := by
  let w := centeredPrice P
  let pbar := (1 / (K : ℝ)) * ∑ i, P.p i
  let den := ∑ i, (w i)^2
  have hw : ∑ i, w i = 0 := sum_centeredPrice_checked P
  have hf : (∑ i, w i * (a - b * P.p i)) = -(b * den) := by
    have hp : ∀ i, P.p i = w i + pbar := fun i => by dsimp [w, centeredPrice, pbar]; ring
    calc
      (∑ i, w i * (a - b * P.p i)) =
          ∑ i, (w i * (a - b * pbar) - b * (w i)^2) := by
        apply Finset.sum_congr rfl
        intro i _
        nth_rw 1 [hp i]
        ring
      _ = -(b * den) := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hw, zero_mul, zero_sub]
  have herr := weighted_response_error_checked Finset.univ w (fun i => a - b * P.p i)
    (dHat P S) ε (fun i _ => hresp i)
  rw [hf] at herr
  unfold bHat
  apply (clipped_slope_stable_checked P.blo P.bhi b _ hlo hhi).trans
  rw [exact_bDagger_weighted_checked]
  change |-(∑ i, w i * dHat P S i) / den - b| ≤ _
  have he : -(∑ i, w i * dHat P S i) / den - b =
      -((∑ i, w i * dHat P S i) - -(b * den)) / den := by
    field_simp [show den ≠ 0 from ne_of_gt hden]
    ring
  rw [he, abs_div, abs_neg, abs_of_pos (show 0 < den from hden)]
  exact div_le_div_of_nonneg_right herr hden.le

end OfflineCensoredPricing.Identifiability
namespace OfflineCensoredPricing.Identifiability
open scoped BigOperators

/-- An end-to-end deterministic error bound for the actual clipped slope
estimator, on the event that the observed uncensored knots match the
true ordered support prefixes. The probability of that event is separate. -/
theorem bHat_matched_discrete_prefix_error_checked {K : ℕ} [NeZero K]
    (P : Public K) {Nv : Fin K → ℕ} (S : Sample K Nv)
    (B F : ℕ → ℝ) (M : ℕ) (u b g δ : ℝ)
    (hB : StrictMono B)
    (hF : ∀ a j, a < j → j < M → F a < F j)
    (hlo : P.blo ≤ b) (hhi : b ≤ P.bhi)
    (hK : 2 ≤ K) (hp : Function.Injective P.p)
    (hg : 0 < g) (hδ : 0 ≤ δ)
    (hlevel : |gammaHatMin P S - u| ≤ δ)
    (hsl : ∀ j < M-1, g ≤ (F (j+1)-F j)/(B (j+1)-B j))
    (hmatch : ∀ i : Fin K,
      let L := visibleSalesPrefix P S i
      let Fh := fun j => ecdfS S i (L.getD j 0)
      0 < L.length ∧ L.length ≤ M ∧
        (∀ j < L.length, L.getD j 0 = B j - b * P.p i) ∧
        (∀ a j, a < j → j < L.length → Fh a < Fh j) ∧
        (∀ j < L.length, |Fh j - F j| ≤ δ) ∧
        u ≤ F (L.length-1) ∧ gammaHatMin P S ≤ Fh (L.length-1)) :
    |bHat P S - b| ≤
      (∑ i, |centeredPrice P i| * ((δ+δ)/g)) / ∑ i, (centeredPrice P i)^2 := by
  apply exact_bHat_response_transfer_checked P S (prefixQuantile B F M u) b _ hlo hhi
    (centeredPrice_den_positive_checked P hK hp)
  intro i
  let L := visibleSalesPrefix P S i
  let Fh : ℕ → ℝ := fun j => ecdfS S i (L.getD j 0)
  let A : ℕ → ℝ := fun j => B j - b * P.p i
  obtain ⟨hl, hm, ha, he, hv, hu, huh⟩ := hmatch i
  have ha' : ∀ j < L.length, L.getD j 0 = A j := ha
  have hAst : StrictMono A := by intro x y hxy; exact sub_lt_sub_right (hB hxy) _
  have hs : ∀ j < L.length-1, g ≤ (F (j+1)-F j)/(A (j+1)-A j) := by
    intro j hj
    have eq : A (j+1) - A j = B (j+1) - B j := by dsimp [A]; ring
    rw [eq]
    exact hsl j (lt_of_lt_of_le hj (Nat.sub_le_sub_right hm 1))
  have htr := prefixQuantile_stability_on_matched_atoms_checked A F Fh L.length u
    (gammaHatMin P S) g δ hl hAst hg hδ
    (fun a j h hj => hF a j h (hj.trans_le hm)) he hs hv hu huh hlevel
  have hx : dHat P S i = prefixQuantile A Fh L.length (gammaHatMin P S) := by
    rw [dHat_actual_uncensored_inverse_checked P S i hl]
    exact prefixQuantile_congr_checked _ _ _ _ _ _ ha' (fun _ _ => rfl)
  have hmon : ∀ a j, a ≤ j → j < M → F a ≤ F j := by
    intro a j h hj
    rcases lt_or_eq_of_le h with hh|rfl
    · exact (hF a j hh hj).le
    · exact le_rfl
  have hy : prefixQuantile A F L.length u = prefixQuantile B F M u - b * P.p i :=
    true_common_percentile_shift_checked B F L.length M u b (P.p i) hl hm hmon hu
  rw [hx, ← hy]
  exact htr

end OfflineCensoredPricing.Identifiability
namespace OfflineCensoredPricing.Identifiability

/-- A nonempty ordered finite support can be extended without changing any
of its atoms, so the global ordering premise of the polygon lemma is harmless. -/
theorem finite_strictMono_extension_checked {M : ℕ} (f : Fin M → ℝ)
    (hM : 0 < M) (hf : StrictMono f) :
    ∃ B : ℕ → ℝ, StrictMono B ∧ ∀ j : Fin M, B j = f j := by
  let last : Fin M := ⟨M-1, by omega⟩
  let B (n : ℕ) : ℝ := if h : n < M then f ⟨n,h⟩ else f last + (n : ℝ) - (last.val : ℝ)
  refine ⟨B, ?_, ?_⟩
  · intro a b hab
    change a < b at hab
    change B a < B b
    by_cases ha : a < M
    · by_cases hb : b < M
      · simpa only [B, dif_pos ha, dif_pos hb] using
          (hf (show (⟨a,ha⟩ : Fin M) < ⟨b,hb⟩ from hab))
      · simp only [B, dif_pos ha, dif_neg hb]
        have hl : f ⟨a,ha⟩ ≤ f last := hf.monotone (show a ≤ last.val by dsimp [last]; omega)
        have hbl : last.val < b := by dsimp [last]; omega
        have hr : (last.val : ℝ) < (b : ℝ) := by exact_mod_cast hbl
        linarith
    · have hb : ¬ b < M := by omega
      simp only [B, dif_neg ha, dif_neg hb]
      have hr : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
      linarith
  · intro j
    simp [B, j.isLt]

end OfflineCensoredPricing.Identifiability
namespace OfflineCensoredPricing.Identifiability
open Set

/-- On exact recovery, observation j in the sorted uncensored sales list
matches true atom j, translated by that historical price. -/
theorem actual_sorted_visible_nth_checked {K M : ℕ} (I : Instance K)
    (β : Fin M → ℝ) (hβ : StrictMono β) {Nv : Fin K → ℕ}
    (ω : Sample K Nv) (i : Fin K)
    (hrec : {t : ℝ | t ∈ breakpts (sales I ω) i ∧ t < I.yh i} =
      (fun z : ℝ => z - I.b * I.p i) '' (↑(visibleBaseAtoms I β i) : Set ℝ)) :
    let L := visibleSalesPrefix I.toPublic (sales I ω) i
    ∃ hlen : L.length ≤ M, ∀ j (hj : j < L.length),
      L.getD j 0 = β ⟨j, hj.trans_le hlen⟩ - I.b * I.p i := by
  classical
  intro L
  let l := List.ofFn (fun k : Fin M => β k - I.b * I.p i)
  have hs : l.SortedLT := (List.pairwise_ofFn.mpr
    (fun _ _ h => sub_lt_sub_right (hβ h) _)).sortedLT
  have heq : L = l.takeWhile (fun t => decide (t < I.yh i)) := by
    change (breakpts (sales I ω) i).takeWhile _ = _
    rw [actual_sorted_visible_prefix_checked I β ω i hrec]
    rw [← filter_threshold_eq_prefix_checked l _ (hs.pairwise.imp fun h => h.le)]
    apply (Finset.sortedLT_sort _).eq_of_mem_iff ((hs.pairwise.filter _).sortedLT)
    intro x
    simp only [Finset.mem_sort, Finset.mem_image, List.mem_filter, decide_eq_true_eq,
      l, List.mem_ofFn]
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨hcut, k, hk⟩ := (mem_visibleBaseAtoms_checked I β i z).mp hz
      exact ⟨⟨k,by rw [hk]⟩,by linarith⟩
    · rintro ⟨⟨k,rfl⟩,hx⟩
      exact ⟨β k,(mem_visibleBaseAtoms_checked I β i (β k)).mpr
        ⟨by linarith, ⟨k,rfl⟩⟩,rfl⟩
  have hpre : L <+: l := by rw [heq]; exact List.takeWhile_prefix _
  refine ⟨by simpa [l] using hpre.length_le, ?_⟩
  intro j hj
  rw [List.getD_eq_getElem _ _ hj, hpre.getElem hj]
  simp [l]

end OfflineCensoredPricing.Identifiability
namespace OfflineCensoredPricing.Identifiability

/-- A fixed strictly ordered finite support has a positive minimum
interpolation slope. Unlike a uniform bound, this constant may depend
on the entire fixed law. For singleton supports there are no slopes. -/
theorem finite_positive_slope_floor_checked (B F : ℕ → ℝ) (M : ℕ)
    (hB : StrictMono B) (hF : ∀ a j, a < j → j < M → F a < F j) :
    ∃ g : ℝ, 0 < g ∧ ∀ j < M-1, g ≤ (F (j+1)-F j)/(B (j+1)-B j) := by
  classical
  by_cases hm : 1 < M
  · let slope : ℕ → ℝ := fun j => (F (j+1)-F j)/(B (j+1)-B j)
    let T := (Finset.range (M-1)).image slope
    have hn : T.Nonempty := ⟨slope 0, Finset.mem_image.mpr
      ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩
    refine ⟨T.min' hn, ?_, ?_⟩
    · obtain ⟨j,hj,hv⟩ := Finset.mem_image.mp (Finset.min'_mem T hn)
      have hj' := Finset.mem_range.mp hj
      rw [← hv]
      exact div_pos (sub_pos.mpr (hF j (j+1) (by omega) (by omega)))
        (sub_pos.mpr (hB (by omega : j < j+1)))
    · intro j hj
      apply Finset.min'_le
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
  · exact ⟨1, zero_lt_one, fun j hj => by omega⟩

end OfflineCensoredPricing.Identifiability
namespace OfflineCensoredPricing.Identifiability
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

theorem visible_true_atoms_nonempty_checked {K M : ℕ} (I : Instance K)
    [IsProbabilityMeasure I.μξ] (β : Fin M → ℝ) (hβ : StrictMono β)
    (hlt : ∀ k, β k < lam I)
    (hmass : I.μξ (Iio (lam I)) = ∑ k, I.μξ {β k})
    (i : Fin K) (hγ : 0 < gammaI I i) :
    (visibleBaseAtoms I β i).Nonempty := by
  by_contra hn
  have hcap : I.yh i + I.b * I.p i ≤ lam I := by
    unfold lam
    exact le_ciSup (finite_range (fun j : Fin K => I.yh j + I.b * I.p j)).bddAbove i
  have hsub : Iio (I.yh i + I.b * I.p i) ⊆ Iio (lam I) \ range β := by
    intro x hx
    refine ⟨hx.trans_le hcap, ?_⟩
    intro hr
    exact hn ⟨x, (mem_visibleBaseAtoms_checked I β i x).mpr ⟨hx,hr⟩⟩
  have hzero := measure_mono_null hsub (discrete_support_leftover_zero_checked I β hβ hlt hmass)
  simp [gammaI, measureReal_def, hzero] at hγ

/-- At each historical price the last true uncensored atom has CDF
value equal to the true uncensored probability, including its whole atom. -/
theorem cdf_last_visible_atom_eq_gamma_checked {K M : ℕ} (I : Instance K)
    [IsProbabilityMeasure I.μξ] (β : Fin M → ℝ) (hβ : StrictMono β)
    (hlt : ∀ k, β k < lam I)
    (hmass : I.μξ (Iio (lam I)) = ∑ k, I.μξ {β k})
    (i : Fin K) (z : ℝ) (hz : z ∈ visibleBaseAtoms I β i)
    (hmax : ∀ t ∈ visibleBaseAtoms I β i, t ≤ z) :
    cdf I.μξ z = gammaI I i := by
  have hcap : I.yh i + I.b * I.p i ≤ lam I := by
    unfold lam
    exact le_ciSup (finite_range (fun j : Fin K => I.yh j + I.b * I.p j)).bddAbove i
  have hz' := ((mem_visibleBaseAtoms_checked I β i z).mp hz).1
  let L : Set ℝ := Iio (I.yh i + I.b * I.p i)
  let C : Set ℝ := Iic z
  have hCL : C ⊆ L := fun t ht => ht.trans_lt hz'
  have hsub : L \ C ⊆ Iio (lam I) \ range β := by
    intro t ht
    refine ⟨ht.1.trans_le hcap, ?_⟩
    intro hm
    exact ht.2 (hmax t ((mem_visibleBaseAtoms_checked I β i t).mpr ⟨ht.1,hm⟩))
  have hz0 := measure_mono_null hsub (discrete_support_leftover_zero_checked I β hβ hlt hmass)
  have he := measure_sdiff_add_inter (μ := I.μξ) L (show MeasurableSet C from measurableSet_Iic)
  rw [hz0, zero_add, inter_eq_right.mpr hCL] at he
  rw [cdf_eq_real, gammaI, measureReal_def, measureReal_def]
  exact congrArg ENNReal.toReal he

end OfflineCensoredPricing.Identifiability
namespace OfflineCensoredPricing.Identifiability
open MeasureTheory ProbabilityTheory Set

/-- A positive atom lies wholly to the right of every lower threshold,
so the true CDF strictly increases at that atom. -/
theorem cdf_strict_at_positive_atom_checked (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {x y : ℝ} (hxy : x < y) (hy : 0 < μ {y}) :
    cdf μ x < cdf μ y := by
  let A : Set ℝ := Iic y
  let C : Set ℝ := Iic x
  have hCA : C ⊆ A := Iic_subset_Iic.mpr hxy.le
  have hp : μ.real ({y} : Set ℝ) ≤ μ.real (A \ C) := by
    refine measureReal_mono ?_
    intro z hz
    simp only [mem_singleton_iff] at hz
    subst z
    change y ≤ y ∧ ¬ y ≤ x
    exact ⟨le_rfl, not_le.mpr hxy⟩
  have hp0 : 0 < μ.real ({y} : Set ℝ) :=
    ENNReal.toReal_pos hy.ne' (measure_ne_top μ _)
  have he := measureReal_sdiff_add_inter (μ := μ) (s := A) (t := C)
    (show MeasurableSet C from measurableSet_Iic)
  rw [inter_eq_right.mpr hCA] at he
  rw [cdf_eq_real, cdf_eq_real]
  change μ.real C < μ.real A
  linarith

end OfflineCensoredPricing.Identifiability
namespace OfflineCensoredPricing.Identifiability

/-- The CDF at the final visible sales knot is exactly the observed
uncensored fraction; no probability mass at the censoring threshold
is counted. -/
theorem ecdf_last_visible_knot_eq_gammaHat_checked {K : ℕ} (P : Public K)
    {Nv : Fin K → ℕ} (S : Sample K Nv) (i : Fin K)
    (hpos : 0 < (visibleSalesPrefix P S i).length) :
    let l := visibleSalesPrefix P S i
    ecdfS S i (l.getD (l.length-1) 0) = gammaHat P S i := by
  classical
  let l := visibleSalesPrefix P S i
  let B := breakpts S i
  have hp : l <+: B := List.takeWhile_prefix _
  have hK : l.length - 1 < l.length := by change 0 < l.length at hpos; omega
  let t := l.getD (l.length-1) 0
  have ht_mem : t ∈ l := by
    dsimp [t]
    rw [List.getD_eq_getElem l 0 hK]
    exact List.getElem_mem hK
  have htt : t < P.yh i := (mem_visibleSalesPrefix_checked P S i t).mp ht_mem |>.2
  have hl : l.Pairwise (· ≤ ·) :=
    List.Pairwise.sublist hp.sublist (Finset.pairwise_sort _ _)
  have hmax : ∀ j, S i j < P.yh i → S i j ≤ t := by
    intro j hj
    have hm : S i j ∈ B := (Finset.mem_sort (· ≤ ·)).mpr
      (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have hmem : S i j ∈ l := (mem_visibleSalesPrefix_checked P S i _).mpr ⟨hm,hj⟩
    obtain ⟨k,hk,hv⟩ := List.mem_iff_getElem.mp hmem
    rw [← hv, show t = l[l.length-1]'hK from List.getD_eq_getElem l 0 hK]
    exact hl.rel_get_of_le (show (⟨k,hk⟩ : Fin l.length) ≤ ⟨l.length-1,hK⟩ from by
      change k ≤ l.length-1
      omega)
  change ecdfS S i t = gammaHat P S i
  unfold gammaHat ecdfS
  have hf : (Finset.univ.filter (fun j => S i j < P.yh i)) =
      (Finset.univ.filter (fun j => S i j ≤ t)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hmax j, fun h => h.trans_lt htt⟩
  rw [hf]

end OfflineCensoredPricing.Identifiability
namespace OfflineCensoredPricing.Identifiability
open MeasureTheory ProbabilityTheory Set

theorem mem_actual_visible_translated_iff_checked {K M : ℕ} (I : Instance K)
    (β : Fin M → ℝ) {Nv : Fin K → ℕ} (ω : Sample K Nv) (i : Fin K)
    (hrec : {t : ℝ | t ∈ breakpts (sales I ω) i ∧ t < I.yh i} =
      (fun z : ℝ => z - I.b * I.p i) '' (↑(visibleBaseAtoms I β i) : Set ℝ))
    (t : ℝ) :
    t ∈ visibleSalesPrefix I.toPublic (sales I ω) i ↔
      ∃ z ∈ visibleBaseAtoms I β i, z - I.b * I.p i = t := by
  rw [mem_visibleSalesPrefix_checked]
  exact Set.ext_iff.mp hrec t

/-- On exact recovery, the final observed knot corresponds to the
maximal visible true atom, so its true CDF is the row's cutoff mass. -/
theorem cdf_at_recovered_last_knot_checked {K M : ℕ} (I : Instance K)
    [IsProbabilityMeasure I.μξ] (β : Fin M → ℝ) (hβ : StrictMono β)
    (hlt : ∀ k, β k < lam I)
    (hmass : I.μξ (Iio (lam I)) = ∑ k, I.μξ {β k})
    {Nv : Fin K → ℕ} (ω : Sample K Nv) (i : Fin K) (hγ : 0 < gammaI I i)
    (hrec : {t : ℝ | t ∈ breakpts (sales I ω) i ∧ t < I.yh i} =
      (fun z : ℝ => z - I.b * I.p i) '' (↑(visibleBaseAtoms I β i) : Set ℝ)) :
    let l := visibleSalesPrefix I.toPublic (sales I ω) i
    0 < l.length ∧ cdf I.μξ (l.getD (l.length-1) 0 + I.b * I.p i) = gammaI I i := by
  let l := visibleSalesPrefix I.toPublic (sales I ω) i
  obtain ⟨w, hw⟩ := visible_true_atoms_nonempty_checked I β hβ hlt hmass i hγ
  have hw' : w - I.b * I.p i ∈ l :=
    (mem_actual_visible_translated_iff_checked I β ω i hrec _).mpr ⟨w,hw,rfl⟩
  have hp : 0 < l.length := List.length_pos_iff.mpr (List.ne_nil_of_mem hw')
  have hk : l.length - 1 < l.length := by omega
  let t := l.getD (l.length-1) 0
  have ht : t ∈ l := by
    rw [show t = l[l.length-1]'hk from List.getD_eq_getElem l 0 hk]
    exact List.getElem_mem hk
  obtain ⟨z,hz,hzt⟩ := (mem_actual_visible_translated_iff_checked I β ω i hrec t).mp ht
  have e : t + I.b * I.p i = z := by linarith
  refine ⟨hp, ?_⟩
  change cdf I.μξ (t + I.b * I.p i) = gammaI I i
  rw [e]
  apply cdf_last_visible_atom_eq_gamma_checked I β hβ hlt hmass i z hz
  intro u hu
  have hu' : u - I.b * I.p i ∈ l :=
    (mem_actual_visible_translated_iff_checked I β ω i hrec _).mpr ⟨u,hu,rfl⟩
  obtain ⟨k,hk',he⟩ := List.mem_iff_getElem.mp hu'
  have hpre : l <+: breakpts (sales I ω) i := List.takeWhile_prefix _
  have hs : l.Pairwise (· ≤ ·) :=
    List.Pairwise.sublist hpre.sublist (Finset.pairwise_sort _ _)
  have hh : u - I.b * I.p i ≤ t := by
    rw [← he, show t = l[l.length-1]'hk from List.getD_eq_getElem l 0 hk]
    exact hs.rel_get_of_le (show (⟨k,hk'⟩ : Fin l.length) ≤ ⟨l.length-1,hk⟩ from by
      change k ≤ l.length-1
      omega)
  linarith

end OfflineCensoredPricing.Identifiability
namespace OfflineCensoredPricing.Identifiability
open Set
theorem finite_common_cutoff_error_checked {ι : Type*} [Finite ι] [Nonempty ι]
    (f fhat : ι → ℝ) (ε : ℝ) (h : ∀ i, |fhat i - f i| ≤ ε) :
    |(⨅ i, fhat i) - (⨅ i, f i)| ≤ ε := by
  apply abs_le.mpr
  constructor
  · have hh : (⨅ i, f i) - ε ≤ ⨅ i, fhat i := by
      apply le_ciInf
      intro i
      have ha := ciInf_le (finite_range f).bddBelow i
      have hx := (abs_le.mp (h i)).1
      linarith
    linarith
  · have hh : (⨅ i, fhat i) - ε ≤ ⨅ i, f i := by
      apply le_ciInf
      intro i
      have ha := ciInf_le (finite_range fhat).bddBelow i
      have hx := (abs_le.mp (h i)).2
      linarith
    linarith


end OfflineCensoredPricing.Identifiability
namespace OfflineCensoredPricing.Identifiability
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

/-- On the fixed-law good-data event the actual slope estimate has a
linear error bound. This uses exact visible-support recovery, not the
refuted uniform finite-sample rates. -/
theorem bHat_fixed_discrete_good_data_checked {K M : ℕ} [NeZero K] (I : Instance K)
    [IsProbabilityMeasure I.μξ] (β : Fin M → ℝ)
    (hM : 0 < M) (hβ : StrictMono β) (hlt : ∀ k, β k < lam I)
    (hmass : I.μξ (Iio (lam I)) = ∑ k, I.μξ {β k}) (hpos : ∀ k, 0 < I.μξ {β k})
    (hγ : ∀ i, 0 < gammaI I i) (hlo : I.blo ≤ I.b) (hhi : I.b ≤ I.bhi)
    (hK : 2 ≤ K) (hp : Function.Injective I.p) :
    ∃ g : ℝ, 0 < g ∧ ∀ {Nv : Fin K → ℕ} (ω : Sample K Nv) (δ : ℝ),
      0 ≤ δ → discreteGoodData I β ω δ →
      |bHat I.toPublic (sales I ω) - I.b| ≤
        (∑ i, |centeredPrice I.toPublic i| * ((δ+δ)/g)) /
          ∑ i, (centeredPrice I.toPublic i)^2 := by
  obtain ⟨B,hB,hβB⟩ := finite_strictMono_extension_checked β hM hβ
  let F : ℕ → ℝ := fun j => cdf I.μξ (B j)
  have hF : ∀ a j, a < j → j < M → F a < F j := by
    intro a j haj hj
    have he : B j = β ⟨j,hj⟩ := hβB ⟨j,hj⟩
    exact cdf_strict_at_positive_atom_checked I.μξ (hB haj)
      (by rw [he]; exact hpos ⟨j,hj⟩)
  obtain ⟨g,hg,hsl⟩ := finite_positive_slope_floor_checked B F M hB hF
  refine ⟨g,hg,?_⟩
  intro Nv ω δ hδ hgood
  let P := I.toPublic
  let S := sales I ω
  let u := ⨅ i, gammaI I i
  have hlevel : |gammaHatMin P S - u| ≤ δ :=
    finite_common_cutoff_error_checked (gammaI I) (gammaHat P S) δ (fun i => (hgood i).2.1)
  apply bHat_matched_discrete_prefix_error_checked P S B F M u I.b g δ
    hB hF hlo hhi hK hp hg hδ hlevel hsl
  intro i
  let L := visibleSalesPrefix P S i
  let Fh : ℕ → ℝ := fun j => ecdfS S i (L.getD j 0)
  obtain ⟨hr,hcut,hvals⟩ := hgood i
  obtain ⟨hLM,hget⟩ := actual_sorted_visible_nth_checked I β hβ ω i hr
  obtain ⟨hn,htrue⟩ := cdf_at_recovered_last_knot_checked I β hβ hlt hmass ω i (hγ i) hr
  have hA (j : ℕ) (hj : j < L.length) : L.getD j 0 = B j - I.b * P.p i := by
    rw [hget j hj, show B j = β ⟨j, hj.trans_le hLM⟩ from hβB ⟨j,hj.trans_le hLM⟩]
  have hpre : L <+: breakpts S i := List.takeWhile_prefix _
  have hC (a j : ℕ) (haj : a < j) (hj : j < L.length) : Fh a < Fh j := by
    have ha := haj.trans hj
    have eq (k : ℕ) (hk : k < L.length) : L.getD k 0 = (breakpts S i).getD k 0 := by
      rw [List.getD_eq_getElem L 0 hk, List.getD_eq_getElem (breakpts S i) 0 (hk.trans_le hpre.length_le)]
      exact hpre.getElem hk
    simpa only [Fh,eq a ha,eq j hj] using
      (empirical_knots_strict_checked S i a j haj (hj.trans_le hpre.length_le))
  have hErro (j : ℕ) (hj : j < L.length) : |Fh j - F j| ≤ δ := by
    have hm : L.getD j 0 ∈ L := by
      rw [List.getD_eq_getElem L 0 hj]
      exact List.getElem_mem hj
    obtain ⟨z,hz,hz'⟩ := (mem_actual_visible_translated_iff_checked I β ω i hr _).mp hm
    have he : z = B j := by
      rw [hA j hj] at hz'
      linarith
    have hv := hvals z hz
    rw [hz',he] at hv
    exact hv
  have hj : L.length-1 < L.length := by change 0 < L.length at hn; omega
  have hU : u ≤ F (L.length-1) := by
    have htrue' : F (L.length-1) = gammaI I i := by
      change cdf I.μξ (L.getD (L.length-1) 0 + I.b * I.p i) = gammaI I i at htrue
      rw [hA _ hj, show B (L.length-1) - I.b * P.p i + I.b * I.p i = B (L.length-1) by
        change B (L.length-1) - I.b * I.p i + I.b * I.p i = B (L.length-1)
        ring] at htrue
      exact htrue
    rw [htrue']
    exact ciInf_le (finite_range (gammaI I)).bddBelow i
  have hUh : gammaHatMin P S ≤ Fh (L.length-1) := by
    have hlast : Fh (L.length-1) = gammaHat P S i :=
      ecdf_last_visible_knot_eq_gammaHat_checked P S i hn
    rw [hlast]
    exact ciInf_le (finite_range (gammaHat P S)).bddBelow i
  exact ⟨hn,hLM,hA,hC,hErro,hU,hUh⟩

end OfflineCensoredPricing.Identifiability
namespace OfflineCensoredPricing.Identifiability
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

/-- Fixed-law consistency of the actual price slope in the discrete
branch, for arbitrary diverging historical sample sizes. -/
theorem bHat_fixed_discrete_consistency_checked {K M : ℕ} [NeZero K] (I : Instance K)
    [IsProbabilityMeasure I.μξ] (H : UnitHoeffding I.μξ) (β : Fin M → ℝ)
    (hM : 0 < M) (hβ : StrictMono β) (hlt : ∀ k, β k < lam I)
    (hmass : I.μξ (Iio (lam I)) = ∑ k, I.μξ {β k}) (hpos : ∀ k, 0 < I.μξ {β k})
    (hγ : ∀ i, 0 < gammaI I i) (hlo : I.blo ≤ I.b) (hhi : I.b ≤ I.bhi)
    (hK : 2 ≤ K) (hp : Function.Injective I.p)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ N : ℕ, ∀ Nv : Fin K → ℕ, (∀ i, N ≤ Nv i) →
      (dataLaw I Nv).real {ω : Sample K Nv | ε < |bHat I.toPublic (sales I ω) - I.b|} < η := by
  obtain ⟨g,hg,hbound⟩ :=
    bHat_fixed_discrete_good_data_checked I β hM hβ hlt hmass hpos hγ hlo hhi hK hp
  let w := centeredPrice I.toPublic
  let D : ℝ := ∑ i, (w i)^2
  have hD : 0 < D := centeredPrice_den_positive_checked I.toPublic hK hp
  let C : ℝ := (∑ i, |w i| * (2/g)) / D
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let δ := ε / (C+1)
  have hdel : 0 < δ := div_pos hε (by linarith)
  have hCd : C * δ ≤ ε := by
    dsimp [δ]
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by linarith : 0 < C+1)).mpr (by nlinarith only [hε])
  have heq : (∑ i, |w i| * ((δ+δ)/g)) / D = C * δ := by
    have hscale : (δ+δ)/g = (2/g)*δ := by ring
    have hs : (∑ i, |w i| * ((δ+δ)/g)) = (∑ i, |w i| * (2/g)) * δ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [hscale, mul_assoc]
    rw [hs]
    dsimp [C]
    ring
  obtain ⟨N,hN⟩ := discrete_good_data_high_probability_checked I H β hβ hlt hpos hmass hdel hη
  refine ⟨N, fun Nv hNv => ?_⟩
  let _ : IsProbabilityMeasure (dataLaw I Nv) := by unfold dataLaw; infer_instance
  apply (measureReal_mono (s₂ := {ω : Sample K Nv | ¬ discreteGoodData I β ω δ}) ?_).trans_lt
    (hN Nv hNv)
  intro ω hω hgood
  have hh := hbound ω δ hdel.le hgood
  change |bHat I.toPublic (sales I ω) - I.b| ≤ (∑ i, |w i| * ((δ+δ)/g)) / D at hh
  rw [heq] at hh
  exact (not_lt_of_ge (hh.trans hCd)) hω

end OfflineCensoredPricing.Identifiability

namespace OfflineCensoredPricing.Identifiability

/-- Uniform errors in scores can displace an estimated best row by at
most twice the score error, measured in true score rather than index. -/
theorem estimated_argmax_true_score_gap_checked {ι : Type*}
    (f fhat : ι → ℝ) (i a : ι) (δ : ℝ)
    (hi : ∀ j, fhat j ≤ fhat i)
    (hδ : ∀ j, |fhat j - f j| ≤ δ) :
    f a - f i ≤ δ + δ := by
  have ha := (abs_le.mp (hδ a)).1
  have hb := (abs_le.mp (hδ i)).2
  have h := hi a
  linarith

/-- With a positive gap to the inferior rows, every estimated best
row is a truly best row for errors under half the gap. Ties among true
maximizers are allowed, and no tie-breaking stability is assumed. -/
theorem estimated_argmax_preserves_true_cutoff_checked {ι : Type*}
    (f fhat : ι → ℝ) (i a : ι) (δ g : ℝ)
    (ha : ∀ j, f j ≤ f a) (hi : ∀ j, fhat j ≤ fhat i)
    (hδ : ∀ j, |fhat j - f j| ≤ δ)
    (hgap : ∀ j, f j < f a → g ≤ f a - f j)
    (hsmall : δ+δ < g) :
    f i = f a := by
  apply le_antisymm (ha i)
  by_contra hn
  have hl := lt_of_not_ge hn
  have hg := hgap i hl
  have hx := estimated_argmax_true_score_gap_checked f fhat i a δ hi hδ
  linarith

/-- The selected score itself is a stable approximation to the true
maximum even when the identity of the maximizing row changes. -/
theorem estimated_max_value_error_checked {ι : Type*}
    (f fhat : ι → ℝ) (i a : ι) (δ : ℝ)
    (ha : ∀ j, f j ≤ f a) (hi : ∀ j, fhat j ≤ fhat i)
    (hδ : ∀ j, |fhat j - f j| ≤ δ) :
    |fhat i - f a| ≤ δ := by
  apply abs_le.mpr
  have hb := (abs_le.mp (hδ a)).1
  have he := (abs_le.mp (hδ i)).2
  constructor
  · have h := hi a
    linarith
  · have h := ha i
    linarith

/-- Finite score sets have a positive gap to inferior rows even
when several rows have the same maximum score. -/
theorem finite_argmax_score_gap_checked {ι : Type*} [Fintype ι]
    (f : ι → ℝ) (a : ι) :
    ∃ g : ℝ, 0 < g ∧ ∀ j, f j < f a → g ≤ f a - f j := by
  classical
  let T := (Finset.univ.filter (fun j => f j < f a)).image (fun j => f a - f j)
  have hmem (j : ι) (hj : f j < f a) : f a - f j ∈ T :=
    Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,rfl⟩
  by_cases hn : T.Nonempty
  · refine ⟨T.min' hn, ?_, ?_⟩
    · obtain ⟨j,hj,hv⟩ := Finset.mem_image.mp (Finset.min'_mem T hn)
      rw [← hv]
      exact sub_pos.mpr (Finset.mem_filter.mp hj).2
    · intro j hj
      exact Finset.min'_le T _ (hmem j hj)
  · refine ⟨1, zero_lt_one, ?_⟩
    intro j hj
    exact (hn ⟨_,hmem j hj⟩).elim

end OfflineCensoredPricing.Identifiability
namespace OfflineCensoredPricing.Identifiability
open Set

/-- At sufficiently small slope error, the row selected by the actual
algorithm is a true maximizer of the historical censoring threshold.
Several rows may share the true largest threshold. -/
theorem actual_best_history_row_stable_checked {K : ℕ} [NeZero K]
    (I : Instance K) {Nv : Fin K → ℕ} :
    ∃ g : ℝ, 0 < g ∧ ∀ (S : Sample K Nv) (B : ℝ),
      (∀ j, |I.p j| ≤ B) → (B * |bHat I.toPublic S-I.b| +
        B * |bHat I.toPublic S-I.b| < g) →
      I.yh (iStar I.toPublic S) + I.b * I.p (iStar I.toPublic S) = lam I ∧
        |lamHat I.toPublic S - lam I| ≤ B * |bHat I.toPublic S-I.b| := by
  classical
  let f := fun j : Fin K => I.yh j + I.b * I.p j
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have ha' (j : Fin K) : f j ≤ f a := ha j (Finset.mem_univ _)
  have hlam : lam I = f a := by
    change (⨆ i,f i) = f a
    exact le_antisymm (ciSup_le ha') (le_ciSup (finite_range f).bddAbove a)
  obtain ⟨g,hg,hgap⟩ := finite_argmax_score_gap_checked f a
  refine ⟨g,hg,?_⟩
  intro S B hB hsmall
  let i := iStar I.toPublic S
  let fh := fun j : Fin K => I.yh j + bHat I.toPublic S * I.p j
  have hi : ∀ j, fh j ≤ fh i := by
    have hm : i ∈ iStarSet I.toPublic S :=
      Finset.min'_mem _ (iStarSet_nonempty I.toPublic S)
    have hm' : ∀ j, I.toPublic.yh j + bHat I.toPublic S * I.toPublic.p j ≤
        I.toPublic.yh i + bHat I.toPublic S * I.toPublic.p i := by
      simpa [iStarSet] using hm
    exact hm'
  have hδ (j : Fin K) : |fh j-f j| ≤ B * |bHat I.toPublic S-I.b| := by
    have e : fh j-f j = (bHat I.toPublic S-I.b)*I.p j := by dsimp [fh,f]; ring
    rw [e, abs_mul, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB j) (abs_nonneg _)
  rw [hlam]
  exact ⟨estimated_argmax_preserves_true_cutoff_checked f fh i a _ g ha' hi hδ hgap hsmall,
    estimated_max_value_error_checked f fh i a _ ha' hi hδ⟩

end OfflineCensoredPricing.Identifiability

namespace OfflineCensoredPricing.Identifiability
open scoped BigOperators

/-- At the censoring switch, the clipped empirical revenue and both
extrapolation branches match exactly on any bounded sales row. -/
theorem revenue_branches_join_checked {n : ℕ} (hN : 0 < n)
    (X : Fin n → ℝ) (l y b q γ : ℝ)
    (hX : ∀ j, X j ≤ l) (hq : b*q = l-y) :
    let a := (∑ j, X j) / (n:ℝ)
    q * ((∑ j, min (X j-b*q) y)/(n:ℝ)) = q * (-b*q+a) ∧
      q * (-γ*b*q+a+(1-γ)*(y-l)) = q * (-b*q+a) := by
  intro a
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have he (j : Fin n) : min (X j - b*q) y = X j - b*q := by
    apply min_eq_left
    rw [hq]
    linarith [hX j]
  refine ⟨?_,?_⟩
  · simp_rw [he]
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    dsimp [a]
    field_simp [hn] <;> ring
  · congr 1
    nlinarith only [hq, congrArg (fun t : ℝ => γ*t) hq]

end OfflineCensoredPricing.Identifiability
namespace OfflineCensoredPricing.Identifiability
open scoped BigOperators

/-- D2ACD's two estimated envelope functions really do stitch through
their common clipped empirical revenue at the estimated switch. -/
theorem actual_revenue_branches_join_checked {K : ℕ} [NeZero K]
    (P : Public K) {Nv : Fin K → ℕ} (S : Sample K Nv)
    (hN : ∀ i, 0 < Nv i) (hS : ∀ i j, S i j ≤ P.yh i)
    (hlo : 0 < P.blo) :
    let q := pTildeHat P S
    RHat P S q = R1Hat P S q ∧ RHat P S q = R2Hat P S q := by
  intro q
  let i := iStar P S
  let b := bHat P S
  let l := lamHat P S
  have hb : 0 < b := hlo.trans_le (le_max_left _ _)
  let X : Fin (Nv i) → ℝ := fun j => S i j + b * P.p i
  have hX (j : Fin (Nv i)) : X j ≤ l := add_le_add (hS i j) le_rfl
  have hq : b*q = l-P.y := by
    change b * ((l-P.y)/b) = l-P.y
    field_simp [hb.ne']
  have hh := revenue_branches_join_checked (hN i) X l P.y b q (gammaHatMax P S) hX hq
  have h2 : RHat P S q = R2Hat P S q := hh.1
  have h12 : R1Hat P S q = R2Hat P S q := hh.2
  exact ⟨h2.trans h12.symm, h2⟩

end OfflineCensoredPricing.Identifiability
namespace OfflineCensoredPricing.Identifiability
open MeasureTheory Set Filter
open scoped BigOperators Topology

noncomputable def empiricalMean {n : ℕ} (f : ℝ → ℝ) (w : Fin n → ℝ) : ℝ :=
  (∑ j, f (w j)) / (n:ℝ)

theorem empiricalMean_measurable_checked {n : ℕ} {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun w : Fin n → ℝ => empiricalMean f w) := by
  unfold empiricalMean
  exact (Finset.measurable_sum _ fun j _ => hf.comp (measurable_pi_apply j)).div_const _

/-- Bounded measurable mean concentration simultaneously across every row
of the joint law, so that later row selection may itself use the data. -/
theorem normalized_means_consistent_checked {K : ℕ} (I : Instance K)
    [IsProbabilityMeasure I.μξ] (H : UnitHoeffding I.μξ)
    (f : ℝ → ℝ) (hf : Measurable f) (hb : ∀ᵐ x ∂I.μξ, 0 ≤ f x ∧ f x ≤ 1)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ Nv : Fin K → ℕ, (∀ i, N ≤ Nv i) →
      (dataLaw I Nv).real {ω : Sample K Nv | ∃ i,
        δ < |empiricalMean f (ω i) - ∫ x, f x ∂I.μξ|} < η := by
  have hrow (Nv : Fin K → ℕ) (i : Fin K) :
      (dataLaw I Nv).real {ω : Sample K Nv |
         δ < |empiricalMean f (ω i) - ∫ x, f x ∂I.μξ|} ≤
       2 * Real.exp (-(2 * (Nv i) * δ^2)) := by
    let μ : (i : Fin K) → Measure (Fin (Nv i) → ℝ) :=
      fun i => Measure.pi (fun _ : Fin (Nv i) => I.μξ)
    let E : Set (Fin (Nv i) → ℝ) := {u | δ < |empiricalMean f u - ∫ x, f x ∂I.μξ|}
    have hAbs : Measurable (fun u : Fin (Nv i) → ℝ =>
        |empiricalMean f u - ∫ x, f x ∂I.μξ|) :=
      continuous_abs.measurable.comp ((empiricalMean_measurable_checked hf).sub_const _)
    have hE : MeasurableSet E := measurableSet_lt measurable_const hAbs
    have hp : MeasurePreserving (Function.eval i) (Measure.pi μ) (μ i) :=
      measurePreserving_eval μ i
    have he : (dataLaw I Nv).real {ω : Sample K Nv |
        δ < |empiricalMean f (ω i) - ∫ x, f x ∂I.μξ|} = (μ i).real E := by
      simp only [measureReal_def]
      exact congrArg ENNReal.toReal (hp.measure_preimage hE.nullMeasurableSet)
    rw [he, measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (H f hf hb (Nv i) δ hδ)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  let c : ℝ := Real.exp (-(2 * δ^2))
  let C : ℝ := (K : ℝ) * 2
  have hc : 0 ≤ c := Real.exp_nonneg _
  have hclt : c < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have he (n : ℕ) : Real.exp (-(2 * n * δ^2)) = c^n := by
    dsimp [c]
    rw [← Real.exp_nat_mul]
    congr 1 <;> ring
  have hs : Tendsto (fun n : ℕ => C * c^n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one hc hclt)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hs).2 η hη)
  refine ⟨N, fun Nv hNv => ?_⟩
  let E (i : Fin K) : Set (Sample K Nv) := {ω |
    δ < |empiricalMean f (ω i) - ∫ x, f x ∂I.μξ|}
  have hE : {ω : Sample K Nv | ∃ i,
        δ < |empiricalMean f (ω i) - ∫ x, f x ∂I.μξ|} =
      ⋃ i ∈ (Finset.univ : Finset (Fin K)), E i := by
    ext x
    simp [E]
  let _ : IsProbabilityMeasure (dataLaw I Nv) := by unfold dataLaw; infer_instance
  rw [hE]
  apply (measureReal_biUnion_finset_le Finset.univ _).trans_lt
  apply LT.lt.trans_le' (hN N le_rfl)
  have hC : C * c^N = ∑ _ : Fin K, 2 * c^N := by simp [C, mul_assoc]
  rw [hC]
  apply Finset.sum_le_sum
  intro i _
  exact (hrow Nv i).trans (by
    rw [he]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hc hclt.le (hNv i)) (by norm_num))

/-- The expected capped demand, used in both exact revenue branches, can
be estimated on every row at once before choosing a row from the data. -/
theorem capped_base_mean_consistent_checked {K : ℕ} (I : Instance K)
    [IsProbabilityMeasure I.μξ] (H : UnitHoeffding I.μξ)
    (hξ : ∀ᵐ x ∂I.μξ, 0 ≤ x) (hcut : 0 ≤ lam I)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ Nv : Fin K → ℕ, (∀ i, N ≤ Nv i) →
      (dataLaw I Nv).real {ω : Sample K Nv | ∃ i,
        δ < |empiricalMean (fun x => min x (lam I)) (ω i) -
          ∫ x, min x (lam I) ∂I.μξ|} < η := by
  let B : ℝ := max 1 (lam I)
  let g : ℝ → ℝ := fun x => min x (lam I)
  let f : ℝ → ℝ := fun x => g x / B
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hg : Measurable g := measurable_id.min measurable_const
  have hf : Measurable f := hg.div_const _
  have hb : ∀ᵐ x ∂I.μξ, 0 ≤ f x ∧ f x ≤ 1 := by
    filter_upwards [hξ] with x hx
    exact ⟨div_nonneg (le_min hx hcut) hB.le,
      (div_le_iff₀ hB).2 (by rw [one_mul]; exact (min_le_right x (lam I)).trans (le_max_right 1 (lam I)))⟩
  obtain ⟨N, hN⟩ := normalized_means_consistent_checked I H f hf hb (div_pos hδ hB) hη
  refine ⟨N, fun Nv hNv => ?_⟩
  convert hN Nv hNv using 1
  congr 1
  ext ω
  simp only [mem_setOf_eq]
  apply exists_congr
  intro i
  have he : empiricalMean f (ω i) = empiricalMean g (ω i) / B := by
    unfold empiricalMean
    simp only [f, ← Finset.sum_div]
    rw [div_div, div_div, mul_comm B]
  rw [he, show (∫ x, f x ∂I.μξ) = (∫ x, g x ∂I.μξ)/B from integral_div B g,
    ← sub_div, abs_div, abs_of_pos hB]
  exact (div_lt_div_iff_of_pos_right hB).symm

/-- For an actual historical row at the true maximal inventory cutoff,
the exact algorithm's shifted sample mean differs from the true capped
sample mean only by a deterministic slope error. -/
theorem actual_shifted_mean_identity_checked {K : ℕ} [NeZero K] (I : Instance K)
    {Nv : Fin K → ℕ} (ω : Sample K Nv) (hN : ∀ i, 0 < Nv i)
    (hi : let i := iStar I.toPublic (sales I ω)
      I.yh i + I.b * I.p i = lam I) :
    let i := iStar I.toPublic (sales I ω)
    shiftedMean I.toPublic (sales I ω) =
      empiricalMean (fun x => min x (lam I)) (ω i) +
        (bHat I.toPublic (sales I ω)-I.b) * I.p i := by
  intro i
  let d := (bHat I.toPublic (sales I ω)-I.b) * I.p i
  have hsum (j : Fin (Nv i)) : sales I ω i j +
      bHat I.toPublic (sales I ω) * I.p i = min (ω i j) (lam I) + d := by
    have e : sales I ω i j + I.b * I.p i = min (ω i j) (lam I) := by
      change min (ω i j - I.b * I.p i) (I.yh i) + I.b * I.p i = _
      rw [← min_add_add_right, sub_add_cancel, hi]
    dsimp [d]
    linarith
  have hpos : (Nv i : ℝ) ≠ 0 := by exact_mod_cast (hN i).ne'
  change ((∑ j, (sales I ω i j + bHat I.toPublic (sales I ω)*I.p i)) / (Nv i : ℝ)) = _
  simp only [hsum, empiricalMean, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_div]
  congr 1
  exact mul_div_cancel_left₀ d hpos

end OfflineCensoredPricing.Identifiability
namespace OfflineCensoredPricing.Identifiability
open MeasureTheory Set Filter
open scoped BigOperators Topology

theorem actual_gamma_max_error_checked {K : ℕ} [NeZero K] (I : Instance K)
    [IsProbabilityMeasure I.μξ] {Nv : Fin K → ℕ} (S : Sample K Nv) (δ : ℝ)
    (h : ∀ i, |gammaHat I.toPublic S i - gammaI I i| ≤ δ) :
    |gammaHatMax I.toPublic S - gam I| ≤ δ := by
  let f := fun j : Fin K => I.yh j + I.b * I.p j
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have ha' (j : Fin K) : f j ≤ f a := ha j (Finset.mem_univ _)
  have hlam : lam I = f a := by
    change (⨆ i,f i) = f a
    exact le_antisymm (ciSup_le ha') (le_ciSup (finite_range f).bddAbove a)
  have he : gam I = gammaI I a := by simp [gam, gammaI, hlam, f]
  have hle (j : Fin K) : gammaI I j ≤ gam I := by
    rw [he]
    exact measureReal_mono (Iio_subset_Iio (ha' j))
  rw [abs_le]
  constructor
  · have hh := le_ciSup (finite_range (gammaHat I.toPublic S)).bddAbove a
    change gammaHat I.toPublic S a ≤ gammaHatMax I.toPublic S at hh
    have hh' := (abs_le.mp (h a)).1
    rw [← he] at hh'
    linarith
  · have hh : gammaHatMax I.toPublic S ≤ gam I + δ := by
      unfold gammaHatMax
      exact ciSup_le (fun j => by linarith [hle j, (abs_le.mp (h j)).2])
    linarith

/-- Uniform errors in the four revenue coefficients suffice for
the two actual polynomial revenue estimates. No division at the switch
appears in this estimate. -/
theorem revenue_polynomial_estimates_checked
    (g gh b bh m mh y l lh q : ℝ) :
    |q * (-gh*bh*q + mh + (1-gh)*(y-lh)) -
        q * (-g*b*q + m + (1-g)*(y-l))| ≤
      |q| * ((|gh| * |bh-b|+|gh-g| * |b|)*|q| + |mh-m| +
        (|1-gh| * |lh-l| + |gh-g| * |y-l|)) ∧
    |q * (-bh*q + mh) - q * (-b*q + m)| ≤
      |q| * (|bh-b| * |q| + |mh-m|) := by
  have hp : |gh*bh-g*b| ≤ |gh| * |bh-b|+|gh-g| * |b| := by
    have e : gh*bh-g*b = gh*(bh-b)+(gh-g)*b := by ring
    rw [e]
    exact (abs_add_le ..).trans_eq (by simp only [abs_mul])
  have ht : |(1-gh)*(y-lh)-(1-g)*(y-l)| ≤
      |1-gh| * |lh-l|+|gh-g| * |y-l| := by
    have e : (1-gh)*(y-lh)-(1-g)*(y-l) = (1-gh)*(-(lh-l)) + (-(gh-g))*(y-l) := by ring
    rw [e]
    exact (abs_add_le ..).trans_eq (by simp only [abs_mul, abs_neg])
  constructor
  · rw [← mul_sub, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have e : (-gh*bh*q+mh+(1-gh)*(y-lh))-(-g*b*q+m+(1-g)*(y-l)) =
        (-(gh*bh-g*b)*q+(mh-m))+((1-gh)*(y-lh)-(1-g)*(y-l)) := by ring
    rw [e]
    apply (abs_add_le ..).trans
    apply add_le_add _ ht
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_neg]
    exact add_le_add (mul_le_mul_of_nonneg_right hp (abs_nonneg q)) le_rfl
  · rw [← mul_sub, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have e : (-bh*q+mh)-(-b*q+m) = -(bh-b)*q + (mh-m) := by ring
    rw [e]
    exact (abs_add_le ..).trans_eq (by simp only [abs_mul, abs_neg])

/-- The expected capped demand exists under the exact model's bounded
nonnegative clipped-demand condition, even if uncapped demand has no mean. -/
theorem true_capped_demand_integrable_checked {K : ℕ} (I : Instance K)
    [IsProbabilityMeasure I.μξ] (hξ : ∀ᵐ x ∂I.μξ, 0 ≤ x) (hcut : 0 ≤ lam I) :
    Integrable (fun x => min x (lam I)) I.μξ := by
  apply Integrable.of_bound ((measurable_id.min measurable_const).aestronglyMeasurable) (lam I)
  filter_upwards [hξ] with x hx
  change ‖min x (lam I)‖ ≤ lam I
  rw [Real.norm_eq_abs, abs_of_nonneg (le_min hx hcut)]
  exact min_le_right _ _

end OfflineCensoredPricing.Identifiability

namespace OfflineCensoredPricing.Identifiability
open MeasureTheory Set Filter
open scoped BigOperators Topology

theorem standing_capped_nonnegative_checked {K : ℕ} [NeZero K] (I : Instance K)
    (h : I.Standing) : (∀ᵐ x ∂I.μξ, 0 ≤ x) ∧ 0 ≤ lam I := by
  obtain ⟨_,_,hplo,hphi,hblo,hb,_,_,_,hp,hy,hξ,_,_⟩ := h
  have hb' : 0 < I.b := hblo.trans_le hb
  have hφ : 0 < I.phi := hplo.trans hphi
  constructor
  · rw [ae_iff]
    apply measure_mono_null _ hξ
    intro x hx
    exact (lt_of_not_ge hx).trans (mul_pos hb' hφ)
  · let i : Fin K := ⟨0, Nat.pos_of_ne_zero (NeZero.ne K)⟩
    have hh : I.yh i + I.b * I.p i ≤ lam I := by
      unfold lam
      exact le_ciSup (finite_range (fun j : Fin K => I.yh j + I.b * I.p j)).bddAbove i
    exact (add_nonneg (hy i) (mul_nonneg hb'.le (hplo.le.trans (hp i).1))).trans hh

/-- Uniform error in the actual shifted mean and the fitted slope
controls the true pessimistic high-price branch. -/
theorem actual_R2_error_checked {K : ℕ} [NeZero K] (I : Instance K)
    {Nv : Fin K → ℕ} (S : Sample K Nv) (q B ε σ : ℝ)
    (hq : |q| ≤ B)
    (hm : |shiftedMean I.toPublic S - ∫ x, min x (lam I) ∂I.μξ| ≤ ε)
    (hb : |bHat I.toPublic S - I.b| ≤ σ) :
    |R2Hat I.toPublic S q - R2 I q| ≤ B * (σ*B+ε) := by
  have hn := (abs_nonneg _).trans hq
  have hσ := (abs_nonneg _).trans hb
  have hε := (abs_nonneg _).trans hm
  let m := ∫ x, min x (lam I) ∂I.μξ
  have H := (revenue_polynomial_estimates_checked 0 0 I.b (bHat I.toPublic S)
    m (shiftedMean I.toPublic S) I.y (lam I) (lamHat I.toPublic S) q).2
  exact H.trans (mul_le_mul hq (add_le_add (mul_le_mul hb hq (abs_nonneg _) hσ) hm)
    (add_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)) hn)

end OfflineCensoredPricing.Identifiability
namespace OfflineCensoredPricing.Identifiability
open MeasureTheory Set Filter
open scoped BigOperators Topology

noncomputable def clippedTrueRevenue {K : ℕ} (I : Instance K) (q : ℝ) : ℝ :=
  q * ∫ x, min (min x (lam I) - I.b*q) I.y ∂I.μξ

/-- Below the true switch, replacing unobserved high demand by the
historical cutoff changes no payoffs, for any underlying law. -/
theorem clipped_true_revenue_below_switch_checked {K : ℕ} (I : Instance K)
    (hb : 0 < I.b) (q : ℝ) (hq : q ≤ pTilde I) :
    clippedTrueRevenue I q = RF I I.μξ q := by
  have hq' := (le_div_iff₀ hb).mp hq
  have hc : I.y ≤ lam I - I.b*q := by linarith
  unfold clippedTrueRevenue RF
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ≤ lam I
  · rw [min_eq_left hx]
  · have h' := (sub_le_sub_right (le_of_not_ge hx) (I.b*q))
    rw [min_eq_right (le_of_not_ge hx), min_eq_right hc, min_eq_right (hc.trans h')]

/-- At the true switch the common clipped payoff and both polynomial
payoffs are equal. This uses only bounded clipped demand, not a law for
or a moment assumption on unobserved demand beyond the cutoff. -/
theorem clipped_true_revenue_join_checked {K : ℕ} (I : Instance K)
    [IsProbabilityMeasure I.μξ] (hb : 0 < I.b)
    (hξ : ∀ᵐ x ∂I.μξ, 0 ≤ x) (hcut : 0 ≤ lam I) :
    clippedTrueRevenue I (pTilde I) = R1 I (pTilde I) ∧
      clippedTrueRevenue I (pTilde I) = R2 I (pTilde I) := by
  let q := pTilde I
  have hq : I.b*q = lam I-I.y := by
    change I.b*((lam I-I.y)/I.b) = _
    field_simp [hb.ne']
  have hi := true_capped_demand_integrable_checked I hξ hcut
  have he : (∫ x, min (min x (lam I) - I.b*q) I.y ∂I.μξ) =
      (∫ x, min x (lam I) ∂I.μξ) - I.b*q := by
    calc
      _ = ∫ x, (min x (lam I) - I.b*q) ∂I.μξ := by
        apply integral_congr_ae
        filter_upwards with x
        apply min_eq_left
        linarith [min_le_right x (lam I)]
      _ = _ := by rw [integral_sub hi (integrable_const _)]; simp
  have h2 : clippedTrueRevenue I q = R2 I q := by
    simp only [clippedTrueRevenue, R2, he]
    ring
  have h12 : R1 I q = R2 I q := by
    unfold R1 R2
    rw [show -(gam I) * I.b * q = -(gam I) * (I.b*q) from by ring,
      show -I.b*q = -(I.b*q) from by ring, hq]
    ring
  exact ⟨h2.trans h12.symm, h2⟩

end OfflineCensoredPricing.Identifiability

namespace OfflineCensoredPricing.Identifiability
open MeasureTheory Set Filter Metric
open scoped BigOperators Topology

/-- A finite collection of high-probability guarantees at possibly
different sample thresholds holds jointly above a single threshold. -/
theorem finite_dataLaw_errors_small_checked {K : ℕ} (I : Instance K)
    [IsProbabilityMeasure I.μξ] {ι : Type*} (T : Finset ι)
    (E : (Nv : Fin K → ℕ) → ι → Set (Sample K Nv))
    (h : ∀ i ∈ T, ∀ η > 0, ∃ N : ℕ, ∀ Nv : Fin K → ℕ,
      (∀ j, N ≤ Nv j) → (dataLaw I Nv).real (E Nv i) < η)
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ Nv : Fin K → ℕ, (∀ j, N ≤ Nv j) →
      (dataLaw I Nv).real (⋃ i ∈ T, E Nv i) < η := by
  classical
  let e := η / ((T.card : ℝ) + 1)
  have he : 0 < e := div_pos hη (by positivity)
  have hN (i : ι) : ∃ n : ℕ, i ∈ T → ∀ Nv : Fin K → ℕ,
      (∀ j, n ≤ Nv j) → (dataLaw I Nv).real (E Nv i) < e := by
    by_cases hi : i ∈ T
    · obtain ⟨n, hn⟩ := h i hi e he
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun hbad => (hi hbad).elim⟩
  choose N hN using hN
  refine ⟨T.sup N, fun Nv hNv => ?_⟩
  have hh (i : ι) (hi : i ∈ T) := hN i hi Nv (fun j => (Finset.le_sup hi).trans (hNv j))
  calc
    _ ≤ ∑ i ∈ T, (dataLaw I Nv).real (E Nv i) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ T, e := Finset.sum_le_sum (fun i hi => (hh i hi).le)
    _ = (T.card : ℝ) * e := by simp
    _ < η := by
      have hB : 0 < (T.card : ℝ) + 1 := by positivity
      have heq : e * ((T.card : ℝ) + 1) = η := (div_mul_cancel₀ η hB.ne')
      nlinarith

/-- Two uniformly Lipschitz families on a compact price interval are
uniformly close with high probability if they converge at each fixed
price. The test grid is finite and chosen before observing any samples. -/
theorem compact_price_uniform_checked {K : ℕ} (I : Instance K)
    [IsProbabilityMeasure I.μξ] (U : Set ℝ) (hU : IsCompact U)
    (A : (Nv : Fin K → ℕ) → Sample K Nv → Fin K → ℝ → ℝ)
    (F : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hA : ∀ Nv ω i q r, q ∈ U → r ∈ U →
      |A Nv ω i q - A Nv ω i r| ≤ L * |q-r|)
    (hF : ∀ q r, q ∈ U → r ∈ U → |F q - F r| ≤ L * |q-r|)
    (hpoint : ∀ r ∈ U, ∀ δ > 0, ∀ η > 0, ∃ N : ℕ, ∀ Nv : Fin K → ℕ,
      (∀ i, N ≤ Nv i) → (dataLaw I Nv).real
        {ω : Sample K Nv | ∃ i, δ < |A Nv ω i r - F r|} < η)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ Nv : Fin K → ℕ, (∀ i, N ≤ Nv i) →
      (dataLaw I Nv).real {ω : Sample K Nv | ∃ i, ∃ q ∈ U,
        δ < |A Nv ω i q - F q|} < η := by
  classical
  let ρ := (δ/4)/(L+1)
  have hL' : 0 < L+1 := by linarith
  have hρ : 0 < ρ := div_pos (by linarith) hL'
  have hρmul : ρ * (L+1) = δ/4 := div_mul_cancel₀ _ hL'.ne'
  obtain ⟨s, hs, hsfin, hcover⟩ := finite_cover_balls_of_compact hU hρ
  let T := hsfin.toFinset
  let E (Nv : Fin K → ℕ) (r : ℝ) : Set (Sample K Nv) :=
    {ω | ∃ i, δ/2 < |A Nv ω i r - F r|}
  obtain ⟨N, hN⟩ := finite_dataLaw_errors_small_checked I T E (by
    intro r hr
    exact hpoint r (hs (hsfin.mem_toFinset.mp hr)) (δ/2) (by linarith)) hη
  refine ⟨N, fun Nv hNv => ?_⟩
  let _ : IsProbabilityMeasure (dataLaw I Nv) := by unfold dataLaw; infer_instance
  apply (measureReal_mono (s₂ := ⋃ i ∈ T, E Nv i) ?_ (measure_ne_top (dataLaw I Nv) _)).trans_lt (hN Nv hNv)
  rintro ω ⟨i, q, hq, hbad⟩
  obtain ⟨r, hr, hqr⟩ := Set.mem_iUnion₂.mp (hcover hq)
  have hr' : r ∈ U := hs hr
  have hdist : |q-r| < ρ := by simpa [Real.dist_eq] using (Metric.mem_ball.mp hqr)
  have hb₁ : |A Nv ω i q - A Nv ω i r| ≤ δ/4 := by
    apply (hA Nv ω i q r hq hr').trans
    have := mul_le_mul_of_nonneg_left hdist.le hL
    nlinarith
  have hb₂ : |F r-F q| ≤ δ/4 := by
    rw [abs_sub_comm]
    apply (hF q r hq hr').trans
    have := mul_le_mul_of_nonneg_left hdist.le hL
    nlinarith
  have hc : |A Nv ω i q-F q| ≤ δ/4 + |A Nv ω i r-F r| + δ/4 := by
    have e : A Nv ω i q-F q = (A Nv ω i q-A Nv ω i r) +
        (A Nv ω i r-F r)+(F r-F q) := by ring
    rw [e]
    apply (abs_add_le ..).trans
    exact add_le_add ((abs_add_le ..).trans (add_le_add hb₁ le_rfl)) hb₂
  exact Set.mem_iUnion₂.mpr ⟨r, hsfin.mem_toFinset.mpr hr, i, by linarith⟩

end OfflineCensoredPricing.Identifiability
namespace OfflineCensoredPricing.Identifiability
open MeasureTheory Set Filter
open scoped BigOperators Topology

noncomputable def clippedDemandAt {K : ℕ} (I : Instance K) (q x : ℝ) : ℝ :=
  min (min x (lam I) - I.b*q) I.y

theorem clipped_demand_measurable_checked {K : ℕ} (I : Instance K) (q : ℝ) :
    Measurable (clippedDemandAt I q) :=
  ((measurable_id.min measurable_const).sub_const _).min measurable_const

theorem clipped_demand_price_Lipschitz_checked {K : ℕ} (I : Instance K) (q r x : ℝ) :
    |clippedDemandAt I q x - clippedDemandAt I r x| ≤ |I.b| * |q-r| := by
  let z := min x (lam I)
  have he : z-I.b*q-(z-I.b*r) = -(I.b*(q-r)) := by ring
  have hh := abs_min_sub_min_le_max (z-I.b*q) I.y (z-I.b*r) I.y
  rw [he, abs_neg, abs_mul, sub_self, abs_zero,
    max_eq_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))] at hh
  exact hh

theorem standing_clipped_demand_bounds_checked {K : ℕ} [NeZero K] (I : Instance K)
    (h : I.Standing) (q : ℝ) (hq : q ≤ I.phi) :
    ∀ᵐ x ∂I.μξ, 0 ≤ clippedDemandAt I q x ∧ clippedDemandAt I q x ≤ I.y := by
  obtain ⟨_,hy,_,_,hblo,hb,_,_,_,_,_,hξ,hγ,_⟩ := h
  let i : Fin K := ⟨0, Nat.pos_of_ne_zero (NeZero.ne K)⟩
  have hi : I.yh i + I.b * I.p i ≤ lam I := by
    unfold lam
    exact le_ciSup (finite_range (fun j : Fin K => I.yh j + I.b * I.p j)).bddAbove i
  have hc : I.b * I.phi ≤ lam I := by
    by_contra! hh
    have hz : I.μξ.real (Iio (I.yh i + I.b * I.p i)) ≤ I.μξ.real (Iio (I.b*I.phi)) :=
      measureReal_mono (Iio_subset_Iio (hi.trans hh.le))
    have hh0 : I.μξ.real (Iio (I.b*I.phi)) = 0 := by rw [measureReal_def, hξ, ENNReal.toReal_zero]
    rw [hh0] at hz
    exact (not_lt_of_ge hz) (hγ i)
  have hx : ∀ᵐ x ∂I.μξ, I.b * I.phi ≤ x := by
    rw [ae_iff]
    simp only [not_le]
    exact hξ
  have hqp : I.b*q ≤ I.b*I.phi := mul_le_mul_of_nonneg_left hq (hblo.le.trans hb)
  filter_upwards [hx] with x hx
  exact ⟨le_min (sub_nonneg.mpr (le_min (hqp.trans hx) (hqp.trans hc))) hy,
    min_le_right _ _⟩

theorem empirical_mean_Lipschitz_checked {n : ℕ} (w : Fin n → ℝ)
    (f g : ℝ → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ x, |f x-g x| ≤ a) :
    |empiricalMean f w-empiricalMean g w| ≤ a := by
  by_cases hn : n = 0
  · subst n
    simpa [empiricalMean] using ha
  have hp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  unfold empiricalMean
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hp]
  apply (div_le_iff₀ hp).2
  calc
    _ ≤ ∑ j, |f (w j)-g (w j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin n, a := Finset.sum_le_sum (fun j _ => h (w j))
    _ = a * (n:ℝ) := by simp [mul_comm]

theorem clipped_demand_integral_Lipschitz_checked {K : ℕ} [NeZero K]
    (I : Instance K) [IsProbabilityMeasure I.μξ] (h : I.Standing)
    (q r : ℝ) (hq : q ≤ I.phi) (hr : r ≤ I.phi) :
    |(∫ x, clippedDemandAt I q x ∂I.μξ) -
      (∫ x, clippedDemandAt I r x ∂I.μξ)| ≤ |I.b| * |q-r| := by
  have hi (p : ℝ) (hp : p ≤ I.phi) : Integrable (clippedDemandAt I p) I.μξ := by
    apply Integrable.of_bound (clipped_demand_measurable_checked I p).aestronglyMeasurable I.y
    filter_upwards [standing_clipped_demand_bounds_checked I h p hp] with x hx
    simpa [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2
  rw [← integral_sub (hi q hq) (hi r hr)]
  have he : ∀ᵐ x ∂I.μξ, ‖clippedDemandAt I q x - clippedDemandAt I r x‖ ≤ |I.b| * |q-r| :=
    Filter.Eventually.of_forall (fun x => by
      simpa only [Real.norm_eq_abs] using clipped_demand_price_Lipschitz_checked I q r x)
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const he

end OfflineCensoredPricing.Identifiability

namespace OfflineCensoredPricing.Identifiability
open MeasureTheory Set Filter
open scoped BigOperators Topology

theorem bounded_means_consistent_checked {K : ℕ} (I : Instance K)
    [IsProbabilityMeasure I.μξ] (H : UnitHoeffding I.μξ) (g : ℝ → ℝ)
    (hg : Measurable g) (B : ℝ) (hB : 0 < B) (hb : ∀ᵐ x ∂I.μξ, 0 ≤ g x ∧ g x ≤ B)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ Nv : Fin K → ℕ, (∀ i, N ≤ Nv i) →
      (dataLaw I Nv).real {ω : Sample K Nv | ∃ i,
        δ < |empiricalMean g (ω i) - ∫ x, g x ∂I.μξ|} < η := by
  let f : ℝ → ℝ := fun x => g x / B
  have hf : Measurable f := hg.div_const _
  have hb' : ∀ᵐ x ∂I.μξ, 0 ≤ f x ∧ f x ≤ 1 := by
    filter_upwards [hb] with x hx
    exact ⟨div_nonneg hx.1 hB.le, (div_le_iff₀ hB).2 (by simpa only [one_mul] using hx.2)⟩
  obtain ⟨N, hN⟩ := normalized_means_consistent_checked I H f hf hb' (div_pos hδ hB) hη
  refine ⟨N, fun Nv hNv => ?_⟩
  convert hN Nv hNv using 1
  congr 1
  ext ω
  simp only [mem_setOf_eq]
  apply exists_congr
  intro i
  have he : empiricalMean f (ω i) = empiricalMean g (ω i) / B := by
    unfold empiricalMean
    simp only [f, ← Finset.sum_div]
    rw [div_div, div_div, mul_comm B]
  rw [he, show (∫ x, f x ∂I.μξ) = (∫ x, g x ∂I.μξ)/B from integral_div B g,
    ← sub_div, abs_div, abs_of_pos hB]
  exact (div_lt_div_iff_of_pos_right hB).symm

/-- The expected capped demand function is learned uniformly across
every feasible candidate price and all historical rows. This step applies
to either the continuous or the discrete case of the original model. -/
theorem clipped_demand_consistent_uniform_checked {K : ℕ} [NeZero K] (I : Instance K)
    [IsProbabilityMeasure I.μξ] (h : I.Standing) (H : UnitHoeffding I.μξ)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ Nv : Fin K → ℕ, (∀ i, N ≤ Nv i) →
      (dataLaw I Nv).real {ω : Sample K Nv | ∃ i, ∃ q ∈ Icc I.plo I.phi,
        δ < |empiricalMean (clippedDemandAt I q) (ω i) -
          ∫ x, clippedDemandAt I q x ∂I.μξ|} < η := by
  apply compact_price_uniform_checked I _ isCompact_Icc
    (fun Nv ω i q => empiricalMean (clippedDemandAt I q) (ω i))
    (fun q => ∫ x, clippedDemandAt I q x ∂I.μξ) |I.b| (abs_nonneg _) _ _ _ hδ hη
  · intro Nv ω i q r _ _
    exact empirical_mean_Lipschitz_checked (ω i) _ _ _ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (clipped_demand_price_Lipschitz_checked I q r)
  · intro q r hq hr
    exact clipped_demand_integral_Lipschitz_checked I h q r hq.2 hr.2
  · intro r hr d hd e he
    apply bounded_means_consistent_checked I H _ (clipped_demand_measurable_checked I r)
      (max 1 I.y) (zero_lt_one.trans_le (le_max_left _ _)) _ hd he
    filter_upwards [standing_clipped_demand_bounds_checked I h r hr.2] with x hx
    exact ⟨hx.1, hx.2.trans (le_max_right _ _)⟩

end OfflineCensoredPricing.Identifiability
namespace OfflineCensoredPricing.Identifiability
open MeasureTheory Set Filter
open scoped BigOperators Topology

/-- At the correctly chosen historical row, the exact fitted empirical
clipped payoff is controlled by estimating two separate quantities:
the slope and the true capped demand payoff. -/
theorem actual_RHat_capped_error_checked {K : ℕ} [NeZero K] (I : Instance K)
    {Nv : Fin K → ℕ} (ω : Sample K Nv) (q : ℝ)
    (hi : let i := iStar I.toPublic (sales I ω)
      I.yh i + I.b * I.p i = lam I) :
    let i := iStar I.toPublic (sales I ω)
    |RHat I.toPublic (sales I ω) q - clippedTrueRevenue I q| ≤
      |q| * (|bHat I.toPublic (sales I ω)-I.b| * |I.p i-q| +
      |empiricalMean (clippedDemandAt I q) (ω i) -
        ∫ x, clippedDemandAt I q x ∂I.μξ|) := by
  intro i
  let bh := bHat I.toPublic (sales I ω)
  let f : ℝ → ℝ := fun x => min (min x (lam I) - I.b*q + (bh-I.b)*(I.p i-q)) I.y
  let g := clippedDemandAt I q
  have he (j : Fin (Nv i)) :
      min (sales I ω i j + bh*I.p i - bh*q) I.y = f (ω i j) := by
    have e : sales I ω i j + I.b * I.p i = min (ω i j) (lam I) := by
      change min (ω i j - I.b * I.p i) (I.yh i) + I.b * I.p i = _
      rw [← min_add_add_right, sub_add_cancel, hi]
    dsimp [f]
    rw [← e]
    congr 1 <;> ring
  have hR : RHat I.toPublic (sales I ω) q = q * empiricalMean f (ω i) := by
    change q * ((∑ j, min (sales I ω i j + bh*I.p i - bh*q) I.y)/(Nv i : ℝ)) = _
    simp only [he, empiricalMean]
  have hT : clippedTrueRevenue I q = q * ∫ x, g x ∂I.μξ := rfl
  have hf (x : ℝ) : |f x-g x| ≤ |bh-I.b| * |I.p i-q| := by
    let a := min x (lam I) - I.b*q
    let d := (bh-I.b)*(I.p i-q)
    have hh := abs_min_sub_min_le_max (a+d) I.y a I.y
    have hz : a+d-a = d := by ring
    rw [hz, sub_self, abs_zero, max_eq_left (abs_nonneg d)] at hh
    simpa only [abs_mul, d, a, f, g, clippedDemandAt] using hh
  have ha := empirical_mean_Lipschitz_checked (ω i) f g _ (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hf
  rw [hR, hT, ← mul_sub, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have e : empiricalMean f (ω i) - (∫ x, g x ∂I.μξ) =
      (empiricalMean f (ω i) - empiricalMean g (ω i)) +
      (empiricalMean g (ω i) - (∫ x, g x ∂I.μξ)) := by ring
  rw [e]
  exact (abs_add_le ..).trans (add_le_add ha le_rfl)

end OfflineCensoredPricing.Identifiability
namespace OfflineCensoredPricing.Identifiability
open MeasureTheory Set Filter
open scoped BigOperators Topology

/-- It is only necessary to control the gap between the true branches
at prices where a fit could choose the wrong one. -/
theorem stable_revenue_switch_from_gap_checked (f g fh gh : ℝ → ℝ)
    (c ch x L ε : ℝ) (hL : 0 ≤ L)
    (hgap : |f x-g x| ≤ L * |x-c|)
    (hf : |fh x-f x| ≤ ε) (hg : |gh x-g x| ≤ ε) :
    |(if x < ch then fh x else gh x) - (if x < c then f x else g x)| ≤
      ε + L * |ch-c| := by
  have hn := mul_nonneg hL (abs_nonneg (ch-c))
  by_cases hx : x < c <;> by_cases hy : x < ch
  · simpa only [if_pos hx, if_pos hy] using hf.trans (le_add_of_nonneg_right hn)
  · simp only [if_pos hx, if_neg hy]
    have hb : |x-c| ≤ |ch-c| := by
      have hh := le_of_not_gt hy
      rw [abs_of_nonpos (sub_nonpos.mpr hx.le), abs_of_nonpos (sub_nonpos.mpr (hh.trans hx.le))]
      linarith
    have hc : |g x-f x| ≤ L*|ch-c| := by
      rw [abs_sub_comm]
      exact hgap.trans (mul_le_mul_of_nonneg_left hb hL)
    have e : gh x-f x = (gh x-g x)+(g x-f x) := by ring
    rw [e]
    exact (abs_add_le ..).trans (add_le_add hg hc)
  · simp only [if_neg hx, if_pos hy]
    have ha := le_of_not_gt hx
    have hb : |x-c| ≤ |ch-c| := by
      rw [abs_of_nonneg (sub_nonneg.mpr ha), abs_of_nonneg (sub_nonneg.mpr (ha.trans hy.le))]
      linarith
    have hc := hgap.trans (mul_le_mul_of_nonneg_left hb hL)
    have e : fh x-g x = (fh x-f x)+(f x-g x) := by ring
    rw [e]
    exact (abs_add_le ..).trans (add_le_add hf hc)
  · simpa only [if_neg hx, if_neg hy] using hg.trans (le_add_of_nonneg_right hn)

/-- For a feasible price the true clipped branch is uniformly near
the two polynomial branches whenever that price is near the switch. -/
theorem true_revenue_cross_gap_checked {K : ℕ} [NeZero K] (I : Instance K)
    [IsProbabilityMeasure I.μξ] (h : I.Standing) (q : ℝ) (hq : q ≤ I.phi) :
    |clippedTrueRevenue I q-R2 I q| ≤ |q| * (|I.b| * |q-pTilde I|) ∧
    |clippedTrueRevenue I q-R1 I q| ≤ |q| * ((1+|1-gam I|) * |I.b| * |q-pTilde I|) := by
  have hb : 0 < I.b := h.2.2.2.2.1.trans_le h.2.2.2.2.2.1
  obtain ⟨hl, hc⟩ := standing_capped_nonnegative_checked I h
  have he : I.b * pTilde I = lam I-I.y := by
    change I.b*((lam I-I.y)/I.b) = _
    field_simp [hb.ne']
  let f := clippedDemandAt I q
  let g : ℝ → ℝ := fun x => min x (lam I)-I.b*q
  have hfg (x : ℝ) : |f x-g x| ≤ |I.b| * |q-pTilde I| := by
    let a := g x
    let z := I.y + I.b*(pTilde I-q)
    have hza : a ≤ z := by dsimp [a,g,z]; linarith [min_le_right x (lam I)]
    have hh := abs_min_sub_min_le_max a I.y a z
    have hz : I.y-z = I.b*(q-pTilde I) := by dsimp [z]; ring
    rw [min_eq_left hza, hz, sub_self, abs_zero, abs_mul,
      max_eq_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))] at hh
    exact hh
  have hf : Integrable f I.μξ := by
    apply Integrable.of_bound (clipped_demand_measurable_checked I q).aestronglyMeasurable I.y
    filter_upwards [standing_clipped_demand_bounds_checked I h q hq] with x hx
    simpa [f,Real.norm_eq_abs,abs_of_nonneg hx.1] using hx.2
  have hg : Integrable g I.μξ := (true_capped_demand_integrable_checked I hl hc).sub (integrable_const _)
  have heq : R2 I q = q * ∫ x, g x ∂I.μξ := by
    unfold R2 g
    rw [integral_sub (true_capped_demand_integrable_checked I hl hc) (integrable_const _)]
    simp [sub_eq_add_neg, add_comm]
  have h2 : |clippedTrueRevenue I q-R2 I q| ≤ |q| * (|I.b| * |q-pTilde I|) := by
    rw [show clippedTrueRevenue I q = q * ∫ x, f x ∂I.μξ by rfl, heq,
      ← mul_sub, abs_mul, ← integral_sub hf hg]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have hnorm : ∀ᵐ x ∂I.μξ, ‖f x-g x‖ ≤ |I.b| * |q-pTilde I| :=
      Filter.Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using hfg x)
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hnorm
  refine ⟨h2, ?_⟩
  have e : R2 I q-R1 I q = -(q*(1-gam I)*I.b*(q-pTilde I)) := by
    unfold R1 R2
    have e' : I.b*q-I.b*pTilde I = I.b*q-(lam I-I.y) := by rw [he]
    linear_combination (q*(1-gam I))*e'
  have e' : clippedTrueRevenue I q-R1 I q =
      (clippedTrueRevenue I q-R2 I q)+(R2 I q-R1 I q) := by ring
  rw [e']
  apply (abs_add_le ..).trans
  apply (add_le_add h2 le_rfl).trans
  rw [e]
  simp only [abs_neg, abs_mul]
  ring_nf
  exact le_rfl

end OfflineCensoredPricing.Identifiability
namespace OfflineCensoredPricing.Identifiability
open MeasureTheory Set Filter
open scoped BigOperators Topology

noncomputable def trueMaxFormula {K : ℕ} (I : Instance K) (q : ℝ) : ℝ :=
  if q < pTilde I then clippedTrueRevenue I q else R1 I q

noncomputable def trueMinFormula {K : ℕ} (I : Instance K) (q : ℝ) : ℝ :=
  if q < pTilde I then clippedTrueRevenue I q else R2 I q

/-- Small errors on the fitted branches and switch control both of
the actual algorithm's complete revenue estimates, including prices
classified into the wrong branch by the fitted slope. -/
theorem actual_envelope_error_checked {K : ℕ} [NeZero K] (I : Instance K)
    [IsProbabilityMeasure I.μξ] (h : I.Standing)
    {Nv : Fin K → ℕ} (S : Sample K Nv) (q B ε σ : ℝ)
    (hq : q ≤ I.phi) (hqb : |q| ≤ B)
    (hR : |RHat I.toPublic S q - clippedTrueRevenue I q| ≤ ε)
    (h1 : |R1Hat I.toPublic S q - R1 I q| ≤ ε)
    (h2 : |R2Hat I.toPublic S q - R2 I q| ≤ ε)
    (hs : |pTildeHat I.toPublic S - pTilde I| ≤ σ) :
    let L := B * (1+|1-gam I|) * |I.b|
    |RHatMax I.toPublic S q - trueMaxFormula I q| ≤ ε + L*σ ∧
      |RHatMin I.toPublic S q - trueMinFormula I q| ≤ ε + L*σ := by
  intro L
  have B0 := (abs_nonneg _).trans hqb
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hh := true_revenue_cross_gap_checked I h q hq
  have hgap1 : |clippedTrueRevenue I q-R1 I q| ≤ L * |q-pTilde I| := by
    apply hh.2.trans
    have H := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hqb (by positivity : 0 ≤ 1+|1-gam I|))
        (abs_nonneg I.b))
      (abs_nonneg (q-pTilde I))
    simpa only [L,mul_assoc] using H
  have hgap2 : |clippedTrueRevenue I q-R2 I q| ≤ L * |q-pTilde I| := by
    apply hh.1.trans
    have H := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hqb (abs_nonneg I.b)) (abs_nonneg (q-pTilde I))
    have hB : B * |I.b| ≤ L := by
      dsimp [L]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg I.b)
      have := mul_nonneg B0 (abs_nonneg (1-gam I))
      nlinarith
    simpa only [mul_assoc] using H.trans (mul_le_mul_of_nonneg_right hB (abs_nonneg _))
  have hs' : ε + L * |pTildeHat I.toPublic S-pTilde I| ≤ ε+L*σ :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hs hL)
  exact ⟨(stable_revenue_switch_from_gap_checked _ _ _ _ _ _ _ _ _ hL hgap1 hR h1).trans hs',
    (stable_revenue_switch_from_gap_checked _ _ _ _ _ _ _ _ _ hL hgap2 hR h2).trans hs'⟩

end OfflineCensoredPricing.Identifiability


namespace OfflineCensoredPricing.Identifiability

/-- The inferred price at the censoring boundary varies continuously
with the estimated threshold and positive demand sensitivity. -/
theorem pricing_switch_threshold_error_checked (l lh y b bh m : ℝ)
    (hm : 0 < m) (hb : m ≤ b) (hbh : m ≤ bh) :
    |(lh-y)/bh - (l-y)/b| ≤ |lh-l|/m + |l-y| * |bh-b|/(m*m) := by
  have hb' : 0 < b := hm.trans_le hb
  have hbh' : 0 < bh := hm.trans_le hbh
  have e : (lh-y)/bh - (l-y)/b = (lh-l)/bh + ((l-y)*(b-bh))/(bh*b) := by
    field_simp [hb'.ne',hbh'.ne']
    <;> ring
  rw [e]
  apply (abs_add_le ..).trans
  apply add_le_add
  · rw [abs_div, abs_of_pos hbh']
    exact div_le_div_of_nonneg_left (abs_nonneg _) hm hbh
  · rw [abs_div, abs_of_pos (mul_pos hbh' hb'), abs_mul, abs_sub_comm b bh]
    exact div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_pos hm hm) (mul_le_mul hbh hb hm.le hbh'.le)

end OfflineCensoredPricing.Identifiability
namespace OfflineCensoredPricing.Identifiability
open MeasureTheory Set Filter
open scoped BigOperators Topology

/-- A deterministic reduction from simultaneous errors in fitted
slope, stockout probability and samples to both revenue curves.
The same positive tolerances apply at every candidate price. -/
theorem actual_envelopes_small_of_inputs_checked {K : ℕ} [NeZero K] (I : Instance K)
    [IsProbabilityMeasure I.μξ] (h : I.Standing) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {Nv : Fin K → ℕ} (ω : Sample K Nv), (∀ i, 0 < Nv i) →
      let S := sales I ω
      |bHat I.toPublic S-I.b| ≤ δ →
      |gammaHatMax I.toPublic S-gam I| ≤ δ →
      (∀ i, |empiricalMean (fun x => min x (lam I)) (ω i) -
          ∫ x, min x (lam I) ∂I.μξ| ≤ δ) →
      (∀ i q, q ∈ Icc I.plo I.phi →
        |empiricalMean (clippedDemandAt I q) (ω i) -
          ∫ x, clippedDemandAt I q x ∂I.μξ| ≤ δ) →
      ∀ q ∈ Icc I.plo I.phi,
        |RHatMax I.toPublic S q-trueMaxFormula I q| ≤ ε ∧
        |RHatMin I.toPublic S q-trueMinFormula I q| ≤ ε := by
  let B := I.phi
  let b₀ := I.blo
  let γ := gam I
  have hlo : 0 < I.plo := h.2.2.1
  have hB : 0 < B := hlo.trans h.2.2.2.1
  have hb₀ : 0 < b₀ := h.2.2.2.2.1
  have hb₁ : b₀ ≤ I.b := h.2.2.2.2.2.1
  have hp (i : Fin K) : |I.p i| ≤ B := by
    have hh := h.2.2.2.2.2.2.2.2.2.1 i
    exact (abs_of_pos (hlo.trans_le hh.1)).symm ▸ hh.2
  obtain ⟨g, hg, hgrow⟩ := 
    (show ∃ g : ℝ, 0 < g ∧ ∀ (Nv : Fin K → ℕ) (S : Sample K Nv) (B : ℝ),
      (∀ j, |I.p j| ≤ B) → (B * |bHat I.toPublic S-I.b| +
        B * |bHat I.toPublic S-I.b| < g) →
      I.yh (iStar I.toPublic S) + I.b * I.p (iStar I.toPublic S) = lam I ∧
        |lamHat I.toPublic S - lam I| ≤ B * |bHat I.toPublic S-I.b| by
        -- The gap depends only on the finite set of true cutoffs.
        classical
        let f := fun j : Fin K => I.yh j + I.b * I.p j
        obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
        have ha' (j : Fin K) : f j ≤ f a := ha j (Finset.mem_univ _)
        have hlam : lam I = f a := by
          change (⨆ i,f i) = f a
          exact le_antisymm (ciSup_le ha') (le_ciSup (finite_range f).bddAbove a)
        obtain ⟨g,hg,hgap⟩ := finite_argmax_score_gap_checked f a
        refine ⟨g, hg, ?_⟩
        intro Nv S B hB hsmall
        let i := iStar I.toPublic S
        let fh := fun j : Fin K => I.yh j + bHat I.toPublic S * I.p j
        have hi : ∀ j, fh j ≤ fh i := by
          have hm : i ∈ iStarSet I.toPublic S := Finset.min'_mem _ (iStarSet_nonempty I.toPublic S)
          have hm' : ∀ j, I.toPublic.yh j + bHat I.toPublic S * I.toPublic.p j ≤
              I.toPublic.yh i + bHat I.toPublic S * I.toPublic.p i := by simpa [iStarSet] using hm
          exact hm'
        have hδ (j : Fin K) : |fh j-f j| ≤ B * |bHat I.toPublic S-I.b| := by
          have e : fh j-f j = (bHat I.toPublic S-I.b)*I.p j := by dsimp [fh,f]; ring
          rw [e, abs_mul, mul_comm B]
          exact mul_le_mul_of_nonneg_left (hB j) (abs_nonneg _)
        rw [hlam]
        exact ⟨estimated_argmax_preserves_true_cutoff_checked f fh i a _ g ha' hi hδ hgap hsmall,
          estimated_max_value_error_checked f fh i a _ ha' hi hδ⟩)
  let A := |γ|+1
  let D := |1-γ|+1
  let C₁ := B*((A+|I.b|)*B+(1+B)+(D*B+|I.y-lam I|))
  let C₂ := B*(B+(1+B))
  let C₃ := B*(2*B+1)
  let C₄ := B/b₀ + |lam I-I.y|/(b₀*b₀)
  let C := C₁+C₂+C₃
  let L := B*(1+|1-γ|)*|I.b|
  let T := C+L*C₄
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have h1n : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have h2n : 0 ≤ C₂ := by dsimp [C₂]; positivity
  have h3n : 0 ≤ C₃ := by dsimp [C₃]; positivity
  have h4n : 0 ≤ C₄ := by dsimp [C₄]; positivity
  have hLn : 0 ≤ L := by dsimp [L]; positivity
  have hT : 0 ≤ T := by dsimp [T,C]; positivity
  let δ := min 1 (min (g/(4*B+1)) (ε/(T+1)))
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min zero_lt_one (lt_min (div_pos hg (by positivity)) (div_pos hε (by linarith)))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδg : δ ≤ g/(4*B+1) := (min_le_right _ _).trans (min_le_left _ _)
  have hδε : δ ≤ ε/(T+1) := (min_le_right _ _).trans (min_le_right _ _)
  have hdg : B*δ+B*δ < g := by
    have hh := (le_div_iff₀ (by positivity : 0 < 4*B+1)).mp hδg
    nlinarith [mul_pos hB hδ]
  have hde : T*δ ≤ ε := by
    have hh := (le_div_iff₀ (by linarith : 0 < T+1)).mp hδε
    nlinarith
  refine ⟨δ,hδ,?_⟩
  intro Nv ω hN S hb hγ hm hcurve q hq
  let i := iStar I.toPublic S
  have hinc : B * |bHat I.toPublic S-I.b| ≤ B*δ := mul_le_mul_of_nonneg_left hb hB.le
  obtain ⟨hi,hl⟩ := hgrow Nv S B hp ((add_le_add hinc hinc).trans_lt hdg)
  have hl' : |lamHat I.toPublic S-lam I| ≤ B*δ := hl.trans hinc
  have hqb : |q| ≤ B := (abs_of_pos (hlo.trans_le hq.1)).symm ▸ hq.2
  have hgA : |gammaHatMax I.toPublic S| ≤ A := by
    have e : gammaHatMax I.toPublic S = (gammaHatMax I.toPublic S-γ)+γ := by ring
    rw [e]
    exact (abs_add_le ..).trans (by dsimp [A]; linarith)
  have hgD : |1-gammaHatMax I.toPublic S| ≤ D := by
    have e : 1-gammaHatMax I.toPublic S = (1-γ)+(-(gammaHatMax I.toPublic S-γ)) := by ring
    rw [e]
    apply (abs_add_le ..).trans
    rw [abs_neg]
    dsimp [D]
    linarith
  have hm' : |shiftedMean I.toPublic S - ∫ x, min x (lam I) ∂I.μξ| ≤ (1+B)*δ := by
    change |shiftedMean I.toPublic (sales I ω) - ∫ x, min x (lam I) ∂I.μξ| ≤ _
    rw [actual_shifted_mean_identity_checked I ω hN hi]
    have e : empiricalMean (fun x => min x (lam I)) (ω i) +
        (bHat I.toPublic S-I.b)*I.p i - (∫ x, min x (lam I) ∂I.μξ) =
        (empiricalMean (fun x => min x (lam I)) (ω i) - (∫ x, min x (lam I) ∂I.μξ)) +
        (bHat I.toPublic S-I.b)*I.p i := by ring
    change |empiricalMean (fun x => min x (lam I)) (ω i) +
        (bHat I.toPublic S-I.b)*I.p i-(∫ x, min x (lam I) ∂I.μξ)| ≤ _
    rw [e]
    apply (abs_add_le ..).trans
    rw [abs_mul]
    have hh := add_le_add (hm i) (mul_le_mul hb (hp i) (abs_nonneg _) hδ.le)
    exact hh.trans (by ring_nf; exact le_rfl)
  have hR : |RHat I.toPublic S q-clippedTrueRevenue I q| ≤ C₃*δ := by
    apply (actual_RHat_capped_error_checked I ω q hi).trans
    have hpq : |I.p i-q| ≤ 2*B := by
      have hh : |I.p i-q| ≤ |I.p i|+|q| := by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (I.p i) (-q)
      linarith [hp i]
    have hh := mul_le_mul hqb (add_le_add (mul_le_mul hb hpq (abs_nonneg _) hδ.le) (hcurve i q hq))
      (add_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)) hB.le
    exact hh.trans (by dsimp [C₃]; ring_nf; exact le_rfl)
  have hR2 : |R2Hat I.toPublic S q-R2 I q| ≤ C₂*δ := by
    apply (actual_R2_error_checked I S q B _ δ hqb hm' hb).trans
    dsimp [C₂]
    ring_nf
    exact le_rfl
  have hR1 : |R1Hat I.toPublic S q-R1 I q| ≤ C₁*δ := by
    have hh := (revenue_polynomial_estimates_checked γ (gammaHatMax I.toPublic S)
      I.b (bHat I.toPublic S) (∫ x, min x (lam I) ∂I.μξ) (shiftedMean I.toPublic S)
      I.y (lam I) (lamHat I.toPublic S) q).1
    apply hh.trans
    have hh' : |q| * ((|gammaHatMax I.toPublic S| * |bHat I.toPublic S-I.b| +
        |gammaHatMax I.toPublic S-γ| * |I.b|)*|q| +
        |shiftedMean I.toPublic S - ∫ x, min x (lam I) ∂I.μξ| +
        (|1-gammaHatMax I.toPublic S| * |lamHat I.toPublic S-lam I|+
          |gammaHatMax I.toPublic S-γ| * |I.y-lam I|)) ≤
          B*((A*δ+δ*|I.b|)*B+(1+B)*δ+(D*(B*δ)+δ*|I.y-lam I|)) := by
      gcongr
    exact hh'.trans (by dsimp [C₁]; ring_nf; exact le_rfl)
  have hswitch : |pTildeHat I.toPublic S-pTilde I| ≤ C₄*δ := by
    have hbhat : b₀ ≤ bHat I.toPublic S := le_max_left _ _
    apply (pricing_switch_threshold_error_checked _ _ _ _ _ _ hb₀ hb₁ hbhat).trans
    have aux := add_le_add (div_le_div_of_nonneg_right hl' hb₀.le)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (abs_nonneg (lam I-I.y)))
        (mul_nonneg hb₀.le hb₀.le))
    apply aux.trans
    dsimp [C₄]
    ring_nf
    exact le_rfl
  have hm1 : C₁*δ ≤ C*δ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hδ.le
  have hm2 : C₂*δ ≤ C*δ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hδ.le
  have hm3 : C₃*δ ≤ C*δ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hδ.le
  obtain ⟨hh₁, hh₂⟩ := actual_envelope_error_checked I h S q B _ _ hq.2 hqb
    (hR.trans hm3) (hR1.trans hm1) (hR2.trans hm2) hswitch
  have e : C*δ+L*(C₄*δ) = T*δ := by dsimp [T]; ring
  exact ⟨hh₁.trans (e.le.trans hde), hh₂.trans (e.le.trans hde)⟩

end OfflineCensoredPricing.Identifiability


namespace OfflineCensoredPricing.Identifiability
open MeasureTheory Set Filter
open scoped BigOperators Topology

/-- An asymptotically accurate slope from a fixed distribution suffices
for accurate entire estimated revenue envelopes, together with the
original model assumptions and the accepted bounded concentration law. -/
theorem fitted_envelopes_consistent_from_slope_checked {K : ℕ} [NeZero K] (I : Instance K)
    [IsProbabilityMeasure I.μξ] (h : I.Standing) (H : UnitHoeffding I.μξ)
    (hslope : ∀ {δ η : ℝ}, 0 < δ → 0 < η →
      ∃ N : ℕ, ∀ Nv : Fin K → ℕ, (∀ i, N ≤ Nv i) →
        (dataLaw I Nv).real {ω : Sample K Nv |
          δ < |bHat I.toPublic (sales I ω)-I.b|} < η)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ N : ℕ, ∀ Nv : Fin K → ℕ, (∀ i, N ≤ Nv i) →
      (dataLaw I Nv).real {ω : Sample K Nv | ∃ q ∈ Icc I.plo I.phi,
        ε < |RHatMax I.toPublic (sales I ω) q-trueMaxFormula I q| ∨
        ε < |RHatMin I.toPublic (sales I ω) q-trueMinFormula I q|} < η := by
  classical
  obtain ⟨δ, hδ, ht⟩ := actual_envelopes_small_of_inputs_checked I h hε
  obtain ⟨hξ, hcut⟩ := standing_capped_nonnegative_checked I h
  let E (Nv : Fin K → ℕ) (k : Fin 4) : Set (Sample K Nv) :=
    if k = 0 then {ω | δ < |bHat I.toPublic (sales I ω)-I.b|}
    else if k = 1 then {ω | ∃ i,
      δ < |gammaHat I.toPublic (sales I ω) i-gammaI I i|}
    else if k = 2 then {ω | ∃ i,
      δ < |empiricalMean (fun x => min x (lam I)) (ω i)- ∫ x, min x (lam I) ∂I.μξ|}
    else {ω | ∃ i, ∃ q ∈ Icc I.plo I.phi,
      δ < |empiricalMean (clippedDemandAt I q) (ω i) - ∫ x, clippedDemandAt I q x ∂I.μξ|}
  have hh (k : Fin 4) (e : ℝ) (he : 0 < e) :
      ∃ N : ℕ, ∀ Nv : Fin K → ℕ, (∀ i, N ≤ Nv i) →
        (dataLaw I Nv).real (E Nv k) < e := by
    fin_cases k
    · simpa [E] using hslope hδ he
    · let A : Fin K → Finset (Set ℝ) :=
        fun i => {Iio (I.yh i+I.b*I.p i)}
      obtain ⟨N, hN⟩ := finite_empirical_errors_small_checked I H A (by
        intro i Z hZ
        have hZ' : Z = Iio (I.yh i+I.b*I.p i) := Finset.mem_singleton.mp hZ
        rw [hZ']
        exact measurableSet_Iio) hδ he
      refine ⟨N, fun Nv hNv => ?_⟩
      have heq : E Nv 1 = {ω : Sample K Nv | ∃ i, ∃ Z ∈ A i,
        δ < |empiricalFraction (ω i) Z-I.μξ.real Z|} := by
        ext ω
        simp [E,A,gammaHat_sales_checked,gammaI]
      exact (congrArg (fun U => (dataLaw I Nv).real U) heq).le.trans_lt (hN Nv hNv)
    · simpa [E] using capped_base_mean_consistent_checked I H hξ hcut hδ he
    · simpa [E] using clipped_demand_consistent_uniform_checked I h H hδ he
  obtain ⟨N, hN⟩ := finite_dataLaw_errors_small_checked I Finset.univ E
    (fun k _ e he => hh k e he) hη
  refine ⟨max N 1, fun Nv hNv => ?_⟩
  let U := ⋃ k ∈ (Finset.univ : Finset (Fin 4)), E Nv k
  let _ : IsProbabilityMeasure (dataLaw I Nv) := by unfold dataLaw; infer_instance
  apply (measureReal_mono (s₂ := U) ?_ (measure_ne_top (dataLaw I Nv) U)).trans_lt
    (hN Nv (fun i => (le_max_left _ _).trans (hNv i)))
  rintro ω ⟨q,hq,hbad⟩
  by_contra hn
  have hn' (k : Fin 4) : ω ∉ E Nv k := fun hk =>
    hn (Set.mem_iUnion₂.mpr ⟨k,Finset.mem_univ _,hk⟩)
  have h0 : |bHat I.toPublic (sales I ω)-I.b| ≤ δ := by simpa [E] using hn' 0
  have h1 : ∀ i, |gammaHat I.toPublic (sales I ω) i-gammaI I i| ≤ δ := by
    simpa [E,not_exists,not_lt] using hn' 1
  have h2 : ∀ i, |empiricalMean (fun x => min x (lam I)) (ω i) -
      ∫ x, min x (lam I) ∂I.μξ| ≤ δ := by simpa [E,not_exists,not_lt] using hn' 2
  have h3 : ∀ i r, r ∈ Icc I.plo I.phi →
      |empiricalMean (clippedDemandAt I r) (ω i) - ∫ x, clippedDemandAt I r x ∂I.μξ| ≤ δ := by
    simpa [E,not_exists,not_lt] using hn' 3
  have hpos (i : Fin K) : 0 < Nv i := lt_of_lt_of_le Nat.zero_lt_one
    ((le_max_right _ _).trans (hNv i))
  have ⟨ht1, ht2⟩ := ht ω hpos h0 (actual_gamma_max_error_checked I _ _ h1) h2 h3 q hq
  exact hbad.elim (not_lt_of_ge ht1) (not_lt_of_ge ht2)

theorem fitted_envelopes_discrete_consistent_checked {K M : ℕ} [NeZero K] (I : Instance K)
    [IsProbabilityMeasure I.μξ] (h : I.Standing) (H : UnitHoeffding I.μξ) (β : Fin M → ℝ)
    (hM : 0 < M) (hβ : StrictMono β) (hlt : ∀ k, β k < lam I)
    (hmass : I.μξ (Iio (lam I)) = ∑ k, I.μξ {β k}) (hpos : ∀ k, 0 < I.μξ {β k})
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ N : ℕ, ∀ Nv : Fin K → ℕ, (∀ i, N ≤ Nv i) →
      (dataLaw I Nv).real {ω : Sample K Nv | ∃ q ∈ Icc I.plo I.phi,
        ε < |RHatMax I.toPublic (sales I ω) q-trueMaxFormula I q| ∨
        ε < |RHatMin I.toPublic (sales I ω) q-trueMinFormula I q|} < η := by
  have hcopy := h
  obtain ⟨_,_,_,_,_,hlo,hhi,hK,hp,_,_,_,hγ,_⟩ := hcopy
  exact fitted_envelopes_consistent_from_slope_checked I h H (fun hd he =>
    bHat_fixed_discrete_consistency_checked I H β hM hβ hlt hmass hpos hγ hlo hhi hK hp hd he) hε hη

end OfflineCensoredPricing.Identifiability


namespace OfflineCensoredPricing.Identifiability
open MeasureTheory Set Filter
open scoped BigOperators Topology

theorem clipped_estimated_revenues_continuous_checked {K : ℕ} [NeZero K]
    (P : Public K) {Nv : Fin K → ℕ} (S : Sample K Nv)
    (hN : ∀ i, 0 < Nv i) (hS : ∀ i j, S i j ≤ P.yh i)
    (hlo : 0 < P.blo) : Continuous (RHatMax P S) ∧ Continuous (RHatMin P S) := by
  have hR : Continuous (RHat P S) := by
    unfold RHat
    fun_prop
  have hR1 : Continuous (R1Hat P S) := by unfold R1Hat; fun_prop
  have hR2 : Continuous (R2Hat P S) := by unfold R2Hat; fun_prop
  have hj := actual_revenue_branches_join_checked P S hN hS hlo
  constructor
  · unfold RHatMax
    exact Continuous.if (fun x hx => by
      have e : x = pTildeHat P S := frontier_lt_subset_eq continuous_id continuous_const hx
      rw [e]
      exact hj.1) hR hR1
  · unfold RHatMin
    exact Continuous.if (fun x hx => by
      have e : x = pTildeHat P S := frontier_lt_subset_eq continuous_id continuous_const hx
      rw [e]
      exact hj.2) hR hR2

/-- The greatest maximizer/minimizer convention in the model really
does return an optimizer for continuous objectives on the interval. -/
theorem largest_Icc_maximizer_checked (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℝ)
    (hf : Continuous f) :
    argmaxIcc a b f ∈ Icc a b ∧ ∀ z ∈ Icc a b, f z ≤ f (argmaxIcc a b f) := by
  let U := Icc a b
  let M := {q ∈ U | ∀ q' ∈ U, f q' ≤ f q}
  obtain ⟨x,hx,hxmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hf.continuousOn
  have hn : M.Nonempty := ⟨x,hx,hxmax⟩
  have he : M = U ∩ ⋂ z ∈ U, {q | f z ≤ f q} := by
    ext q
    simp [M]
  have hc : IsCompact M := by
    rw [he]
    exact isCompact_Icc.inter_right (isClosed_iInter (fun z => isClosed_iInter (fun _ =>
      isClosed_le continuous_const hf)))
  exact hc.sSup_mem hn

theorem largest_Icc_minimizer_checked (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℝ)
    (hf : Continuous f) :
    argminIcc a b f ∈ Icc a b ∧ ∀ z ∈ Icc a b, f (argminIcc a b f) ≤ f z := by
  have he : argminIcc a b f = argmaxIcc a b (fun q => -(f q)) := by
    unfold argminIcc argmaxIcc
    simp
  rw [he]
  have hh := largest_Icc_maximizer_checked a b hab (fun q => -(f q)) hf.neg
  exact ⟨hh.1, fun z hz => neg_le_neg_iff.mp (hh.2 z hz)⟩

/-- The exact final selection maximizes and minimizes where specified;
no tie-breaking divergence or proxy algorithm is used. -/
theorem actual_estimated_optimizers_checked {K : ℕ} [NeZero K]
    (P : Public K) {Nv : Fin K → ℕ} (S : Sample K Nv)
    (hN : ∀ i, 0 < Nv i) (hS : ∀ i j, S i j ≤ P.yh i)
    (hlo : 0 < P.blo) (hab : P.plo ≤ P.phi) :
    let U := Icc P.plo P.phi
    let V := fun q => max (WHatMax P S q) (WHatMin P S q)
    pHatMax P S ∈ U ∧ (∀ q ∈ U, RHatMax P S q ≤ RHatMax P S (pHatMax P S)) ∧
    pHatMin P S ∈ U ∧ (∀ q ∈ U, RHatMin P S q ≤ RHatMin P S (pHatMin P S)) ∧
    d2acd P Nv S ∈ U ∧ ∀ q ∈ U, V (d2acd P Nv S) ≤ V q := by
  classical
  intro U V
  obtain ⟨hc₁,hc₂⟩ := clipped_estimated_revenues_continuous_checked P S hN hS hlo
  obtain ⟨h₁,h₂⟩ := largest_Icc_maximizer_checked P.plo P.phi hab (RHatMax P S) hc₁
  obtain ⟨h₃,h₄⟩ := largest_Icc_maximizer_checked P.plo P.phi hab (RHatMin P S) hc₂
  have hV : Continuous V := by
    change Continuous (fun q => max (RHatMax P S (pHatMax P S) - RHatMax P S q)
      (RHatMin P S (pHatMin P S) - RHatMin P S q))
    exact (continuous_const.sub hc₁).max (continuous_const.sub hc₂)
  obtain ⟨hm₁,hm₂⟩ := largest_Icc_minimizer_checked P.plo P.phi hab V hV
  have hn : (pD2ACDSet P S).Nonempty := ⟨argminIcc P.plo P.phi V, hm₁, hm₂⟩
  have he : d2acd P Nv S = argminIcc P.plo P.phi V := by
    have hz : ¬ ∃ i, Nv i = 0 := by
      rintro ⟨i,hi⟩
      exact (hN i).ne' hi
    unfold d2acd
    rw [if_neg hz]
    unfold pD2ACD
    rw [if_pos hn]
    rfl
  rw [he]
  exact ⟨h₁,h₂,h₃,h₄,hm₁,hm₂⟩

end OfflineCensoredPricing.Identifiability


namespace OfflineCensoredPricing.Identifiability
open MeasureTheory Set Filter
open scoped BigOperators Topology

theorem clipped_true_revenue_continuous_checked {K : ℕ} [NeZero K] (I : Instance K)
    [IsProbabilityMeasure I.μξ] (h : I.Standing) : Continuous (clippedTrueRevenue I) := by
  obtain ⟨hl, hc⟩ := standing_capped_nonnegative_checked I h
  have hi (q : ℝ) : Integrable (clippedDemandAt I q) I.μξ := by
    apply Integrable.of_bound (clipped_demand_measurable_checked I q).aestronglyMeasurable
      (lam I+|I.b*q|+|I.y|)
    filter_upwards [hl] with x hx
    rw [Real.norm_eq_abs]
    let a := min x (lam I)
    have hax : |a-I.b*q| ≤ lam I+|I.b*q| := by
      have e : |a| ≤ lam I := (abs_of_nonneg (le_min hx hc)).symm ▸ min_le_right _ _
      simpa only [sub_eq_add_neg, abs_neg] using (abs_add_le a (-(I.b*q))).trans
        (add_le_add e (by rw [abs_neg]))
    have hh := abs_min_sub_min_le_max (a-I.b*q) I.y 0 0
    simp only [min_self, sub_zero] at hh
    apply hh.trans
    exact max_le (hax.trans (le_add_of_nonneg_right (abs_nonneg _)))
      (le_add_of_nonneg_left (add_nonneg hc (abs_nonneg _)))
  have hc' : LipschitzWith ⟨|I.b|,abs_nonneg _⟩ (fun q => ∫ x, clippedDemandAt I q x ∂I.μξ) := by
    apply LipschitzWith.of_dist_le_mul
    intro q r
    simp only [Real.dist_eq]
    change |(∫ x, clippedDemandAt I q x ∂I.μξ) -
      (∫ x, clippedDemandAt I r x ∂I.μξ)| ≤ |I.b| * |q-r|
    rw [← integral_sub (hi q) (hi r)]
    have he : ∀ᵐ x ∂I.μξ, ‖clippedDemandAt I q x - clippedDemandAt I r x‖ ≤ |I.b| * |q-r| :=
      Filter.Eventually.of_forall (fun x => by
        simpa only [Real.norm_eq_abs] using clipped_demand_price_Lipschitz_checked I q r x)
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using norm_integral_le_of_norm_le_const he
  exact continuous_id.mul hc'.continuous

theorem true_formula_continuous_checked {K : ℕ} [NeZero K] (I : Instance K)
    [IsProbabilityMeasure I.μξ] (h : I.Standing) :
    Continuous (trueMaxFormula I) ∧ Continuous (trueMinFormula I) := by
  obtain ⟨hx,hcut⟩ := standing_capped_nonnegative_checked I h
  have hb : 0 < I.b := h.2.2.2.2.1.trans_le h.2.2.2.2.2.1
  have hj := clipped_true_revenue_join_checked I hb hx hcut
  have hf := clipped_true_revenue_continuous_checked I h
  have h₁ : Continuous (R1 I) := by unfold R1; fun_prop
  have h₂ : Continuous (R2 I) := by unfold R2; fun_prop
  constructor
  · unfold trueMaxFormula
    exact Continuous.if (fun x hx' => by
      have e : x = pTilde I := frontier_lt_subset_eq continuous_id continuous_const hx'
      rw [e]
      exact hj.1) hf h₁
  · unfold trueMinFormula
    exact Continuous.if (fun x hx' => by
      have e : x = pTilde I := frontier_lt_subset_eq continuous_id continuous_const hx'
      rw [e]
      exact hj.2) hf h₂

theorem argmaxIcc_congr_restrict_checked (a b : ℝ) (f g : ℝ → ℝ)
    (h : ∀ q ∈ Icc a b, f q = g q) :
    argmaxIcc a b f = argmaxIcc a b g := by
  unfold argmaxIcc
  congr 1
  ext q
  constructor <;> rintro ⟨hq,hmax⟩ <;> refine ⟨hq, fun z hz => ?_⟩
  · rw [← h z hz, ← h q hq]
    exact hmax z hz
  · rw [h z hz, h q hq]
    exact hmax z hz

end OfflineCensoredPricing.Identifiability


namespace OfflineCensoredPricing.Identifiability
open MeasureTheory Set Filter
open scoped BigOperators Topology

/-- Inputs from the paper's deterministic Propositions 2 and 7.
They are explicit hypotheses, not local proof axioms. -/
def DeterministicPricingBridge {K : ℕ} (I : Instance K) : Prop :=
  (∀ q ∈ Icc I.plo I.phi, Rmax I q = trueMaxFormula I q) ∧
  (∀ q ∈ Icc I.plo I.phi, Rmin I q = trueMinFormula I q) ∧
  ∀ q ∈ Icc I.plo I.phi,
    worstLoss I q = max (Rmax I (pStarMax I)-Rmax I q) (Rmin I (pStarMin I)-Rmin I q)

/-- Uniform error ε in either revenue estimate gives at most 4ε actual
worst-case loss at the selected price when the true optimizers coincide. -/
theorem actual_good_data_low_regret_checked {K : ℕ} [NeZero K] (I : Instance K)
    [IsProbabilityMeasure I.μξ] (h : I.Standing) (bridge : DeterministicPricingBridge I)
    (hstar : pStarMax I = pStarMin I) {Nv : Fin K → ℕ} (ω : Sample K Nv)
    (hN : ∀ i, 0 < Nv i) (ε : ℝ)
    (hest : ∀ q ∈ Icc I.plo I.phi,
      |RHatMax I.toPublic (sales I ω) q-trueMaxFormula I q| ≤ ε ∧
      |RHatMin I.toPublic (sales I ω) q-trueMinFormula I q| ≤ ε) :
    worstLoss I (d2acd I.toPublic Nv (sales I ω)) ≤ 4*ε := by
  let P := I.toPublic
  let S := sales I ω
  let U := Icc I.plo I.phi
  let p := d2acd P Nv S
  let q := pStarMax I
  let u := pHatMax P S
  let v := pHatMin P S
  let f := Rmax I
  let g := Rmin I
  let fh := RHatMax P S
  let gh := RHatMin P S
  let V := fun x => max (fh u-fh x) (gh v-gh x)
  obtain ⟨bf,bg,bl⟩ := bridge
  have hlo : 0 < I.blo := h.2.2.2.2.1
  have hab : I.plo ≤ I.phi := h.2.2.2.1.le
  have hSales (i : Fin K) (j : Fin (Nv i)) : S i j ≤ P.yh i := min_le_right _ _
  obtain ⟨hu,hu',hv,hv',hp,hp'⟩ := actual_estimated_optimizers_checked P S hN hSales hlo hab
  change u ∈ U at hu
  change v ∈ U at hv
  change p ∈ U at hp
  change ∀ x ∈ U, fh x ≤ fh u at hu'
  change ∀ x ∈ U, gh x ≤ gh v at hv'
  change ∀ x ∈ U, V p ≤ V x at hp'
  obtain ⟨hf,hg⟩ := true_formula_continuous_checked I h
  have hfe : q = argmaxIcc I.plo I.phi (trueMaxFormula I) :=
    argmaxIcc_congr_restrict_checked _ _ f _ bf
  have hge : q = argmaxIcc I.plo I.phi (trueMinFormula I) :=
    hstar.trans (argmaxIcc_congr_restrict_checked _ _ g _ bg)
  have hq : q ∈ U := hfe ▸ (largest_Icc_maximizer_checked I.plo I.phi hab _ hf).1
  have hqf (x : ℝ) (hx : x ∈ U) : f x ≤ f q := by
    change Rmax I x ≤ Rmax I q
    rw [bf x hx, bf q hq]
    exact hfe ▸ (largest_Icc_maximizer_checked I.plo I.phi hab _ hf).2 x hx
  have hqg (x : ℝ) (hx : x ∈ U) : g x ≤ g q := by
    change Rmin I x ≤ Rmin I q
    rw [bg x hx, bg q hq]
    exact hge ▸ (largest_Icc_maximizer_checked I.plo I.phi hab _ hg).2 x hx
  have hef (x : ℝ) (hx : x ∈ U) : |fh x-f x| ≤ ε := by
    change |RHatMax P S x-Rmax I x| ≤ ε
    rw [bf x hx]
    exact (hest x hx).1
  have heg (x : ℝ) (hx : x ∈ U) : |gh x-g x| ≤ ε := by
    change |RHatMin P S x-Rmin I x| ≤ ε
    rw [bg x hx]
    exact (hest x hx).2
  have hVq : V q ≤ 2*ε := by
    apply max_le
    · linarith [(abs_le.mp (hef u hu)).2, (abs_le.mp (hef q hq)).1, hqf u hu]
    · linarith [(abs_le.mp (heg v hv)).2, (abs_le.mp (heg q hq)).1, hqg v hv]
  have hVp : V p ≤ 2*ε := (hp' q hq).trans hVq
  have hfp : f q - f p ≤ 4*ε := by
    have hh : fh u-fh p ≤ V p := le_max_left _ _
    linarith [(abs_le.mp (hef q hq)).1, (abs_le.mp (hef p hp)).2, hu' q hq, hh]
  have hgp : g q - g p ≤ 4*ε := by
    have hh : gh v-gh p ≤ V p := le_max_right _ _
    linarith [(abs_le.mp (heg q hq)).1, (abs_le.mp (heg p hp)).2, hv' q hq, hh]
  change worstLoss I p ≤ _
  rw [bl p hp, ← hstar]
  exact max_le hfp hgp

/-- The actual price output is near-optimal for fixed finite-support
demand below the censoring boundary, without the disproved uniform
finite-sample rate. -/
theorem actual_discrete_pricing_near_optimal_checked {K M : ℕ} [NeZero K] (I : Instance K)
    [IsProbabilityMeasure I.μξ] (h : I.Standing) (H : UnitHoeffding I.μξ)
    (bridge : DeterministicPricingBridge I)
    (hstar : pStarMax I = pStarMin I) (β : Fin M → ℝ)
    (hM : 0 < M) (hβ : StrictMono β) (hlt : ∀ k, β k < lam I)
    (hmass : I.μξ (Iio (lam I)) = ∑ k, I.μξ {β k}) (hpos : ∀ k, 0 < I.μξ {β k}) :
    NearOptimal I (d2acd I.toPublic) := by
  intro ε hε η hη
  obtain ⟨N,hN⟩ := fitted_envelopes_discrete_consistent_checked I h H β hM hβ hlt hmass hpos
    (by linarith : 0 < ε/8) hη
  refine ⟨max N 1, fun Nv hNv => ?_⟩
  have hh (i : Fin K) : max N 1 ≤ Nv i := hNv.trans (ciInf_le (finite_range Nv).bddBelow i)
  let E : Set (Sample K Nv) := {ω | ∃ q ∈ Icc I.plo I.phi,
    ε/8 < |RHatMax I.toPublic (sales I ω) q-trueMaxFormula I q| ∨
    ε/8 < |RHatMin I.toPublic (sales I ω) q-trueMinFormula I q|}
  have hreal : (dataLaw I Nv).real E < η := hN Nv (fun i => (le_max_left _ _).trans (hh i))
  let _ : IsProbabilityMeasure (dataLaw I Nv) := by unfold dataLaw; infer_instance
  have hEN : dataLaw I Nv E ≤ ENNReal.ofReal η := by
    apply (ENNReal.toReal_le_toReal (measure_ne_top (dataLaw I Nv) E) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hη.le]
    exact hreal.le
  refine (measure_mono (t := E) ?_).trans hEN
  intro ω hbad
  by_contra hn
  have hgood (q : ℝ) (hq : q ∈ Icc I.plo I.phi) :
      |RHatMax I.toPublic (sales I ω) q-trueMaxFormula I q| ≤ ε/8 ∧
      |RHatMin I.toPublic (sales I ω) q-trueMinFormula I q| ≤ ε/8 := by
    exact ⟨le_of_not_gt (fun h => hn ⟨q,hq,Or.inl h⟩),
      le_of_not_gt (fun h => hn ⟨q,hq,Or.inr h⟩)⟩
  have hsize (i : Fin K) : 0 < Nv i := lt_of_lt_of_le Nat.zero_lt_one
    ((le_max_right _ _).trans (hh i))
  have hg := actual_good_data_low_regret_checked I h bridge hstar ω hsize (ε/8) hgood
  change ε ≤ worstLoss I (d2acd I.toPublic Nv (sales I ω)) at hbad
  linarith

end OfflineCensoredPricing.Identifiability


namespace OfflineCensoredPricing.Identifiability
open MeasureTheory Set Filter
open scoped BigOperators Topology

/-- The modified quantile lies on the correct side of each observed
knot as the query level crosses the knot's empirical CDF. -/
theorem quantMod_order_at_knot_checked {K : ℕ} {Nv : Fin K → ℕ}
    (S : Sample K Nv) (i : Fin K) (x : ℝ) (k : ℕ)
    (hk : k < (breakpts S i).length) :
    let t := (breakpts S i).getD k 0
    (x ≤ ecdfS S i t → quantMod S i x ≤ t) ∧
    (ecdfS S i t ≤ x → t ≤ quantMod S i x) := by
  classical
  intro t
  let M := (breakpts S i).length
  let B := fun j : ℕ => (breakpts S i).getD j 0
  let F := fun j : ℕ => ecdfS S i (B j)
  change (x ≤ F k → quantMod S i x ≤ B k) ∧
    (F k ≤ x → B k ≤ quantMod S i x)
  have hk' : k < M := hk
  have hM : 0 < M := by omega
  have hFS (a b : ℕ) (hab : a < b) (hb : b < M) : F a < F b :=
    empirical_knots_strict_checked S i a b hab hb
  have hF (a b : ℕ) (hab : a ≤ b) (hb : b < M) : F a ≤ F b := by
    rcases lt_or_eq_of_le hab with hh | rfl
    · exact (hFS a b hh hb).le
    · exact le_rfl
  have hBs : (breakpts S i).SortedLT := Finset.sortedLT_sort (Finset.univ.image (S i))
  have hB (a b : ℕ) (hab : a ≤ b) (hb : b < M) : B a ≤ B b := by
    have ha := hab.trans_lt hb
    dsimp [B]
    rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]
    exact hBs.monotone (show (⟨a,ha⟩ : Fin M) ≤ ⟨b,hb⟩ from hab)
  by_cases h0 : x ≤ F 0
  · have H : quantMod S i x = B 0 := by
      unfold quantMod
      exact if_neg hM.ne' |>.trans (if_pos h0)
    rw [H]
    refine ⟨fun _ => hB 0 k (Nat.zero_le _) hk', fun h => ?_⟩
    have e : k = 0 := by
      by_contra hn
      have hh := hFS 0 k (Nat.pos_of_ne_zero hn) hk'
      linarith
    simp [e]
  by_cases hlast : F (M-1) < x
  · have H : quantMod S i x = B (M-1) := by
      unfold quantMod
      exact (if_neg hM.ne').trans ((if_neg h0).trans (if_pos hlast))
    rw [H]
    refine ⟨fun h => ?_, fun _ => hB k (M-1) (by omega) (by omega)⟩
    have hh := hF k (M-1) (by omega) (by omega)
    linarith
  obtain ⟨j,hj,hjl,hjr⟩ := quantile_bracket_exists_checked F M hM (lt_of_not_ge h0)
    (le_of_not_gt hlast)
  have he := quantMod_eq_chord_checked S i x j M B F rfl rfl rfl hj hF hjl hjr
  let W := (x-F j)*(B (j+1)-B j)/(F (j+1)-F j)+B j
  have hden : 0 < F (j+1)-F j := sub_pos.mpr (hFS j (j+1) (by omega) hj)
  have hspan : 0 ≤ B (j+1)-B j := sub_nonneg.mpr (hB j (j+1) (by omega) hj)
  have hlow : B j ≤ W := by
    dsimp [W]
    have := div_nonneg (mul_nonneg (sub_nonneg.mpr hjl.le) hspan) hden.le
    linarith
  have hupp : W ≤ B (j+1) := by
    have hv : (x-F j)*(B (j+1)-B j)/(F (j+1)-F j) ≤ B (j+1)-B j := by
      apply (div_le_iff₀ hden).2
      have h := mul_le_mul_of_nonneg_right (sub_le_sub_right hjr (F j)) hspan
      simpa only [mul_comm] using h
    dsimp [W]
    linarith
  rw [show quantMod S i x = W from he]
  constructor
  · intro hx
    have hb : j+1 ≤ k := by
      by_contra! hh
      have := hF k j (by omega) (by omega)
      linarith
    exact hupp.trans (hB (j+1) k hb hk')
  · intro hx
    by_cases hkj : k ≤ j
    · exact (hB k j hkj (by omega)).trans hlow
    have hk'': k = j+1 := by
      by_contra hne
      have hh := hFS (j+1) k (by omega) hk'
      linarith
    have hx' : x = F (j+1) := le_antisymm hjr (hk'' ▸ hx)
    rw [hk'']
    dsimp [W]
    rw [hx', mul_div_cancel_left₀ _ hden.ne']
    linarith

end OfflineCensoredPricing.Identifiability


namespace OfflineCensoredPricing.Identifiability
open MeasureTheory Set Filter
open scoped BigOperators Topology

theorem quantMod_order_at_observation_checked {K : ℕ} {Nv : Fin K → ℕ}
    (S : Sample K Nv) (i : Fin K) (x : ℝ) (j : Fin (Nv i)) :
    (x ≤ ecdfS S i (S i j) → quantMod S i x ≤ S i j) ∧
    (ecdfS S i (S i j) ≤ x → S i j ≤ quantMod S i x) := by
  classical
  have hm : S i j ∈ breakpts S i :=
    (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  obtain ⟨k,hk,hget⟩ := List.getElem_of_mem hm
  have hh := quantMod_order_at_knot_checked S i x k hk
  simpa only [List.getD_eq_getElem _ _ hk, hget] using hh

theorem ecdfS_increase_witness_checked {K : ℕ} {Nv : Fin K → ℕ} (S : Sample K Nv)
    (i : Fin K) (a b : ℝ) (hab : a ≤ b) (h : ecdfS S i a < ecdfS S i b) :
    ∃ j, a < S i j ∧ S i j ≤ b := by
  classical
  by_contra! hno
  have he : (Finset.univ.filter (fun j => S i j ≤ a)) =
      (Finset.univ.filter (fun j => S i j ≤ b)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hj => hj.trans hab, fun hj => le_of_not_gt (fun hn => (not_lt_of_ge hj) (hno j hn))⟩
  unfold ecdfS at h
  rw [he] at h
  exact (lt_irrefl _) h

theorem quantMod_upper_from_threshold_checked {K : ℕ} {Nv : Fin K → ℕ}
    (S : Sample K Nv) (i : Fin K) (x t : ℝ)
    (hex : ∃ j, S i j ≤ t) (hx : x ≤ ecdfS S i t) :
    quantMod S i x ≤ t := by
  classical
  let T : Finset (Fin (Nv i)) := Finset.univ.filter (fun j => S i j ≤ t)
  have hn : T.Nonempty := by
    obtain ⟨a,ha⟩ := hex
    exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image T (S i) hn
  have hj' : S i j ≤ t := (Finset.mem_filter.mp hj).2
  have he : (Finset.univ.filter (fun k => S i k ≤ S i j)) = T := by
    ext a
    refine ⟨fun ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp ha).2.trans hj'⟩, fun ha => ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hmax a ha⟩
  have hf : ecdfS S i (S i j) = ecdfS S i t := by unfold ecdfS; rw [he]
  exact ((quantMod_order_at_observation_checked S i x j).1 (hf ▸ hx)).trans hj'

theorem quantMod_lower_from_interval_checked {K : ℕ} {Nv : Fin K → ℕ}
    (S : Sample K Nv) (i : Fin K) (x a b : ℝ)
    (hab : a ≤ b) (hobs : ecdfS S i a < ecdfS S i b) (hx : ecdfS S i b ≤ x) :
    a ≤ quantMod S i x := by
  obtain ⟨j,hja,hjb⟩ := ecdfS_increase_witness_checked S i a b hab hobs
  have he := (ecdfS_mono_checked S i hjb).trans hx
  exact hja.le.trans ((quantMod_order_at_observation_checked S i x j).2 he)

theorem gammaHatMin_close_checked {K : ℕ} [NeZero K] (I : Instance K)
    {Nv : Fin K → ℕ} (S : Sample K Nv) (i : Fin K) (δ : ℝ)
    (hi : ∀ j, gammaI I i ≤ gammaI I j)
    (h : ∀ j, |gammaHat I.toPublic S j-gammaI I j| ≤ δ) :
    |gammaHatMin I.toPublic S-gammaI I i| ≤ δ := by
  have hm : gammaHatMin I.toPublic S ≤ gammaHat I.toPublic S i :=
    ciInf_le (finite_range _).bddBelow i
  have hbot : gammaI I i - δ ≤ gammaHatMin I.toPublic S := by
    exact le_ciInf (fun j => by linarith [hi j,(abs_le.mp (h j)).1])
  exact abs_le.mpr ⟨by linarith, by linarith [(abs_le.mp (h i)).2]⟩

theorem dHat_below_row_cutoff_checked {K : ℕ} [NeZero K] (I : Instance K)
    {Nv : Fin K → ℕ} (ω : Sample K Nv) (i : Fin K) (hi : 0 < Nv i) :
    dHat I.toPublic (sales I ω) i ≤ I.yh i := by
  let S := sales I ω
  have hx : gammaHatMin I.toPublic S ≤ gammaHat I.toPublic S i :=
    ciInf_le (finite_range _).bddBelow i
  apply quantMod_upper_from_threshold_checked S i _ (I.yh i)
    ⟨⟨0,hi⟩,min_le_right _ _⟩
  apply hx.trans
  unfold gammaHat ecdfS
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsub : (Finset.univ.filter (fun j => S i j < I.yh i)) ⊆
      (Finset.univ.filter (fun j => S i j ≤ I.yh i)) := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.le⟩
  exact_mod_cast Finset.card_le_card hsub

end OfflineCensoredPricing.Identifiability


namespace OfflineCensoredPricing.Identifiability
open MeasureTheory Set Filter
open scoped BigOperators Topology

/-- An interval strictly inside the observable continuous support
carries positive probability, even with arbitrary hidden mass at or
beyond the inventory cutoff. -/
theorem continuous_visible_interval_pos_checked {K : ℕ} (I : Instance K)
    [IsProbabilityMeasure I.μξ]
    (f : ℝ → ℝ) (ell a b : ℝ) (hg : 0 < I.g)
    (hd : I.μξ.restrict (Iio (lam I)) =
      (volume.restrict (Iio (lam I))).withDensity (fun x => ENNReal.ofReal (f x)))
    (hf : ∀ x ∈ Ico ell (lam I), I.g ≤ f x)
    (ha : ell ≤ a) (hab : a < b) (hb : b ≤ lam I) :
    0 < I.μξ.real (Ioo a b) := by
  have hs : Ioo a b ⊆ Iio (lam I) := fun x hx => hx.2.trans_le hb
  have he : I.μξ (Ioo a b) = ∫⁻ x in Ioo a b, ENNReal.ofReal (f x) := by
    calc
      _ = I.μξ.restrict (Iio (lam I)) (Ioo a b) := by
        rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hs]
      _ = _ := by
        rw [hd, withDensity_apply _ measurableSet_Ioo, Measure.restrict_restrict_of_subset hs]
  have hl : ENNReal.ofReal I.g * ENNReal.ofReal (b-a) ≤ I.μξ (Ioo a b) := by
    rw [he, ← Real.volume_Ioo]
    have hm : (∫⁻ _ : ℝ in Ioo a b, ENNReal.ofReal I.g) ≤
        ∫⁻ x in Ioo a b, ENNReal.ofReal (f x) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with x hx
      exact ENNReal.ofReal_le_ofReal (hf x ⟨ha.trans hx.1.le, hx.2.trans_le hb⟩)
    simpa [lintegral_const] using hm
  have hp : 0 < ENNReal.ofReal I.g * ENNReal.ofReal (b-a) := by
    rw [← ENNReal.ofReal_mul hg.le]
    exact ENNReal.ofReal_pos.mpr (mul_pos hg (sub_pos.mpr hab))
  rw [measureReal_def]
  exact ENNReal.toReal_pos (hp.trans_le hl).ne' (measure_ne_top _ _)

/-- A positive-measure interval lying between nested events forces
a strict difference between their probabilities. -/
theorem strict_probability_of_separated_sets_checked {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {s t u : Set α}
    (hs : MeasurableSet s) (hst : s ⊆ t) (hu : u ⊆ t \ s) (hp : 0 < μ.real u) :
    μ.real s < μ.real t := by
  have hh := hp.trans_le (measureReal_mono hu)
  rwa [measureReal_sdiff hst hs, sub_pos] at hh

end OfflineCensoredPricing.Identifiability


namespace OfflineCensoredPricing.Identifiability
open MeasureTheory Set Filter
open scoped BigOperators Topology

/-- Uniform recovery of the common regression response in the
continuous branch. The limiting percentile is the smallest true
historical inventory cutoff; there is no need to estimate the full
uncensored demand distribution. -/
theorem continuous_quantile_responses_consistent_checked {K : ℕ} [NeZero K] (I : Instance K)
    [IsProbabilityMeasure I.μξ] (H : UnitHoeffding I.μξ)
    (f : ℝ → ℝ) (ell : ℝ) (hg : 0 < I.g)
    (hd : I.μξ.restrict (Iio (lam I)) =
      (volume.restrict (Iio (lam I))).withDensity (fun x => ENNReal.ofReal (f x)))
    (hf : ∀ x ∈ Ico ell (lam I), I.g ≤ f x) (hEll : I.μξ (Iio ell) = 0)
    (hγ : ∀ i, 0 < gammaI I i) :
    ∃ c : ℝ, ∀ {τ η : ℝ}, 0 < τ → 0 < η →
    ∃ N : ℕ, ∀ Nv : Fin K → ℕ, (∀ i, N ≤ Nv i) →
      (dataLaw I Nv).real {ω : Sample K Nv | ∃ i,
        τ < |dHat I.toPublic (sales I ω) i - (c-I.b*I.p i)|} < η := by
  classical
  let cut (i : Fin K) := I.yh i+I.b*I.p i
  obtain ⟨i₀, -, hmin⟩ := Finset.exists_min_image Finset.univ cut Finset.univ_nonempty
  let c := cut i₀
  let G := gammaI I i₀
  have hc (i : Fin K) : c ≤ cut i := hmin i (Finset.mem_univ _)
  have hlam (i : Fin K) : cut i ≤ lam I := le_ciSup (finite_range cut).bddAbove i
  have hminG (i : Fin K) : G ≤ gammaI I i := measureReal_mono (Iio_subset_Iio (hc i))
  have hell : ell < c := by
    by_contra! hle
    have hh := measureReal_mono (μ := I.μξ) (Iio_subset_Iio hle)
    have h0 : I.μξ.real (Iio ell) = 0 := by rw [measureReal_def,hEll,ENNReal.toReal_zero]
    exact (not_lt_of_ge (hh.trans h0.le)) (hγ i₀)
  refine ⟨c, ?_⟩
  intro τ η hτ hη
  let r := min (τ/2) ((c-ell)/2)
  let a := c-r
  let b := c-r/2
  let z := c+τ/2
  have hr : 0 < r := lt_min (by linarith) (by linarith)
  have hrt : r ≤ τ/2 := min_le_left _ _
  have hre : r ≤ (c-ell)/2 := min_le_right _ _
  have ha : ell ≤ a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a,b]; linarith
  have hbc : b < c := by dsimp [b]; linarith
  have hac : a < c := hab.trans hbc
  have hcz : c < z := by dsimp [z]; linarith
  have hzτ : z < c+τ := by dsimp [z]; linarith
  let m (x : ℝ) := I.μξ.real (Iic x)
  have hg₁ : m a < m b := by
    apply strict_probability_of_separated_sets_checked I.μξ measurableSet_Iic
      (Iic_subset_Iic.mpr hab.le) (u := Ioo a b)
    · intro x hx
      exact ⟨hx.2.le, not_le.mpr hx.1⟩
    · exact continuous_visible_interval_pos_checked I f ell a b hg hd hf ha hab
        (hbc.le.trans (hlam i₀))
  have hg₂ : m b < G := by
    change m b < I.μξ.real (Iio c)
    apply strict_probability_of_separated_sets_checked I.μξ measurableSet_Iic
      (fun x hx => (mem_Iic.mp hx).trans_lt hbc) (u := Ioo b c)
    · intro x hx
      exact ⟨hx.2, not_le.mpr hx.1⟩
    · exact continuous_visible_interval_pos_checked I f ell b c hg hd hf
        (ha.trans hab.le) hbc (hlam i₀)
  have hg₃ (hz : z < lam I) : G < m z := by
    change I.μξ.real (Iio c) < m z
    apply strict_probability_of_separated_sets_checked I.μξ measurableSet_Iio
      (fun x hx => (mem_Iio.mp hx).le.trans hcz.le) (u := Ioo c z)
    · intro x hx
      exact ⟨hx.2.le, not_lt.mpr hx.1.le⟩
    · exact continuous_visible_interval_pos_checked I f ell c z hg hd hf
        (ha.trans hac.le) hcz hz.le
  let d := min ((m b-m a)/4) (min ((G-m b)/4)
    (if z < lam I then (m z-G)/4 else 1))
  have hdpos : 0 < d := by
    dsimp [d]
    apply lt_min (by linarith)
    apply lt_min (by linarith)
    split_ifs with hh
    · linarith [hg₃ hh]
    · norm_num
  have hd₁ : d ≤ (m b-m a)/4 := min_le_left _ _
  have hd₂ : d ≤ (G-m b)/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hd₃ (hh : z < lam I) : d ≤ (m z-G)/4 := by
    have he := (min_le_right ((m b-m a)/4) _).trans
      (min_le_right ((G-m b)/4) (if z < lam I then (m z-G)/4 else 1))
    simpa [d, hh] using he
  let T (i : Fin K) : Finset (Set ℝ) := {Iio (cut i),Iic a,Iic b,Iic z}
  obtain ⟨N,hN⟩ := finite_empirical_errors_small_checked I H T (by
    intro i Z hZ
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hZ
    rcases hZ with rfl | rfl | rfl | rfl
    · exact measurableSet_Iio
    all_goals exact measurableSet_Iic) hdpos hη
  refine ⟨max N 1, fun Nv hNv => ?_⟩
  let E : Set (Sample K Nv) := {ω | ∃ i, ∃ Z ∈ T i,
    d < |empiricalFraction (ω i) Z - I.μξ.real Z|}
  let _ : IsProbabilityMeasure (dataLaw I Nv) := by unfold dataLaw; infer_instance
  apply (measureReal_mono (s₂ := E) ?_).trans_lt (hN Nv (fun i => (le_max_left _ _).trans (hNv i)))
  rintro ω ⟨i,hbad⟩
  by_contra he
  have good (j : Fin K) (Z : Set ℝ) (hZ : Z ∈ T j) :
      |empiricalFraction (ω j) Z-I.μξ.real Z| ≤ d :=
    le_of_not_gt (fun h => he ⟨j,Z,hZ,h⟩)
  let S := sales I ω
  let u := gammaHatMin I.toPublic S
  let sh := I.b*I.p i
  have hi (j : Fin K) : 0 < Nv j := lt_of_lt_of_le Nat.zero_lt_one
    ((le_max_right _ _).trans (hNv j))
  have hfit : |u-G| ≤ d := by
    apply gammaHatMin_close_checked I S i₀ d hminG
    intro j
    rw [show gammaHat I.toPublic S j = empiricalFraction (ω j) (Iio (cut j)) from gammaHat_sales_checked I ω j]
    exact good j _ (by simp [T])
  have ha' : |ecdfS S i (a-sh)-m a| ≤ d := by
    rw [ecdfS_sales_below_cut_checked I ω i a (hac.trans_le (hc i))]
    exact good i _ (by simp [T])
  have hb' : |ecdfS S i (b-sh)-m b| ≤ d := by
    rw [ecdfS_sales_below_cut_checked I ω i b (hbc.trans_le (hc i))]
    exact good i _ (by simp [T])
  have hObs : ecdfS S i (a-sh) < ecdfS S i (b-sh) := by
    linarith [(abs_le.mp ha').2, (abs_le.mp hb').1]
  have hUb : ecdfS S i (b-sh) ≤ u := by
    linarith [(abs_le.mp hb').2, (abs_le.mp hfit).1]
  have hLow : a-sh ≤ dHat I.toPublic S i :=
    quantMod_lower_from_interval_checked S i u (a-sh) (b-sh) (sub_le_sub_right hab.le _) hObs hUb
  have hUp : dHat I.toPublic S i ≤ c+τ-sh := by
    by_cases hclose : cut i ≤ c+τ
    · have hhh := dHat_below_row_cutoff_checked I ω i (hi i)
      change I.yh i+sh ≤ c+τ at hclose
      linarith
    have hzc : z < cut i := hzτ.trans (lt_of_not_ge hclose)
    have hz' : |ecdfS S i (z-sh)-m z| ≤ d := by
      rw [ecdfS_sales_below_cut_checked I ω i z hzc]
      exact good i _ (by simp [T])
    have hU : u ≤ ecdfS S i (z-sh) := by
      linarith [(abs_le.mp hz').1,(abs_le.mp hfit).2,hd₃ (hzc.trans_le (hlam i))]
    obtain ⟨j,_,hj⟩ := ecdfS_increase_witness_checked S i (a-sh) (b-sh)
      (sub_le_sub_right hab.le _) hObs
    have hj' : S i j ≤ z-sh := hj.trans (sub_le_sub_right (hbc.trans hcz).le _)
    have hh := quantMod_upper_from_threshold_checked S i u (z-sh) ⟨j,hj'⟩ hU
    exact hh.trans (sub_le_sub_right hzτ.le _)
  change τ < |dHat I.toPublic S i-(c-sh)| at hbad
  apply (not_lt_of_ge (abs_le.mpr ⟨?_,?_⟩)) hbad
  · dsimp [a] at hLow
    linarith
  · linarith

end OfflineCensoredPricing.Identifiability


namespace OfflineCensoredPricing.Identifiability
open MeasureTheory Set Filter
open scoped BigOperators Topology

/-- Fixed-law slope consistency in the actual algorithm's continuous
branch. Its proof uses finitely many observations bracketing the
smallest cutoff, rather than a rate assumed uniformly over laws. -/
theorem bHat_fixed_continuous_consistency_checked {K : ℕ} [NeZero K] (I : Instance K)
    [IsProbabilityMeasure I.μξ] (H : UnitHoeffding I.μξ)
    (f : ℝ → ℝ) (ell : ℝ) (hg : 0 < I.g)
    (hd : I.μξ.restrict (Iio (lam I)) =
      (volume.restrict (Iio (lam I))).withDensity (fun x => ENNReal.ofReal (f x)))
    (hf : ∀ x ∈ Ico ell (lam I), I.g ≤ f x) (hEll : I.μξ (Iio ell) = 0)
    (hγ : ∀ i, 0 < gammaI I i) (hlo : I.blo ≤ I.b) (hhi : I.b ≤ I.bhi)
    (hK : 2 ≤ K) (hp : Function.Injective I.p)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ N : ℕ, ∀ Nv : Fin K → ℕ, (∀ i, N ≤ Nv i) →
      (dataLaw I Nv).real {ω : Sample K Nv | ε < |bHat I.toPublic (sales I ω) - I.b|} < η := by
  obtain ⟨c, hresp⟩ := continuous_quantile_responses_consistent_checked I H f ell hg hd hf hEll hγ
  let w := centeredPrice I.toPublic
  let den := ∑ i, (w i)^2
  have hden : 0 < den := centeredPrice_den_positive_checked I.toPublic hK hp
  let C := (∑ i, |w i|)/den
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let τ := ε/(C+1)
  have ht : 0 < τ := div_pos hε (by linarith)
  have hCt : C*τ ≤ ε := by
    have hh : τ*(C+1) = ε := div_mul_cancel₀ _ (by linarith)
    nlinarith
  obtain ⟨N,hN⟩ := hresp ht hη
  refine ⟨N, fun Nv hNv => ?_⟩
  let E : Set (Sample K Nv) := {ω | ∃ i,
    τ < |dHat I.toPublic (sales I ω) i - (c-I.b*I.p i)|}
  let _ : IsProbabilityMeasure (dataLaw I Nv) := by unfold dataLaw; infer_instance
  apply (measureReal_mono (s₂ := E) ?_).trans_lt (hN Nv hNv)
  intro ω hω
  by_contra hn
  have hh (i : Fin K) : |dHat I.toPublic (sales I ω) i-(c-I.b*I.p i)| ≤ τ :=
    le_of_not_gt (fun hi => hn ⟨i,hi⟩)
  have he := exact_bHat_response_transfer_checked I.toPublic (sales I ω) c I.b τ hlo hhi hden hh
  change |bHat I.toPublic (sales I ω)-I.b| ≤ (∑ i, |w i| * τ)/den at he
  rw [← Finset.sum_mul, mul_comm (∑ i, |w i|) τ, mul_div_assoc, mul_comm τ] at he
  exact (not_lt_of_ge (he.trans hCt)) hω

/-- Every law allowed by Assumption 1 yields an asymptotically
accurate slope for the actual D2ACD algorithm. -/
theorem bHat_standing_consistency_checked {K : ℕ} [NeZero K] (I : Instance K)
    [IsProbabilityMeasure I.μξ] (h : I.Standing) (H : UnitHoeffding I.μξ)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ N : ℕ, ∀ Nv : Fin K → ℕ, (∀ i, N ≤ Nv i) →
      (dataLaw I Nv).real {ω : Sample K Nv | ε < |bHat I.toPublic (sales I ω) - I.b|} < η := by
  obtain ⟨_,_,_,_,_,hlo,hhi,hK,hp,_,_,_,hγ,hA⟩ := h
  obtain ⟨hg, hdis | hcon⟩ := hA
  · obtain ⟨M,β,hM,hβ,hlt,hpos,hmass,_⟩ := hdis
    exact bHat_fixed_discrete_consistency_checked I H β hM hβ hlt hmass hpos hγ hlo hhi hK hp hε hη
  · obtain ⟨f,_,_,hd,ell,hEll,hf⟩ := hcon
    exact bHat_fixed_continuous_consistency_checked I H f ell hg hd hf hEll hγ hlo hhi hK hp hε hη

end OfflineCensoredPricing.Identifiability


namespace OfflineCensoredPricing.Identifiability
open MeasureTheory Set Filter
open scoped BigOperators Topology

/-- The actual algorithm is near-optimal for either branch of the exact
standing assumptions, using fixed-law rather than uniform finite-sample rates. -/
theorem actual_pricing_near_optimal_checked {K : ℕ} [NeZero K] (I : Instance K)
    [IsProbabilityMeasure I.μξ] (h : I.Standing) (H : UnitHoeffding I.μξ)
    (bridge : DeterministicPricingBridge I)
    (hstar : pStarMax I = pStarMin I) :
    NearOptimal I (d2acd I.toPublic) := by
  intro ε hε η hη
  obtain ⟨N,hN⟩ := fitted_envelopes_consistent_from_slope_checked I h H (bHat_standing_consistency_checked I h H)
    (by linarith : 0 < ε/8) hη
  refine ⟨max N 1, fun Nv hNv => ?_⟩
  have hh (i : Fin K) : max N 1 ≤ Nv i := hNv.trans (ciInf_le (finite_range Nv).bddBelow i)
  let E : Set (Sample K Nv) := {ω | ∃ q ∈ Icc I.plo I.phi,
    ε/8 < |RHatMax I.toPublic (sales I ω) q-trueMaxFormula I q| ∨
    ε/8 < |RHatMin I.toPublic (sales I ω) q-trueMinFormula I q|}
  have hreal : (dataLaw I Nv).real E < η := hN Nv (fun i => (le_max_left _ _).trans (hh i))
  let _ : IsProbabilityMeasure (dataLaw I Nv) := by unfold dataLaw; infer_instance
  have hEN : dataLaw I Nv E ≤ ENNReal.ofReal η := by
    apply (ENNReal.toReal_le_toReal (measure_ne_top (dataLaw I Nv) E) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hη.le]
    exact hreal.le
  refine (measure_mono (t := E) ?_).trans hEN
  intro ω hbad
  by_contra hn
  have hgood (q : ℝ) (hq : q ∈ Icc I.plo I.phi) :
      |RHatMax I.toPublic (sales I ω) q-trueMaxFormula I q| ≤ ε/8 ∧
      |RHatMin I.toPublic (sales I ω) q-trueMinFormula I q| ≤ ε/8 := by
    exact ⟨le_of_not_gt (fun h => hn ⟨q,hq,Or.inl h⟩),
      le_of_not_gt (fun h => hn ⟨q,hq,Or.inr h⟩)⟩
  have hsize (i : Fin K) : 0 < Nv i := lt_of_lt_of_le Nat.zero_lt_one
    ((le_max_right _ _).trans (hh i))
  have hg := actual_good_data_low_regret_checked I h bridge hstar ω hsize (ε/8) hgood
  change ε ≤ worstLoss I (d2acd I.toPublic Nv (sales I ω)) at hbad
  linarith

theorem d2acd_exact_valid_checked {K : ℕ} [NeZero K] (P : Public K)
    (hab : P.plo ≤ P.phi) : Valid P (d2acd P) := by
  classical
  intro Nv S
  have ha : P.plo ∈ Icc P.plo P.phi := ⟨le_rfl,hab⟩
  unfold d2acd
  split_ifs with hzero
  · exact ha
  unfold pD2ACD
  split_ifs with hn
  · have hb : BddAbove (pD2ACDSet P S) := ⟨P.phi, fun _ hx => hx.1.2⟩
    obtain ⟨z,hz⟩ := hn
    exact ⟨hz.1.1.trans (le_csSup hb hz), csSup_le ⟨z,hz⟩ (fun x hx => hx.1.2)⟩
  · exact ha

def DeterministicPricingLower {K : ℕ} (I : Instance K) : Prop :=
  pStarMax I ≠ pStarMin I →
    0 < gam I * I.b / (Real.sqrt (gam I) + 1)^2 * (pStarMax I-pStarMin I)^2 ∧
    ∀ q ∈ Icc I.plo I.phi,
      gam I * I.b / (Real.sqrt (gam I) + 1)^2 * (pStarMax I-pStarMin I)^2 ≤ worstLoss I q

theorem not_identifiable_of_loss_floor_checked {K : ℕ} [NeZero K] (I : Instance K)
    [IsProbabilityMeasure I.μξ] {c : ℝ} (hc : 0 < c)
    (hfloor : ∀ q ∈ Icc I.plo I.phi, c ≤ worstLoss I q) : ¬Identifiable I := by
  rintro ⟨A,hv,hn⟩
  obtain ⟨N,hN⟩ := hn c hc (1/2) (by norm_num)
  let Nv : Fin K → ℕ := fun _ => N
  have hNv : N ≤ Nmin Nv := le_ciInf (fun _ => le_rfl)
  have he : {ω : Sample K Nv | c ≤ worstLoss I (A Nv (sales I ω))} = Set.univ := by
    ext ω
    simp only [mem_setOf_eq, mem_univ, iff_true]
    exact hfloor _ (hv Nv (sales I ω))
  have hh := hN Nv hNv
  let _ : IsProbabilityMeasure (dataLaw I Nv) := by unfold dataLaw; infer_instance
  rw [he,measure_univ] at hh
  have hb : ENNReal.ofReal (1/2) < 1 := by
    exact ENNReal.ofReal_lt_one.mpr (by norm_num)
  exact (not_lt_of_ge hh) hb

/-- All conclusions of the site's main theorem. The three historical
deterministic results and bounded Hoeffding statement are explicit
inputs so their independently checked platform proofs can be imported. -/
theorem theorem_one_from_verified_dependencies_checked {K : ℕ} [NeZero K]
    (I : Instance K) (hI : I.Standing) (H : UnitHoeffding I.μξ)
    (hDet : DeterministicPricingBridge I) (hLower : DeterministicPricingLower I) :
    (Valid I.toPublic (d2acd I.toPublic) ∧
      (pStarMax I = pStarMin I → NearOptimal I (d2acd I.toPublic))) ∧
    (pStarMax I ≠ pStarMin I →
      0 < gam I * I.b / (Real.sqrt (gam I) + 1)^2 * (pStarMax I-pStarMin I)^2 ∧
      ∀ q ∈ Icc I.plo I.phi,
        gam I * I.b / (Real.sqrt (gam I) + 1)^2 * (pStarMax I-pStarMin I)^2 ≤ worstLoss I q) ∧
    (Identifiable I ↔ pStarMax I = pStarMin I) := by
  let _ : IsProbabilityMeasure I.μξ := hI.1
  have hV := d2acd_exact_valid_checked I.toPublic hI.2.2.2.1.le
  have hNear : pStarMax I = pStarMin I → NearOptimal I (d2acd I.toPublic) :=
    actual_pricing_near_optimal_checked I hI H hDet
  refine ⟨⟨hV,hNear⟩,hLower,?_⟩
  constructor
  · intro h
    by_contra hn
    obtain ⟨hp,hl⟩ := hLower hn
    exact not_identifiable_of_loss_floor_checked I hp hl h
  · intro h
    exact ⟨d2acd I.toPublic,hV,hNear h⟩

end OfflineCensoredPricing.Identifiability

namespace OfflineCensoredPricing.Identifiability
open MeasureTheory Set Filter
open scoped BigOperators Topology

theorem pricing_bridge_of_prop2_prop7_checked {K : ℕ} (I : Instance K)
    (hb : 0 < I.b)
    (hl : ∀ q ∈ Icc I.plo I.phi, q < pTilde I → Rmax I q = RF I I.μξ q ∧ Rmin I q = RF I I.μξ q)
    (hh : ∀ q ∈ Icc I.plo I.phi, pTilde I ≤ q → Rmax I q = R1 I q ∧ Rmin I q = R2 I q)
    (hw : ∀ q ∈ Icc I.plo I.phi,
      worstLoss I q = max (Rmax I (pStarMax I)-Rmax I q) (Rmin I (pStarMin I)-Rmin I q)) :
    DeterministicPricingBridge I := by
  refine ⟨?_,?_,hw⟩
  · intro q hq
    unfold trueMaxFormula
    split_ifs with h
    · exact (hl q hq h).1.trans (clipped_true_revenue_below_switch_checked I hb q h.le).symm
    · exact (hh q hq (le_of_not_gt h)).1
  · intro q hq
    unfold trueMinFormula
    split_ifs with h
    · exact (hl q hq h).2.trans (clipped_true_revenue_below_switch_checked I hb q h.le).symm
    · exact (hh q hq (le_of_not_gt h)).2

theorem pricing_loss_nonnegative_checked {K : ℕ} [NeZero K] (I : Instance K)
    (h : I.Standing) (H : DeterministicPricingBridge I) (q : ℝ) (hq : q ∈ Icc I.plo I.phi) :
    0 ≤ worstLoss I q := by
  let _ : IsProbabilityMeasure I.μξ := h.1
  obtain ⟨hf,_,hw⟩ := H
  have ha := true_formula_continuous_checked I h
  have hfe : pStarMax I = argmaxIcc I.plo I.phi (trueMaxFormula I) :=
    argmaxIcc_congr_restrict_checked _ _ (Rmax I) _ hf
  have hmax := largest_Icc_maximizer_checked I.plo I.phi h.2.2.2.1.le _ ha.1
  have hp : pStarMax I ∈ Icc I.plo I.phi := hfe ▸ hmax.1
  have hh : Rmax I q ≤ Rmax I (pStarMax I) := by
    rw [hf q hq, hf _ hp, hfe]
    exact hmax.2 q hq
  rw [hw q hq]
  exact (sub_nonneg.mpr hh).trans (le_max_left _ _)

theorem pricing_loss_floor_positive_checked {K : ℕ} [NeZero K] (I : Instance K)
    (h : I.Standing) (hne : pStarMax I ≠ pStarMin I) :
    0 < gam I * I.b / (Real.sqrt (gam I) + 1)^2 * (pStarMax I-pStarMin I)^2 := by
  let _ : IsProbabilityMeasure I.μξ := h.1
  have hb : 0 < I.b := h.2.2.2.2.1.trans_le h.2.2.2.2.2.1
  have hgam : ∀ i, 0 < gammaI I i := by
    have H := h
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,H,_⟩ := H
    exact H
  let i : Fin K := ⟨0, Nat.pos_of_ne_zero (NeZero.ne K)⟩
  have hi : I.yh i+I.b*I.p i ≤ lam I := le_ciSup (finite_range (fun j => I.yh j + I.b*I.p j)).bddAbove i
  have hg : 0 < gam I := (hgam i).trans_le (measureReal_mono (Iio_subset_Iio hi))
  exact mul_pos (div_pos (mul_pos hg hb) (by positivity)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))

theorem pricing_lower_of_delta_checked {K : ℕ} [NeZero K] (I : Instance K)
    (h : I.Standing) (H : DeterministicPricingBridge I)
    (hDelta : pStarMax I ≠ pStarMin I →
      gam I * I.b / (Real.sqrt (gam I) + 1)^2 * (pStarMax I-pStarMin I)^2 ≤ Delta I) :
    DeterministicPricingLower I := by
  intro hne
  refine ⟨pricing_loss_floor_positive_checked I h hne, ?_⟩
  intro q hq
  have hh : BddBelow (worstLoss I '' Icc I.plo I.phi) := by
    refine ⟨0, ?_⟩
    rintro z ⟨x,hx,rfl⟩
    exact pricing_loss_nonnegative_checked I h H x hx
  exact (hDelta hne).trans (csInf_le hh ⟨q,hq,rfl⟩)

end OfflineCensoredPricing.Identifiability

open OfflineCensoredPricing.Identifiability MeasureTheory Set

theorem solution {K : ℕ} [NeZero K] (I : Instance K) (hI : I.Standing) :
    (Valid I.toPublic (d2acd I.toPublic) ∧
      (pStarMax I = pStarMin I → NearOptimal I (d2acd I.toPublic))) ∧
    (pStarMax I ≠ pStarMin I →
      0 < gam I * I.b / (Real.sqrt (gam I) + 1) ^ 2 * (pStarMax I - pStarMin I) ^ 2 ∧
      ∀ q ∈ Icc I.plo I.phi,
        gam I * I.b / (Real.sqrt (gam I) + 1) ^ 2 * (pStarMax I - pStarMin I) ^ 2 ≤
          worstLoss I q) ∧
    (Identifiable I ↔ pStarMax I = pStarMin I) := by
  let _ : IsProbabilityMeasure I.μξ := hI.1
  have hb : 0 < I.b := hI.2.2.2.2.1.trans_le hI.2.2.2.2.2.1
  have H : UnitHoeffding I.μξ := by
    intro θ hθ hbnd n δ hδ
    simpa [UnderstandingML.iidLaw] using
      UnderstandingML.hoeffding_inequality I.μξ θ hθ (a := 0) (b := 1) hbnd n hδ
  have hDet : DeterministicPricingBridge I := by
    apply pricing_bridge_of_prop2_prop7_checked I hb
    · intro q hq hlt
      obtain ⟨_,_,hmax,hmin⟩ := proposition_2 I hI q hq
      exact ⟨by simpa only [if_pos hlt] using hmax, by simpa only [if_pos hlt] using hmin⟩
    · intro q hq hge
      obtain ⟨_,_,hmax,hmin⟩ := proposition_2 I hI q hq
      exact ⟨by simpa only [if_neg (not_lt.mpr hge)] using hmax,
        by simpa only [if_neg (not_lt.mpr hge)] using hmin⟩
    · exact fun q hq => (proposition_7 I hI q hq).2
  have hLower : DeterministicPricingLower I := fun hne =>
    ⟨pricing_loss_floor_positive_checked I hI hne, (proposition_6 I hI hne).2⟩
  exact theorem_one_from_verified_dependencies_checked I hI H hDet hLower
